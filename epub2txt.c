/*
 * epub2txt - convert an EPUB file to plain text
 *
 * Usage:
 *   epub2txt book.epub          -> writes book.txt
 *   epub2txt all                -> converts every .epub in this directory and
 *                                  in all of its subdirectories, recursively
 *   epub2txt folder             -> converts every .epub in the current directory
 *   epub2txt                    -> prompts for a filename (or "all"/"folder")
 *
 * Build:
 *   cc -O2 -o epub2txt epub2txt.c -lz
 *
 * The EPUB format is a ZIP archive. This program implements a minimal
 * ZIP reader (central directory parsing, stored + deflate entries via
 * zlib) and a small HTML-to-text converter. It reads the OPF package
 * document to discover the spine (reading order) of XHTML documents.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <errno.h>
#include <dirent.h>
#include <sys/stat.h>
#include <zlib.h>

/* ------------------------------------------------------------------ */
/* Dynamic byte buffer                                                */
/* ------------------------------------------------------------------ */

typedef struct {
    unsigned char *data;
    size_t len;
    size_t cap;
} Buf;

static void buf_init(Buf *b) {
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
}

static void buf_free(Buf *b) {
    free(b->data);
    b->data = NULL;
    b->len = b->cap = 0;
}

static int buf_reserve(Buf *b, size_t extra) {
    if (b->len + extra <= b->cap)
        return 0;
    size_t ncap = b->cap ? b->cap : 256;
    while (ncap < b->len + extra)
        ncap *= 2;
    unsigned char *nd = realloc(b->data, ncap);
    if (!nd)
        return -1;
    b->data = nd;
    b->cap = ncap;
    return 0;
}

static int buf_append(Buf *b, const void *src, size_t n) {
    if (buf_reserve(b, n) != 0)
        return -1;
    memcpy(b->data + b->len, src, n);
    b->len += n;
    return 0;
}

static int buf_append_str(Buf *b, const char *s) {
    return buf_append(b, s, strlen(s));
}

static int buf_append_char(Buf *b, char c) {
    return buf_append(b, &c, 1);
}

/* ------------------------------------------------------------------ */
/* Little-endian helpers                                              */
/* ------------------------------------------------------------------ */

static unsigned int rd16(const unsigned char *p) {
    return (unsigned int)p[0] | ((unsigned int)p[1] << 8);
}

static unsigned long rd32(const unsigned char *p) {
    return (unsigned long)p[0] | ((unsigned long)p[1] << 8) |
           ((unsigned long)p[2] << 16) | ((unsigned long)p[3] << 24);
}

/* ------------------------------------------------------------------ */
/* ZIP reader                                                         */
/* ------------------------------------------------------------------ */

typedef struct {
    char *name;
    unsigned int method;
    unsigned long comp_size;
    unsigned long uncomp_size;
    unsigned long local_offset;
} ZipEntry;

typedef struct {
    FILE *fp;
    ZipEntry *entries;
    size_t count;
} Zip;

static void zip_close(Zip *z) {
    if (z->fp)
        fclose(z->fp);
    for (size_t i = 0; i < z->count; i++)
        free(z->entries[i].name);
    free(z->entries);
    z->fp = NULL;
    z->entries = NULL;
    z->count = 0;
}

/* Find End Of Central Directory record by scanning backwards. */
static long find_eocd(FILE *fp, long file_size) {
    if (file_size < 22)
        return -1;
    long max_back = file_size < 65557 ? file_size : 65557;
    unsigned char *tail = malloc((size_t)max_back);
    if (!tail)
        return -1;
    long start = file_size - max_back;
    if (fseek(fp, start, SEEK_SET) != 0) {
        free(tail);
        return -1;
    }
    size_t got = fread(tail, 1, (size_t)max_back, fp);
    long found = -1;
    for (long i = (long)got - 22; i >= 0; i--) {
        if (tail[i] == 'P' && tail[i + 1] == 'K' &&
            tail[i + 2] == 5 && tail[i + 3] == 6) {
            found = start + i;
            break;
        }
    }
    free(tail);
    return found;
}

static int zip_open(Zip *z, const char *path) {
    memset(z, 0, sizeof(*z));
    z->fp = fopen(path, "rb");
    if (!z->fp) {
        fprintf(stderr, "error: cannot open '%s': %s\n", path, strerror(errno));
        return -1;
    }
    if (fseek(z->fp, 0, SEEK_END) != 0) {
        zip_close(z);
        return -1;
    }
    long file_size = ftell(z->fp);
    if (file_size < 0) {
        zip_close(z);
        return -1;
    }
    long eocd = find_eocd(z->fp, file_size);
    if (eocd < 0) {
        fprintf(stderr, "error: '%s' is not a valid ZIP/EPUB file\n", path);
        zip_close(z);
        return -1;
    }
    unsigned char e[22];
    if (fseek(z->fp, eocd, SEEK_SET) != 0 || fread(e, 1, 22, z->fp) != 22) {
        zip_close(z);
        return -1;
    }
    unsigned int total = rd16(e + 10);
    unsigned long cd_size = rd32(e + 12);
    unsigned long cd_off = rd32(e + 16);

    if (cd_off == 0xFFFFFFFFUL || total == 0xFFFF) {
        fprintf(stderr, "error: ZIP64 archives are not supported\n");
        zip_close(z);
        return -1;
    }

    unsigned char *cd = malloc(cd_size ? cd_size : 1);
    if (!cd) {
        zip_close(z);
        return -1;
    }
    if (fseek(z->fp, (long)cd_off, SEEK_SET) != 0 ||
        fread(cd, 1, cd_size, z->fp) != cd_size) {
        fprintf(stderr, "error: failed to read ZIP central directory\n");
        free(cd);
        zip_close(z);
        return -1;
    }

    z->entries = calloc(total ? total : 1, sizeof(ZipEntry));
    if (!z->entries) {
        free(cd);
        zip_close(z);
        return -1;
    }

    size_t pos = 0;
    for (unsigned int i = 0; i < total; i++) {
        if (pos + 46 > cd_size)
            break;
        unsigned char *h = cd + pos;
        if (!(h[0] == 'P' && h[1] == 'K' && h[2] == 1 && h[3] == 2))
            break;
        unsigned int method = rd16(h + 10);
        unsigned long comp = rd32(h + 20);
        unsigned long uncomp = rd32(h + 24);
        unsigned int name_len = rd16(h + 28);
        unsigned int extra_len = rd16(h + 30);
        unsigned int comment_len = rd16(h + 32);
        unsigned long local_off = rd32(h + 42);

        if (pos + 46 + name_len > cd_size)
            break;
        char *name = malloc(name_len + 1);
        if (!name)
            break;
        memcpy(name, h + 46, name_len);
        name[name_len] = '\0';

        z->entries[z->count].name = name;
        z->entries[z->count].method = method;
        z->entries[z->count].comp_size = comp;
        z->entries[z->count].uncomp_size = uncomp;
        z->entries[z->count].local_offset = local_off;
        z->count++;

        pos += 46 + name_len + extra_len + comment_len;
    }
    free(cd);
    return 0;
}

static ZipEntry *zip_find(Zip *z, const char *name) {
    for (size_t i = 0; i < z->count; i++) {
        if (strcmp(z->entries[i].name, name) == 0)
            return &z->entries[i];
    }
    return NULL;
}

/* Extract an entry into a newly allocated buffer (NUL-terminated). */
static unsigned char *zip_extract(Zip *z, ZipEntry *e, size_t *out_len) {
    if (fseek(z->fp, (long)e->local_offset, SEEK_SET) != 0)
        return NULL;
    unsigned char lh[30];
    if (fread(lh, 1, 30, z->fp) != 30)
        return NULL;
    if (!(lh[0] == 'P' && lh[1] == 'K' && lh[2] == 3 && lh[3] == 4))
        return NULL;
    unsigned int name_len = rd16(lh + 26);
    unsigned int extra_len = rd16(lh + 28);
    if (fseek(z->fp, (long)(name_len + extra_len), SEEK_CUR) != 0)
        return NULL;

    unsigned char *comp = malloc(e->comp_size ? e->comp_size : 1);
    if (!comp)
        return NULL;
    if (fread(comp, 1, e->comp_size, z->fp) != e->comp_size) {
        free(comp);
        return NULL;
    }

    unsigned char *out = malloc(e->uncomp_size + 1);
    if (!out) {
        free(comp);
        return NULL;
    }

    if (e->method == 0) {
        memcpy(out, comp, e->uncomp_size);
    } else if (e->method == 8) {
        z_stream zs;
        memset(&zs, 0, sizeof(zs));
        if (inflateInit2(&zs, -MAX_WBITS) != Z_OK) {
            free(comp);
            free(out);
            return NULL;
        }
        zs.next_in = comp;
        zs.avail_in = (uInt)e->comp_size;
        zs.next_out = out;
        zs.avail_out = (uInt)e->uncomp_size;
        int rc = inflate(&zs, Z_FINISH);
        inflateEnd(&zs);
        if (rc != Z_STREAM_END) {
            free(comp);
            free(out);
            return NULL;
        }
    } else {
        fprintf(stderr, "warning: unsupported compression method %u for '%s'\n",
                e->method, e->name);
        free(comp);
        free(out);
        return NULL;
    }
    free(comp);
    out[e->uncomp_size] = '\0';
    if (out_len)
        *out_len = e->uncomp_size;
    return out;
}

/* ------------------------------------------------------------------ */
/* Small string helpers                                               */
/* ------------------------------------------------------------------ */

static char *str_dup(const char *s) {
    size_t n = strlen(s) + 1;
    char *d = malloc(n);
    if (d)
        memcpy(d, s, n);
    return d;
}

/* Join a directory prefix and a relative path, normalizing "./" and "../". */
static char *path_join(const char *base, const char *rel) {
    Buf b;
    buf_init(&b);
    if (base && base[0]) {
        buf_append_str(&b, base);
        if (b.len && b.data[b.len - 1] != '/')
            buf_append_char(&b, '/');
    }
    buf_append_str(&b, rel);
    buf_append_char(&b, '\0');

    /* Normalize path segments. */
    char *raw = (char *)b.data;
    char *out = malloc(strlen(raw) + 1);
    if (!out) {
        buf_free(&b);
        return NULL;
    }
    size_t olen = 0;
    char *p = raw;
    while (*p) {
        while (*p == '/')
            p++;
        if (!*p)
            break;
        char *seg = p;
        while (*p && *p != '/')
            p++;
        size_t slen = (size_t)(p - seg);
        if (slen == 1 && seg[0] == '.')
            continue;
        if (slen == 2 && seg[0] == '.' && seg[1] == '.') {
            while (olen > 0 && out[olen - 1] != '/')
                olen--;
            if (olen > 0)
                olen--;
            continue;
        }
        if (olen > 0)
            out[olen++] = '/';
        memcpy(out + olen, seg, slen);
        olen += slen;
    }
    out[olen] = '\0';
    buf_free(&b);
    return out;
}

/* Return directory portion of a path (without trailing slash). */
static char *path_dirname(const char *path) {
    const char *slash = strrchr(path, '/');
    if (!slash)
        return str_dup("");
    size_t n = (size_t)(slash - path);
    char *d = malloc(n + 1);
    if (!d)
        return NULL;
    memcpy(d, path, n);
    d[n] = '\0';
    return d;
}

/* ------------------------------------------------------------------ */
/* HTML to text                                                       */
/* ------------------------------------------------------------------ */

static void decode_entity(const char *ent, size_t len, Buf *out) {
    /* ent points just after '&', len is length up to ';' */
    if (len == 3 && strncmp(ent, "amp", 3) == 0) {
        buf_append_char(out, '&');
    } else if (len == 2 && strncmp(ent, "lt", 2) == 0) {
        buf_append_char(out, '<');
    } else if (len == 2 && strncmp(ent, "gt", 2) == 0) {
        buf_append_char(out, '>');
    } else if (len == 4 && strncmp(ent, "quot", 4) == 0) {
        buf_append_char(out, '"');
    } else if (len == 4 && strncmp(ent, "apos", 4) == 0) {
        buf_append_char(out, '\'');
    } else if (len == 4 && strncmp(ent, "nbsp", 4) == 0) {
        buf_append_char(out, ' ');
    } else if (len >= 2 && ent[0] == '#') {
        long code = 0;
        if (ent[1] == 'x' || ent[1] == 'X') {
            for (size_t i = 2; i < len; i++) {
                char c = ent[i];
                if (c >= '0' && c <= '9')
                    code = code * 16 + (c - '0');
                else if (c >= 'a' && c <= 'f')
                    code = code * 16 + (c - 'a' + 10);
                else if (c >= 'A' && c <= 'F')
                    code = code * 16 + (c - 'A' + 10);
                else
                    break;
            }
        } else {
            for (size_t i = 1; i < len; i++) {
                if (ent[i] >= '0' && ent[i] <= '9')
                    code = code * 10 + (ent[i] - '0');
                else
                    break;
            }
        }
        /* Encode as UTF-8. */
        if (code > 0 && code <= 0x10FFFF) {
            unsigned char u[4];
            size_t n = 0;
            if (code < 0x80) {
                u[n++] = (unsigned char)code;
            } else if (code < 0x800) {
                u[n++] = (unsigned char)(0xC0 | (code >> 6));
                u[n++] = (unsigned char)(0x80 | (code & 0x3F));
            } else if (code < 0x10000) {
                u[n++] = (unsigned char)(0xE0 | (code >> 12));
                u[n++] = (unsigned char)(0x80 | ((code >> 6) & 0x3F));
                u[n++] = (unsigned char)(0x80 | (code & 0x3F));
            } else {
                u[n++] = (unsigned char)(0xF0 | (code >> 18));
                u[n++] = (unsigned char)(0x80 | ((code >> 12) & 0x3F));
                u[n++] = (unsigned char)(0x80 | ((code >> 6) & 0x3F));
                u[n++] = (unsigned char)(0x80 | (code & 0x3F));
            }
            buf_append(out, u, n);
        }
    } else {
        /* Unknown entity: emit literally. */
        buf_append_char(out, '&');
        buf_append(out, ent, len);
        buf_append_char(out, ';');
    }
}

/* Tags that should produce a paragraph break. */
static int is_block_tag(const char *tag, size_t len) {
    static const char *blocks[] = {
        "p", "div", "br", "h1", "h2", "h3", "h4", "h5", "h6",
        "li", "tr", "blockquote", "section", "article", "header",
        "footer", "pre", "hr", "table", "ul", "ol", "dl", "dt", "dd",
        NULL
    };
    for (int i = 0; blocks[i]; i++) {
        if (strlen(blocks[i]) == len && strncasecmp(tag, blocks[i], len) == 0)
            return 1;
    }
    return 0;
}

/* Tags whose content should be skipped entirely. */
static int is_skip_tag(const char *tag, size_t len) {
    return (len == 5 && strncasecmp(tag, "style", 5) == 0) ||
           (len == 6 && strncasecmp(tag, "script", 6) == 0) ||
           (len == 4 && strncasecmp(tag, "head", 4) == 0);
}

static void html_to_text(const char *html, Buf *out) {
    const char *p = html;
    int skip_depth = 0;
    char skip_name[16] = {0};
    int pending_space = 0;
    int pending_newline = 0;

    while (*p) {
        if (*p == '<') {
            /* Comment? */
            if (p[1] == '!' && p[2] == '-' && p[3] == '-') {
                const char *end = strstr(p + 4, "-->");
                p = end ? end + 3 : p + strlen(p);
                continue;
            }
            if (p[1] == '!' || p[1] == '?') {
                const char *end = strchr(p, '>');
                p = end ? end + 1 : p + strlen(p);
                continue;
            }
            int closing = (p[1] == '/');
            const char *t = p + (closing ? 2 : 1);
            const char *name_start = t;
            while (*t && (isalnum((unsigned char)*t) || *t == '-' || *t == ':'))
                t++;
            size_t name_len = (size_t)(t - name_start);
            const char *end = strchr(t, '>');
            if (!end)
                break;

            if (skip_depth > 0) {
                if (closing && name_len == strlen(skip_name) &&
                    strncasecmp(name_start, skip_name, name_len) == 0) {
                    skip_depth--;
                } else if (!closing && name_len < sizeof(skip_name) &&
                           is_skip_tag(name_start, name_len)) {
                    skip_depth++;
                }
                p = end + 1;
                continue;
            }

            if (!closing && name_len < sizeof(skip_name) &&
                is_skip_tag(name_start, name_len)) {
                skip_depth = 1;
                memcpy(skip_name, name_start, name_len);
                skip_name[name_len] = '\0';
                p = end + 1;
                continue;
            }

            if (is_block_tag(name_start, name_len)) {
                pending_newline = 1;
                pending_space = 0;
            }
            p = end + 1;
            continue;
        }

        if (*p == '&') {
            const char *semi = strchr(p, ';');
            if (semi && (size_t)(semi - p) <= 10) {
                if (pending_newline) {
                    buf_append_char(out, '\n');
                    pending_newline = 0;
                }
                if (pending_space) {
                    buf_append_char(out, ' ');
                    pending_space = 0;
                }
                decode_entity(p + 1, (size_t)(semi - p - 1), out);
                p = semi + 1;
                continue;
            }
        }

        if (isspace((unsigned char)*p)) {
            if (!pending_newline)
                pending_space = 1;
            p++;
            continue;
        }

        if (pending_newline) {
            buf_append_char(out, '\n');
            pending_newline = 0;
        }
        if (pending_space) {
            buf_append_char(out, ' ');
            pending_space = 0;
        }
        buf_append_char(out, *p);
        p++;
    }
    buf_append_char(out, '\n');
}

/* ------------------------------------------------------------------ */
/* EPUB parsing                                                       */
/* ------------------------------------------------------------------ */

/* Extract an attribute value from a tag string. Returns malloc'd string. */
static char *get_attr(const char *tag, const char *attr) {
    size_t alen = strlen(attr);
    const char *p = tag;
    while ((p = strchr(p, ' ')) != NULL) {
        p++;
        while (*p == ' ')
            p++;
        if (strncasecmp(p, attr, alen) == 0 && p[alen] == '=') {
            p += alen + 1;
            char quote = 0;
            if (*p == '"' || *p == '\'')
                quote = *p++;
            const char *start = p;
            if (quote) {
                while (*p && *p != quote)
                    p++;
            } else {
                while (*p && !isspace((unsigned char)*p) && *p != '>')
                    p++;
            }
            size_t n = (size_t)(p - start);
            char *v = malloc(n + 1);
            if (!v)
                return NULL;
            memcpy(v, start, n);
            v[n] = '\0';
            return v;
        }
    }
    return NULL;
}

/* Find the OPF package document path from META-INF/container.xml. */
static char *find_opf_path(Zip *z) {
    ZipEntry *e = zip_find(z, "META-INF/container.xml");
    if (!e) {
        fprintf(stderr, "error: META-INF/container.xml not found\n");
        return NULL;
    }
    size_t len;
    unsigned char *data = zip_extract(z, e, &len);
    if (!data)
        return NULL;
    char *opf = NULL;
    const char *p = (const char *)data;
    while ((p = strstr(p, "<rootfile")) != NULL) {
        const char *end = strchr(p, '>');
        if (!end)
            break;
        char *tag = malloc((size_t)(end - p) + 1);
        if (!tag)
            break;
        memcpy(tag, p, (size_t)(end - p));
        tag[end - p] = '\0';
        opf = get_attr(tag, "full-path");
        free(tag);
        if (opf)
            break;
        p = end;
    }
    free(data);
    return opf;
}

/* Extract manifest id -> href mapping and spine order from OPF. */
typedef struct {
    char **ids;
    char **hrefs;
    size_t count;
} Manifest;

static void manifest_free(Manifest *m) {
    for (size_t i = 0; i < m->count; i++) {
        free(m->ids[i]);
        free(m->hrefs[i]);
    }
    free(m->ids);
    free(m->hrefs);
    m->ids = m->hrefs = NULL;
    m->count = 0;
}

static const char *manifest_href(Manifest *m, const char *id) {
    for (size_t i = 0; i < m->count; i++) {
        if (strcmp(m->ids[i], id) == 0)
            return m->hrefs[i];
    }
    return NULL;
}

static int parse_opf(const char *opf, Manifest *m, char ***spine, size_t *spine_count) {
    memset(m, 0, sizeof(*m));
    *spine = NULL;
    *spine_count = 0;

    /* Parse manifest items. */
    const char *p = opf;
    while ((p = strstr(p, "<item")) != NULL) {
        const char *end = strchr(p, '>');
        if (!end)
            break;
        char *tag = malloc((size_t)(end - p) + 1);
        if (!tag)
            break;
        memcpy(tag, p, (size_t)(end - p));
        tag[end - p] = '\0';
        char *id = get_attr(tag, "id");
        char *href = get_attr(tag, "href");
        free(tag);
        if (id && href) {
            char **nids = realloc(m->ids, (m->count + 1) * sizeof(char *));
            char **nhrefs = realloc(m->hrefs, (m->count + 1) * sizeof(char *));
            if (!nids || !nhrefs) {
                free(id);
                free(href);
                break;
            }
            m->ids = nids;
            m->hrefs = nhrefs;
            m->ids[m->count] = id;
            m->hrefs[m->count] = href;
            m->count++;
        } else {
            free(id);
            free(href);
        }
        p = end;
    }

    /* Parse spine itemrefs. */
    p = opf;
    while ((p = strstr(p, "<itemref")) != NULL) {
        const char *end = strchr(p, '>');
        if (!end)
            break;
        char *tag = malloc((size_t)(end - p) + 1);
        if (!tag)
            break;
        memcpy(tag, p, (size_t)(end - p));
        tag[end - p] = '\0';
        char *idref = get_attr(tag, "idref");
        free(tag);
        if (idref) {
            char **ns = realloc(*spine, (*spine_count + 1) * sizeof(char *));
            if (!ns) {
                free(idref);
                break;
            }
            *spine = ns;
            (*spine)[*spine_count] = idref;
            (*spine_count)++;
        }
        p = end;
    }
    return 0;
}

/* ------------------------------------------------------------------ */
/* Main conversion                                                    */
/* ------------------------------------------------------------------ */

static int convert(const char *epub_path, const char *out_path) {
    Zip z;
    if (zip_open(&z, epub_path) != 0)
        return 1;

    char *opf_path = find_opf_path(&z);
    if (!opf_path) {
        zip_close(&z);
        return 1;
    }

    ZipEntry *opf_entry = zip_find(&z, opf_path);
    if (!opf_entry) {
        fprintf(stderr, "error: OPF file '%s' not found in archive\n", opf_path);
        free(opf_path);
        zip_close(&z);
        return 1;
    }
    size_t opf_len;
    unsigned char *opf_data = zip_extract(&z, opf_entry, &opf_len);
    if (!opf_data) {
        fprintf(stderr, "error: failed to extract OPF file\n");
        free(opf_path);
        zip_close(&z);
        return 1;
    }

    Manifest m;
    char **spine = NULL;
    size_t spine_count = 0;
    parse_opf((const char *)opf_data, &m, &spine, &spine_count);
    free(opf_data);

    char *opf_dir = path_dirname(opf_path);

    FILE *out = fopen(out_path, "wb");
    if (!out) {
        fprintf(stderr, "error: cannot write '%s': %s\n", out_path, strerror(errno));
        free(opf_dir);
        free(opf_path);
        manifest_free(&m);
        for (size_t i = 0; i < spine_count; i++)
            free(spine[i]);
        free(spine);
        zip_close(&z);
        return 1;
    }

    Buf text;
    buf_init(&text);

    for (size_t i = 0; i < spine_count; i++) {
        const char *href = manifest_href(&m, spine[i]);
        if (!href)
            continue;
        char *full = path_join(opf_dir, href);
        if (!full)
            continue;
        ZipEntry *e = zip_find(&z, full);
        if (!e) {
            fprintf(stderr, "warning: spine item '%s' not found\n", full);
            free(full);
            continue;
        }
        size_t len;
        unsigned char *data = zip_extract(&z, e, &len);
        if (!data) {
            fprintf(stderr, "warning: failed to extract '%s'\n", full);
            free(full);
            continue;
        }
        html_to_text((const char *)data, &text);
        free(data);
        free(full);
    }

    if (text.len > 0)
        fwrite(text.data, 1, text.len, out);
    fclose(out);
    buf_free(&text);

    printf("wrote %s\n", out_path);

    free(opf_dir);
    free(opf_path);
    manifest_free(&m);
    for (size_t i = 0; i < spine_count; i++)
        free(spine[i]);
    free(spine);
    zip_close(&z);
    return 0;
}

/* Derive output path: replace .epub extension with .txt. */
static char *make_output_path(const char *input) {
    size_t n = strlen(input);
    char *out = malloc(n + 5);
    if (!out)
        return NULL;
    memcpy(out, input, n + 1);
    if (n >= 5 && strcasecmp(out + n - 5, ".epub") == 0) {
        strcpy(out + n - 5, ".txt");
    } else {
        strcat(out, ".txt");
    }
    return out;
}

/* ------------------------------------------------------------------ */
/* Batch conversion                                                   */
/* ------------------------------------------------------------------ */

typedef struct {
    char **names;
    size_t count;
    int oom;
} PathList;

static void path_list_free(PathList *l) {
    for (size_t i = 0; i < l->count; i++)
        free(l->names[i]);
    free(l->names);
    l->names = NULL;
    l->count = 0;
}

static void path_list_add(PathList *l, char *path) {
    if (!path) {
        l->oom = 1;
        return;
    }
    char **nn = realloc(l->names, (l->count + 1) * sizeof(char *));
    if (!nn) {
        free(path);
        l->oom = 1;
        return;
    }
    l->names = nn;
    l->names[l->count++] = path;
}

/* Join a directory and a filename. An empty dir means "no prefix". */
static char *path_concat(const char *dir, const char *name) {
    size_t dl = strlen(dir);
    size_t nl = strlen(name);
    int slash = dl > 0 && dir[dl - 1] != '/';
    char *out = malloc(dl + (size_t)slash + nl + 1);
    if (!out)
        return NULL;
    memcpy(out, dir, dl);
    size_t off = dl;
    if (slash)
        out[off++] = '/';
    memcpy(out + off, name, nl + 1);
    return out;
}

static int is_epub_name(const char *name) {
    size_t n = strlen(name);
    return n >= 5 && strcasecmp(name + n - 5, ".epub") == 0;
}

static int cmp_names(const void *a, const void *b) {
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

/* Add the .epub files in dir to the list. When recurse is non-zero the
 * subdirectories are walked as well; symlinks are skipped so that a
 * self-referencing directory cannot loop forever. */
static void collect_epubs(const char *dir, int recurse, PathList *list) {
    DIR *d = opendir(dir);
    if (!d) {
        fprintf(stderr, "warning: cannot read directory '%s': %s\n",
                dir, strerror(errno));
        return;
    }

    /* Paths at the top level are listed without a leading "./". */
    const char *prefix = strcmp(dir, ".") == 0 ? "" : dir;
    char **subdirs = NULL;
    size_t subcount = 0;

    struct dirent *ent;
    while (!list->oom && (ent = readdir(d)) != NULL) {
        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0)
            continue;

        char *full = path_concat(prefix, ent->d_name);
        if (!full) {
            list->oom = 1;
            break;
        }

        struct stat st;
        if (lstat(full, &st) != 0) {
            free(full);
            continue;
        }

        if (S_ISDIR(st.st_mode)) {
            if (recurse) {
                char **ns = realloc(subdirs, (subcount + 1) * sizeof(char *));
                if (!ns) {
                    free(full);
                    list->oom = 1;
                    break;
                }
                subdirs = ns;
                subdirs[subcount++] = full;
                continue;
            }
        } else if (S_ISREG(st.st_mode) && is_epub_name(ent->d_name)) {
            path_list_add(list, full);
            continue;
        }
        free(full);
    }
    closedir(d);

    for (size_t i = 0; i < subcount; i++) {
        collect_epubs(subdirs[i], recurse, list);
        free(subdirs[i]);
    }
    free(subdirs);
}

/* Convert every path in the list, returning non-zero on any failure. */
static int convert_list(PathList *list, const char *none_msg) {
    if (list->oom) {
        fprintf(stderr, "error: out of memory\n");
        path_list_free(list);
        return 1;
    }

    if (list->count == 0) {
        printf("%s\n", none_msg);
        path_list_free(list);
        return 1;
    }

    qsort(list->names, list->count, sizeof(char *), cmp_names);

    int failures = 0;
    for (size_t i = 0; i < list->count; i++) {
        printf("[%zu/%zu] %s\n", i + 1, list->count, list->names[i]);
        char *out_path = make_output_path(list->names[i]);
        if (!out_path) {
            fprintf(stderr, "error: out of memory\n");
            failures++;
            continue;
        }
        if (convert(list->names[i], out_path) != 0)
            failures++;
        free(out_path);
    }

    printf("converted %zu of %zu file%s\n",
           list->count - (size_t)failures, list->count,
           list->count == 1 ? "" : "s");

    path_list_free(list);
    return failures ? 1 : 0;
}

/* Convert every .epub file in the current directory. */
static int convert_here(void) {
    PathList list = {NULL, 0, 0};
    collect_epubs(".", 0, &list);
    return convert_list(&list, "no .epub files found in the current directory");
}

/* Convert every .epub file in the current directory and its subdirectories. */
static int convert_recursive(void) {
    PathList list = {NULL, 0, 0};
    collect_epubs(".", 1, &list);
    return convert_list(&list,
                        "no .epub files found in the current directory "
                        "or its subdirectories");
}

int main(int argc, char **argv) {
    char *input = NULL;
    char input_buf[4096];

    if (argc >= 2) {
        input = argv[1];
    } else {
        printf("Enter EPUB filename: ");
        fflush(stdout);
        if (!fgets(input_buf, sizeof(input_buf), stdin)) {
            fprintf(stderr, "error: no input\n");
            return 1;
        }
        size_t len = strlen(input_buf);
        while (len > 0 && (input_buf[len - 1] == '\n' || input_buf[len - 1] == '\r'))
            input_buf[--len] = '\0';
        if (len == 0) {
            fprintf(stderr, "error: empty filename\n");
            return 1;
        }
        input = input_buf;
    }

    if (strcasecmp(input, "all") == 0)
        return convert_recursive();

    if (strcasecmp(input, "folder") == 0)
        return convert_here();

    char *out_path = make_output_path(input);
    if (!out_path) {
        fprintf(stderr, "error: out of memory\n");
        return 1;
    }

    int rc = convert(input, out_path);
    free(out_path);
    return rc;
}
