# epubToTextConverter243324
Converts epubs to text as a linux binary.

AI generated.

Convert epub file/s to a txt file.

Compile with - cc -O2 -Wall -Wextra -o epub2txt epub2txt.c -lz

Install to use as a binary - sudo install -m 755 epub2txt /usr/local/bin

How to use - type in epub2txt and then filename or command in your bash terminal.
Otherwise do ./epub2txt filename/command if using locally.

Command list -

epub2txt book.epub   # single file -> book.txt

epub2txt all         # this folder + every subfolder, recursively

epub2txt folder      # only what's in this folder (no recursion)

Version 1.0.2
