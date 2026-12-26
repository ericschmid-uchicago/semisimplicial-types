# Semisimplicial towers with 4-truncated fibres and exact truncation bounds at every level

Eric Makoto Schmid Jr. · December 2026 · research draft

The compiled paper is Towers.pdf. The article source is Towers.lagda.tex. Its code blocks form one Agda module.
The 29 modules under anc supply the proofs. The checked profile uses
Agda 2.8.0 with no libraries, --safe, --without-K and --warning=error.
The parameter is small univalence. UAFoundation derives small function
extensionality. There is no parametricity axiom.

Run from the directory containing this file.

    make check
    make latex
    make pdf

The last target uses Tectonic to build latex/Towers.pdf. An existing
cache may be used with make pdf TEXFLAGS=--only-cached. Alternatively
run XeLaTeX on Towers.tex inside latex until references stabilise.
The draft uses Computer Modern Roman and math, Latin Modern for the
section sign, DejaVu Sans and DejaVu Sans Mono for code, and the stock
style installed by Agda 2.8.0.

BookFour constructs the tower with arbitrary vertices, edges and
triangles and 4-truncated fibres above them (three tests and the
relative step: BookTri, BookTriRelative, BookFour, BookFourCoherence).
BookThree is the version with two tests and 3-truncated fibres. BookSharp,
BookVisible, BookTwin, BookTwinNext, BookSingle, BookThrough and BookReady
study the limitations of this particular encoding. They do not give
an unrestricted iteration or a general impossibility theorem.
BookLevelSharp, BookLevelTests and BookLevelSingle prove the statements
about the encoding at every truncation level, with the level an
internal natural number. They do not extend the tower.
BookTri and BookTriCoherence add the third test (Section 8). Checking
BookTri, BookTriRelative and BookFour takes a few minutes each and up
to about ten gigabytes of memory.

The paper cites C. B. Aberlé for the Cayley approach and compares the
assumptions. ChatGPT Codex and Claude Code assisted with proofs, Agda and writing.
The manuscript requires author review before submission.
