# Very dependent function types and semisimplicial types

Eric Makoto Schmid Jr. · December 2026 · research note

`VeryDependent.pdf` is the note; `VeryDependent.tex` is its source
(pdfLaTeX, run twice).

The note proposes a rule set VDT extending Martin-Löf type theory, in
which semisimplicial types are definable by construction, and studies
its models. It is about an extension of homotopy type theory. It does
not construct semisimplicial types in homotopy type theory itself.

`agda/` holds supporting evidence, checked with Agda 2.8.0 and no
libraries:

    agda --safe --without-K --no-libraries --warning=error Numerals.agda
    agda --safe --without-K --no-libraries --warning=error FailVar.agda
    agda --safe --without-K --two-level --no-libraries --warning=error VDTTwoLevel.agda

`Numerals.agda` and `VDTTwoLevel.agda` are accepted. `FailVar.agda` is
rejected on purpose: it records the clause that does not type-check for
a variable level. None of the files uses postulates or rewrite rules,
and none of them checks the rule set VDT itself.

Claude Code assisted with the formulation, proofs and drafting.
