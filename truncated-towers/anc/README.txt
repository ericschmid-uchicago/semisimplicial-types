Semisimplicial towers with 4-truncated fibres and exact truncation bounds at every level
Eric Makoto Schmid Jr.

Towers.agda extracts the article's Agda blocks in reading order.
Run in this directory with Agda 2.8.0

  for f in BookThree BookThreeCoherence BookTwinNext BookReady BookLevelSingle BookTri BookTriCoherence BookFourCoherence Towers
  do
    agda --no-libraries --safe --without-K --warning=error "$f.agda" || exit 1
  done

The checks are split into processes to limit peak memory use. Only
the sources are distributed. The first check builds the interfaces.

Small univalence is the parameter ua. UAFoundation derives small
function extensionality. No Agda libraries or parametricity axiom are
required. Arbitrary labels in all dimensions remain an open goal here.

The article acknowledges C. B. Aberlé's precomposition idea and
details the relation to her Coherence from Cayley project.
ChatGPT Codex and Claude Code assisted with Agda development and drafting.
The stock agda.sty is from Agda 2.8.0. Its upstream notice is in
LICENSE-Agda.txt, from https://github.com/agda/agda/blob/v2.8.0/LICENSE
and applies to the style file.
