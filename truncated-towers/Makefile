AGDA ?= agda
TECTONIC ?= tectonic
FLAGS = --no-libraries --safe --without-K --warning=error -i . -i anc
.PHONY: all deps check latex pdf
all: pdf
deps:
	cd anc && for f in BookThree BookThreeCoherence BookTwinNext BookReady BookLevelSingle BookTri BookTriCoherence BookFourCoherence; do \
	  $(AGDA) --no-libraries --safe --without-K --warning=error "$$f.agda" || exit 1; \
	done
check: deps
	$(AGDA) $(FLAGS) Towers.lagda.tex
latex: deps
	$(AGDA) $(FLAGS) --latex Towers.lagda.tex
pdf: latex
	cd latex && $(TECTONIC) $(TEXFLAGS) Towers.tex
