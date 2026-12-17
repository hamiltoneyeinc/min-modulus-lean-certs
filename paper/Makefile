LATEX  := pdflatex -interaction=nonstopmode -halt-on-error
BIBTEX := bibtex

.PHONY: all clean clean-aux

all: main.pdf

figures/fig1_bounds_profiles.pdf figures/fig2_cyclic_census.pdf: make_figures.py
	cd .. && python3 paper/make_figures.py

main.pdf: main.tex references.bib figures/fig1_bounds_profiles.pdf figures/fig2_cyclic_census.pdf
	$(LATEX) main.tex
	$(BIBTEX) main
	$(LATEX) main.tex
	$(LATEX) main.tex
	$(LATEX) main.tex

clean-aux:
	rm -f main.aux main.bbl main.blg main.log main.out main.toc

clean: clean-aux
	rm -f main.pdf
