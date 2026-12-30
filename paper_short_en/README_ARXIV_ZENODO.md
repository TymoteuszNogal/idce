# Short Paper — Ready for Zenodo / arXiv Submission

**Title:** *Resolving the ISW Tension, Algebraic Classification, and Lean 4 Formal Verification of Horndeski/KGB Dark Energy in Cyclic Cosmology*  
**Author:** Tymoteusz Nogal (Gdańsk, Poland)  
**Repository:** https://github.com/TymoteuszNogal/idce

## Contents
- `main.tex`: standalone LaTeX source (no exotic packages — compiles with standard `pdflatex` on Overleaf, TeX Live, or MiKTeX).

## Quick Compilation
```bash
pdflatex main.tex
pdflatex main.tex
```

## Verified Backing Data in Repository
- Lean 4.37.1 proofs (29 files, 61/61 jobs, 200 `#print axioms`, 0 `sorry`): `../lean4/`
- Lean 4 + Mathlib v4.37.1 continuous proofs on `ℝ`: `../lean4-mathlib/`
- Scripts & JSONs: `../research/isw_band_robustness.py`, `../research/minimal_unification_test.py`, `../research/impossibility_dhost_cpl.py`, `../research/kgb_classification.py`, `../research/hi_class_configs/`

## Recommended Zenodo Categories / Metadata
- Type: Preprint
- Subjects: Cosmology and Nongalactic Astrophysics (`astro-ph.CO`); General Relativity and Quantum Cosmology (`gr-qc`)
- Keywords: `Horndeski gravity`, `KGB`, `ISW`, `DESI DR2`, `cyclic cosmology`, `Lean 4`, `Mathlib`, `formal verification`, `hi_class`
