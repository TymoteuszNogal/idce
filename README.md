# IDCE — Information-Driven Cyclic Evolution (Cyclic Cosmology & Lean 4 Formal Proofs)

**Author:** Tymoteusz Nogal  
**Live site:** https://TymoteuszNogal.github.io/idce/  
**Full Monograph PDF (491 pp., EN):** [`pdf/idce_monografia_en.pdf`](pdf/idce_monografia_en.pdf) (14.16 MiB / 14.84 MB, 32 bookmarks, 0 KaTeX errors)  
**Full Monograph PDF (502 pp., PL):** [`pdf/idce_monografia_pl.pdf`](pdf/idce_monografia_pl.pdf)

> Note on naming: the project uses **IDCE** (*Information-Driven Cyclic Evolution* / *Ewolucja Cykliczna Napędzana Informacją*; also discussed in earlier notes as *Informational Debt in a Cyclic Universe* — cyclic cosmology, scalar-field memory, baryon asymmetry alternation, Horndeski/KGB dark energy, and machine-checked Lean 4 proofs).

## What is in this repository

1. **Full Monograph PDFs — English (491 pp.) & Polish (502 pp.):**
   - **EN:** `pdf/idce_monografia_en.pdf` (491 pp. A4, 14.16 MiB / 14.84 MB, 32 bookmarks, 0 KaTeX errors).
   - **PL:** `pdf/idce_monografia_pl.pdf` (502 pp. A4, 14.51 MiB / 15.22 MB, 32 bookmarks, 0 KaTeX errors).
   - Core physics: LQC phantom turnaround, black hole BDE accretion ($A=4$), DESI DR2 + Planck 2018 likelihood, Horndeski/KGB & DHOST analysis, Theorems I–VI, UV clockwork + seesaw EFT, 2D FFT lattice GW simulations.
   - **Appendix E (61 pp.):** full listings of all **29 Lean 4.37.1 files**.
   - **Appendix I:** honest synthesis of the discovery swarm, red-team impossibility proofs, Mathlib continuous proofs, and empirical limits.
2. **Pure Lean 4.37.1 Formal Verification** ([`lean4/`](lean4/)):
   - `lake build`: **61/61 jobs (`EXIT=0`)**, **200 `#print axioms` checks**, **zero `sorry`**, **zero custom axioms**.
   - Core modules (`All.lean`, 55 checks), discovery modules (`DiscoveryAll.lean`, 81 checks including `ISWNoGo`, `ISWIsland`, `CyclicNoGo`, `Identifiability`, `KGBClassification`, `GlobalNoGo`), and red-team impossibility modules (`ImpossibilityAll.lean`, 64 checks: `ImpossibilityBridge`, `ImpossibilityKGBDesi`, `ImpossibilityBaryo`, `ImpossibilityGWObs`).
3. **Continuous Real-Analysis Proofs in Lean 4 + Mathlib v4.37.1** ([`lean4-mathlib/`](lean4-mathlib/)):
   - `IDCEMathlib.lean` (5 theorems on $\mathbb{R}$, 4,281 `lake build` jobs, zero `sorry`).
   - `IDCEMathlibImpossibility.lean` (4 theorems on $\mathbb{R}$: `strict_dissipation_forbids_period`, `strict_growth_forbids_negative_isw`, `alternation_prob_vanishes`, `exact_z2_alternation_vanishes`).
4. **Reproducible Python Research Scripts & MCMC / `hi_class` Configs** ([`research/`](research/)):
   - All 11 discovery & red-team scripts + JSON outputs (`isw_nogo_kgb`, `isw_alpha_m_search`, `isw_dhost_search`, `cyclic_return_map`, `fisher_identifiability`, `kgb_classification`, `impossibility_bridge`, `impossibility_kgb_desi`, `impossibility_dhost_cpl`, `impossibility_baryo`, `impossibility_gw_obs`).
   - Option B joint Metropolis–Hastings MCMC (`option_b_mcmc_and_hiclass.py`, `results_option_b_mcmc.json`) and ready-to-run `hi_class`/`mochi_class` `.ini` files in [`research/hi_class_configs/`](research/hi_class_configs/).

## Key Verified Results (ISW Repaired & Occam-Audited)

- **ISW Tension Repaired — Robust $\alpha_M \neq 0$ Band** ([`research/isw_band_robustness.py`](research/isw_band_robustness.py)): replacing the older wrong-sign KGB $n_G=2$ point ($I_{\rm ISW}(0)=+0.3242$), the GW170817- and Crisostomi-safe band ($\beta_1=\alpha_T=0$, $\alpha_i=\alpha_{i0}\Omega_{\rm DE}/\Omega_{\rm DE0}$) $\alpha_{M0}\in[0.010,0.140]$, $\alpha_{B0}\in[-0.420,-0.190]$ ($\alpha_{K0}\gtrsim 0.8$) achieves **$I_{\rm ISW}(0)=-0.5623$** (vs. $\Lambda$CDM $-0.4865$), **$\chi^2_{f\sigma_8}=5.682$** (vs. $6.197$), **$M_*^2(z=1100)=M_*^2(z=10^9)=0.9560$**, and **100% survival (400/400) under $\pm 20\%$ perturbations** (467/1,537 = 30.38% of the 2D grid).
- **Minimal Unification Audit** ([`research/minimal_unification_test.py`](research/minimal_unification_test.py)): separates the minimal 1-field late-time EFT ($\Delta\mathrm{BIC}=-8.96$ in joint MCMC) from the multi-field cyclic/baryogenesis program (explicitly showing why $M_s/H_0=2.20\times 10^{55}$ and the $\mathbb{Z}_2$-odd bit $u=\mathrm{sgn}(\chi)$ prevent naive 2-field collapse).
- **Standalone English Short Paper (arXiv / Zenodo ready):** [`paper_short_en/main.tex`](paper_short_en/main.tex).
- **Exact KGB classification & ISW no-go** (`ISWNoGo.lean`, `KGBClassification.lean`): pure-kinetic tracker forces wrong ISW sign for all $n_G \ge 1$; adding $V_0 > 0$ or $\alpha_M \ne 0$ restores $I_{\rm ISW} < 0$.
- **Strict impossibility proofs** (`CyclicNoGo`, `GlobalNoGo`, `Impossibility*`, `IDCEMathlibImpossibility`): single-field canonical/NEC cyclic return, guaranteed infinite $\mathbb{Z}_2\times\mathbb{Z}_2'$ baryon alternation ($1/2^N \to 0$), and dual-channel single-scale EFT detection ($\mathrm{SNR}\ge 8$ with $S_B \ge S_B^{\rm CMBS4}$).
- **Honest limit:** mathematics and Lean 4 prove logical consequences and no-go bounds — they do *not* empirically prove that our Universe is cyclic. Full Boltzmann (`hi_class`) runs and future g-ISW observations remain essential.

## Keywords

`IDCE`, `Information-Driven Cyclic Evolution`, `Informational Debt in a Cyclic Universe`, `cyclic cosmology`, `Horndeski gravity`, `KGB`, `DHOST`, `DESI DR2`, `Integrated Sachs-Wolfe`, `ISW`, `Lean 4`, `Mathlib`, `formal verification`, `hi_class`, `baryogenesis`, `Tymoteusz Nogal`
