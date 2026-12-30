# IDCE — Information-Driven Cyclic Evolution (Cyclic Cosmology & Lean 4 Formal Proofs)

**Author:** Tymoteusz Nogal  
**Live site:** https://TymoteuszNogal.github.io/idce/  
**Full Monograph PDF (502 pp., PL):** [`pdf/idce_monografia_pl.pdf`](pdf/idce_monografia_pl.pdf)

> Note on naming: the project uses **IDCE** (*Information-Driven Cyclic Evolution* / *Ewolucja Cykliczna Napędzana Informacją*; also discussed in earlier notes as *Informational Debt in a Cyclic Universe* — cyclic cosmology, scalar-field memory, baryon asymmetry alternation, Horndeski/KGB dark energy, and machine-checked Lean 4 proofs).

## What is in this repository

1. **502-page Monograph PDF** (`pdf/idce_monografia_pl.pdf`, 14.51 MiB / 15.22 MB, 32 bookmarks, 0 KaTeX errors):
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

## Key Verified Results (No Hype)

- **Narrow viable band discovered on DESI Dovekie CPL** ($w_0 = -0.803, w_a = -0.720$): $\alpha_{M0} \approx 0.01\text{–}0.08$, $\alpha_{B0} \approx -0.39\text{–}-0.02$ (**120/22,589** models on $z \in [0, 2]$, **38** Crisostomi-safe with $|\beta_1| \le 10^{-5}$, $\chi^2_{f\sigma_8}=5.380$, $I_{\rm ISW} < 0$).
- **Exact KGB classification & ISW no-go** (`ISWNoGo.lean`, `KGBClassification.lean`): pure-kinetic tracker forces wrong ISW sign for all $n_G \ge 1$; adding $V_0 > 0$ or $\alpha_M \ne 0$ restores $I_{\rm ISW} < 0$.
- **Strict impossibility proofs** (`CyclicNoGo`, `GlobalNoGo`, `Impossibility*`, `IDCEMathlibImpossibility`): single-field canonical/NEC cyclic return, guaranteed infinite $\mathbb{Z}_2\times\mathbb{Z}_2'$ baryon alternation ($1/2^N \to 0$), and dual-channel single-scale EFT detection ($\mathrm{SNR}\ge 8$ with $S_B \ge S_B^{\rm CMBS4}$).
- **Honest limit:** mathematics and Lean 4 prove logical consequences and no-go bounds — they do *not* empirically prove that our Universe is cyclic. Distinguishing KGB $n_G=2$ from $\Lambda$CDM requires real observations (specifically the g-ISW cross-correlation sign).

## Keywords

`IDCE`, `Information-Driven Cyclic Evolution`, `Informational Debt in a Cyclic Universe`, `cyclic cosmology`, `Horndeski gravity`, `KGB`, `DHOST`, `DESI DR2`, `Integrated Sachs-Wolfe`, `ISW`, `Lean 4`, `Mathlib`, `formal verification`, `hi_class`, `baryogenesis`, `Tymoteusz Nogal`
