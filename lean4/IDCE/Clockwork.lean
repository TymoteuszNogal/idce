/-
  IDCE Formal Verification — Module 4: Discrete N-Site Clockwork Axion Chain
  Exact algebraic proof that the N-site clockwork mass-squared matrix
    V_cw = (μ²/2) ∑_{j=0}^{N-1} (π_j - q π_{j+1})²
  annihilates the exponentially localized zero mode v_0[j] = q^{N - j}.
  Zero `sorry`, zero external dependencies (pure Lean 4 core).
-/
namespace IDCE.Clockwork

/-- Left boundary row (j = 0): v_0 - q v_1. -/
def leftBoundaryAction (q v0 v1 : Int) : Int :=
  v0 - q * v1

/-- Interior row (0 < j < N): (q² + 1) v_j - q v_{j-1} - q v_{j+1}. -/
def interiorAction (q v_prev v_curr v_next : Int) : Int :=
  (q * q + 1) * v_curr - q * v_prev - q * v_next

/-- Right boundary row (j = N): q² v_N - q v_{N-1}. -/
def rightBoundaryAction (q vPrev vN : Int) : Int :=
  q * q * vN - q * vPrev

/-- Unnormalized zero-mode component at site j for chain length N: q^(N-j). -/
def zeroMode (q : Int) (N j : Nat) : Int :=
  q ^ (N - j)

/-- Theorem: left boundary (j = 0) is annihilated for all q, N ≥ 1. -/
theorem zero_mode_left_boundary (q : Int) (N : Nat) (hN : 1 ≤ N) :
    leftBoundaryAction q (zeroMode q N 0) (zeroMode q N 1) = 0 := by
  unfold leftBoundaryAction zeroMode
  have h1 : N - 0 = (N - 1) + 1 := by omega
  rw [h1, Int.pow_succ]
  grind

/-- Theorem: right boundary (j = N) is annihilated for all q, N ≥ 1. -/
theorem zero_mode_right_boundary (q : Int) (N : Nat) (hN : 1 ≤ N) :
    rightBoundaryAction q (zeroMode q N (N - 1)) (zeroMode q N N) = 0 := by
  unfold rightBoundaryAction zeroMode
  have h1 : N - (N - 1) = 1 := by omega
  have h2 : N - N = 0 := by omega
  rw [h1, h2]
  simp [Int.pow_one]

/-- Theorem: every interior site 0 < j < N is annihilated for all q. -/
theorem zero_mode_interior (q : Int) (N j : Nat) (hj0 : 1 ≤ j) (hjN : j < N) :
    interiorAction q (zeroMode q N (j - 1)) (zeroMode q N j) (zeroMode q N (j + 1)) = 0 := by
  unfold interiorAction zeroMode
  have h_curr : N - j = (N - (j + 1)) + 1 := by omega
  have h_prev : N - (j - 1) = (N - (j + 1)) + 2 := by omega
  rw [h_prev, h_curr, Int.pow_succ, Int.pow_succ, Int.pow_succ]
  grind

/-- Exact benchmark hierarchy for q = 3, N = 9 (10 sites): M_* / f_eff = 3^9 = 19683. -/
theorem clockwork_q3_N9_hierarchy : (3 : Int) ^ 9 = 19683 := by decide

end IDCE.Clockwork
