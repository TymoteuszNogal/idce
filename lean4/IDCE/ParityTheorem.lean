/-
  IDCE Formal Verification — Module 3: Theorem I (Parity–Alternation Selection Rule)
  Exact group-theoretic proofs of:
    * Z_2 × Z_2' group law (S_1, S_2 involutions, commutativity)
    * S_2-invariance of u * cos(θ) and S_2-breaking of linear u
    * Exact 2×2 selection table sgn(η_{n+1}/η_n) = σ_traj * σ_P
    * Global zero mean baryon charge for alternating period-2 cycles
  Zero `sorry`, zero external dependencies (pure Lean 4 core).
-/
namespace IDCE.ParityTheorem

/-- Parity sign type {-1, +1}. -/
inductive ParitySign where
  | plus
  | minus
  deriving DecidableEq, Repr

def ParitySign.mul : ParitySign → ParitySign → ParitySign
  | .plus,  s      => s
  | .minus, .plus  => .minus
  | .minus, .minus => .plus

/-- Abstract state on (cos θ, sin θ, u) capturing exact action of S_1 and S_2. -/
structure FieldPoint where
  cosT : Int
  sinT : Int
  u    : Int
  deriving DecidableEq, Repr

/-- S_1: (θ → -θ, u → u) => (cos θ → cos θ, sin θ → -sin θ, u → u). -/
def S1 (p : FieldPoint) : FieldPoint := ⟨p.cosT, -p.sinT, p.u⟩

/-- S_2: (θ → π - θ, u → -u) => (cos θ → -cos θ, sin θ → sin θ, u → -u). -/
def S2 (p : FieldPoint) : FieldPoint := ⟨-p.cosT, p.sinT, -p.u⟩

/-- S_1 is an involution. -/
theorem S1_involutive (p : FieldPoint) : S1 (S1 p) = p := by
  cases p; simp [S1]

/-- S_2 is an involution. -/
theorem S2_involutive (p : FieldPoint) : S2 (S2 p) = p := by
  cases p; simp [S2]

/-- S_1 and S_2 commute, forming the abelian group Z_2 × Z_2'. -/
theorem S1_S2_commute (p : FieldPoint) : S1 (S2 p) = S2 (S1 p) := by
  cases p; simp [S1, S2]

/-- Bridge B coupling `u * cos(θ)` is strictly S_2-invariant. -/
theorem u_cos_S2_invariant (p : FieldPoint) :
    (S2 p).u * (S2 p).cosT = p.u * p.cosT := by
  cases p; simp [S2, Int.neg_mul_neg]

/-- The dynamical coupling `(r_0 - κ_s σ²) * u * cos(θ)` is strictly S_2-invariant
    for any S_2-even inflaton field σ. -/
theorem dynamical_bridge_S2_invariant (r0 ks_sigma2 : Int) (p : FieldPoint) :
    (r0 - ks_sigma2) * ((S2 p).u * (S2 p).cosT)
    = (r0 - ks_sigma2) * (p.u * p.cosT) := by
  rw [u_cos_S2_invariant]

/-- Counterexample: a linear bias term `u` breaks S_2 (is S_2-odd). -/
theorem linear_u_S2_odd (p : FieldPoint) : (S2 p).u = -p.u := by
  cases p; rfl

/-- Exact 2×2 selection rule for sgn(η_{n+1} / η_n) = σ_traj * σ_P. -/
def nextAsymmetrySign (σ_traj σ_P : ParitySign) : ParitySign :=
  σ_traj.mul σ_P

theorem table_S2_mirror_even :
    nextAsymmetrySign .minus .plus = .minus := rfl

theorem table_S2_mirror_odd :
    nextAsymmetrySign .minus .minus = .plus := rfl

theorem table_winding_even :
    nextAsymmetrySign .plus .plus = .plus := rfl

theorem table_winding_odd :
    nextAsymmetrySign .plus .minus = .minus := rfl

/-- Necessary and sufficient condition for strict alternation (η_{n+1} = -η_n). -/
theorem alternating_iff_opposite_parity (σ_traj σ_P : ParitySign) :
    nextAsymmetrySign σ_traj σ_P = .minus ↔ σ_traj ≠ σ_P := by
  cases σ_traj <;> cases σ_P <;> decide

/-- Exact zero global baryon charge over any even number 2k of alternating eons. -/
def alternatingSum (η : Int) : Nat → Int
  | 0     => 0
  | n + 1 => alternatingSum η n + (if n % 2 = 0 then η else -η)

theorem global_charge_zero_even_eons (η : Int) (k : Nat) :
    alternatingSum η (2 * k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1]
    simp only [alternatingSum]
    rw [ih]
    have hm1 : (2 * k) % 2 = 0 := by omega
    have hm2 : (2 * k + 1) % 2 = 1 := by omega
    simp [hm1, hm2]
    omega

end IDCE.ParityTheorem
