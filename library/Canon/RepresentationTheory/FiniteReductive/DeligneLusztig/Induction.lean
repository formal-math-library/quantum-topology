import Canon.RepresentationTheory.FiniteGroup.PerfectIsometry
import Canon.RepresentationTheory.FiniteReductive.Frobenius
import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Deligne–Lusztig induction by counting fixed points

Let `G` be a connected reductive group over an algebraic closure of a finite field, with a Frobenius
endomorphism `F`, let `P = U L` be a parabolic subgroup with unipotent radical `U` and an `F`-stable
Levi subgroup `L`. The finite groups `G^F` and `L^F` act on the left and on the right of the variety
`X = {x | x⁻¹ F(x) ∈ U}`, and `R_L^G` is the generalised induction attached to the character
`(g, l) ↦ ∑ (-1)^i Tr((g, l) | H_c^i(X))`.

The trace formula gives this character without cohomology. If `F^m` maps `U` to `U`, then the number
of fixed points of `g F^(m n) l` on `X` is `∑ (-1)^i Tr(g F^(m n) l | H_c^i(X))` for `n ≥ 1`. This is
an exponential sum `∑ c_z z ^ n` over the eigenvalues `z ≠ 0` of `F^m`, and its value `∑ c_z` at
`n = 0` is the trace of `(g, l)`. So the character is defined here, on the points of the groups.
-/

noncomputable section

/-- The points `x` of `G` with `x⁻¹ F(x) ∈ U`. -/
def MonoidHom.deligneLusztigVariety {G : Type*} [Group G] (F : G →* G) (U : Subgroup G) : Set G :=
  {g | F.langMap g ∈ U}

namespace ComplementaryLemmas

/-- `N` is the value at `0` of the sequence `a 1, a 2, …`, written as an exponential sum
`a n = ∑ c_z z ^ n` over finitely many complex numbers `z ≠ 0`. By the independence of characters
there is at most one such `N`. -/
def IsLefschetzNumber (a : ℕ → ℕ) (N : ℤ) : Prop :=
  ∃ c : ℂ →₀ ℂ, c 0 = 0 ∧ (∀ n : ℕ, 1 ≤ n → (a n : ℂ) = c.sum fun z w => w * z ^ n) ∧
    (N : ℂ) = c.sum fun _ w => w

open Classical in
/-- The value at `0` of a sequence that is an exponential sum from `1` on; `0` for the others. -/
def lefschetzNumber (a : ℕ → ℕ) : ℤ :=
  if h : ∃ N, IsLefschetzNumber a N then h.choose else 0

variable {G : Type*} [Group G] (F : G →* G) (U L : Subgroup G)

/-- The number of points `x` of the Deligne–Lusztig variety of `U` with `g F^n(x) l = x`. -/
def deligneLusztigFixedPoints (g l : G) (n : ℕ) : ℕ :=
  Nat.card {x : G // x ∈ F.deligneLusztigVariety U ∧ g * F^[n] x * l = x}

/-- The trace of `(g, l)` on the cohomology with compact support of the Deligne–Lusztig variety of
`U`, by the numbers of fixed points of `g F^(m n) l` for `n ≥ 1`, where `m` is the least positive
integer with `F^m(U) = U`. -/
def deligneLusztigTrace (g l : G) : ℤ :=
  lefschetzNumber fun n =>
    deligneLusztigFixedPoints F U g l (Function.minimalPeriod (Subgroup.map F) U * n)

/-- Deligne–Lusztig induction `R_L^G` from the functions on `L^F` to those on `G^F`, where `U` is the
unipotent radical of a parabolic subgroup with the `F`-stable Levi subgroup `L`. -/
def deligneLusztigInduction (K : Type*) [Field K] [Finite (F.eqLocus (MonoidHom.id G))] :
    (L.subgroupOf (F.eqLocus (MonoidHom.id G)) → K) →ₗ[K] (F.eqLocus (MonoidHom.id G) → K) :=
  letI := Fintype.ofFinite (L.subgroupOf (F.eqLocus (MonoidHom.id G)))
  bimoduleInduction fun gl =>
    (deligneLusztigTrace F U gl.1 (gl.2 : F.eqLocus (MonoidHom.id G)) : K)

end ComplementaryLemmas
