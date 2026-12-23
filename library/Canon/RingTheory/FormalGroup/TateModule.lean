import Canon.NumberTheory.Padics.Fracture
import Canon.RingTheory.FormalGroup.OneDimensional
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuedField

noncomputable section

open scoped NNReal

namespace AlgebraicClosure

variable (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- The algebraic closure `K_sc` of a complete nonarchimedean field `K`, valued by the spectral
norm `spectralNorm K (AlgebraicClosure K)`, as an `ℝ≥0`-valued valuation. Then
`A(K_sc) = 𝒪[K_sc]`, `m(K_sc) = 𝓂[K_sc]`, `U(K_sc) = 𝒪[K_sc]ˣ`.
See more: Hazewinkel, Formal Groups and Applications, §35, unnumbered (standing notation).
Catalogue: ht-not-standing-notation-for-valued-fields-in-section-35. -/
@[instance_reducible]
def spectralValued : Valued (AlgebraicClosure K) ℝ≥0 :=
  letI := spectralNorm.normedField K (AlgebraicClosure K)
  haveI : IsUltrametricDist (AlgebraicClosure K) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K := K) (L := AlgebraicClosure K))
  NormedField.toValued

end AlgebraicClosure

namespace Valued

/-- The inclusion `A(K) ⊆ A(L)` of rings of integers as an algebra structure, for a valued
extension `L` of `K` whose valuation restricts to `‖·‖` on `K` (for `L = K_sc` with
`AlgebraicClosure.spectralValued K`, by `spectralNorm_extends`; for `PadicAlgCl p`, by
`PadicAlgCl.norm_extends`), and a ring `A` with `K` an `A`-algebra (`algebraMap A K`) landing
in the closed unit ball (`A = A(K)`, or `ℤ_[p]` for `K = ℚ_[p]`): the restriction of
`algebraMap A L` to `𝒪[L]`. A law over `A` is
evaluated at points of `L` through it.
See more: Hazewinkel, Formal Groups and Applications, §35, unnumbered (standing notation).
Catalogue: ht-not-standing-notation-for-valued-fields-in-section-35. -/
@[instance_reducible]
def integerAlgebra (K : Type*) [NormedField K] (A : Type*) [CommRing A] [Algebra A K]
    (hA : ∀ a : A, ‖algebraMap A K a‖ ≤ 1) (L : Type*) [Field L] [Algebra K L] [Valued L ℝ≥0]
    (hL : ∀ k : K, Valued.v (algebraMap K L k) = ‖k‖₊) : Algebra A (Valued.integer L) :=
  (((algebraMap K L).comp (algebraMap A K)).codRestrict (Valued.integer L) fun a ↦ by
    rw [RingHom.comp_apply, Valuation.mem_integer_iff, hL, ← NNReal.coe_le_one, coe_nnnorm]
    exact hA a).toAlgebra

end Valued

namespace FormalGroup

variable {A : Type*} [CommRing A]

/-- `[n]_F(x)` for `x` in a linearly topologised `A`-algebra `B`, computed by iterating the
operation `x +_F y = F(x, y)`: `[0]_F(x) = 0`, `[n + 1]_F(x) = x +_F [n]_F(x)`.
See more: Hazewinkel, Formal Groups and Applications, (35.1.1).
Catalogue: ht-def-points-of-a-formal-group-law-torsion-points. -/
def nsmulEval {B : Type*} [CommRing B] [Algebra A B] [UniformSpace B] (F : FormalGroup A)
    (x : B) : ℕ → B
  | 0 => 0
  | n + 1 => F.evalAdd x (F.nsmulEval x n)

variable (L : Type*) [Field L] [Valued L ℝ≥0] [Algebra A (Valued.integer L)]

/-- The points `F(L)` of a formal group law `F` over `A` with values in a valued field `L`
(`L = K_sc` in the source): the topologically nilpotent elements `x ∈ 𝓂[L]`, added by
`x +_F y = F(x, y)` (`FormalGroup.evalAdd`, computed in `𝒪[L]`).
See more: Hazewinkel, Formal Groups and Applications, (35.1.1).
Catalogue: ht-def-points-of-a-formal-group-law-torsion-points. -/
abbrev Points (F : FormalGroup A) : Type _ := F.IdealPoint (Valued.maximalIdeal L)

/-- The torsion points `Λ(F) ⊆ F(L)`: the `x` with `[n]_F(x) = 0` for some `n ≥ 1`. A set: its
subgroup structure waits on the group law of `F(L)`.
See more: Hazewinkel, Formal Groups and Applications, (35.1.1).
Catalogue: ht-def-points-of-a-formal-group-law-torsion-points. -/
def torsionPoints (F : FormalGroup A) : Set (F.Points L) :=
  {x | ∃ n, 0 < n ∧ F.nsmulEval x.val n = 0}

/-- The filtration step `F^ρ(L) = {x ∈ F(L) | v(x) ≥ ρ}`, `ρ ∈ ℝ`, for `v` the exponential
valuation normalised by `v(π) = 1`: with `q = ‖π‖`, `v(x) ≥ ρ` iff `‖x‖ ≤ q ^ ρ`.
See more: Hazewinkel, Formal Groups and Applications, (35.1.4).
Catalogue: ht-def-filtration-of-f-k-sc-by-valuation. -/
def valuationFiltration (F : FormalGroup A) (q : ℝ≥0) (ρ : ℝ) : Set (F.Points L) :=
  {x | Valued.v (x.val : L) ≤ q ^ ρ}

/-- The filtration step `F^{ρ+}(L) = {x ∈ F(L) | v(x) > ρ}`: with `q = ‖π‖`, `‖x‖ < q ^ ρ`.
See more: Hazewinkel, Formal Groups and Applications, (35.1.4).
Catalogue: ht-def-filtration-of-f-k-sc-by-valuation. -/
def valuationFiltrationStrict (F : FormalGroup A) (q : ℝ≥0) (ρ : ℝ) : Set (F.Points L) :=
  {x | Valued.v (x.val : L) < q ^ ρ}

/-- The Tate module `T(F) = Mod_{ℤ_p}(ℚ_p/ℤ_p, F(L))`: the maps `f : ℚ_p/ℤ_p → F(L)` with
`f(s + t) = f(s) +_F f(t)`, where `ℚ_p/ℤ_p` is the `ℤ_[p]`-module quotient of `ℚ_[p]` by the
submodule `ℤ_[p]` (`1 : Submodule ℤ_[p] ℚ_[p]`); they take values in `Λ(F)`, and are
`ℤ_p`-linear for `a · x = [a]_F(x)` since `ℚ_p/ℤ_p` is `p`-power torsion. The addition of
`T(F)` (pointwise `+_F`) is not defined here; the `ℤ_p`-action by precomposition is
`FormalGroup.tateModule.instMulAction`.
See more: Hazewinkel, Formal Groups and Applications, Definition (35.3.1).
Catalogue: ht-def-tate-module-of-a-formal-group-law. -/
def tateModule (F : FormalGroup A) (p : ℕ) [Fact p.Prime] :
    Set (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]) → F.Points L) :=
  {f | ∀ s t, (f (s + t)).val = F.evalAdd (f s).val (f t).val}

/-- The `ℤ_p`-action on `T(F)` by precomposition, `(a · f)(s) = f(a s)`: the action of
`ℤ_p` on `Mod_{ℤ_p}(ℚ_p/ℤ_p, F(L))` through the source. It needs no group law on `F(L)`.
See more: Hazewinkel, Formal Groups and Applications, Definition (35.3.1).
Catalogue: ht-def-tate-module-of-a-formal-group-law. -/
instance tateModule.instMulAction (F : FormalGroup A) (p : ℕ) [Fact p.Prime] :
    MulAction ℤ_[p] (F.tateModule L p) where
  smul a f := ⟨fun s ↦ f.1 (a • s), by
    have h := f.2
    simp only [tateModule, Set.mem_ofPred_eq] at h ⊢
    all_goals exact fun s t ↦ by rw [smul_add]; exact h _ _⟩
  one_smul f := Subtype.ext <| funext fun s ↦ congrArg f.1 (one_smul ℤ_[p] s)
  mul_smul a b f := Subtype.ext <| funext fun s ↦ by
    change f.1 ((a * b) • s) = f.1 (b • a • s)
    rw [mul_comm, mul_smul]

/-- `T(F)` as the projective limit of the `p`-power torsion points under `[p]_F`: sequences
`(x_n)_{n ≥ 0}` in `F(L)` with `x_0 = 0` and `[p]_F(x_{n + 1}) = x_n`; `x_n` is the value at
`p^{-n}` of the corresponding map `ℚ_p/ℤ_p → F(L)`. Its coordinatewise addition `+_F` is not defined here.
See more: Hazewinkel, Formal Groups and Applications, (35.3.4)-(35.3.5).
Catalogue: ht-con-t-f-as-an-inverse-limit-of-p-power-torsion-points. -/
def tateModuleLimit (F : FormalGroup A) (p : ℕ) : Set (ℕ → F.Points L) :=
  {x | (x 0).val = 0 ∧ ∀ n, F.nsmulEval (x (n + 1)).val p = (x n).val}

/-- The rational Tate module `V(F) = Mod_{ℤ_p}(ℚ_p, Λ(F))`, as the projective limit of `Λ(F)`
under `[p]_F`: sequences `(x_n)_{n ≥ 0}` in `Λ(F)` with `[p]_F(x_{n + 1}) = x_n`; `x_n` is the
value at `p^{-n}` of the corresponding map `ℚ_p → Λ(F)`; `T(F)` is the part with `x_0 = 0`. Its
coordinatewise addition `+_F`, `ℤ_p`-action and `ℚ_p`-vector-space structure (`p⁻¹` acting by
the shift) wait on the group law of `F(L)`.
See more: Hazewinkel, Formal Groups and Applications, (35.3.6)-(35.3.8).
Catalogue: ht-def-rationalized-tate-module-of-a-formal-group-law. -/
def rationalTateModule (F : FormalGroup A) (p : ℕ) : Set (ℕ → F.Points L) :=
  {x | (∀ n, x n ∈ F.torsionPoints L) ∧ ∀ n, F.nsmulEval (x (n + 1)).val p = (x n).val}

end FormalGroup
