import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Finsupp.Option
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution

noncomputable section

namespace LieAlgebra

variable (k 𝔤 ι : Type*) [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Fintype ι]
  (H : LieSubalgebra k 𝔤)

/-- A principal gradation datum on `𝔤`: a `LieAlgebra.Basis ι H` (Chevalley–Serre generators
`h_i, e_i, f_i` generating `𝔤`, with `H` the span of the `h_i`) and the grading element `ρ̌ ∈ H`
with `⁅ρ̌, e_i⁆ = e_i` and `⁅ρ̌, f_i⁆ = -f_i`. For `𝔤` simple, `ρ̌` is the element of `𝔥` with
`α_i(ρ̌) = 1`, and the `ad ρ̌`-eigenspaces are the principal gradation `𝔤 = ⊕ 𝔤_i`.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 112.
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
structure PrincipalGrading extends LieAlgebra.Basis ι H where
  /-- The grading element `ρ̌`. -/
  rhoCheck : 𝔤
  rhoCheck_mem : rhoCheck ∈ H
  lie_rhoCheck_e (i : ι) : ⁅rhoCheck, e i⁆ = e i
  lie_rhoCheck_f (i : ι) : ⁅rhoCheck, f i⁆ = -f i

namespace PrincipalGrading

variable {k 𝔤 ι H} (P : PrincipalGrading k 𝔤 ι H)

/-- The degree-`i` piece `𝔤_i = {x | ⁅ρ̌, x⁆ = i x}` of the principal gradation; for `i ≥ 0` it is
`𝔟_i`, and `𝔟_0 = 𝔥`.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 112.
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
def piece (i : ℤ) : Submodule k 𝔤 :=
  Module.End.eigenspace (ad k 𝔤 P.rhoCheck) (i : k)

/-- The element `p_{-1} = Σ_i f_i`, of degree `-1` in the principal gradation.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 112.
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
def pMinusOne : 𝔤 :=
  ∑ i, P.f i

/-- A choice of transversal subspaces: for each `i ≥ 0` a subspace `V_i ⊆ 𝔟_i` with
`𝔟_i = [p_{-1}, 𝔟_{i+1}] ⊕ V_i`.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 112.
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
structure Transversal where
  /-- The subspace `V_i ⊆ 𝔟_i`. -/
  V : ℕ → Submodule k 𝔤
  disjoint (i : ℕ) : Disjoint ((P.piece (i + 1)).map (ad k 𝔤 P.pMinusOne)) (V i)
  sup_eq (i : ℕ) : (P.piece (i + 1)).map (ad k 𝔤 P.pMinusOne) ⊔ V i = P.piece i

/-- The transversal subspace `V = ⊕_{i ∈ E} V_i ⊆ 𝔫` attached to a choice of the `V_i`.
See more: frenkel-langlands-loop-groups, §4.2.4, unnumbered, p. 112.
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
def Transversal.total {P : PrincipalGrading k 𝔤 ι H} (T : P.Transversal) : Submodule k 𝔤 :=
  ⨆ i, T.V i

end PrincipalGrading

namespace SpecialLinear

variable (k : Type*) [Field k] (n : ℕ) [NeZero n]

/-- The component `V_i` of the first-row transversal subspace of `𝔰𝔩_n`: the traceless matrices
supported at the entry `(0, i)` (Frenkel's `C · E_{1,i+1}`); it is `0` for `i = 0` and `i ≥ n`.
See more: frenkel-langlands-loop-groups, §4.2.5, unnumbered, p. 116.
Catalogue: rt-con-alternative-transversal-subspace-sl-n-opers-traceless-first-. -/
def firstRowPiece (i : ℕ) : Submodule k (sl (Fin n) k) where
  carrier := {A | ∀ a b : Fin n, (a ≠ 0 ∨ (b : ℕ) ≠ i) → A.1 a b = 0}
  add_mem' {A B} hA hB a b h := by
    simp only [AddMemClass.coe_add, Matrix.add_apply, hA a b h, hB a b h, add_zero]
  zero_mem' a b _ := by simp only [ZeroMemClass.coe_zero, Matrix.zero_apply]
  smul_mem' c A hA a b h := by
    simp only [SetLike.val_smul, Matrix.smul_apply, hA a b h, smul_eq_mul, mul_zero]

/-- The alternative transversal subspace `V ⊆ 𝔫` for `𝔰𝔩_n`-opers: the traceless matrices whose
entries vanish outside the first row.
See more: frenkel-langlands-loop-groups, §4.2.5, unnumbered, p. 116.
Catalogue: rt-con-alternative-transversal-subspace-sl-n-opers-traceless-first-. -/
def firstRowTransversal : Submodule k (sl (Fin n) k) where
  carrier := {A | ∀ a b : Fin n, a ≠ 0 → A.1 a b = 0}
  add_mem' {A B} hA hB a b h := by
    simp only [AddMemClass.coe_add, Matrix.add_apply, hA a b h, hB a b h, add_zero]
  zero_mem' a b _ := by simp only [ZeroMemClass.coe_zero, Matrix.zero_apply]
  smul_mem' c A hA a b h := by
    simp only [SetLike.val_smul, Matrix.smul_apply, hA a b h, smul_eq_mul, mul_zero]

end SpecialLinear

end LieAlgebra

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Fintype ι]

/-- The invariant `Δ = 2⟨ρ̌, ρ⟩` of a root system with base `b`: the sum `Σ_{α > 0} ht α` of the
heights of the positive roots (`⟨ρ̌, α⟩ = ht α`). It is `0` for the empty root system.
See more: raskin-w-algebras-whittaker, §2.7, unnumbered.
Catalogue: rt-not-invariant-delta-2. -/
def twoRhoCheckRho (b : P.Base) : ℕ :=
  ∑ i, (b.height i).toNat

end RootPairing.Base

namespace MvPowerSeries

universe u

variable (R : Type u) [Field R]

/-- The diagonal shift `η ↦ η(ζ + t_1, …, ζ + t_r)` in `r` variables, an `R`-linear map
`R[[t_1, …, t_r]] → R((ζ))[[t_1, …, t_r]]`: the substitution `t_i ↦ ζ + t_i` in
`R[[ζ, t_1, …, t_r]]`, read coefficientwise in `t` as power series in `ζ`. For coefficients in
a finite-dimensional space `V_r` (`V_r = (𝔤*)^{⊗r}` in Beilinson–Drinfeld) the `V_r`-valued
series are `V_r ⊗ R[[t]]` and the shift acts on the series factor only, `T = id ⊗ shift`: the
coefficient-valued map is `LinearMap.lTensor V_r` of this one, so the scalar map determines it.
See more: beilinson-drinfeld-hitchin, eq. (32), §2.9.5.
Catalogue: rt-con-operator-t-k-c-0-k. -/
def diagonalShift (r : ℕ) :
    MvPowerSeries (Fin r) R →ₗ[R] MvPowerSeries (Fin r) (LaurentSeries R) where
  toFun η := @id (MvPowerSeries (Fin r) (LaurentSeries R)) fun b : Fin r →₀ ℕ =>
    HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun j => coeff (b.optionElim j)
      (subst (fun i : Fin r => (X none + X (some i) : MvPowerSeries (Option (Fin r)) R)) η))
  map_add' η η' := by
    have ha : HasSubst (fun i : Fin r => (X none + X (some i) :
        MvPowerSeries (Option (Fin r)) R)) := hasSubst_of_constantCoeff_zero fun i => by
          simp only [map_add, constantCoeff_X, add_zero]
    funext b
    show HahnSeries.ofPowerSeries ℤ R _ = HahnSeries.ofPowerSeries ℤ R _ +
      HahnSeries.ofPowerSeries ℤ R _
    rw [← map_add]
    congr 1
    ext j
    simp only [subst_add ha, map_add, PowerSeries.coeff_mk]
  map_smul' c η := by
    have ha : HasSubst (fun i : Fin r => (X none + X (some i) :
        MvPowerSeries (Option (Fin r)) R)) := hasSubst_of_constantCoeff_zero fun i => by
          simp only [map_add, constantCoeff_X, add_zero]
    funext b
    show HahnSeries.ofPowerSeries ℤ R _ = c • HahnSeries.ofPowerSeries ℤ R _
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.ofPowerSeries_C, ← map_mul,
      ← PowerSeries.smul_eq_C_mul]
    congr 1
    ext j
    simp only [subst_smul ha, map_smul, smul_eq_mul, PowerSeries.coeff_mk]

/-- The operator `T` of Beilinson–Drinfeld (32) in `η`-coordinates, pole order `n` along
`t_i = 0`, as an `R`-linear map on families: `(η_r)_r`, `w_r = η_r / (∏ t_i^n · Δ_r)`, goes to
the family whose `r`-th term is `η_r(ζ + t_1, …, ζ + t_r) · ∏_i (ζ + t_i)^{-n}` in
`C((ζ))[[t_1, …, t_r]]`, the coefficient of `Δ_r^{-1}` in `w_r(ζ + t_1, …, ζ + t_r)`: the
`diagonalShift` followed by multiplication by the pole factor `∏_i (ζ + t_i)^{-n}`.
See more: beilinson-drinfeld-hitchin, eq. (32), §2.9.5.
Catalogue: rt-con-operator-t-k-c-0-k. -/
def diagonalTranslatePole (n : ℕ) :
    (∀ r : ℕ, MvPowerSeries (Fin r) R) →ₗ[R] ∀ r : ℕ, MvPowerSeries (Fin r) (LaurentSeries R) :=
  LinearMap.pi fun r =>
    { toFun F := F * ∏ i : Fin r, (C (HahnSeries.single (1 : ℤ) (1 : R)) + X i)⁻¹ ^ n
      map_add' F G := add_mul F G _
      map_smul' c F := by
        have key : ∀ {A : Type u} [Semiring A] [Module R A],
            (∀ x y : A, (c • x) * y = c • (x * y)) →
              ∀ G Q : MvPowerSeries (Fin r) A, (c • G) * Q = c • (G * Q) := by
          intro A _ _ hA G Q
          have hc : ∀ m (G : MvPowerSeries (Fin r) A), coeff m (c • G) = c • coeff m G :=
            fun _ _ => rfl
          ext1 b
          simp only [coeff_mul, hc, Finset.smul_sum, hA]
        exact key (fun x y => by
          rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]) F _ } ∘ₗ
    diagonalShift R r ∘ₗ LinearMap.proj r

end MvPowerSeries
