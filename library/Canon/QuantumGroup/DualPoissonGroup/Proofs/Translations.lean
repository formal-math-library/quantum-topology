/-
Translations of the l-centre and the Lie algebra of the dual group.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.CotangentCobracket
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.Linearised
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.RMatrixValues

/-!
# The translations of `Z₀` represent the Lie algebra of `G*`

An element `d` of `𝔤` stands for the tangent vector `(R' d, -R d)` of `G*` at the unit and acts
on the cotangent space of `Z₀` at the identity by `-(ζ / 2l²) B (d, ·)`.  The translations of
`Z₀` by these functionals commute like the tangent vectors of `G*`.

## Main definitions

* `Uq.tangentFunctional`: the functional of a tangent vector.
* `Uq.dualBracket`: the bracket of the tangent vectors of `G*`.

## Main results

* `Uq.tangentFunctional_surjective`: all functionals occur.
* `Uq.lieCobracket_eq`: the cobracket is `(2l² / ζ) [·, r]`.
* `Uq.translation_commutator`: the commutator of two translations is that of the bracket.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent InfinitesimalTranslation
open scoped TensorProduct

namespace QuantumGroup

namespace Uq

universe u

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)

/-- The bracket of tangent vectors of `G*`, each given by the difference of its components. -/
def dualBracket (u v : Matrix.ToLieAlgebra ℂ C.cartan) : Matrix.ToLieAlgebra ℂ C.cartan :=
  ⁅C.posHalf hC u, C.posHalf hC v⁆ - ⁅C.negHalf hC u, C.negHalf hC v⁆

/-- The pairing of the coboundary of the r-matrix is minus the bracket of tangent vectors. -/
theorem pairTensor_lie_rMatrix (a u v : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.pairTensor hC u v ⁅a, C.rMatrix hC⁆ = -C.invariantForm hC (dualBracket hC u v) a := by
  rw [C.pairTensor_lie hC, C.pairTensor_rMatrix, C.pairTensor_rMatrix, dualBracket,
    C.invariantForm_comm hC _ a, C.invariantForm_half_lie_sub hC, ← lie_skew a u, ← lie_skew a v,
    map_neg, map_neg, map_neg, LinearMap.neg_apply, neg_add, neg_neg, neg_neg]

variable {ζ : ℂˣ} {l : ℕ} (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : ℂ) l) {w : List I} (hw : C.IsLongestWord w)

/-- The functional `-(ζ / 2l²) B (d, ·)` on the cotangent space. -/
def tangentFunctional :
    Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ]
      ((Fin w.length → ℂ) × (I → ℂ) × (Fin w.length → ℂ)) →ₗ[ℂ] ℂ :=
  (-((ζ : ℂ) / (2 * l * l))) •
    (C.invariantForm hC).compl₂ (cotangentEquiv hC hl hodd hd hζ hw).symm.toLinearMap

/-- The value of a tangent functional. -/
theorem tangentFunctional_apply (d : Matrix.ToLieAlgebra ℂ C.cartan)
    (x : (Fin w.length → ℂ) × (I → ℂ) × (Fin w.length → ℂ)) :
    tangentFunctional hC hl hodd hd hζ hw d x = -((ζ : ℂ) / (2 * l * l)) *
      C.invariantForm hC d ((cotangentEquiv hC hl hodd hd hζ hw).symm x) :=
  rfl

/-- Every functional is that of a tangent vector. -/
theorem tangentFunctional_surjective :
    Function.Surjective (tangentFunctional hC hl hodd hd hζ hw) := fun v => by
  have := C.finiteDimensional_lieAlgebra hC
  set e := cotangentEquiv hC hl hodd hd hζ hw
  have hc : -((ζ : ℂ) / (2 * l * l)) ≠ 0 := by
    have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [this, ζ.ne_zero]
  obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 (fun x y h => C.ext_invariantForm hC fun z =>
      LinearMap.congr_fun h z) ((-((ζ : ℂ) / (2 * l * l)))⁻¹ • v ∘ₗ e.toLinearMap)
  refine ⟨d, LinearMap.ext fun x => ?_⟩
  rw [tangentFunctional_apply, hd]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, smul_eq_mul, e,
    LinearEquiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

variable {Δ : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) →ₐ[ℂ]
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[ℂ]
        AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
  (hε : ∀ f, contractRight (aug ℂ (Fin w.length) I (Fin w.length)).toLinearMap (Δ f) = f)
  (hε' : ∀ f, contractLeft (aug ℂ (Fin w.length) I (Fin w.length)).toLinearMap (Δ f) = f)
  (hP : ∀ f g, Δ ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) =
      (lCenterBracket hC hl hodd hd hζ hw).tensorBracket (Δ f) (Δ g))
  (hx : ∀ i r, C.wordRoot w r = Finsupp.single i 1 → Δ (rootCoordinate ℂ w (.inl r)) =
      rootCoordinate ℂ w (.inl r) ⊗ₜ single (0, Finsupp.single i 1, 0) 1 +
        1 ⊗ₜ rootCoordinate ℂ w (.inl r))
  (hy : ∀ i r, C.wordRoot w r = Finsupp.single i 1 → Δ (rootCoordinate ℂ w (.inr r)) =
      rootCoordinate ℂ w (.inr r) ⊗ₜ 1 +
        single (0, -Finsupp.single i 1, 0) 1 ⊗ₜ rootCoordinate ℂ w (.inr r))

include hε hε' hP hx hy

/-- **The cobracket is the coboundary of a multiple of the r-matrix.** -/
theorem lieCobracket_eq (a : Matrix.ToLieAlgebra ℂ C.cartan) :
    lieCobracket hC hl hodd hd hζ hw Δ a =
      ((2 : ℂ) * l * l / (ζ : ℂ)) • ⁅a, C.rMatrix hC⁆ := by
  rw [← lie_smul]
  refine lieCobracket_eq_of_values _ (lieCobracket_lie hC hl hodd hd hζ hw hε hε' hP) _
    (fun i => ?_) (fun i => ?_) a
  · rw [lieCobracket_serreE hC hl hodd hd hζ hw hε hε' i (hx i), lie_smul,
      C.lie_serreE_rMatrix hC, smul_smul]
    congr 1
    field_simp
  · rw [lieCobracket_serreF hC hl hodd hd hζ hw hε hε' i (hy i), lie_smul,
      C.lie_serreF_rMatrix hC, smul_smul]
    congr 1
    field_simp

/-- The functional of a bracket of tangent vectors is their pairing with the cobracket. -/
theorem tangentFunctional_dualBracket (u v : Matrix.ToLieAlgebra ℂ C.cartan)
    (f : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    tangentFunctional hC hl hodd hd hζ hw (dualBracket hC u v)
        (lin ℂ (Fin w.length) I (Fin w.length) f) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (tangentFunctional hC hl hodd hd hζ hw u)
        (tangentFunctional hC hl hodd hd hζ hw v)
        (cobracketOf (lin ℂ (Fin w.length) I (Fin w.length)) Δ f)) := by
  set e := cotangentEquiv hC hl hodd hd hζ hw
  set c := -((ζ : ℂ) / (2 * l * l)) with hc
  have key : ∀ X : ((Fin w.length → ℂ) × (I → ℂ) × (Fin w.length → ℂ)) ⊗[ℂ]
        ((Fin w.length → ℂ) × (I → ℂ) × (Fin w.length → ℂ)),
      LinearMap.mul' ℂ ℂ (TensorProduct.map (tangentFunctional hC hl hodd hd hζ hw u)
        (tangentFunctional hC hl hodd hd hζ hw v) X) = c * c * C.pairTensor hC u v
          (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, C.pairTensor_tmul,
        LinearEquiv.coe_coe, tangentFunctional_apply, e, hc]
      ring
    | add X Y hX hY => simp only [map_add, hX, hY, mul_add]
  rw [key, ← lieCobracket_lin hC hl hodd hd hζ hw hε hε',
    lieCobracket_eq hC hl hodd hd hζ hw hε hε' hP hx hy, map_smul, smul_eq_mul,
    pairTensor_lie_rMatrix, tangentFunctional_apply, hc]
  have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have := ζ.ne_zero
  field_simp

/-- **Translations commute like the tangent vectors of `G*`.** -/
theorem translation_commutator
    (hΔ : ∀ f, TensorProduct.assoc ℂ _ _ _ (Δ.toLinearMap.rTensor _ (Δ f)) =
      Δ.toLinearMap.lTensor _ (Δ f))
    (u v : Matrix.ToLieAlgebra ℂ C.cartan)
    (f : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw u)
          (translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw v) f) -
        translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw v)
          (translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw u) f) =
      translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw (dualBracket hC u v)) f :=
  translation_translation_sub lin_mul Δ hε hΔ _ _ _
    (tangentFunctional_dualBracket hC hl hodd hd hζ hw hε hε' hP hx hy u v) f

end Uq

end QuantumGroup
