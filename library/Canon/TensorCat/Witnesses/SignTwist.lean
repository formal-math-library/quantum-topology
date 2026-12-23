/-
A sign-twisted adjoint on finite-dimensional Hilbert spaces.
-/
import Canon.Lemmas.FurtherNotions.ProperDagger
import Canon.TensorCat.Witnesses.FdHilb
import Canon.TensorCat.Witnesses.UnitaryRepSqrt
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The sign-twisted adjoint of finite-dimensional Hilbert spaces

The adjoint of linear maps is a dagger on `TensorCat.FdHilb`. Multiplying the adjoint of
`f : X ⟶ Y` by `sgn X * sgn Y`, where `sgn X` is `-1` to the power of the exponent of `2` in the
dimension of `X`, gives another dagger. The sign is multiplicative on spaces of nonzero dimension
and equal on isomorphic spaces, so the twisted dagger still commutes with tensor products, makes
the associator and the unitors unitary and vanishes on `f† ∘ f` only for `f = 0`. On a map from a
line to a plane, however, `f† ∘ f` is a negative multiple of the identity: the twisted dagger is
not positive. So the adjoint makes `TensorCat.FdHilb` a unitary fusion category and the twisted
adjoint does not.

## Main definitions

* `TensorCat.FdHilb.adjointDagger`: the adjoint as a dagger.
* `TensorCat.FdHilb.sgn`, `TensorCat.FdHilb.signTwistedDagger`: the sign and the twisted dagger.

## Main results

* `FurtherNotions.isUnitaryFusion_adjointDagger`: with the adjoint, `TensorCat.FdHilb` is a unitary
  fusion category.
* `FurtherNotions.isProperMonoidalDagger_signTwistedDagger`: the twisted dagger satisfies the laws of
  a unitary fusion category except for positivity.
* `TensorCat.FdHilb.exists_comp_signTwistedDagger_ne`: a map `f` for which `f† ∘ f`, for the
  twisted dagger, is no `g† ∘ g`.
* `FurtherNotions.not_isUnitaryFusion_signTwistedDagger`: the twisted dagger does not make
  `TensorCat.FdHilb` a unitary fusion category.
-/

noncomputable section

namespace TensorCat

namespace FdHilb

open CategoryTheory MonoidalCategory DaggerCategory
open scoped TensorProduct

/-- The adjoint of linear maps as a dagger on finite-dimensional Hilbert spaces. -/
@[instance_reducible]
def adjointDagger : DaggerCategory FdHilb where
  dagger := adjoint
  dagger_comp := adjoint_comp
  dagger_dagger := adjoint_adjoint

/-- The sign of a finite-dimensional Hilbert space: `-1` to the power of the exponent of `2` in
its dimension. -/
def sgn (X : FdHilb) : ℂ :=
  (-1) ^ padicValNat 2 (Module.finrank ℂ X)

/-- The sign squares to one. -/
theorem sgn_mul_self (X : FdHilb) : sgn X * sgn X = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- The sign is real. -/
theorem conj_sgn (X : FdHilb) : starRingEnd ℂ (sgn X) = sgn X := by
  rw [sgn, map_pow, map_neg, map_one]

/-- The sign is not zero. -/
theorem sgn_ne_zero (X : FdHilb) : sgn X ≠ 0 :=
  pow_ne_zero _ (by norm_num)

/-- Isomorphic spaces have the same sign. -/
theorem sgn_eq_of_iso {X Y : FdHilb} (e : X ≅ Y) : sgn X = sgn Y := by
  have h : Module.finrank ℂ X = Module.finrank ℂ Y :=
    LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap (e.hom : X →ₗ[ℂ] Y) (e.inv : Y →ₗ[ℂ] X)
      e.inv_hom_id e.hom_inv_id)
  rw [sgn, sgn, h]

/-- The sign is multiplicative on spaces of nonzero dimension. -/
theorem sgn_tensor {X Y : FdHilb} (hX : Module.finrank ℂ X ≠ 0) (hY : Module.finrank ℂ Y ≠ 0) :
    sgn (X ⊗ Y) = sgn X * sgn Y := by
  have h : Module.finrank ℂ (X ⊗ Y : FdHilb) = Module.finrank ℂ X * Module.finrank ℂ Y :=
    Module.finrank_tensorProduct
  rw [sgn, sgn, sgn, h, padicValNat.mul hX hY, pow_add]

/-- The adjoint twisted by the signs of source and target: `f ↦ (sgn X * sgn Y) • f†` for
`f : X ⟶ Y`. It is a dagger because the sign is real and squares to one. -/
@[instance_reducible]
def signTwistedDagger : DaggerCategory FdHilb where
  dagger {X Y} := (sgn X * sgn Y) • (adjoint : (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X))
  dagger_comp {X Y Z} f g := by
    change (sgn X * sgn Z) • adjoint (f ≫ g) =
      ((sgn Y * sgn Z) • adjoint g) ≫ ((sgn X * sgn Y) • adjoint f)
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, adjoint_comp]
    congr 1
    calc sgn X * sgn Z = sgn X * sgn Z * (sgn Y * sgn Y) := by rw [sgn_mul_self, mul_one]
      _ = sgn Y * sgn Z * (sgn X * sgn Y) := by ring
  dagger_dagger {X Y} f := by
    change (sgn Y * sgn X) • adjoint ((sgn X * sgn Y) • adjoint f) = f
    rw [map_smulₛₗ, smul_smul, adjoint_adjoint, map_mul, conj_sgn, conj_sgn]
    have h : sgn Y * sgn X * (sgn X * sgn Y) = 1 := by
      calc sgn Y * sgn X * (sgn X * sgn Y) = sgn X * sgn X * (sgn Y * sgn Y) := by ring
        _ = 1 := by rw [sgn_mul_self, sgn_mul_self, mul_one]
    rw [h, one_smul]

/-- The twisted dagger of `f : X ⟶ Y` is `(sgn X * sgn Y) • f†`. -/
theorem signTwistedDagger_apply {X Y : FdHilb} (f : X ⟶ Y) :
    @dagger FdHilb _ _ _ signTwistedDagger X Y f = (sgn X * sgn Y) • adjoint f := rfl

/-- A morphism out of a space of dimension zero is zero. -/
theorem eq_zero_of_finrank_source {X Y : FdHilb} (f : X ⟶ Y) (h : Module.finrank ℂ X = 0) :
    f = 0 := by
  have hs : Subsingleton X := Module.finrank_zero_iff.1 h
  refine LinearMap.ext fun x => ?_
  rw [Subsingleton.elim x 0]
  exact (LinearMap.map_zero (f : X →ₗ[ℂ] Y)).trans (LinearMap.zero_apply _).symm

/-- A morphism into a space of dimension zero is zero. -/
theorem eq_zero_of_finrank_target {X Y : FdHilb} (f : X ⟶ Y) (h : Module.finrank ℂ Y = 0) :
    f = 0 := by
  have hs : Subsingleton Y := Module.finrank_zero_iff.1 h
  exact LinearMap.ext fun x => Subsingleton.elim _ _

/-- For the sign-twisted dagger there is a map `f`, from a line to a plane, such that `f† ∘ f`
is not `g† ∘ g` for any endomorphism `g` of the line: `f† ∘ f` is a negative multiple of the
identity and every `g† ∘ g` is a non-negative one. -/
theorem exists_comp_signTwistedDagger_ne :
    ∃ (X Y : FdHilb) (f : X ⟶ Y), ∀ g : X ⟶ X,
      f ≫ @dagger FdHilb _ _ _ signTwistedDagger X Y f ≠
        g ≫ @dagger FdHilb _ _ _ signTwistedDagger X X g := by
  let X₁ : FdHilb := ⟨ℂ⟩
  let X₂ : FdHilb := ⟨EuclideanSpace ℂ (Fin 2)⟩
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun _ => 1
  have hv : v ≠ 0 := fun h0 =>
    one_ne_zero (congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w 0) h0)
  let fl : ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toSpanSingleton ℂ (EuclideanSpace ℂ (Fin 2)) v
  let f : X₁ ⟶ X₂ := fl
  refine ⟨X₁, X₂, f, fun g hg => ?_⟩
  let gl : ℂ →ₗ[ℂ] ℂ := g
  have h1 : sgn X₁ = 1 := by
    have : Module.finrank ℂ X₁ = 1 := Module.finrank_self ℂ
    rw [sgn, this, padicValNat_one_right, pow_zero]
  have h2 : sgn X₂ = -1 := by
    have : Module.finrank ℂ X₂ = 2 := by
      change Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2
      rw [finrank_euclideanSpace, Fintype.card_fin]
    rw [sgn, this, padicValNat_self, pow_one]
  rw [signTwistedDagger_apply, signTwistedDagger_apply, h1, h2] at hg
  have key : (1 * -1 : ℂ) • LinearMap.adjoint fl (fl 1) =
      (1 * 1 : ℂ) • LinearMap.adjoint gl (gl 1) :=
    congrArg (fun φ : X₁ ⟶ X₁ => (φ : ℂ →ₗ[ℂ] ℂ) 1) hg
  have key' := congrArg (fun z : ℂ => RCLike.re (inner ℂ (1 : ℂ) z)) key
  simp only [inner_smul_right, LinearMap.adjoint_inner_right, mul_one, one_mul, neg_mul,
    map_neg, inner_self_eq_norm_sq] at key'
  have hf1 : fl 1 = v := by
    rw [LinearMap.toSpanSingleton_apply, one_smul]
  rw [hf1] at key'
  have hpos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have hnn : 0 ≤ ‖gl 1‖ ^ 2 := sq_nonneg _
  linarith

end FdHilb

end TensorCat

namespace FurtherNotions

open CategoryTheory MonoidalCategory TensorCat TensorCat.DaggerCategory TensorCat.FdHilb
open scoped TensorProduct

/-- Finite-dimensional Hilbert spaces with the adjoint of linear maps are a unitary fusion
category: `f† ∘ f` is the square of its positive square root. -/
theorem isUnitaryFusion_adjointDagger : @IsUnitaryFusion FdHilb _ _ _ _ _ adjointDagger := by
  let _ := adjointDagger
  exact
    { eq_zero_of_dagger_comp_self := fun f h => eq_zero_of_adjoint_comp_self f h
      exists_comp_dagger_eq := fun f => by
        obtain ⟨g, hg, hgg, -⟩ := exists_adjoint_eq_self_and_comp_adjoint_eq_and_commute f
        exact ⟨g, hgg.trans (congrArg (g ≫ ·) hg.symm)⟩
      dagger_tensorHom := adjoint_tensorHom
      dagger_associator := adjoint_associator_hom
      dagger_leftUnitor := adjoint_leftUnitor_hom
      dagger_rightUnitor := adjoint_rightUnitor_hom }

/-- The sign-twisted adjoint is proper and respects the tensor product: the signs are
multiplicative, so they cancel in every law. -/
theorem isProperMonoidalDagger_signTwistedDagger :
    @IsProperMonoidalDagger FdHilb _ _ _ _ signTwistedDagger := by
  let _ := signTwistedDagger
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f h
    rw [signTwistedDagger_apply, Linear.smul_comp] at h
    exact eq_zero_of_adjoint_comp_self f
      ((smul_eq_zero.1 h).resolve_left (mul_ne_zero (sgn_ne_zero X) (sgn_ne_zero Y)))
  · intro W X Y Z f g
    rw [signTwistedDagger_apply, signTwistedDagger_apply, signTwistedDagger_apply,
      adjoint_tensorHom]
    change (sgn (W ⊗ Y) * sgn (X ⊗ Z)) •
        TensorProduct.map (adjoint f : X →ₗ[ℂ] W) (adjoint g : Z →ₗ[ℂ] Y) =
      TensorProduct.map ((sgn W * sgn X) • (adjoint f : X →ₗ[ℂ] W))
        ((sgn Y * sgn Z) • (adjoint g : Z →ₗ[ℂ] Y))
    rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul]
    by_cases hW : Module.finrank ℂ W = 0
    · have h0 : (adjoint f : X →ₗ[ℂ] W) = 0 := eq_zero_of_finrank_target _ hW
      rw [h0, TensorProduct.map_zero_left, smul_zero, smul_zero]
    by_cases hX : Module.finrank ℂ X = 0
    · have h0 : (adjoint f : X →ₗ[ℂ] W) = 0 := eq_zero_of_finrank_source _ hX
      rw [h0, TensorProduct.map_zero_left, smul_zero, smul_zero]
    by_cases hY : Module.finrank ℂ Y = 0
    · have h0 : (adjoint g : Z →ₗ[ℂ] Y) = 0 := eq_zero_of_finrank_target _ hY
      rw [h0, TensorProduct.map_zero_right, smul_zero, smul_zero]
    by_cases hZ : Module.finrank ℂ Z = 0
    · have h0 : (adjoint g : Z →ₗ[ℂ] Y) = 0 := eq_zero_of_finrank_source _ hZ
      rw [h0, TensorProduct.map_zero_right, smul_zero, smul_zero]
    rw [sgn_tensor hW hY, sgn_tensor hX hZ]
    congr 1
    ring
  · intro X Y Z
    rw [signTwistedDagger_apply, sgn_eq_of_iso (α_ X Y Z), sgn_mul_self, one_smul,
      adjoint_associator_hom]
  · intro X
    rw [signTwistedDagger_apply, sgn_eq_of_iso (λ_ X), sgn_mul_self, one_smul,
      adjoint_leftUnitor_hom]
  · intro X
    rw [signTwistedDagger_apply, sgn_eq_of_iso (ρ_ X), sgn_mul_self, one_smul,
      adjoint_rightUnitor_hom]

/-- The sign-twisted adjoint does not make finite-dimensional Hilbert spaces a unitary fusion
category: it is not positive. -/
theorem not_isUnitaryFusion_signTwistedDagger :
    ¬ @IsUnitaryFusion FdHilb _ _ _ _ _ signTwistedDagger := by
  let _ := signTwistedDagger
  intro h
  obtain ⟨X, Y, f, hf⟩ := exists_comp_signTwistedDagger_ne
  obtain ⟨g, hg⟩ := h.exists_comp_dagger_eq f
  exact hf g hg

end FurtherNotions
