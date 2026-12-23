/-
Tests for the comparison maps of a twist.
-/
import Canon.Lemmas.DrinfeldCategory.Action
import Canon.Lemmas.Hadic.AbelianEnveloping
import Canon.Lie.EnvelopingTensorPower.Sanity
import Canon.Published2.DrinfeldCategory.InvariantAction
import Canon.Published2.DrinfeldCategory.TwistComparison

/-!
# Tests for the comparison maps of a twist

* every twist belongs to exactly one coproduct;
* the comparison maps of a twist are natural and have the expected terms of low order;
* for an invariant twist they are the comparison maps of `twistIso`;
* they satisfy the associativity and unit laws of a monoidal functor.
-/

namespace Published2.DrinfeldCategory.TwistComparisonSanity

universe u

open CategoryTheory PowerSeries TopologicallyFreeLieModule
open scoped MonoidalCategory TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- Every twist belongs to exactly one coproduct. -/
theorem existsUnique_comul (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    ∃! Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
        Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
          F.1 * PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom x * F⁻¹.1 := by
  have hb := Hadic.FormalSeries.tensorSquare_bijective k (UniversalEnvelopingAlgebra k g)
  let G : (Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ := F
  let c : Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
    { toFun z := G * z * G⁻¹.1
      map_one' := by rw [mul_one, Units.mul_inv]
      map_mul' z z' := by simp only [mul_assoc, Units.inv_mul_cancel_left]
      map_zero' := by rw [mul_zero, zero_mul]
      map_add' z z' := by rw [mul_add, add_mul]
      commutes' r := by rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one] }
  refine ⟨((AlgEquiv.ofBijective _ hb).symm : _ →ₐ[k⟦X⟧] _).comp
    (c.comp (Hadic.FormalSeries.map (UniversalEnvelopingAlgebra.comul k g))), fun x => ?_,
    fun Δ hΔ => AlgHom.ext fun x => hb.injective ?_⟩
  · exact (AlgEquiv.ofBijective _ hb).apply_symm_apply _
  · exact (hΔ x).trans ((AlgEquiv.ofBijective _ hb).apply_symm_apply _).symm

/-! ### The comparison maps of a twist -/

section Twist

variable {Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
    Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))}
  {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
  (hΔ : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
    Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
      F.1 * PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom x * F⁻¹.1)

private theorem mul_inv_mul_inv_of_eq {R : Type*} [Monoid R] (b c d e : Rˣ) {p : R}
    (h : c * b * p = d * e) : p * e⁻¹.1 * d⁻¹.1 = b⁻¹.1 * c⁻¹.1 := by
  rw [Units.mul_inv_eq_iff_eq_mul, Units.mul_inv_eq_iff_eq_mul, mul_assoc _ (d : R), ← h]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

include hΔ

/-- The comparison maps are natural in the first module. -/
theorem rTensorHom_comp_twistTensorIso {X X' : TopologicallyFreeLieModule k g} (f : X ⟶ X')
    (Y : TopologicallyFreeLieModule k g) :
    Hadic.TopologicallyFreeModule.rTensorHom Δ (envelopingModule.map f) (envelopingModule.obj Y) ≫
        (twistTensorIso hΔ X' Y).hom =
      (twistTensorIso hΔ X Y).hom ≫ envelopingModule.map (rTensorHom f Y) :=
  Subtype.ext (comp_rTensor_actSeries₂ f.2 Y _).symm

/-- The comparison maps are natural in the second module. -/
theorem lTensorHom_comp_twistTensorIso (X : TopologicallyFreeLieModule k g)
    {Y Y' : TopologicallyFreeLieModule k g} (f : Y ⟶ Y') :
    Hadic.TopologicallyFreeModule.lTensorHom Δ (envelopingModule.obj X) (envelopingModule.map f) ≫
        (twistTensorIso hΔ X Y').hom =
      (twistTensorIso hΔ X Y).hom ≫ envelopingModule.map (lTensorHom X f) :=
  Subtype.ext (comp_lTensor_actSeries₂ X f.2 _).symm

/-- For a twist `1 + ℏ x ⊗ y + …` the comparison map is `v ⊗ w ↦ v ⊗ w - ℏ x v ⊗ y w + …`. -/
theorem twistTensorIso_hom_val (X Y : TopologicallyFreeLieModule k g) {x y : g}
    (h₀ : PowerSeries.coeff 0 F.1 = 1)
    (h₁ : PowerSeries.coeff 1 F.1 =
      UniversalEnvelopingAlgebra.legι k g 2 0 x * UniversalEnvelopingAlgebra.legι k g 2 1 y)
    (v : X.V) (w : Y.V) :
    (twistTensorIso hΔ X Y).hom.1 0 (v ⊗ₜ[k] w) = v ⊗ₜ[k] w ∧
      (twistTensorIso hΔ X Y).hom.1 1 (v ⊗ₜ[k] w) =
        -((PowerSeries.coeff 0 (X.ρ x) v) ⊗ₜ[k] (PowerSeries.coeff 0 (Y.ρ y) w)) := by
  have e : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  have g₀ : PowerSeries.coeff 0 F⁻¹.1 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) F.inv_mul
    rwa [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h₀, mul_one,
      PowerSeries.coeff_zero_one] at h
  have g₁ : PowerSeries.coeff 1 F⁻¹.1 = -PowerSeries.coeff 1 F.1 := by
    have h := congrArg (PowerSeries.coeff 1) F.inv_mul
    rw [PowerSeries.coeff_mul, e, Finset.sum_pair (by decide), g₀, one_mul, h₀, mul_one,
      PowerSeries.coeff_one, if_neg one_ne_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  constructor
  · change PowerSeries.coeff 0 (PowerSeries.extend (act₂ X Y).toRingHom F⁻¹.1) (v ⊗ₜ[k] w) = _
    rw [PowerSeries.coeff_extend, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, g₀, map_one,
      PowerSeries.coeff_zero_one]
    rfl
  · change PowerSeries.coeff 1 (PowerSeries.extend (act₂ X Y).toRingHom F⁻¹.1) (v ⊗ₜ[k] w) = _
    rw [PowerSeries.coeff_extend, e, Finset.sum_pair (by decide), g₀, map_one,
      PowerSeries.coeff_one, if_neg one_ne_zero, zero_add, g₁, h₁, map_neg, map_mul]
    have h : ∀ i z, (act₂ X Y).toRingHom (UniversalEnvelopingAlgebra.legι k g 2 i z) =
        actLeg₂ X Y i (UniversalEnvelopingAlgebra.ι k z) := fun i z => by
      rw [UniversalEnvelopingAlgebra.legι_apply]
      exact PiTensorProduct.liftCommute_single _ _ i _
    rw [h, h]
    change PowerSeries.coeff 0 (-(PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V)
      (X.act (UniversalEnvelopingAlgebra.ι k x)) *
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V)
          (Y.act (UniversalEnvelopingAlgebra.ι k y)))) (v ⊗ₜ[k] w) = _
    rw [act_ι, act_ι, map_neg, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_lTensor]
    rfl

/-- For an invariant twist the comparison maps are those of `twistIso`. -/
theorem twistTensorIso_eq_twistIso (hF : ∀ i, PowerSeries.coeff i
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
        UniversalEnvelopingAlgebra.invariants k g 2) (X Y : TopologicallyFreeLieModule k g) :
    (twistTensorIso hΔ X Y).hom.1 = (envelopingModule.map (twistIso X Y F hF).hom).1 :=
  rfl

/-- The associativity law of a monoidal functor.  The associativity constraint of the modules of
`g` is that of a series `Φ` with `F₂₃ (id ⊗ Δ₀)(F) Φ = F₁₂ (Δ₀ ⊗ id)(F)`, for the usual coproduct
`Δ₀`. -/
theorem associator_eq {ε : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧}
    (h : Hadic.IsBialgebra k Δ ε)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (hu : IsUnit Φ)
    (hi : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hΦ : PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 2)).toRingHom F.1 *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom F.1 * Φ =
      PowerSeries.map (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom F.1 *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom F.1)
    (X Y Z : TopologicallyFreeLieModule k g) :
    letI := Hadic.TopologicallyFreeModule.monoidalStruct h
    (twistTensorIso hΔ X Y).hom ▷ envelopingModule.obj Z ≫
        (twistTensorIso hΔ (tensorObj X Y) Z).hom ≫ envelopingModule.map (associator Φ X Y Z).hom =
      (α_ (envelopingModule.obj X) (envelopingModule.obj Y) (envelopingModule.obj Z)).hom ≫
        envelopingModule.obj X ◁ (twistTensorIso hΔ Y Z).hom ≫
          (twistTensorIso hΔ X (tensorObj Y Z)).hom := by
  refine Subtype.ext ?_
  change FormalHom.comp (FormalHom.comp (assocSeries Φ X Y Z)
      (FormalHom.ofSeries (actSeries₂ (tensorObj X Y) Z F⁻¹.1)))
        (FormalHom.rTensor Z.V (FormalHom.ofSeries (actSeries₂ X Y F⁻¹.1))) =
    FormalHom.comp (FormalHom.comp (FormalHom.ofSeries (actSeries₂ X (tensorObj Y Z) F⁻¹.1))
      (FormalHom.lTensor X.V (FormalHom.ofSeries (actSeries₂ Y Z F⁻¹.1))))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
  have key := mul_inv_mul_inv_of_eq
    (Units.map (PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom).toMonoidHom F)
    (Units.map (PowerSeries.map
      (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 2)).toRingHom).toMonoidHom F)
    (Units.map (PowerSeries.map
      (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom).toMonoidHom F)
    (Units.map (PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom).toMonoidHom F)
    hΦ
  rw [← map_inv, ← map_inv, ← map_inv, ← map_inv] at key
  have hr : FormalHom.comp (FormalHom.ofSeries (actSeries₂ X (tensorObj Y Z) F⁻¹.1))
        (FormalHom.lTensor X.V (FormalHom.ofSeries (actSeries₂ Y Z F⁻¹.1))) =
      FormalHom.ofSeries (actSeries₃ X Y Z
        (PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom F⁻¹.1 *
          PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 2)).toRingHom
            F⁻¹.1)) := by
    rw [map_mul, FormalHom.ofSeries_mul, ← mapAlgHom_lTensor_actSeries₂,
      ← FormalHom.lTensor_ofSeries, actSeries₂_tensorObj_right]
    rfl
  rw [hr, assocSeries, assocUnit_of_isUnit hu hi, FormalHom.comp_assoc, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.const _), assoc_comp_actSeries₂_tensorObj_left,
    FormalHom.comp_assoc, assoc_comp_rTensor_actSeries₂, ← FormalHom.comp_assoc,
    ← FormalHom.comp_assoc, ← FormalHom.ofSeries_mul, ← FormalHom.ofSeries_mul, ← map_mul,
    ← map_mul]
  exact congrArg (fun z => FormalHom.comp (FormalHom.ofSeries (actSeries₃ X Y Z z)) _) key

end Twist

/-! ### The units -/

/-- The usual counit extends to the series in exactly one way. -/
theorem existsUnique_counit :
    ∃! ε : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧,
      ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
        ε x = PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom x :=
  ⟨{ toRingHom := PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
     commutes' r := PowerSeries.ext fun n => (PowerSeries.coeff_map _ n _).trans
        ((congrArg (UniversalEnvelopingAlgebra.counit k g) (PowerSeries.coeff_map _ n r)).trans
          ((UniversalEnvelopingAlgebra.counit k g).commutes _)) }, fun _ => rfl,
    fun _ h => AlgHom.ext h⟩

section Unit

variable {ε : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧}
  (hε : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
    ε x = PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom x)

/-- The comparison of the units is the identity of `k[[ℏ]]`. -/
theorem twistUnitIso_hom_val (n : ℕ) (c : k) :
    (twistUnitIso hε).hom.1 n c = if n = 0 then c else 0 := by
  change FormalHom.const (LinearMap.id : k →ₗ[k] k) n c = _
  cases n <;> simp

/-- The action of the first tensor power of the enveloping algebra. -/
private noncomputable def act₁ (X : TopologicallyFreeLieModule k g) :
    (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g) →ₐ[k] PowerSeries (Module.End k X.V) :=
  PiTensorProduct.liftCommute (fun _ => X.act) fun i j hij => absurd (Subsingleton.elim i j) hij

private theorem lid_comp_act₂ (X : TopologicallyFreeLieModule k g)
    (a : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
        (FormalHom.ofSeries (act₂ (unit k g) X a)) =
      FormalHom.comp (FormalHom.ofSeries (act₁ X (UniversalEnvelopingAlgebra.counitAt k g 0 a)))
        (FormalHom.const (TensorProduct.lid k X.V).toLinearMap) := by
  refine UniversalEnvelopingAlgebra.tensorPower_algHom_mem ((act₂ (unit k g) X).prod
    ((act₁ X).comp (UniversalEnvelopingAlgebra.counitAt k g 0)))
    (FormalHom.intertwiner (FormalHom.const (TensorProduct.lid k X.V).toLinearMap))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · have h₁ : act₂ (unit k g) X (UniversalEnvelopingAlgebra.legι k g 2 0 x) = 0 := by
      rw [act₂_legι_zero, unit_ρ_apply, map_zero]
    have h₂ : act₁ X (UniversalEnvelopingAlgebra.counitAt k g 0
        (UniversalEnvelopingAlgebra.legι k g 2 0 x)) = 0 := by
      rw [UniversalEnvelopingAlgebra.counitAt_zero_legι_zero, map_zero]
    exact (congrArg (fun z => FormalHom.comp _ (FormalHom.ofSeries z)) h₁).trans (Eq.trans (by
      rw [FormalHom.ofSeries_zero, FormalHom.ofSeries_zero, FormalHom.comp_zero,
        FormalHom.zero_comp]) (congrArg (fun z => FormalHom.comp (FormalHom.ofSeries z) _) h₂.symm))
  · have h₁ := act₂_legι_one (unit k g) X x
    have h₂ : act₁ X (UniversalEnvelopingAlgebra.counitAt k g 0
        (UniversalEnvelopingAlgebra.legι k g 2 1 x)) = X.ρ x :=
      (congrArg (act₁ X) (UniversalEnvelopingAlgebra.counitAt_legι_succAbove k g 0 0 x)).trans
        ((PiTensorProduct.liftCommute_single _ _ 0 _).trans (act_ι X x))
    exact (congrArg (fun z => FormalHom.comp _ (FormalHom.ofSeries z)) h₁).trans
      ((congrArg (FormalHom.comp _) (FormalHom.lTensor_ofSeries _).symm).trans
        ((FormalHom.lid_lTensor _).trans
          (congrArg (fun z => FormalHom.comp (FormalHom.ofSeries z) _) h₂.symm)))

variable {Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
    Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))}
  {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
  (hΔ : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
    Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
      F.1 * PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom x * F⁻¹.1)

/-- The unit law of a monoidal functor, for a twist `F` with `(ε ⊗ id)(F) = 1`. -/
theorem leftUnitor_eq (h : Hadic.IsBialgebra k Δ ε)
    (hF : PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 0).toRingHom F.1 = 1)
    (X : TopologicallyFreeLieModule k g) :
    letI := Hadic.TopologicallyFreeModule.monoidalStruct h
    (λ_ (envelopingModule.obj X)).hom = (twistUnitIso hε).hom ▷ envelopingModule.obj X ≫
      (twistTensorIso hΔ (unit k g) X).hom ≫ envelopingModule.map (lid X).hom := by
  refine Subtype.ext ?_
  change FormalHom.const (TensorProduct.lid k X.V).toLinearMap =
    FormalHom.comp (FormalHom.comp (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
      (FormalHom.ofSeries (actSeries₂ (unit k g) X F⁻¹.1)))
        (FormalHom.rTensor X.V (FormalHom.const (LinearMap.id : k →ₗ[k] k)))
  have hF' : PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 0).toRingHom F⁻¹.1 = 1 := by
    have e := congrArg (PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 0).toRingHom)
      F.mul_inv
    rwa [map_mul, hF, one_mul, map_one] at e
  have e : PowerSeries.extend ((act₁ X).comp (UniversalEnvelopingAlgebra.counitAt k g 0)).toRingHom
      F⁻¹.1 = 1 :=
    (PowerSeries.extend_map (act₁ X).toRingHom _ _).symm.trans
      ((congrArg (PowerSeries.extend (act₁ X).toRingHom) hF').trans (map_one _))
  have e' := (FormalHom.comp_ofSeries_extend (θ₁ := (act₂ (unit k g) X).toRingHom)
    (θ₂ := ((act₁ X).comp (UniversalEnvelopingAlgebra.counitAt k g 0)).toRingHom)
    (lid_comp_act₂ X) F⁻¹.1).trans ((congrArg (fun z => FormalHom.comp (FormalHom.ofSeries z) _)
      e).trans ((congrArg (fun z => FormalHom.comp z _) FormalHom.ofSeries_one).trans
        (FormalHom.const_id_comp _)))
  exact (((congrArg (FormalHom.comp _) FormalHom.rTensor_const_id).trans
    (FormalHom.comp_const_id _)).trans e').symm

end Unit

end Published2.DrinfeldCategory.TwistComparisonSanity
