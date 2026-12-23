import Canon.Other.Proofs.Lemmas.StateSum.PairingContraction
import Canon.Other.Proofs.Lemmas.StateSum.SimpleFamily

/-!
# Resolution of the identity through a complete family of simple objects

In a finite semisimple spherical category the identity of any object is the sum, over a complete
family, of the dimensions times the composites of dual bases of morphisms out of and into a
member. Contracting a trace against dual bases substitutes one morphism into the other.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C]

namespace StateSum

variable (k) in
/-- The trace of an endomorphism as a scalar, as a linear map. -/
noncomputable def traceScalar (X : C) : (X ⟶ X) →ₗ[k] k where
  toFun f := endScalar k (catTrace f)
  map_add' f g := by rw [catTrace_add]; exact endScalar_add _ _
  map_smul' c f := by rw [catTrace_smul]; exact endScalar_smul _ _

theorem traceScalar_apply {X : C} (f : X ⟶ X) : traceScalar k X f = endScalar k (catTrace f) :=
  rfl

/-- The scalar trace is cyclic. -/
theorem traceScalar_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    traceScalar k X (f ≫ g) = traceScalar k Y (g ≫ f) := by
  rw [traceScalar_apply, catTrace_comp_comm]; rfl

/-- The scalar trace of an identity is the dimension. -/
theorem traceScalar_id (X : C) : traceScalar k X (𝟙 X) = qdim k X := by
  rw [traceScalar_apply, catTrace_id]; rfl

theorem homTracePairing_apply {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    homTracePairing k X Y f g = traceScalar k X (f ≫ g) := rfl

/-- Morphisms are determined by their scalar traces against all morphisms the other way. -/
theorem hom_ext_traceScalar {X Y : C} {f g : X ⟶ Y}
    (h : ∀ u : Y ⟶ X, traceScalar k X (f ≫ u) = traceScalar k X (g ≫ u)) : f = g := by
  refine homTracePairing_flip_injective k Y X (LinearMap.ext fun u => ?_)
  rw [LinearMap.flip_apply, LinearMap.flip_apply, homTracePairing_apply, homTracePairing_apply,
    traceScalar_comp_comm, h, traceScalar_comp_comm]

variable {X Y : C} {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ k (X ⟶ Y))

/-- The basis dual to `b` under the trace pairing. -/
noncomputable abbrev traceDual : Module.Basis κ k (Y ⟶ X) :=
  pairingDualBasis (homTracePairing k X Y) (homTracePairing_flip_bijective k X Y) b

/-- The expansion of a morphism in a basis, the coefficients read off by dual vectors. -/
theorem sum_traceScalar_smul (h : X ⟶ Y) :
    ∑ i, traceScalar k X (h ≫ traceDual b i) • b i = h := by
  simp only [← homTracePairing_apply, traceDual, pairing_apply_pairingDualBasis]
  exact b.sum_repr h

/-- The expansion of a morphism in a dual basis, the coefficients read off by the basis. -/
theorem sum_traceScalar_smul_dual (g : Y ⟶ X) :
    ∑ i, traceScalar k X (b i ≫ g) • traceDual b i = g := by
  conv_rhs => rw [← (traceDual b).sum_repr g]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  conv_lhs => rw [← (traceDual b).sum_repr g]
  rw [Preadditive.comp_sum, map_sum]
  simp only [Linear.comp_smul, map_smul, ← homTracePairing_apply, traceDual,
    pairing_pairingDualBasis]
  simp

/-- Contracting a functional of the dual vectors with a trace against the basis substitutes. -/
theorem sum_apply_dual_mul_traceScalar (F : (Y ⟶ X) →ₗ[k] k) (g : Y ⟶ X) :
    ∑ i, F (traceDual b i) * traceScalar k X (b i ≫ g) = F g := by
  conv_rhs => rw [← sum_traceScalar_smul_dual b g, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- Contracting a functional of the basis with a trace against the dual vectors substitutes. -/
theorem sum_apply_mul_traceScalar (F : (X ⟶ Y) →ₗ[k] k) (h : X ⟶ Y) :
    ∑ i, F (b i) * traceScalar k X (h ≫ traceDual b i) = F h := by
  conv_rhs => rw [← sum_traceScalar_smul b h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- An object with scalar endomorphisms has non-zero dimension. -/
theorem qdim_ne_zero_of_hasScalarEnd (X : C) [HasScalarEnd_o k X] : qdim k X ≠ 0 := by
  intro h
  have h1 : (𝟙 X : X ⟶ X) = 0 := by
    refine hom_ext_traceScalar (k := k) fun u => ?_
    rw [Category.id_comp, Limits.zero_comp, map_zero, ← endScalar_smul_id (k := k) u, map_smul,
      traceScalar_id, h, smul_zero]
  exact one_ne_zero ((HasScalarEnd_o.bijective_smul_id (k := k) (X := X)).1
    (show (1 : k) • 𝟙 X = (0 : k) • 𝟙 X by rw [h1, smul_zero, smul_zero]))

/-- An endomorphism of an object with scalar endomorphisms is its trace over the dimension. -/
theorem endScalar_eq_traceScalar_div [HasScalarEnd_o k X] (f : X ⟶ X) :
    endScalar k f = traceScalar k X f / qdim k X := by
  rw [eq_div_iff (qdim_ne_zero_of_hasScalarEnd X)]
  conv_rhs => rw [← endScalar_smul_id (k := k) f, map_smul, traceScalar_id]
  rfl

end StateSum

namespace IsCompleteSimpleFamily

open StateSum

variable {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C}
  (hJ : IsCompleteSimpleFamily k J)

include hJ

/-- The identity is the dimension-weighted sum of dual bases through the family. -/
theorem sum_qdim_smul_dual_comp (X : C) {κ : ι → Type*} [∀ a, Fintype (κ a)]
    [∀ a, DecidableEq (κ a)] (b : ∀ a, Module.Basis (κ a) k (J a ⟶ X)) :
    ∑ a, qdim k (J a) • ∑ i, traceDual (b a) i ≫ b a i = 𝟙 X := by
  set Φ := ∑ a, qdim k (J a) • ∑ i, traceDual (b a) i ≫ b a i
  have key : ∀ a (f : J a ⟶ X), f ≫ Φ = f := fun a f => by
    have := hJ.hasScalarEnd a
    simp only [Φ, Preadditive.comp_sum, Linear.comp_smul]
    rw [Finset.sum_eq_single a]
    · calc qdim k (J a) • ∑ i, f ≫ traceDual (b a) i ≫ b a i
          = ∑ i, traceScalar k (J a) (f ≫ traceDual (b a) i) • b a i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Category.assoc]
            conv_lhs => rw [← endScalar_smul_id (k := k) (f ≫ traceDual (b a) i)]
            rw [Linear.smul_comp, Category.id_comp, smul_smul, endScalar_eq_traceScalar_div,
              mul_div_cancel₀ _ (qdim_ne_zero_of_hasScalarEnd (k := k) (J a))]
        _ = f := sum_traceScalar_smul (b a) f
    · intro c _ hc
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
      rw [← Category.assoc, hJ.hom_eq_zero (Ne.symm hc) (f ≫ _), Limits.zero_comp]
    · simp
  obtain ⟨z, hz⟩ := (hJ.composition_bijective X X).2 (𝟙 X)
  suffices h : ∀ z, DirectSum.toModule k ι (X ⟶ X) (fun i => TensorProduct.lift
      (Linear.comp X (J i) X : (X ⟶ J i) →ₗ[k] (J i ⟶ X) →ₗ[k] (X ⟶ X))) z ≫ Φ =
      DirectSum.toModule k ι (X ⟶ X) (fun i => TensorProduct.lift
      (Linear.comp X (J i) X : (X ⟶ J i) →ₗ[k] (J i ⟶ X) →ₗ[k] (X ⟶ X))) z by
    have h1 := h z
    rwa [hz, Category.id_comp] at h1
  intro z
  induction z using DirectSum.induction_on with
  | zero => simp
  | of a t =>
    rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [key]
    | add s t hs ht => rw [map_add, Preadditive.add_comp, hs, ht]
  | add s t hs ht => rw [map_add, Preadditive.add_comp, hs, ht]

/-- A dimension is the sum of the dimensions of the simple objects with multiplicity. -/
theorem qdim_eq_sum_finrank (X : C) :
    qdim k X = ∑ a, qdim k (J a) * (Module.finrank k (J a ⟶ X) : k) := by
  rw [← traceScalar_id, ← hJ.sum_qdim_smul_dual_comp X fun a => Module.finBasis k (J a ⟶ X),
    map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_sum, smul_eq_mul]
  congr 1
  calc _ = ∑ _i : Fin (Module.finrank k (J a ⟶ X)), (1 : k) :=
        Finset.sum_congr rfl fun i _ => by
          rw [traceScalar_comp_comm, ← homTracePairing_apply, traceDual, pairing_pairingDualBasis,
            if_pos rfl]
    _ = _ := by simp

end IsCompleteSimpleFamily

end Canon
