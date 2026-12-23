import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.IntegralColour
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Characters of endomorphisms of integral representations

The character of an endomorphism is the formal sum over the weights of the traces on the weight
spaces, with coefficients in the field of fractions. It is multiplicative for tensor products, the
transpose has the character with opposite weights, and its coefficients sum to the trace.

## Main definitions

* `Canon.WeightRepresentation.weightTrace`: the trace of an endomorphism on a weight space.
* `Canon.RepQFd.character`: the character of an endomorphism.

## Main statements

* `Canon.RepQFd.character_tensorHom`
* `Canon.RepQFd.coeff_character_rightAdjointMate`
* `Canon.RepQFd.totalWeight_character`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}

namespace WeightRepresentation

variable {S : Type u} [CommRing S] {q : Sˣ} {V W : WeightRepresentation R q}

/-- The trace of an endomorphism followed by the projection on a weight space. -/
def weightTrace (f : V ⟶ V) (ν : X) : S :=
  LinearMap.trace S V.space (V.weightProj ν * f.toLinearMap)

/-- Morphisms commute with the projections on the weight spaces. -/
theorem weightProj_comp (f : V ⟶ W) (ν : X) :
    W.weightProj ν ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ V.weightProj ν :=
  V.ext_weight fun μ v hv => by
    rcases eq_or_ne μ ν with rfl | h
    · simp [W.weightProj_self (f.map_mem μ v hv), V.weightProj_self hv]
    · simp [W.weightProj_ne h (f.map_mem μ v hv), V.weightProj_ne h hv]

theorem weightTrace_comp_comm (f : V ⟶ W) (g : W ⟶ V) (ν : X) :
    weightTrace (f ≫ g) ν = weightTrace (g ≫ f) ν := by
  simp only [weightTrace, comp_toLinearMap, Module.End.mul_eq_comp]
  rw [← LinearMap.comp_assoc, weightProj_comp, LinearMap.comp_assoc,
    LinearMap.trace_comp_comm', LinearMap.comp_assoc]

theorem weightTrace_smul (c : S) (f : V ⟶ V) (ν : X) :
    weightTrace (c • f) ν = c * weightTrace f ν := by
  simp [weightTrace, smul_toLinearMap]

theorem weightTrace_eq_zero_of_weightSpace (f : V ⟶ V) {ν : X} (h : V.weightSpace ν = ⊥) :
    weightTrace f ν = 0 := by
  have e : V.weightProj ν = 0 := LinearMap.ext fun v => by
    have := V.weightProj_mem ν v
    rwa [h, Submodule.mem_bot] at this
  rw [weightTrace, e, zero_mul, map_zero]

end WeightRepresentation

namespace RepQFd

open WeightRepresentation

variable {d : ℕ} {V W : RepQFd R d}

/-- The traces of an endomorphism on the weight spaces are those of its extension. -/
theorem weightTrace_mapBaseChange (f : V ⟶ V) (ν : X) :
    weightTrace (mapBaseChange (FractionRing ℤ[T;T⁻¹]) f.hom) ν = algebraMap ℤ[T;T⁻¹]
      (FractionRing ℤ[T;T⁻¹]) (weightTrace f.hom ν) := by
  have e : (extension V).weightProj ν = (V.obj.weightProj ν).baseChange (FractionRing ℤ[T;T⁻¹]) :=
    (extension V).ext_weight fun μ x hx => by
      rw [V.obj.baseChange_weightProj (FractionRing ℤ[T;T⁻¹]) hx]
      split_ifs with h
      · subst h
        exact (extension V).weightProj_self hx
      · exact (extension V).weightProj_ne h hx
  rw [weightTrace, e, mapBaseChange_toLinearMap, ← LinearMap.baseChange_mul,
    LinearMap.trace_baseChange, weightTrace]

/-- The character of an endomorphism. -/
def character (f : V ⟶ V) : AddMonoidAlgebra (FractionRing ℤ[T;T⁻¹]) X :=
  ∑ ν ∈ V.obj.exists_weights.choose,
    AddMonoidAlgebra.single ν (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (weightTrace f.hom ν))

theorem coeff_character (f : V ⟶ V) (ν : X) :
    (character f).coeff ν = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (weightTrace f.hom ν) := by
  classical
  rw [character, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [weightTrace_eq_zero_of_weightSpace _ (V.obj.exists_weights.choose_spec ν h), map_zero]

/-- The character of a tensor product of endomorphisms is the product. -/
theorem character_tensorHom (f : V ⟶ V) (g : W ⟶ W) :
    character (f ⊗ₘ g) = character f * character g := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun l => ?_)
  rw [coeff_character]
  simp only [character, Finset.sum_mul_sum, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, ← map_mul]
  set s := V.obj.exists_weights.choose
  set t := W.obj.exists_weights.choose
  have e : (V ⊗ W).obj.weightProj l = ∑ μ ∈ s, ∑ ν ∈ t,
      if μ + ν = l then TensorProduct.map (V.obj.weightProj μ) (W.obj.weightProj ν) else 0 := by
    refine TensorProduct.ext' fun v w => ?_
    have hv := LinearMap.congr_fun (V.obj.sum_weightProj V.obj.exists_weights.choose_spec) v
    have hw := LinearMap.congr_fun (W.obj.sum_weightProj W.obj.exists_weights.choose_spec) w
    rw [LinearMap.sum_apply, Module.End.one_apply] at hv hw
    conv_lhs => rw [← hv, ← hw]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have hmem := V.obj.tmul_mem_tensorWeightSpace W.obj (V.obj.weightProj_mem μ v)
      (W.obj.weightProj_mem ν w)
    split_ifs with h
    · subst h
      exact (V ⊗ W).obj.weightProj_self hmem
    · exact (V ⊗ W).obj.weightProj_ne h hmem
  change algebraMap _ _ (LinearMap.trace ℤ[T;T⁻¹] (V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space)
    ((V ⊗ W).obj.weightProj l * TensorProduct.map f.hom.toLinearMap g.hom.toLinearMap)) = _
  rw [e]
  simp only [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs with h
  · rw [← TensorProduct.map_mul, LinearMap.trace_tensorProduct']
    rfl
  · rw [zero_mul, map_zero, map_zero]

theorem character_id_unit : character (𝟙 (𝟙_ (RepQFd R d))) = 1 := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
  rw [coeff_character, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  change algebraMap _ _ (LinearMap.trace ℤ[T;T⁻¹] ℤ[T;T⁻¹]
    ((𝟙_ (RepQFd R d)).obj.weightProj ν * 1)) = _
  rw [mul_one]
  split_ifs with h
  · subst h
    have e : (𝟙_ (RepQFd R d)).obj.weightProj 0 = 1 := LinearMap.ext fun x =>
      (𝟙_ (RepQFd R d)).obj.weightProj_self (mem_unit_weightSpace_zero R _ (show ℤ[T;T⁻¹] from x))
    rw [e]
    simp
  · have e : (𝟙_ (RepQFd R d)).obj.weightProj ν = 0 := LinearMap.ext fun x =>
      (𝟙_ (RepQFd R d)).obj.weightProj_ne h (mem_unit_weightSpace_zero R _ (show ℤ[T;T⁻¹] from x))
    rw [e]
    simp

/-- The transpose is precomposition. -/
theorem rightAdjointMate_apply (f : V ⟶ V) :
    (fᘁ).hom.toLinearMap = f.hom.toLinearMap.dualMap := by
  refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
  have h := LinearMap.congr_fun (congrArg (fun g : Vᘁ ⊗ V ⟶ 𝟙_ (RepQFd R d) => g.hom.toLinearMap)
    (rightAdjointMate_comp_evaluation f)) (φ ⊗ₜ x)
  exact h

/-- The transpose has the character with opposite weights. -/
theorem coeff_character_rightAdjointMate (f : V ⟶ V) (ν : X) :
    (character (fᘁ)).coeff ν = (character f).coeff (-ν) := by
  rw [coeff_character, coeff_character]
  congr 1
  have e : (Vᘁ).obj.weightProj ν = (V.obj.weightProj (-ν)).dualMap :=
    show V.obj.dual.weightProj ν = _ from
    V.obj.dual.ext_weight fun μ φ hφ => V.obj.ext_weight fun l v hv => by
      change (V.obj.dual.weightProj ν φ : Module.Dual ℤ[T;T⁻¹] V.obj.space) v =
        (φ : Module.Dual ℤ[T;T⁻¹] V.obj.space) (V.obj.weightProj (-ν) v)
      rcases eq_or_ne μ ν with rfl | hμ
      · rw [show V.obj.dual.weightProj μ φ = φ from V.obj.dual.weightProj_self hφ]
        rcases eq_or_ne l (-μ) with rfl | hl
        · rw [V.obj.weightProj_self hv]
        · rw [V.obj.weightProj_ne hl hv, V.obj.mem_dualWeightSpace.1 hφ l hl v hv, map_zero]
      · rw [show V.obj.dual.weightProj ν φ = 0 from V.obj.dual.weightProj_ne hμ hφ,
        LinearMap.zero_apply]
        rcases eq_or_ne l (-ν) with rfl | hl
        · rw [V.obj.weightProj_self hv,
            V.obj.mem_dualWeightSpace.1 hφ (-ν) (fun h => hμ (neg_inj.1 h).symm) v hv]
        · rw [V.obj.weightProj_ne hl hv, map_zero]
  change LinearMap.trace ℤ[T;T⁻¹] (Module.Dual ℤ[T;T⁻¹] V.obj.space)
    ((Vᘁ).obj.weightProj ν * (fᘁ).hom.toLinearMap) =
      LinearMap.trace ℤ[T;T⁻¹] V.obj.space (V.obj.weightProj (-ν) * f.hom.toLinearMap)
  rw [e, rightAdjointMate_apply]
  change LinearMap.trace ℤ[T;T⁻¹] (Module.Dual ℤ[T;T⁻¹] V.obj.space)
    ((V.obj.weightProj (-ν)).dualMap ∘ₗ f.hom.toLinearMap.dualMap) = _
  exact (congrArg (LinearMap.trace ℤ[T;T⁻¹] (Module.Dual ℤ[T;T⁻¹] V.obj.space))
    (LinearMap.dualMap_comp_dualMap _ _)).trans <| (LinearMap.trace_transpose' _).trans
      (LinearMap.trace_comp_comm' _ _)

variable (X) in
/-- The sum of the coefficients. -/
def totalWeight : AddMonoidAlgebra (FractionRing ℤ[T;T⁻¹]) X →ₐ[FractionRing ℤ[T;T⁻¹]]
  FractionRing ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.lift (FractionRing ℤ[T;T⁻¹]) (FractionRing ℤ[T;T⁻¹]) X 1

/-- The coefficients of a character sum to the trace. -/
theorem totalWeight_character (f : V ⟶ V) :
    totalWeight X (character f) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (LinearMap.trace ℤ[T;T⁻¹] V.obj.space
        f.hom.toLinearMap) := by
  rw [character, map_sum]
  simp only [totalWeight, AddMonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
  rw [← map_sum]
  congr 1
  simp only [weightTrace, ← map_sum, ← Finset.sum_mul]
  rw [V.obj.sum_weightProj V.obj.exists_weights.choose_spec, one_mul]

end RepQFd

end Canon

end
