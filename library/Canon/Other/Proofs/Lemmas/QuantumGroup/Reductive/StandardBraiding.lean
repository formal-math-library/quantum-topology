import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.QuasiROperator
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightPairScalar

/-!
# The standard braiding of integral representations

For every reductive root datum and every braiding form the flip after the Cartan part of the form
and the quasi-R-matrix braids `Rep_q^fd(G)`, and it is the standard braiding: it is the flip times
the form on singular vectors in the first and cosingular vectors in the second factor, which
gives naturality and the hexagons.

## Main definitions

* `Canon.RepQFd.standardBraided`: the braided category.

## Main statements

* `Canon.RepQFd.hom_ext_highest`
* `Canon.RepQFd.exists_braidingIso`
* `Canon.RepQFd.isStandardBraiding_standardBraided`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}

namespace RepQFd

open WeightRepresentation

variable {d : ℕ} {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ} (hR : D.IsFiniteType) (hd : 0 < d)

include hR hd

/-- Morphisms out of a tensor product that agree on highest weight vectors in the first factor
tensored with weight vectors are equal. -/
theorem hom_ext_highest {V W Z : RepQFd R d} {f g : V ⊗ W ⟶ Z}
    (h : ∀ μ ν, ∀ v ∈ V.obj.weightSpace μ, (∀ i, V.obj.E i v = 0) →
      ∀ w ∈ W.obj.weightSpace ν, f.hom.toLinearMap (v ⊗ₜ w) = g.hom.toLinearMap (v ⊗ₜ w)) :
    f = g :=
  ObjectProperty.hom_ext _ <| hom_ext_singular hR
    (fun n hn e => extension_parameter_pow_ne_one hd n hn (by rw [← map_pow, e, map_one]))
    fun μ v hv hE ν w hw => h μ ν v hv hE w hw

/-- The standard braiding of two representations, with its values on highest weight vectors in
the first and lowest weight vectors in the second factor. -/
theorem exists_braidingIso (hb : R.IsBraidingForm d b) (V W : RepQFd R d) :
    ∃ c : V ⊗ W ≅ W ⊗ V,
      (∀ μ ν, ∀ v ∈ V.obj.weightSpace μ, (∀ i, V.obj.E i v = 0) → ∀ w ∈ W.obj.weightSpace ν,
        c.hom.hom.toLinearMap (v ⊗ₜ w) =
          ((rootVariable ^ b μ ν : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (w ⊗ₜ[ℤ[T;T⁻¹]] v)) ∧
      ∀ μ ν, ∀ v ∈ V.obj.weightSpace μ, ∀ w ∈ W.obj.weightSpace ν, (∀ i, W.obj.F i w = 0) →
        c.hom.hom.toLinearMap (v ⊗ₜ w) =
          ((rootVariable ^ b μ ν : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (w ⊗ₜ[ℤ[T;T⁻¹]] v) := by
  obtain ⟨Θ, hw, hw', hhigh, hlow, hE, hF⟩ := exists_quasiROperator hd V W hR
  set f : X → X → ℤ[T;T⁻¹] := fun μ ν => ((rootVariable ^ b μ ν : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) with hf
  set f' : X → X → ℤ[T;T⁻¹] :=
    fun μ ν => ((rootVariable ^ (-b μ ν) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) with hf'
  set P := pairWeightScalar V.obj W.obj f
  have hP : ∀ {μ ν v w}, v ∈ V.obj.weightSpace μ → w ∈ W.obj.weightSpace ν →
      P (v ⊗ₜ w) = f μ ν • (v ⊗ₜ[ℤ[T;T⁻¹]] w) := fun hv hw => pairWeightScalar_tmul _ _ _ hv hw
  let Pe : (V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space) ≃ₗ[ℤ[T;T⁻¹]]
      (V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space) :=
    LinearEquiv.ofLinearMap P (pairWeightScalar V.obj W.obj f')
      (by
        rw [← Module.End.mul_eq_comp, ← pairWeightScalar_mul]
        simp [hf, hf', ← Units.val_mul, pairWeightScalar_one, Module.End.one_eq_id])
      (by
        rw [← Module.End.mul_eq_comp, ← pairWeightScalar_mul]
        simp [hf, hf', ← Units.val_mul, pairWeightScalar_one, Module.End.one_eq_id])
  let e := Θ.trans (Pe.trans (TensorProduct.comm ℤ[T;T⁻¹] V.obj.space W.obj.space))
  have he : ∀ z, e z = TensorProduct.comm ℤ[T;T⁻¹] V.obj.space W.obj.space (P (Θ z)) := fun _ => rfl
  refine ⟨ObjectProperty.isoMk _ (isoOfLinearEquiv (V := tensor V.obj W.obj)
      (W := tensor W.obj V.obj) e (fun l z hz => ?_) (fun l z hz => ?_) (fun i z => ?_)
      fun i z => ?_), fun μ ν v hv hEv w hw => ?_, fun μ ν v hv w hw hFw => ?_⟩
  · rw [he]
    refine V.obj.tensorWeightSpace_le W.obj
      (N := (W.obj.tensorWeightSpace V.obj l).comap
        ((TensorProduct.comm ℤ[T;T⁻¹] V.obj.space W.obj.space).toLinearMap ∘ₗ P))
      (fun μ ν h v hv w hw => ?_) (hw l z hz)
    rw [Submodule.mem_comap, LinearMap.comp_apply, hP hv hw, map_smul, ← h, add_comm]
    exact Submodule.smul_mem _ _ (W.obj.tmul_mem_tensorWeightSpace V.obj hw hv)
  · refine hw' l _ (W.obj.tensorWeightSpace_le V.obj
      (N := (V.obj.tensorWeightSpace W.obj l).comap
        (Pe.symm.toLinearMap ∘ₗ
          (TensorProduct.comm ℤ[T;T⁻¹] V.obj.space W.obj.space).symm.toLinearMap))
      (fun ν μ h w hw v hv => ?_) hz)
    rw [Submodule.mem_comap, LinearMap.comp_apply]
    change pairWeightScalar V.obj W.obj f'
      ((TensorProduct.comm ℤ[T;T⁻¹] V.obj.space W.obj.space).symm (w ⊗ₜ v)) ∈ _
    rw [TensorProduct.comm_symm_tmul]
    rw [pairWeightScalar_tmul _ _ _ hv hw, ← h, add_comm]
    exact Submodule.smul_mem _ _ (V.obj.tmul_mem_tensorWeightSpace W.obj hv hw)
  · rw [he, he]
    change _ = W.obj.tensorE V.obj i _
    rw [hE]
    refine LinearMap.congr_fun
      (f := (TensorProduct.comm ℤ[T;T⁻¹] V.obj.space W.obj.space).toLinearMap ∘ₗ P ∘ₗ
        (TensorProduct.map (V.obj.E i) (W.obj.Kinv i) + (W.obj.E i).lTensor _))
      (g := W.obj.tensorE V.obj i ∘ₗ
        (TensorProduct.comm ℤ[T;T⁻¹] V.obj.space W.obj.space).toLinearMap ∘ₗ P)
      (V.obj.ext_tensor W.obj fun μ ν v hv w hw => ?_) (Θ z)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, W.obj.Kinv_apply i hw, TensorProduct.tmul_smul, map_add, map_smul,
      hP (V.obj.E_mem i μ v hv) hw, hP hv (W.obj.E_mem i ν w hw), hP hv hw,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, tensorE_tmul, V.obj.K_apply i hv, smul_smul,
      smul_add, hf, KValue_eq hb, ← Units.val_mul, ← zpow_neg, ← zpow_add]
    rw [hb.symm μ (R.root i)]
    ring_nf
    abel
  · rw [he, he]
    change _ = W.obj.tensorF V.obj i _
    rw [hF]
    refine LinearMap.congr_fun
      (f := (TensorProduct.comm ℤ[T;T⁻¹] V.obj.space W.obj.space).toLinearMap ∘ₗ P ∘ₗ
        ((V.obj.F i).rTensor _ + TensorProduct.map (V.obj.K i) (W.obj.F i)))
      (g := W.obj.tensorF V.obj i ∘ₗ
        (TensorProduct.comm ℤ[T;T⁻¹] V.obj.space W.obj.space).toLinearMap ∘ₗ P)
      (V.obj.ext_tensor W.obj fun μ ν v hv w hw => ?_) (Θ z)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul, V.obj.K_apply i hv, ← TensorProduct.smul_tmul', map_add, map_smul,
      hP (V.obj.F_mem i μ v hv) hw, hP hv (W.obj.F_mem i ν w hw), hP hv hw,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, tensorF_tmul, W.obj.Kinv_apply i hw,
      smul_smul, smul_add, hf, KValue_eq hb, ← Units.val_mul, ← zpow_neg, ← zpow_add]
    simp only [map_sub, LinearMap.sub_apply]
    rw [hb.symm μ (R.root i)]
    ring_nf
    abel
  · change e (v ⊗ₜ w) = _
    rw [he, hhigh v hEv, hP hv hw, map_smul, TensorProduct.comm_tmul]
  · change e (v ⊗ₜ w) = _
    rw [he, hlow w hFw, hP hv hw, map_smul, TensorProduct.comm_tmul]

omit hR hd in
/-- The isomorphisms of the standard braiding form a braiding. -/
theorem exists_braidedCategory (hR : D.IsFiniteType) (hb : R.IsBraidingForm d b) :
    ∃ β : BraidedCategory (RepQFd R d), ∀ V W : RepQFd R d,
      (β.braiding V W).hom = (exists_braidingIso hR hb.pos hb V W).choose.hom := by
  have h := fun V W : RepQFd R d => (exists_braidingIso hR hb.pos hb V W).choose_spec
  obtain ⟨β, hβ⟩ := exists_braidedCategory_of_isFlip hR
    (fun n hn e => extension_parameter_pow_ne_one hb.pos n hn (by rw [← map_pow, e, map_one]))
    (fun μ μ' ν => by rw [map_add, LinearMap.add_apply, zpow_add])
    (fun μ ν => by rw [hb.symm]) (integralRepresentations R d)
    (fun V W =>
      (integralRepresentations R d).ι.mapIso (exists_braidingIso hR hb.pos hb V W).choose)
    (fun V W => (h V W).1) (fun V W => (h V W).2)
  exact ⟨β, fun V W => ObjectProperty.hom_ext _ (hβ V W)⟩

omit hR hd in
variable (b) in
/-- The braided category of the standard braiding. -/
@[implicit_reducible]
def standardBraided (hR : D.IsFiniteType) (hb : R.IsBraidingForm d b) :
    BraidedCategory (RepQFd R d) :=
  (exists_braidedCategory hR hb).choose

omit hR hd in
/-- It is the standard braiding. -/
theorem isStandardBraiding_standardBraided (hR : D.IsFiniteType) (hb : R.IsBraidingForm d b) :
    letI := standardBraided b hR hb
    IsStandardBraiding (R := R) (d := d) b :=
  letI := standardBraided b hR hb
  ⟨hb, fun V W μ ν v hv hE w hw => by
    rw [(exists_braidedCategory hR hb).choose_spec V W]
    exact (exists_braidingIso hR hb.pos hb V W).choose_spec.1 μ ν v hv hE w hw⟩

end RepQFd

end Canon

end
