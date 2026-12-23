import Canon.RepresentationTheory.Lie.Localization.Chevalley
import Canon.RepresentationTheory.Lie.HarishChandraIsomorphism

universe u

namespace LocalizationChevalleySanity

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Dual

variable {K : Type u} [Field K] {L : Type u} [LieRing L] [LieAlgebra K L]

/-- A sum of `𝔥`-finite vectors is `𝔥`-finite. -/
theorem hFinite_add (𝔥 : LieSubalgebra K L) (M : Type u) [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    {f g : M} (hf : (∃ W : Submodule K M, f ∈ W ∧ FiniteDimensional K W ∧
      ∀ h ∈ 𝔥, ∀ g ∈ W, ι K h • g ∈ W))
    (hg : (∃ W : Submodule K M, g ∈ W ∧ FiniteDimensional K W ∧
      ∀ h ∈ 𝔥, ∀ g ∈ W, ι K h • g ∈ W)) :
    (∃ W : Submodule K M, (f + g) ∈ W ∧ FiniteDimensional K W ∧
      ∀ h ∈ 𝔥, ∀ g ∈ W, ι K h • g ∈ W) := by
  obtain ⟨W₁, h₁, _, s₁⟩ := hf
  obtain ⟨W₂, h₂, _, s₂⟩ := hg
  refine ⟨W₁ ⊔ W₂, add_mem (Submodule.mem_sup_left h₁) (Submodule.mem_sup_right h₂),
    inferInstance, fun h hh g hg => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hg
  rw [smul_add]
  exact add_mem (Submodule.mem_sup_left (s₁ h hh a ha)) (Submodule.mem_sup_right (s₂ h hh b hb))

/-- A multiple of an `𝔥`-finite vector is `𝔥`-finite. -/
theorem hFinite_smul_K (𝔥 : LieSubalgebra K L) (M : Type u) [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    (c : K) {f : M} (hf : (∃ W : Submodule K M, f ∈ W ∧ FiniteDimensional K W ∧
      ∀ h ∈ 𝔥, ∀ g ∈ W, ι K h • g ∈ W)) :
    (∃ W : Submodule K M, (c • f) ∈ W ∧ FiniteDimensional K W ∧
      ∀ h ∈ 𝔥, ∀ g ∈ W, ι K h • g ∈ W) := by
  obtain ⟨W, h₁, h₂, s⟩ := hf
  exact ⟨W, W.smul_mem c h₁, h₂, s⟩

/-- For finite-dimensional `𝔤`, `x f` is `𝔥`-finite with `f` (the span of `𝔤 W` is
finite-dimensional and `𝔥`-stable, as `h x = x h + [h, x]` in `U(𝔤)`). -/
theorem hFinite_ι_smul [FiniteDimensional K L] (𝔥 : LieSubalgebra K L) (M : Type u)
    [AddCommGroup M] [Module K M]
    [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
    (x : L) {f : M} (hf : (∃ W : Submodule K M, f ∈ W ∧ FiniteDimensional K W ∧
      ∀ h ∈ 𝔥, ∀ g ∈ W, ι K h • g ∈ W)) :
    (∃ W : Submodule K M, (ι K x • f) ∈ W ∧ FiniteDimensional K W ∧
      ∀ h ∈ 𝔥, ∀ g ∈ W, ι K h • g ∈ W) := by
  obtain ⟨W, hfW, hW, s⟩ := hf
  let B : L →ₗ[K] W →ₗ[K] M :=
    { toFun := fun y ↦ (DistribSMul.toLinearMap K M (ι K y)).comp W.subtype
      map_add' := fun y z ↦ by
        ext g
        simp only [map_add, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          DistribSMul.toLinearMap_apply, add_smul, LinearMap.add_apply]
      map_smul' := fun c y ↦ by
        ext g
        simp only [map_smul, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          DistribSMul.toLinearMap_apply, smul_assoc, RingHom.id_apply, LinearMap.smul_apply] }
  let R : Submodule K M := LinearMap.range (TensorProduct.lift B)
  have hR : ∀ y : L, ∀ g ∈ W, ι K y • g ∈ R := fun y g hg ↦
    ⟨y ⊗ₜ ⟨g, hg⟩, by
      rw [TensorProduct.lift.tmul]
      rfl⟩
  refine ⟨W ⊔ R, Submodule.mem_sup_right (hR x f hfW), inferInstance, fun h hh g hg ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hg
  rw [smul_add]
  refine add_mem (Submodule.mem_sup_left (s h hh a ha)) ?_
  have key : R ≤ (W ⊔ R).comap (DistribSMul.toLinearMap K M (ι K h)) := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul y g =>
      show ι K h • (ι K y • (g : M)) ∈ W ⊔ R
      rw [← mul_smul]
      have hc : ι K h * ι K y = ι K y * ι K h + ι K ⁅h, y⁆ := by
        rw [LieHom.map_lie, Ring.lie_def]; abel
      rw [hc, add_smul, mul_smul]
      exact add_mem (Submodule.mem_sup_right (hR y _ (s h hh g g.2)))
        (Submodule.mem_sup_right (hR _ g g.2))
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  exact key hb

end Dual

end LocalizationChevalleySanity
