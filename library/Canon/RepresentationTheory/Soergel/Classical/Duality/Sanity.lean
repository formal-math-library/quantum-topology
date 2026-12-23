import Canon.Lemmas.ComplementaryLemmas.Soergel.StandardFamily
import Canon.RepresentationTheory.Soergel.Classical.Duality

namespace Bimodule.Sanity

universe u v

open CategoryTheory Limits Module TensorProduct
open scoped GradedBimodule

section LusztigDual

variable {k : Type v} {R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] {W : Type v} [Group W]
  (b : W → GradedBimodule.{u, v} 𝒜) [Soergel.IsHomOrthonormal b k]
  (mul : W → W → GradedBimodule.{u, v} 𝒜) (d : W) {Z : Set W} {x : W}

/-- The dual of a line is a line. -/
noncomputable def dualLine {L : Type*} [AddCommGroup L] [Module k L] (e : L ≃ₗ[k] k) :
    Dual k L ≃ₗ[k] k :=
  e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf k k k)

/-- `D(B_x) = B_{x⁻¹}` for `x ∈ Z`, when `V_{x,x⁻¹,d}` and `V_{d,d,d}` are lines. -/
theorem nonempty_lusztigDual_iso (hx : x ∈ Z) (e₁ : (b d⁻¹ ⟶ mul x x⁻¹) ≃ₗ[k] k)
    (e₂ : (b d⁻¹ ⟶ mul d d) ≃ₗ[k] k) : Nonempty (lusztigDual b mul d Z (b x) ≅ b x⁻¹) := by
  let e : k ≃ₗ[k] (b x ⟶ b x) := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (b x)))
    (Soergel.IsHomOrthonormal.bijective_smul_id x)
  refine ComplementaryLemmas.GradedTensor.nonempty_directSum_iso (fun z : Z ↦ b (z : W)⁻¹)
    (fun z ↦ ModuleCat.of k (Dual k (b z ⟶ b x) ⊗[k]
      (Dual k (b d⁻¹ ⟶ mul z (z : W)⁻¹) ⊗[k] Dual k (b d⁻¹ ⟶ mul d d)))) ⟨x, hx⟩
    ((TensorProduct.congr (dualLine e.symm) ((TensorProduct.congr (dualLine e₁) (dualLine e₂)).trans
      (TensorProduct.lid k k))).trans (TensorProduct.lid k k)) fun z hz ↦ ?_
  have := Soergel.IsHomOrthonormal.subsingleton_hom (b := b) k z x fun h ↦ hz (Subtype.ext h)
  exact inferInstanceAs (Subsingleton (Dual k (b z ⟶ b x) ⊗[k] _))

/-- `D D(B_x) = B_x` for `x ∈ Z`, when `V_{x,x⁻¹,d}`, `V_{x⁻¹,x,d}` and `V_{d,d,d}` are lines. -/
theorem nonempty_lusztigDual_lusztigDual_iso (hx : x ∈ Z) (hx' : x⁻¹ ∈ Z)
    (e₁ : (b d⁻¹ ⟶ mul x x⁻¹) ≃ₗ[k] k) (e₁' : (b d⁻¹ ⟶ mul x⁻¹ x) ≃ₗ[k] k)
    (e₂ : (b d⁻¹ ⟶ mul d d) ≃ₗ[k] k) :
    Nonempty (lusztigDual b mul d Z (lusztigDual b mul d Z (b x)) ≅ b x) := by
  obtain ⟨i⟩ := nonempty_lusztigDual_iso b mul d hx e₁ e₂
  obtain ⟨j⟩ := nonempty_lusztigDual_iso b mul d hx' (by rwa [inv_inv]) e₂
  rw [inv_inv] at j
  exact ⟨(ComplementaryLemmas.GradedTensor.directSumFunctor fun z : Z ↦
    lusztigDualSummand b mul d z).mapIso i.symm.op ≪≫ j⟩

/-- Exclusion: `D(B_x) = 0` for `x ∉ Z`. -/
theorem isZero_lusztigDual (hx : x ∉ Z) : IsZero (lusztigDual b mul d Z (b x)) :=
  (IsZero.iff_id_eq_zero _).2 (GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ ↦
    DFinsupp.ext fun z ↦ by
      have := Soergel.IsHomOrthonormal.subsingleton_hom (b := b) k z x fun h ↦ hx (h ▸ z.2)
      exact Subsingleton.elim (α := (b (z : W)⁻¹).bimod ⊗[k] (Dual k (b z ⟶ b x) ⊗[k]
        (Dual k (b d⁻¹ ⟶ mul z (z : W)⁻¹) ⊗[k] Dual k (b d⁻¹ ⟶ mul d d)))) _ _)))

attribute [local instance] ComplementaryLemmas.GradedTensor.hasFiniteBiproducts

/-- The functor `D` has the values `lusztigDual`. -/
theorem lusztigDualFunctor_obj (hZ : ∀ z ∈ Z, z⁻¹ ∈ Z) (hd : d ∈ Z)
    (hmul : ∀ x ∈ Z, ∀ y ∈ Z, Soergel.finiteSums b Z (mul x y)) (M) :
    ((lusztigDualFunctor b mul d hZ hd hmul).obj M).obj = lusztigDual b mul d Z M.unop.obj :=
  rfl

end LusztigDual

section RankOne

/-! Real example: type `A₁` with its bimodules `B_1 = R` and `B_s`, and the left cell `Z = {s}`,
where `d = s` and `B_s • B_s = B_s`. -/

open ComplementaryLemmas.RankOne

attribute [local instance] isHomOrthonormal_family

/-- `D(B_s) = B_s`. -/
theorem rankOne_lusztigDual_reflection :
    Nonempty (lusztigDual family (fun _ _ ↦ family (system.simple 0)) (system.simple 0)
      {system.simple 0} (family (system.simple 0)) ≅ family (system.simple 0)) := by
  let e : (family (system.simple 0) ⟶ family (system.simple 0)) ≃ₗ[ℚ] ℚ :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ _ (𝟙 (family (system.simple 0))))
      (isHomOrthonormal_family.bijective_smul_id _)).symm
  have hs : (system.simple 0)⁻¹ = system.simple 0 := system.inv_simple 0
  have h := nonempty_lusztigDual_iso family (fun _ _ ↦ family (system.simple 0)) (system.simple 0)
    (Set.mem_singleton (system.simple 0)) (hs.symm ▸ e) (hs.symm ▸ e)
  rwa [hs] at h

/-- `D(R) = 0`, as there is no map of degree 0 from `B_s` to `R`. -/
theorem rankOne_isZero_lusztigDual :
    IsZero (lusztigDual family (fun _ _ ↦ family (system.simple 0)) (system.simple 0)
      {system.simple 0} (family 1)) :=
  isZero_lusztigDual _ _ _ fun h ↦ by
    have := system.length_simple 0
    rw [← Set.mem_singleton_iff.1 h, system.length_one] at this
    exact zero_ne_one this

end RankOne

section RankTwo

/-! The inverse in `D(B_x) = B_{x⁻¹}`: the bimodules `R_x` of functions on the graphs of the
elements `x` of the Weyl group of type `A₂`, with the products `R_x R_y = R_{xy}`. -/

open ComplementaryLemmas.StandardFamily CoxeterMatrix.Realization Equiv

/-- The bimodules `R_x` in type `A₂`. -/
noncomputable abbrev standard (x : Perm (Fin 3)) :=
  rankTwo.gradedGraphBimodule (Perm.coxeterSystem 2) {x}

/-- The maps of degree 0 between the bimodules `R_x`. -/
theorem isHomOrthonormal_standard : Soergel.IsHomOrthonormal standard ℚ :=
  isHomOrthonormal (polyAction_injective _ _ isFaithful_rankTwo)

attribute [local instance] isHomOrthonormal_standard

/-- `D(R_x) = R_{x⁻¹}` for all `x`. -/
theorem standard_lusztigDual : ∀ x : Perm (Fin 3), Nonempty
    (lusztigDual standard (fun x y ↦ standard (x * y)) 1 Set.univ (standard x) ≅
      standard x⁻¹) := by
  intro x
  have e {y z : Perm (Fin 3)} (h : y = z) : Nonempty ((standard y ⟶ standard z) ≃ₗ[ℚ] ℚ) := by
    subst h
    exact ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ _ (𝟙 (standard y)))
      (isHomOrthonormal_standard.bijective_smul_id _)).symm⟩
  obtain ⟨e₁⟩ := e (inv_one.trans (mul_inv_cancel x).symm)
  obtain ⟨e₂⟩ := e (inv_one.trans (mul_one 1).symm)
  exact nonempty_lusztigDual_iso standard (fun x y ↦ standard (x * y)) 1 (Set.mem_univ x) e₁ e₂

end RankTwo

end Bimodule.Sanity
