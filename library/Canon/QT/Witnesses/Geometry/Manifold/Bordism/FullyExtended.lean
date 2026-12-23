import Canon.Geometry.Manifold.Bordism.FullyExtended
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Normed.Module.Connected

open Bundle Manifold Topology

namespace QT.Witnesses.Geometry.Manifold.Bordism.FullyExtended

/-- The real plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The plane `ℝ²` with its standard `2`-framing: the trivialization of `ℝ^0 ⊕ Tℝ²` given by the
trivial bundle and the coordinate chart of the model space. -/
noncomputable def framedPlane : DFraming 𝓘(ℝ, Plane) Plane 2 :=
  let e₁ := Bundle.Trivial.trivialization Plane
    (EuclideanSpace ℝ (Fin (2 - Module.finrank ℝ Plane)))
  let e₂ := trivializationAt Plane (TangentSpace 𝓘(ℝ, Plane)) (0 : Plane)
  ⟨by simp, ⟨e₁.prod e₂, by
    show e₁.baseSet ∩ e₂.baseSet = Set.univ
    simp [e₁, e₂, TangentBundle.trivializationAt_baseSet, chartAt_self_eq], inferInstance⟩⟩

/-- The product of the identity with a covering map is a covering map. -/
theorem isCoveringMap_prodMap_id {A Y Z : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : Y → Z} (hf : IsCoveringMap f) :
    IsCoveringMap (Prod.map (id : A → A) f) := by
  rintro ⟨a, z⟩
  obtain ⟨hI, U, hzU, hU, hfU, H, hH⟩ := hf z
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := f ⁻¹' {z})
    ⟨hI, Set.univ ×ˢ U, ⟨trivial, hzU⟩, isOpen_univ.prod hU, isOpen_univ.prod hfU, ?_, ?_⟩
  · exact (Homeomorph.Set.prod Set.univ (f ⁻¹' U)).trans
      ((((Homeomorph.Set.univ A).prodCongr H).trans (Homeomorph.prodAssoc _ _ _).symm).trans
        ((((Homeomorph.Set.univ A).symm.prodCongr (Homeomorph.refl U)).trans
          (Homeomorph.Set.prod Set.univ U).symm).prodCongr (Homeomorph.refl _)))
  · rintro ⟨⟨a', y⟩, hy⟩
    exact Prod.ext rfl (hH ⟨y, hy.2⟩)

/-- The isometry `ℂ ≃ ℝ²`, `1 ↦ e₀`, `i ↦ e₁`. -/
noncomputable abbrev complexPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

/-- `ℂ^× ≃ₜ ℝ² ∖ 0`. -/
noncomputable def unitsHomeomorph : {z : ℂ // z ≠ 0} ≃ₜ {w : Plane // w ≠ 0} where
  toFun z := ⟨complexPlane z, fun h => z.2 (complexPlane.injective (h.trans (map_zero _).symm))⟩
  invFun w := ⟨complexPlane.symm w,
    fun h => w.2 (complexPlane.symm.injective (h.trans (map_zero _).symm))⟩
  left_inv z := Subtype.ext (complexPlane.symm_apply_apply z.1)
  right_inv w := Subtype.ext (complexPlane.apply_symm_apply w.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `ℝ² × (ℝ² ∖ 0) ≃ₜ Tℝ² ∖ 0`. -/
noncomputable def puncturedTangent :
    Plane × {w : Plane // w ≠ 0} ≃ₜ {v : TangentBundle 𝓘(ℝ, Plane) Plane // v.2 ≠ 0} where
  toFun p := ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  invFun v := (v.1.proj, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous fun p : Plane × Plane => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, Plane) Plane) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Plane)).symm.continuous
    exact (h.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun := by
    have h := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Plane)).continuous.comp
      (continuous_subtype_val (p := fun v : TangentBundle 𝓘(ℝ, Plane) Plane => v.2 ≠ 0))
    exact h.fst.prodMk (h.snd.subtype_mk _)

/-- The square-root cover `ℝ² × ℂ^× → Tℝ² ∖ 0`, `(x, z) ↦ (x, z²)`. -/
noncomputable def spinProj (p : Plane × {z : ℂ // z ≠ 0}) :
    {v : TangentBundle 𝓘(ℝ, Plane) Plane // v.2 ≠ 0} :=
  puncturedTangent (p.1, unitsHomeomorph ⟨p.2.1 ^ 2, pow_ne_zero 2 p.2.2⟩)

theorem isCoveringMap_spinProj : IsCoveringMap spinProj := by
  have h2 : IsCoveringMap fun z : {z : ℂ // z ≠ 0} =>
      unitsHomeomorph ⟨z.1 ^ 2, pow_ne_zero 2 z.2⟩ :=
    (isCoveringMap_npow 2 (by norm_num)).homeomorph_comp unitsHomeomorph
  exact (isCoveringMap_prodMap_id (A := Plane) h2).homeomorph_comp puncturedTangent

theorem encard_preimage_spinProj (v : {v : TangentBundle 𝓘(ℝ, Plane) Plane // v.2 ≠ 0}) :
    (spinProj ⁻¹' {v}).encard = (2 : ℕ) := by
  obtain ⟨p, rfl⟩ := puncturedTangent.surjective v
  obtain ⟨x, w⟩ := p
  obtain ⟨c, rfl⟩ := unitsHomeomorph.surjective w
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c.1 (n := 2) two_pos
  have hs0 : s ≠ 0 := by rintro rfl; exact c.2 (by simpa using hs.symm)
  have hne : s ≠ -s := fun h => hs0 (by linear_combination h / 2)
  have hpre : spinProj ⁻¹' {puncturedTangent (x, unitsHomeomorph c)} =
      {(x, ⟨s, hs0⟩), (x, ⟨-s, neg_ne_zero.2 hs0⟩)} := by
    ext ⟨y, z⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, spinProj,
      puncturedTangent.injective.eq_iff, unitsHomeomorph.injective.eq_iff, Prod.mk.injEq,
      Subtype.ext_iff]
    rw [← hs, sq_eq_sq_iff_eq_or_eq_neg]
    tauto
  rw [hpre, Set.encard_pair (by simpa [Subtype.ext_iff] using hne)]
  rfl

theorem isConnected_preimage_spinProj (x : Plane) :
    IsConnected (spinProj ⁻¹' {v | v.1.proj = x}) := by
  have hc : IsConnected ({0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp) 0
  have : ConnectedSpace {z : ℂ // z ≠ 0} := isConnected_iff_connectedSpace.1 hc
  have hpre : spinProj ⁻¹' {v | v.1.proj = x} = {x} ×ˢ Set.univ := by
    ext ⟨y, z⟩
    exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  rw [hpre]
  exact isConnected_singleton.prod isConnected_univ

/-- The standard basis of `ℝ²`. -/
noncomputable abbrev stdBasis : Module.Basis (Fin 2) ℝ Plane :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The Spin structure (`r = 2`) on the plane `ℝ²` with its standard orientation: the
square-root double cover `(x, z) ↦ (x, z²)` of `Tℝ² ∖ 0 ≅ ℝ² × ℂ^×`, connected on each fibre
(the reduction of the oriented frame bundle to the connected double cover of `GL⁺(2)`). -/
noncomputable def planeSpin : RSpinStructure 𝓘(ℝ, Plane) Plane 2 where
  orientation _ := stdBasis.orientation
  exists_frame x₀ := by
    refine ⟨Set.univ, Filter.univ_mem, fun k x => ⟨x, stdBasis k⟩, fun k => ?_,
      fun x _ => ⟨stdBasis, fun k => ⟨rfl, rfl⟩, rfl⟩⟩
    exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Plane)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  carrier := Plane × {z : ℂ // z ≠ 0}
  proj := spinProj
  isCoveringMap := isCoveringMap_spinProj
  encard_preimage := encard_preimage_spinProj
  isConnected_preimage_fiber := isConnected_preimage_spinProj

/-- `z ↦ -z` on `ℂ^×`. -/
noncomputable def negUnits : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0} where
  toFun z := ⟨-z.1, neg_ne_zero.2 z.2⟩
  invFun z := ⟨-z.1, neg_ne_zero.2 z.2⟩
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The deck involution `(x, z) ↦ (x, -z)` of the Spin structure `planeSpin`: an automorphism
of the Spin structure on `ℝ²` that is not the identity (`planeSpinDeck_ne_refl`). -/
noncomputable def planeSpinDeck : RSpinStructure.Iso planeSpin planeSpin where
  orientation_eq := rfl
  toHomeomorph := (Homeomorph.refl Plane).prodCongr negUnits
  proj_comp := by
    funext ⟨x, z⟩
    change spinProj (x, negUnits z) = spinProj (x, z)
    have h : (⟨(negUnits z).1 ^ 2, pow_ne_zero 2 (negUnits z).2⟩ : {z : ℂ // z ≠ 0}) =
        ⟨z.1 ^ 2, pow_ne_zero 2 z.2⟩ := Subtype.ext (neg_sq z.1)
    simp only [spinProj, h]

/-- The deck involution of `planeSpin` is not the identity isomorphism. -/
theorem planeSpinDeck_ne_refl : planeSpinDeck.toHomeomorph ≠ Homeomorph.refl _ := by
  intro h
  have := congrArg (fun f => (f ((0 : Plane), ⟨(1 : ℂ), one_ne_zero⟩)).2.1) h
  change -(1 : ℂ) = 1 at this
  norm_num at this

end QT.Witnesses.Geometry.Manifold.Bordism.FullyExtended

