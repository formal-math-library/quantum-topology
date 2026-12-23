/-
Tests for groups with a surface subgroup.
-/
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Canon.Lemmas.Links2.OrientableCover
import Canon.Lemmas.Surface.TorusType
import Canon.Published2.SurfaceSubgroup

/-!
# Tests for `Published2.HasSurfaceSubgroup`

* Examples: `ℤ²`, the group of the torus; the fundamental group of a closed orientable surface of
  genus `g` exactly when `g ≥ 1`.
* Non-examples: the finite groups and `ℤ`.
* A group that contains a group with a surface subgroup has one.
* Surfaces that are not orientable give nothing new: a group has a surface subgroup exactly when it
  contains an infinite fundamental group of some closed surface.
* Link: the surface groups of `IsSurfaceGroup` have a surface subgroup.
-/

namespace Published2.SurfaceSubgroupSanity

open Surface

variable {G H : Type*} [Group G] [Group H]

/-- Groups that contain a group with a surface subgroup have one. -/
theorem hasSurfaceSubgroup_of_injective (h : HasSurfaceSubgroup G) (f : G →* H)
    (hf : Function.Injective f) : HasSurfaceSubgroup H := by
  obtain ⟨S, _, x, g, i, hg, hS, hi⟩ := h
  exact ⟨S, _, x, g, f.comp i, hg, hS, hf.comp hi⟩

/-- A finite group has no surface subgroup. -/
theorem not_hasSurfaceSubgroup_of_finite [Finite G] : ¬ HasSurfaceSubgroup G := by
  rintro ⟨S, _, x, g, f, hg, hS, hf⟩
  have := infinite_fundamentalGroup_of_one_le hS hg x
  exact (Infinite.of_injective f hf).not_finite inferInstance

/-- The group `ℤ²` is a surface group, that of the torus. -/
theorem hasSurfaceSubgroup_int_prod_int :
    HasSurfaceSubgroup (Multiplicative ℤ × Multiplicative ℤ) :=
  have e := FundamentalGroup.torusEquiv 1 1
  ⟨Circle × Circle, inferInstance, (1, 1), 1, e.toMonoidHom, le_rfl, isOfType_torus, e.injective⟩

/-- The fundamental group of a closed orientable surface of genus `g` has a surface subgroup exactly
when `g ≥ 1`. -/
theorem hasSurfaceSubgroup_iff_of_isOfType {S : Type} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) (x : S) : HasSurfaceSubgroup (FundamentalGroup S x) ↔ 1 ≤ g := by
  refine ⟨fun h => Nat.one_le_iff_ne_zero.2 ?_, fun hg =>
    ⟨S, _, x, g, MonoidHom.id _, hg, hS, Function.injective_id⟩⟩
  rintro rfl
  have := simplyConnectedSpace_of_genus_zero hS
  have : Subsingleton (FundamentalGroup S x) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x x))
  exact not_hasSurfaceSubgroup_of_finite h

/-- Surfaces that are not orientable give nothing new: a group has a surface subgroup exactly when
it contains an infinite fundamental group of a closed connected surface. -/
theorem hasSurfaceSubgroup_iff_isClosedManifold :
    HasSurfaceSubgroup G ↔ ∃ (S : Type) (_ : TopologicalSpace S) (x : S)
      (f : FundamentalGroup S x →* G), TopManifold.IsClosedManifold 2 S ∧ ConnectedSpace S ∧
        Infinite (FundamentalGroup S x) ∧ Function.Injective f := by
  constructor
  · rintro ⟨S, _, x, g, f, hg, hS, hf⟩
    exact ⟨S, _, x, f, isClosedManifold_of_isOfType hS, hS.connectedSpace,
      infinite_fundamentalGroup_of_one_le hS hg x, hf⟩
  · rintro ⟨S, _, x, f, hS, _, _, hf⟩
    obtain ⟨F, _, y, g, i, hg, hF, hi⟩ := exists_isOfType_injective hS x
    exact ⟨F, _, y, g, f.comp i, hg, hF, hf.comp hi⟩

/-- Link. The groups of the closed orientable surfaces of genus at least two, given by their
standard presentations, have a surface subgroup. -/
theorem hasSurfaceSubgroup_of_isSurfaceGroup (h : IsSurfaceGroup G) : HasSurfaceSubgroup G := by
  obtain ⟨g, hg, ⟨e⟩⟩ := h
  have hS : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hS.connectedSpace
  obtain ⟨x⟩ : Nonempty (standard g) := inferInstance
  obtain ⟨f⟩ := Goldman.nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  exact hasSurfaceSubgroup_of_injective ((hasSurfaceSubgroup_iff_of_isOfType hS x).2 (by omega))
    ((MulEquiv.inv' _).trans (f.trans e.symm)).toMonoidHom (MulEquiv.injective _)

/-- The group `ℤ` has no surface subgroup. -/
theorem not_hasSurfaceSubgroup_int : ¬ HasSurfaceSubgroup (Multiplicative ℤ) := by
  rintro ⟨S, _, x, g, f, hg, h, hf⟩
  have hM := isClosedManifold_of_isOfType h
  have := h.connectedSpace
  have := hM.chartedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨c, hcyc⟩ := (isCyclic_of_injective f hf).exists_generator
  let φ : Bruschlinsky.H1 S →ₗ[ℤ] ℤ := AddMonoidHom.toIntLinearMap
    ((AddMonoidHom.eval (Additive.ofMul (Abelianization.of c))).comp (Bruschlinsky.loopPairing x))
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    refine Bruschlinsky.eq_zero_of_loopPairing_eq_zero x u fun a =>
      DFunLike.congr_fun (Bruschlinsky.addMonoidHom_ext_of (g := 0) fun γ => ?_) a
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hcyc γ)
    rw [map_zpow, ofMul_zpow, map_zsmul, show Bruschlinsky.loopPairing x u
      (Additive.ofMul (Abelianization.of c)) = 0 from hu, smul_zero, AddMonoidHom.zero_apply]
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  rw [h.finrank_H1.2.2 rfl, Module.finrank_self] at h1
  omega

end Published2.SurfaceSubgroupSanity
