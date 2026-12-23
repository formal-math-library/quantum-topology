/-
A topological Heegaard surface carried to the middle of a smooth collar.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.Straighten
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold3.GenusBound.SurfaceBicollar
import Canon.Lemmas.StableMappingClass.BirmanCraggs.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides

/-!
# A Heegaard surface made the middle of a smooth collar

Let a topological Heegaard splitting of the 3-sphere be given with a homeomorphism of a standard
surface onto its surface.  The bicollar of the surface, read through the standard collar in space,
is an open embedding of smooth three-manifolds.  A homeomorphism of the sphere makes it regular
about the middle; a diffeomorphism then moves the pole off it.  So a homeomorphism of the sphere
carries the surface to the middle of a collar in space, in the given parameters.

## Main results

* `StableMappingClass.exists_regular_bicollar`: the smooth collar in the sphere.
* `StableMappingClass.exists_layerCollar_of_splitting`: the collar in space.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace StableMappingClass

open Canon Canon.SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {g : ℕ} {H₁ H₂ : Set SphereThree}

/-- A homeomorphism of the sphere carries the surface of a splitting to the middle of a smooth
collar with a pole-free image, the complement of the second piece to the negative side and the
pole outside the closure of that side. -/
theorem exists_regular_bicollar (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (θ : Surface.standard g ≃ₜ ↥(H₁ ∩ H₂)) :
    ∃ (T : SphereThree ≃ₜ SphereThree) (C : Surface.standard g × ℝ → SphereThree),
      IsSideCollar C (T '' H₂ᶜ) ∧ northPole ∉ range C ∧ northPole ∉ T '' H₁ ∧
        ∀ p, C (p, 0) = T (θ p) := by
  obtain ⟨u, hu, hu0, hu₁, hu₂⟩ := BirmanCraggs.exists_bicollar h
  obtain ⟨b, hb, hbinj, -, -, -⟩ :=
    Manifold3.GenusBound.exists_standardCollar g (U := univ) isOpen_univ (subset_univ _)
  have hbo : IsOpenEmbedding b :=
    .of_continuous_injective_isOpenMap (IsLocalDiffeomorph.contMDiff hb).continuous hbinj
      (IsLocalDiffeomorph.isLocalHomeomorph hb).isOpenMap
  let Mo : TopologicalSpace.Opens E3 := ⟨range b, hbo.isOpen_range⟩
  let eB : ℝ × Surface.standard g ≃ₜ ↥Mo := hbo.isEmbedding.toHomeomorph
  let j : ↥Mo → SphereThree := fun x => u (θ (eB.symm x).2, (eB.symm x).1)
  have hj : IsOpenEmbedding j :=
    hu.comp (eB.symm.trans
      ((Homeomorph.prodComm _ _).trans (θ.prodCongr (Homeomorph.refl ℝ)))).isOpenEmbedding
  have : CompactSpace (Surface.standard g) := by
    have := h.compactSpace
    have : CompactSpace ↥(H₁ ∩ H₂) :=
      isCompact_iff_compactSpace.1 (h.isClosed_fst.inter h.isClosed_snd).isCompact
    exact θ.symm.compactSpace
  obtain ⟨T₀, -, -, -, -, hreg⟩ := LatticeConjectures.Skein.exists_homeomorph_regular_rel hj
    (C := eB '' (Icc (-1) 1 ×ˢ univ)) ((isCompact_Icc.prod isCompact_univ).image eB.continuous)
    isClosed_empty (empty_subset _) isOpen_univ (subset_univ _)
  -- a point off the middle, to become the pole
  obtain ⟨q, hq₁⟩ : ∃ q : SphereThree, q ∉ T₀ '' H₁ := by
    obtain ⟨p⟩ : Nonempty (Surface.standard g) :=
      (Surface.StandardModel.isPathConnected_carrier g).nonempty.to_subtype
    refine ⟨T₀ (u (θ p, 1)), fun hq => ?_⟩
    exact absurd ((hu₁ (θ p) 1).1 (T₀.injective.mem_set_image.1 hq)) (by norm_num)
  have hq : q ∉ T₀ '' (H₁ ∩ H₂) := fun h' => hq₁ (image_mono inter_subset_left h')
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨R, hR, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) (M := SphereThree) isOpen_univ
    ((isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        0 1)).isPreconnected_univ)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (mem_univ q) (mem_univ northPole)
  let T : SphereThree ≃ₜ SphereThree := T₀.trans R.toHomeomorph
  let w : Surface.standard g × ℝ → SphereThree := fun z => T₀ (u (θ z.1, z.2))
  have hw : Continuous w := T₀.continuous.comp (hu.continuous.comp
    ((θ.continuous.comp continuous_fst).prodMk continuous_snd))
  have hw0 : ∀ p, w (p, 0) = T₀ (θ p) := fun p => congrArg T₀ (hu0 (θ p))
  obtain ⟨δ, hδ, hδq⟩ := Bridge.exists_band_subset (P := SphereThree) hw
    (isOpen_compl_singleton (x := q)) fun p hp => hq ⟨θ p, (θ p).2, (hw0 p).symm.trans hp⟩
  obtain ⟨s, hs, hsinj, hs0, hsδ, hssign⟩ := Bridge.exists_squash (lt_min hδ one_pos)
  let C : Surface.standard g × ℝ → SphereThree := fun z => R (w (z.1, s z.2))
  have hwloc : ∀ p t, |t| ≤ 1 →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ w (p, t) := by
    intro p t ht
    let B : Surface.standard g × ℝ → ↥Mo := fun z => eB (z.2, z.1)
    have hB : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ B (p, t) := by
      refine IsLocalDiffeomorphAt.of_comp (Mo.isLocalDiffeomorph_val (B (p, t)))
        (eB.continuous.comp continuous_swap).continuousAt ?_
      exact ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) (Surface.standard g) ℝ ∞).isLocalDiffeomorph
        (p, t)).comp _ _ (hb (t, p))
    refine (hB.comp _ _
      (hreg (Or.inl ⟨(t, p), ⟨abs_le.1 ht, mem_univ _⟩, rfl⟩))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    show T₀ (u (θ z.1, z.2)) = T₀ (u (θ (eB.symm (eB (z.2, z.1))).2, (eB.symm (eB (z.2, z.1))).1))
    rw [eB.symm_apply_apply]
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C := by
    rintro ⟨p, t⟩
    have h1 : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
        (Prod.map id s : Surface.standard g × ℝ → Surface.standard g × ℝ) (p, t) :=
      ((Diffeomorph.refl (𝓡 2) (Surface.standard g) ∞).isLocalDiffeomorph p).prodMap (hs t)
    exact (h1.comp _ _ (hwloc p (s t) ((hsδ t).le.trans (min_le_right _ _)))).comp _ _
      (R.isLocalDiffeomorph _)
  have hCinj : Injective C := fun a a' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hu.injective (T₀.injective (R.injective e)))
    exact Prod.ext (θ.injective e₁) (hsinj e₂)
  have hmem : ∀ p t, C (p, t) ∈ T '' H₂ᶜ ↔ t < 0 := by
    intro p t
    show T (u (θ p, s t)) ∈ T '' H₂ᶜ ↔ t < 0
    rw [T.injective.mem_set_image, mem_compl_iff, hu₂, not_le]
    constructor
    · intro hlt
      rcases ((hssign t).1 hlt.le).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (h' ▸ hlt) (by rw [hs0]; exact lt_irrefl 0)
    · intro hlt
      rcases ((hssign t).2 hlt.le).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (hsinj (h'.trans hs0.symm)) hlt.ne
  have hC0 : ∀ p, C (p, 0) = T (θ p) := fun p => by
    show T (u (θ p, s 0)) = T (θ p)
    rw [hs0, hu0]
  refine ⟨T, C, ⟨hC, hCinj, hmem, T.isOpenMap _ h.isClosed_snd.isOpen_compl, ?_⟩, ?_, ?_, hC0⟩
  · have hfr : frontier H₂ᶜ = H₁ ∩ H₂ := by
      rw [frontier_compl, h.isClosed_snd.frontier_eq]
      ext x
      constructor
      · rintro ⟨hx₂, hx⟩
        refine ⟨by_contra fun hx₁ => hx (mem_interior.2 ⟨H₁ᶜ, fun y hy => ?_,
          h.isClosed_fst.isOpen_compl, hx₁⟩), hx₂⟩
        exact (h.union_eq_univ.symm.subset (mem_univ y)).resolve_left hy
      · intro hx
        refine ⟨hx.2, fun hint => ?_⟩
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), u (⟨x, hx⟩, t) ∈ interior H₂ :=
          (hu.continuous.comp (Continuous.prodMk_right _)).continuousAt.eventually_mem
            (isOpen_interior.mem_nhds (by rwa [comp_apply, hu0]))
        obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] (0 : ℝ))).exists
        exact absurd ((hu₂ _ t).1 (interior_subset ht)) (not_le.2 ht0)
    rw [← T.image_frontier, hfr]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(θ.symm ⟨x, hx⟩, 0), ⟨trivial, rfl⟩, by rw [hC0, θ.apply_symm_apply]⟩
    · rintro ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
      exact ⟨θ p, (θ p).2, (hC0 p).symm⟩
  · rintro ⟨⟨p, t⟩, hp⟩
    exact hδq p (s t) ((hsδ t).trans_le (min_le_left _ _)) (R.injective (hp.trans hR.symm))
  · rintro ⟨x, hx, hxp⟩
    exact hq₁ ⟨x, hx, R.injective (hxp.trans hR.symm)⟩

/-- A homeomorphism of the sphere carries the surface of a splitting to the middle of a collar
in space, in given parameters, and the first piece to a set of space. -/
theorem exists_layerCollar_of_splitting (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (θ : Surface.standard g ≃ₜ ↥(H₁ ∩ H₂)) :
    ∃ (T : SphereThree ≃ₜ SphereThree) (c : LayerCollar (Surface.standard g)),
      IsSideCollar (toSphereThree ∘ c.toFun) (T '' H₂ᶜ) ∧ northPole ∉ T '' H₁ ∧
        ∀ p, toSphereThree (c.toFun (p, 0)) = T (θ p) := by
  obtain ⟨T, C, hC, hpole, hside, hC0⟩ := exists_regular_bicollar h θ
  have hne : ∀ z, C z ≠ northPole := fun z hz => hpole ⟨z, hz⟩
  have hto : toSphereThree ∘ (ofSphereThree ∘ C) = C :=
    funext fun z => toSphereThree_ofSphereThree (hne z)
  refine ⟨T, ⟨ofSphereThree ∘ C, fun z => (hC.isLocalDiffeomorph z).comp _ _
    (Canon.isLocalDiffeomorphAt_ofSphereThree (hne z)).1, fun a a' e => ?_⟩, ?_, hside,
    fun p => ?_⟩
  · exact hC.injective ((congrFun hto a).symm.trans
      ((congrArg toSphereThree e).trans (congrFun hto a')))
  · rw [hto]
    exact hC
  · exact (congrFun hto (p, 0)).trans (hC0 p)

end StableMappingClass
