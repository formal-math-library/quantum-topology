/-
The shape of the cells at infinity and the fronts of their two-dimensional cells.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Lemmas.SpineCalculus.PolygonFlips.Filled
import Canon.ThreeDIndex.Invariance.Proofs.Cells.TwoCells
import Canon.ThreeDIndex.Invariance.Proofs.Regular.PolygonTree

/-!
# The cells as a shape for fillings

The points at infinity of the sites carry the cells and, for any choice of the cell below and the
cell above each two-dimensional cell, form a shape of cells with common faces.  The triangulations
that the two cells cut on a face are given by two trees on one cyclic order of its vertices.

## Main definitions

* `SpineCalculus.cuspOf`: the parabolic fixed point of a site.
* `SpineCalculus.cuspShape`: the shape.

## Main results

* `SpineCalculus.isShape_cuspShape`.
* `SpineCalculus.exists_trees`: the trees of the two triangulations of a face.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure Function
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped MatrixGroups OnePoint Classical

namespace SpineCalculus

-- equality of points is decided as in the files on regular triangulations
attribute [local instance 2000] decEqPoint

namespace PolygonFlips

/-- Renaming the vertices renames the triangles of a tree. -/
theorem PolygonTree.tris_comp {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] (f : ι → ι')
    (e : ℕ → ι) (t : PolygonTree) (a : ℕ) :
    t.tris (f ∘ e) a = (t.tris e a).image (Finset.image f) := by
  induction t generalizing a with
  | side => simp [tris]
  | join l r ihl ihr => simp [tris, ihl, ihr, Finset.image_insert, Finset.image_union]

end PolygonFlips

namespace Filling

variable {ι : Type*} [DecidableEq ι] {C : Sites ι}

/-- Three sites of a two-dimensional cell span it. -/
theorem IsTwoCell.span_eq_of_three (hnull : ∀ a, quad (C.site a) = 0) {F t : Finset ι}
    (hF : IsTwoCell C F) (ht : t.card = 3) (htF : t ⊆ F) :
    Submodule.span ℝ (C.site '' t) = Submodule.span ℝ (C.site '' F) := by
  obtain ⟨A, B, hA, hB, hne, rfl, h3⟩ := hF
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 ht
  rw [(span_inter_eq_ker hnull hA hB hne h3).1, facetForm]
  refine EpsteinPenner.span_eq_ker (hA.sub_ne_zero hB hne) hnull (fun u hu => ?_)
    (a := p) (b := q) (c := r) (by simp) (by simp) (by simp) hpq hpr hqr
  obtain ⟨hu₁, hu₂⟩ := Finset.mem_inter.1 (htF (Finset.mem_coe.1 hu))
  rw [map_sub, hB.value_centre hu₂, hA.value_centre hu₁, sub_self]

/-- A cell with three sites of a two-dimensional cell has all of them. -/
theorem IsTwoCell.subset_of_three (hnull : ∀ a, quad (C.site a) = 0) {F A t : Finset ι}
    (hF : IsTwoCell C F) (hA : IsCellSet C A) (ht : t.card = 3) (htF : t ⊆ F) (htA : t ⊆ A) :
    F ⊆ A := by
  obtain ⟨P, Q, hP, hQ, hne, e, h3⟩ := id hF
  intro u hu
  have huP : u ∈ P := (Finset.mem_inter.1 (e.symm ▸ hu)).1
  have hle : Submodule.span ℝ (C.site '' t) ≤ LinearMap.ker (facetForm C P A) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact (hP.facetForm_nonneg hA (Finset.mem_inter.1 (e.symm ▸ htF hw)).1).2.2 (htA hw)
  rw [hF.span_eq_of_three hnull ht htF] at hle
  exact (hP.facetForm_nonneg hA huP).2.1
    (LinearMap.mem_ker.1 (hle (Submodule.subset_span ⟨u, hu, rfl⟩)))

end Filling

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hΓ : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)

/-- The parabolic fixed point of a site. -/
def cuspOf (u : CuspSite hΓ g) : S.Cusp :=
  ⟨cuspPoint hΓ g u, isParabolicFixedPoint_cuspPoint h u⟩

/-- Different sites have different points at infinity. -/
theorem cuspOf_injective : Injective (cuspOf (hΓ := hΓ) h) :=
  fun _ _ e => EpsteinPenner.cuspPoint_injective h (congrArg Subtype.val e)

/-- The cells at infinity, with the given cells below and above the two-dimensional cells. -/
def cuspShape (below above : Finset (CuspSite hΓ g) → Finset (CuspSite hΓ g)) :
    CellShape S.Cusp {F // Filling.IsTwoCell (cuspSites (hΓ := hΓ) hk h) F} where
  cells := Finset.image (cuspOf h) '' {A | Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) A}
  fst i := (below i.1).image (cuspOf h)
  snd i := (above i.1).image (cuspOf h)

variable {h hk} {below above : Finset (CuspSite hΓ g) → Finset (CuspSite hΓ g)}
  (hba : ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hΓ) hk h) F →
    Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) (below F) ∧
      Filling.IsCellSet (cuspSites (hΓ := hΓ) hk h) (above F) ∧
        below F ≠ above F ∧ below F ∩ above F = F)

include hba

/-- The faces of the shape are the two-dimensional cells. -/
theorem face_cuspShape (i : {F // Filling.IsTwoCell (cuspSites (hΓ := hΓ) hk h) F}) :
    (cuspShape h hk below above).face i = i.1.image (cuspOf h) := by
  rw [CellShape.face, cuspShape, ← Finset.image_inter _ _ (cuspOf_injective h),
    (hba i.1 i.2).2.2.2]

/-- **The cells at infinity form a shape.** -/
theorem isShape_cuspShape : IsShape (cuspShape h hk below above) := by
  have hinj := cuspOf_injective (hΓ := hΓ) h
  have hnull := quad_site_cuspSites (hΓ := hΓ) h hk
  have hpre : ∀ {F : Finset (CuspSite hΓ g)} {t : Finset S.Cusp}, t.card = 3 →
      t ⊆ F.image (cuspOf h) → ∃ t' : Finset (CuspSite hΓ g),
        t' ⊆ F ∧ t'.card = 3 ∧ t'.image (cuspOf h) = t := by
    intro F t h3 hsub
    obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.1 hsub
    exact ⟨t', Finset.coe_subset.1 ht', by rwa [Finset.card_image_of_injective _ hinj] at h3, rfl⟩
  refine ⟨fun i => ⟨_, (hba i.1 i.2).1, rfl⟩, fun i => ⟨_, (hba i.1 i.2).2.1, rfl⟩,
    fun i e => (hba i.1 i.2).2.2.1 (Finset.image_injective hinj e), ?_, ?_, ?_⟩
  · rintro ⟨F, hF⟩ P ⟨A, hA, rfl⟩ t h3 htF htA
    rw [face_cuspShape hba] at htF
    obtain ⟨t', ht', h3', rfl⟩ := hpre h3 htF
    rw [Finset.image_subset_image_iff hinj] at htA
    have hFA := hF.subset_of_three hnull hA h3' ht' htA
    obtain ⟨h1, h2, hne, hi⟩ := hba F hF
    refine (Filling.eq_or_eq_of_subset hnull h1 h2 hne ?_ hA (hi.symm ▸ hFA)).imp
      (congrArg _) (congrArg _)
    rw [hi]
    exact h3'.symm.trans_le (Finset.card_le_card ht')
  · rintro ⟨F, hF⟩ ⟨F', hF'⟩ t h3 htF htF'
    rw [face_cuspShape hba] at htF htF'
    obtain ⟨t', ht', h3', rfl⟩ := hpre h3 htF
    rw [Finset.image_subset_image_iff hinj] at htF'
    have key : ∀ {F F' : Finset (CuspSite hΓ g)},
        Filling.IsTwoCell (cuspSites (hΓ := hΓ) hk h) F →
        Filling.IsTwoCell (cuspSites (hΓ := hΓ) hk h) F' → t' ⊆ F → t' ⊆ F' → F ⊆ F' := by
      intro F F' hF hF' htF htF'
      obtain ⟨h1, h2, -, hi⟩ := hba F' hF'
      rw [← hi] at htF' ⊢
      exact Finset.subset_inter
        (hF.subset_of_three hnull h1 h3' htF (htF'.trans Finset.inter_subset_left))
        (hF.subset_of_three hnull h2 h3' htF (htF'.trans Finset.inter_subset_right))
    exact Subtype.ext ((key hF hF' ht' htF').antisymm (key hF' hF htF' ht'))
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ t hne h3 htA htB
    have hsub : t ⊆ (A ∩ B).image (cuspOf h) := by
      rw [Finset.image_inter _ _ hinj]
      exact Finset.subset_inter htA htB
    have h3' : 3 ≤ (A ∩ B).card :=
      h3.symm.trans_le ((Finset.card_le_card hsub).trans Finset.card_image_le)
    refine ⟨⟨A ∩ B, A, B, hA, hB, fun e => hne (e ▸ rfl), rfl, h3'⟩, ?_⟩
    rw [face_cuspShape hba]
    exact hsub

/-- **On one cyclic order of the vertices of a face the triangulations cut by the two cells are
trees.** -/
theorem exists_trees {R : Space → Finset (Fin 4 → CuspSite hΓ g)}
    (hR : ∀ x, IsVertex (cuspSites (hΓ := hΓ) hk h) x → IsQuadrupleTriangulation h hk x (R x))
    (i : {F // Filling.IsTwoCell (cuspSites (hΓ := hΓ) hk h) F}) :
    ∃ (e : ℕ → S.Cusp) (n : ℕ) (t u : PolygonTree), InjOn e (Iic n) ∧ t.leaves = n ∧
      u.leaves = n ∧
      t.tris e 0 = (Filling.faceTrace (fun v : CuspSite hΓ g => v.vec) i.1
        ((R (Filling.centre (cuspSites (hΓ := hΓ) hk h) (below i.1))).image
          fun q => Finset.univ.image q)).image (Finset.image (cuspOf h)) ∧
      u.tris e 0 = (Filling.faceTrace (fun v : CuspSite hΓ g => v.vec) i.1
        ((R (Filling.centre (cuspSites (hΓ := hΓ) hk h) (above i.1))).image
          fun q => Finset.univ.image q)).image (Finset.image (cuspOf h)) := by
  obtain ⟨F, hF⟩ := i
  obtain ⟨hA, hB, hne, hi⟩ := hba F hF
  obtain ⟨ω, hω, e₀⟩ := exists_face_heights h hk hA hB (hR _ hA.centre_spec.1)
  obtain ⟨ω', hω', e₁⟩ := exists_face_heights h hk hB hA (hR _ hB.centre_spec.1)
  rw [hi] at hω e₀
  rw [Finset.inter_comm, hi] at hω' e₁
  have h3 : 3 ≤ F.card := by
    obtain ⟨_, _, -, -, -, -, h3⟩ := hF
    exact h3
  have hfin := (Filling.span_inter_eq_ker (quad_site_cuspSites h hk) hA hB hne (hi.symm ▸ h3)).2
  rw [hi] at hfin
  have hbasis := fun G hG => card_of_isBasisIn_image_sitePoint h hfin (B := G) hG
  have hconv := isConvexPosition_image_sitePoint (hΓ := hΓ) h F
  obtain ⟨e, he⟩ := Regular.exists_isCyclicEnum hconv hbasis
  set n := (F.image (sitePoint (hΓ := hΓ) (g := g))).card with hn
  rw [Finset.card_image_of_injective _ (sitePoint_injective h)] at hn
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hinj, t, ht, htt⟩ := he.exists_polygonTree hconv hbasis hω hn2
  obtain ⟨-, u, hu, huu⟩ := he.exists_polygonTree hconv hbasis hω' hn2
  have hne' : Nonempty (CuspSite hΓ g) := ⟨Orbit.of 1 ⟨0, hk⟩⟩
  set r := invFun (sitePoint (hΓ := hΓ) (g := g))
  have hr : ∀ v, r (sitePoint v) = v := leftInverse_invFun (sitePoint_injective h)
  have hcone : ∀ {ω : (Fin 3 → ℝ) → ℝ}, Regular.IsSimplicial (F.image sitePoint) ω →
      Regular.IsConeOver.coneSimplices F sitePoint ω =
        (Regular.simplices (F.image sitePoint) ω).image (Finset.image r) := by
    intro ω hω
    rw [Regular.IsConeOver.coneSimplices]
    refine Finset.image_congr fun G hG => ?_
    have hsub : G ⊆ F.image sitePoint := (hω.mem_simplices.1 (Finset.mem_coe.1 hG)).subset
    obtain ⟨G', hG', rfl⟩ := Finset.subset_image_iff.1 hsub
    ext v
    simp only [Regular.IsConeOver.indices, Finset.mem_filter,
      (sitePoint_injective h).mem_finset_image, Finset.image_image]
    refine ⟨fun hv => Finset.mem_image.2 ⟨v, hv.2, hr v⟩, fun hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    rw [comp_apply, hr]
    exact ⟨hG' hw, hw⟩
  refine ⟨cuspOf h ∘ r ∘ e, n - 1, t, u, fun p hp q hq hpq => hinj hp hq ?_, ht, hu, ?_, ?_⟩
  · have hmem : ∀ {j}, j ∈ Iic (n - 1) → ∃ v, sitePoint v = e j := fun {j} hj => by
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (he.mem (i := j) (by simp at hj; omega))
      exact ⟨v, hv⟩
    obtain ⟨v, hv⟩ := hmem hp
    obtain ⟨w, hw⟩ := hmem hq
    have := cuspOf_injective h hpq
    simp only [comp_apply, ← hv, ← hw, hr] at this
    rw [← hv, ← hw, this]
  · rw [PolygonTree.tris_comp, PolygonTree.tris_comp, htt, ← hcone hω, e₀]
  · rw [PolygonTree.tris_comp, PolygonTree.tris_comp, huu, ← hcone hω', e₁]

end SpineCalculus

end
