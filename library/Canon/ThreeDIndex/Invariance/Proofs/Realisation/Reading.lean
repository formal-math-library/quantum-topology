/-
Lifts read as the tetrahedra of a layout.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CuspSiteCells
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Layout
import Canon.ThreeDIndex.Invariance.Proofs.Realisation.LaySteps

/-!
# Readings of the lifts

A reading of the lifts of a triangulation names each lift as a tetrahedron of a layout of the
cells: the ideal vertices are the points of its sites, the simplices are positively oriented, and
glued lifts are mates.

## Main definitions

* `SpineCalculus.Realisation.IsReading`: readings along a layout.
* `SpineCalculus.Realisation.IsReading.triangle`: the triangle of a side.

## Main results

* `SpineCalculus.Realisation.IsReading.mate_nextSide`: glued lifts are mates.
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.Filling
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus.Realisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- Glued sides have the same vertices. -/
theorem sideVertices_nextSide [T2Space M] [CompactSpace M] {v : T.Lift S → Fin 4 → OnePoint ℂ}
    (hv : ∀ x : T.Lift S, x.HasIdealVertices (v x)) (p : T.Lift S × Fin 4) :
    sideVertices v (nextSide p) = sideVertices v p := by
  obtain ⟨x, b⟩ := p
  have h := fun a (ha : a ≠ b) => vert_eq_of_isGlued hv (isGlued_neighbourLift x b) ha
  have hb := T.gluingPerm_apply_self x.tet b
  ext q
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := (T.gluingPerm x.tet b).surjective c
    have ha : a ≠ b := fun e => hc (by rw [e, hb]; rfl)
    exact ⟨a, ha, (h a ha).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, fun e => ha ((T.gluingPerm x.tet b).injective (e.trans hb.symm)), h a ha⟩

variable {k : ℕ} {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ}
  {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) (hk : 0 < k)
  [T2Space M] [CompactSpace M]

/-- The lifts are the tetrahedra of the layout, with the points of the sites as ideal vertices and
glued as they are; the simplices are positively oriented. -/
structure IsReading (L : Layout (CuspSite hS g)) (v : T.Lift S → Fin 4 → OnePoint ℂ)
    (node : T.Lift S → Node (CuspSite hS g)) : Prop where
  hasIdealVertices : ∀ x : T.Lift S, x.HasIdealVertices (v x)
  bijOn : BijOn node univ {u | L.IsTet (cuspSites (hΓ := hS) hk h) u}
  range_v : ∀ x, range (v x) = cuspPoint hS g '' (L.verts (node x) : Set (CuspSite hS g))
  isPositive : ∀ x A s, node x = Sum.inl (A, s) → IsPositiveTetrahedron (v x)
  mate : ∀ (p : T.Lift S × Fin 4) (t : Finset (CuspSite hS g)),
    cuspPoint hS g '' t = sideVertices v p →
      L.Mate (cuspSites (hΓ := hS) hk h) (node p.1) (node (nextSide p).1) t

namespace IsReading

variable {h hk} {L : Layout (CuspSite hS g)} {v : T.Lift S → Fin 4 → OnePoint ℂ}
  {node : T.Lift S → Node (CuspSite hS g)} (N : IsReading h hk L v node)
  (hL : IsLayout (cuspSites (hΓ := hS) hk h) L)

/-- The triangle of a side of a lift. -/
def triangle (_ : IsReading h hk L v node) (p : T.Lift S × Fin 4) : Finset (CuspSite hS g) :=
  (L.verts (node p.1)).filter fun i => cuspPoint hS g i ≠ v p.1 p.2

include N

/-- The lifts are tetrahedra of the layout. -/
theorem isTet_node (x : T.Lift S) : L.IsTet (cuspSites (hΓ := hS) hk h) (node x) :=
  N.bijOn.mapsTo (mem_univ x)

/-- Each tetrahedron of the layout is that of a lift. -/
theorem exists_node_eq {u : Node (CuspSite hS g)} (hu : L.IsTet (cuspSites (hΓ := hS) hk h) u) :
    ∃ x, node x = u :=
  (N.bijOn.surjOn hu).imp fun _ hx => hx.2

/-- Different lifts are different tetrahedra. -/
theorem node_injective : Injective node :=
  injOn_univ.1 N.bijOn.injOn

include hL

/-- The ideal vertices of a lift are different. -/
theorem v_injective (x : T.Lift S) : Injective (v x) := by
  have h4 : (L.verts (node x)).card = 4 := by
    have ht := N.isTet_node x
    rcases hu : node x with ⟨A, s⟩ | ⟨F, j⟩ <;> rw [hu] at ht
    · exact hL.card_of_mem_tri ht.1 ht.2
    · exact (Finset.card_image_of_injective _ (hL.isFlip F ht.1 j ht.2).injective).trans
        (Finset.card_fin 4)
  have hc := congrArg Set.ncard (N.range_v x)
  rw [ncard_image_of_injective _ (cuspPoint_injective (hΓ := hS) h), ncard_coe_finset, h4,
    ← image_univ, ← Finset.coe_univ, ← Finset.coe_image, ncard_coe_finset] at hc
  exact injOn_univ.1 (Finset.coe_univ (α := Fin 4) ▸
    Finset.injOn_of_card_image_eq (hc.trans (Finset.card_fin 4).symm))

/-- The vertices of a side are the points of its triangle. -/
theorem image_triangle (p : T.Lift S × Fin 4) :
    cuspPoint hS g '' (N.triangle p : Set (CuspSite hS g)) = sideVertices v p := by
  ext q
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    obtain ⟨c, hc⟩ := (N.range_v p.1).symm.subset (mem_image_of_mem _ h1)
    exact ⟨c, fun e => h2 (by rw [← hc, e]), hc⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨i, hi, he⟩ := (N.range_v p.1).subset (mem_range_self c)
    exact ⟨i, Finset.mem_filter.2 ⟨hi, fun e => hc (N.v_injective hL p.1 (he.symm.trans e))⟩, he⟩

/-- A triangle has three sites of the tetrahedron. -/
theorem triangle_spec (p : T.Lift S × Fin 4) :
    N.triangle p ⊆ L.verts (node p.1) ∧ (N.triangle p).card = 3 := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  have hc := congrArg Set.ncard (N.image_triangle hL p)
  rw [ncard_image_of_injective _ (cuspPoint_injective (hΓ := hS) h), ncard_coe_finset, sideVertices,
    ncard_image_of_injective _ (N.v_injective hL p.1)] at hc
  rw [hc, show {a | a ≠ p.2} = ((Finset.univ.erase p.2 : Finset (Fin 4)) : Set (Fin 4)) by
    ext; simp, ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- A side is determined by its triangle. -/
theorem triangle_injective {x : T.Lift S} {a c : Fin 4}
    (he : N.triangle (x, a) = N.triangle (x, c)) : a = c := by
  by_contra hne
  have h1 : v x a ∈ sideVertices v (x, c) := ⟨a, hne, rfl⟩
  rw [← N.image_triangle hL, ← he, N.image_triangle hL] at h1
  obtain ⟨i, hi, e⟩ := h1
  exact hi (N.v_injective hL x e)

/-- A triangle of the tetrahedron of a lift is that of one of its sides. -/
theorem exists_triangle_eq {x : T.Lift S} {t : Finset (CuspSite hS g)}
    (hts : t ⊆ L.verts (node x)) (ht : t.card = 3) : ∃ c, N.triangle (x, c) = t := by
  obtain ⟨c, hc⟩ : ∃ c, v x c ∉ cuspPoint hS g '' (t : Set (CuspSite hS g)) := by
    by_contra! hall
    have := Set.ncard_le_ncard (range_subset_iff.2 hall)
    rw [ncard_image_of_injective _ (cuspPoint_injective (hΓ := hS) h), ncard_coe_finset, ht,
      ← image_univ, ncard_image_of_injective _ (N.v_injective hL x), ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  have hsub : t ⊆ N.triangle (x, c) := fun i hi =>
    Finset.mem_filter.2 ⟨hts hi, fun e => hc ⟨i, hi, e⟩⟩
  exact ⟨c, (Finset.eq_of_subset_of_card_le hsub (by rw [(N.triangle_spec hL _).2, ht])).symm⟩

/-- Glued sides have one triangle. -/
theorem triangle_nextSide (p : T.Lift S × Fin 4) : N.triangle (nextSide p) = N.triangle p := by
  refine Finset.coe_injective ((cuspPoint_injective (hΓ := hS) h).image_injective ?_)
  simp only [N.image_triangle hL, sideVertices_nextSide N.hasIdealVertices]

/-- **Glued lifts are mates** at the triangle of the side. -/
theorem mate_nextSide (p : T.Lift S × Fin 4) :
    L.Mate (cuspSites (hΓ := hS) hk h) (node p.1) (node (nextSide p).1) (N.triangle p) :=
  N.mate p _ (N.image_triangle hL p)

/-- The lift across a side is the one of the mate. -/
theorem node_nextSide {p : T.Lift S × Fin 4} {u : Node (CuspSite hS g)}
    (hu : L.Mate (cuspSites (hΓ := hS) hk h) (node p.1) u (N.triangle p)) :
    node (nextSide p).1 = u :=
  (hL.existsUnique_mate (N.isTet_node p.1) (N.triangle_spec hL p).1
    (N.triangle_spec hL p).2).unique (N.mate_nextSide hL p) hu

end IsReading

end SpineCalculus.Realisation

end
