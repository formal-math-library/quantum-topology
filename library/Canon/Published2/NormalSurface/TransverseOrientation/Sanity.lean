import Canon.Published2.NormalSurface.TransverseOrientation
import Canon.Export.Knot.NormalPattern.Sanity

/-!
# Tests for transverse orientations of arc patterns

* The vertex links of a tetrahedron, each pointing to its vertex, are transversely oriented, and so
  is a sphere round the middle of an edge, pointing inwards; but a corner arc cannot point to its
  corner at one end only, and a returning arc cannot point one way at both ends.
* A normal pattern that crosses only edges between a set of vertices and its complement points to
  this set.
* The core of a triangulated Möbius band has no transverse orientation.
* The opposite of a transverse orientation is one, and two transverse orientations that agree at
  one end of an arc agree at the other.
-/

namespace Published2.NormalSurface.TransverseOrientationTest

open Finset Export Export.ArcPatternTest

/-- The vertex of a tetrahedron whose links cross an edge at a given place: those of the lower
vertex lie at the places `0` and `1`, those of the higher vertex at `2` and `3`. -/
def linkVertex (x : Finset (Fin 4) × ℤ) : Fin 4 :=
  if h : x.1.Nonempty then if x.2 ≤ 1 then x.1.min' h else x.1.max' h else 0

/-- Two copies of each vertex link of a tetrahedron are transversely oriented when each of them
points to its own vertex. -/
theorem isTransverseOrientation_links : IsTransverseOrientation links linkVertex := by
  have key : ∀ F ∈ solid.biUnion (powersetCard 3), ∀ x ∈ links.points, ∀ v ∈ x.1, x.1 ⊆ F →
      v ∈ (links.partner F x).1 → (linkVertex x = v ↔ linkVertex (links.partner F x) = v) := by
    decide +kernel
  refine ⟨by decide +kernel, ?_, fun F x hx h => absurd h (isNormal_links F x hx)⟩
  rintro F x v ⟨⟨_, t, ht, hFt⟩, h3, hx, hxF⟩ - hv hv'
  exact key F (mem_biUnion.2 ⟨t, ht, mem_powersetCard.2 ⟨hFt, h3⟩⟩) x hx v hv hxF hv'

/-- A small sphere round the middle of the edge `01` of a tetrahedron crosses this edge twice; with
both points directed to the middle it is transversely oriented. -/
theorem isTransverseOrientation_returning :
    IsTransverseOrientation returning (fun x => if x.2 = 0 then 1 else 0) := by
  have key : ∀ F ∈ solid.biUnion (powersetCard 3), ∀ x ∈ returning.points, x.1 ⊆ F →
      (returning.partner F x).1 = x.1 ∧
        (if (returning.partner F x).2 = 0 then 1 else 0 : Fin 4) ≠ if x.2 = 0 then 1 else 0 := by
    decide +kernel
  have key' : ∀ F x, IsRimPoint (complexOf (solid : Set (Finset (Fin 4)))) returning.points F x →
      (returning.partner F x).1 = x.1 ∧
        (if (returning.partner F x).2 = 0 then 1 else 0 : Fin 4) ≠ if x.2 = 0 then 1 else 0 := by
    rintro F x ⟨⟨_, t, ht, hFt⟩, h3, hx, hxF⟩
    exact key F (mem_biUnion.2 ⟨t, ht, mem_powersetCard.2 ⟨hFt, h3⟩⟩) x hx hxF
  exact ⟨by decide +kernel, fun F x v hx hne => absurd (key' F x hx).1 hne,
    fun F x hx _ => (key' F x hx).2⟩

/-- The two points of this sphere cannot both point to the vertex `1`. -/
theorem not_isTransverseOrientation_returning {c : Finset (Fin 4) × ℤ → Fin 4}
    (h0 : c ({0, 1}, 0) = 1) (h1 : c ({0, 1}, 1) = 1) : ¬ IsTransverseOrientation returning c :=
  fun h => by
    have hp : returning.partner {0, 1, 2} ({0, 1}, 0) = ({0, 1}, 1) := by decide +kernel
    have := h.returning {0, 1, 2} ({0, 1}, 0) ⟨⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp, by decide⟩,
      rfl, by decide +kernel, by decide⟩ (by rw [hp])
    rw [hp, h0, h1] at this
    exact this rfl

/-- The link of the vertex `0` cannot point to `0` on one edge and away from it on another edge of
the same triangle. -/
theorem not_isTransverseOrientation_links {c : Finset (Fin 4) × ℤ → Fin 4}
    (h0 : c ({0, 1}, 0) = 0) (h1 : c ({0, 2}, 0) = 2) : ¬ IsTransverseOrientation links c :=
  fun h => by
    have hp : links.partner {0, 1, 2} ({0, 1}, 0) = ({0, 2}, 0) := by decide +kernel
    have := (h.corner {0, 1, 2} ({0, 1}, 0) 0 ⟨⟨⟨0, by simp⟩, {0, 1, 2, 3}, by simp, by decide⟩,
      rfl, by decide +kernel, by decide⟩ (by rw [hp]; decide) (by simp) (by rw [hp]; simp)).1 h0
    rw [hp, h1] at this
    exact absurd this (by decide)

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- A normal pattern all of whose points lie on edges with exactly one end in a set `H` of vertices
separates `H` from the other vertices, and it is transversely oriented by pointing to `H`. -/
theorem isTransverseOrientation_of_separating {P : ArcPattern K} (hP : P.IsNormal) {H : Set V}
    {c : Finset V × ℤ → V} (hc : ∀ x ∈ P.points, c x ∈ x.1 ∧ ∀ v ∈ x.1, v ∈ H ↔ v = c x) :
    IsTransverseOrientation P c := by
  refine ⟨fun x hx => (hc x hx).1, fun F x v hx _ hv hv' => ?_,
    fun F x hx h => absurd h (hP F x hx)⟩
  rw [eq_comm, ← (hc x hx.2.2.1).2 v hv, eq_comm,
    ← (hc _ (P.partner_mem F x hx).2.2.1).2 v hv']

/-- The opposite directions form a transverse orientation too. -/
theorem IsTransverseOrientation.opposite {P : ArcPattern K} {c d : Finset V × ℤ → V}
    (h : IsTransverseOrientation P c) (hd : ∀ x ∈ P.points, d x ∈ x.1 ∧ d x ≠ c x) :
    IsTransverseOrientation P d := by
  have two : ∀ x ∈ P.points, ∀ v ∈ x.1, v = d x ↔ v ≠ c x := by
    intro x hx v hv
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (P.edge_mem x hx).2
    have hc := h.mem x hx
    obtain ⟨hdm, hdc⟩ := hd x hx
    rw [he] at hc hdm hv
    simp only [mem_insert, mem_singleton] at hc hdm hv
    grind
  refine ⟨fun x hx => (hd x hx).1, fun F x v hx hne hv hv' => ?_, fun F x hx he => ?_⟩
  · rw [eq_comm, two x hx.2.2.1 v hv, eq_comm, two _ (P.partner_mem F x hx).2.2.1 v hv', ne_comm,
      Ne, h.corner F x v hx hne hv hv', ne_comm]
  · have hx' := (P.partner_mem F x hx).2.2.1
    have h1 := (two x hx.2.2.1 (d (P.partner F x)) (he ▸ (hd _ hx').1)).1
    intro hdd
    refine h1 hdd ?_
    have h2 := (two _ hx' (c x) (he ▸ h.mem x hx.2.2.1)).2 (h.returning F x hx he).symm
    exact h2.symm

/-- Two transverse orientations that agree at one end of an arc agree at the other end. -/
theorem IsTransverseOrientation.eq_partner {P : ArcPattern K} {c d : Finset V × ℤ → V}
    (h : IsTransverseOrientation P c) (h' : IsTransverseOrientation P d) {F : Finset V}
    {x : Finset V × ℤ} (hx : IsRimPoint K P.points F x) (hcd : c x = d x) :
    c (P.partner F x) = d (P.partner F x) := by
  have hy := P.partner_mem F x hx
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (P.edge_mem _ hy.2.2.1).2
  have hc := h.mem _ hy.2.2.1
  have hd := h'.mem _ hy.2.2.1
  by_cases hs : (P.partner F x).1 = x.1
  · have h1 := h.returning F x hx hs
    have h2 := h'.returning F x hx hs
    have h3 := h.mem x hx.2.2.1
    rw [← hs, he] at h3
    rw [he] at hc hd
    simp only [mem_insert, mem_singleton] at hc hd h3
    grind
  · obtain ⟨v, hv⟩ : (x.1 ∩ (P.partner F x).1).Nonempty := by
      rw [← card_pos]
      have h1 := card_union_add_card_inter x.1 (P.partner F x).1
      have h2 := card_le_card (union_subset hx.2.2.2 hy.2.2.2)
      rw [hx.2.1] at h2
      rw [(P.edge_mem x hx.2.2.1).2, (P.edge_mem _ hy.2.2.1).2] at h1
      omega
    obtain ⟨hv, hv'⟩ := mem_inter.1 hv
    have h1 := h.corner F x v hx hs hv hv'
    have h2 := h'.corner F x v hx hs hv hv'
    rw [he] at hc hd hv'
    simp only [mem_insert, mem_singleton] at hc hd hv'
    grind

/-- The Möbius band with five triangles. -/
abbrev moebius : Finset (Finset (Fin 5)) :=
  {{0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {0, 3, 4}, {0, 1, 4}}

/-- The core of the Möbius band: it crosses each of the five inner edges once. -/
def core : ArcPattern (complexOf (moebius : Set (Finset (Fin 5)))) :=
  patternOf moebius {({0, 1}, 0), ({1, 2}, 0), ({2, 3}, 0), ({3, 4}, 0), ({0, 4}, 0)}
    [({0, 1, 2}, ({0, 1}, 0), ({1, 2}, 0)), ({1, 2, 3}, ({1, 2}, 0), ({2, 3}, 0)),
      ({2, 3, 4}, ({2, 3}, 0), ({3, 4}, 0)), ({0, 3, 4}, ({3, 4}, 0), ({0, 4}, 0)),
      ({0, 1, 4}, ({0, 4}, 0), ({0, 1}, 0))]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The core of a Möbius band is one-sided: it has no transverse orientation. -/
theorem not_isTransverseOrientation_core (c : Finset (Fin 5) × ℤ → Fin 5) :
    ¬ IsTransverseOrientation core c := by
  intro h
  have key : ∀ F ∈ moebius, ∀ x ∈ core.points, ∀ v, x.1 ⊆ F → (core.partner F x).1 ≠ x.1 →
      v ∈ x.1 → v ∈ (core.partner F x).1 → (c x = v ↔ c (core.partner F x) = v) :=
    fun F hF x hx v hxF => h.corner F x v
      ⟨⟨(by decide : ∀ F ∈ moebius, F.Nonempty) F hF, F, hF, Subset.refl _⟩,
        (by decide : ∀ F ∈ moebius, F.card = 3) F hF, hx, hxF⟩
  have h01 := h.mem ({0, 1}, 0) (by decide +kernel)
  have h12 := h.mem ({1, 2}, 0) (by decide +kernel)
  have h23 := h.mem ({2, 3}, 0) (by decide +kernel)
  have h34 := h.mem ({3, 4}, 0) (by decide +kernel)
  have h04 := h.mem ({0, 4}, 0) (by decide +kernel)
  have k1 := key {0, 1, 2} (by decide) ({0, 1}, 0) (by decide +kernel) 1 (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)
  have k2 := key {1, 2, 3} (by decide) ({1, 2}, 0) (by decide +kernel) 2 (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)
  have k3 := key {2, 3, 4} (by decide) ({2, 3}, 0) (by decide +kernel) 3 (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)
  have k4 := key {0, 3, 4} (by decide) ({3, 4}, 0) (by decide +kernel) 4 (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)
  have k5 := key {0, 1, 4} (by decide) ({0, 4}, 0) (by decide +kernel) 0 (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [show core.partner {0, 1, 2} ({0, 1}, 0) = ({1, 2}, 0) by decide +kernel] at k1
  rw [show core.partner {1, 2, 3} ({1, 2}, 0) = ({2, 3}, 0) by decide +kernel] at k2
  rw [show core.partner {2, 3, 4} ({2, 3}, 0) = ({3, 4}, 0) by decide +kernel] at k3
  rw [show core.partner {0, 3, 4} ({3, 4}, 0) = ({0, 4}, 0) by decide +kernel] at k4
  rw [show core.partner {0, 1, 4} ({0, 4}, 0) = ({0, 1}, 0) by decide +kernel] at k5
  simp only [mem_insert, mem_singleton] at h01 h12 h23 h34 h04
  grind

end Published2.NormalSurface.TransverseOrientationTest
