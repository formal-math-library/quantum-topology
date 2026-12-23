/-
Tests of `CombinatorialTriangulation.CutSurface` and `CombinatorialTriangulation.gluedSidePairs`,
the triangle decomposition of an ideally triangulated surface, the ideal triangulations of a punctured surface, `PuncturedSurface.IdealTriangulation`, and of its interior edges,
`CombinatorialTriangulation.IsInteriorEdge` and
`CombinatorialTriangulation.IdealRealization.interiorEdges`.
-/
import Canon.Skein.Surface.Triangulation.Ideal
import Canon.Skein.Triangulation.Realization.Sanity
import Canon.Lemmas.Skein.Teichmuller.TorusTriangulation
import Canon.Lemmas.Skein.Teichmuller.TetrahedronTriangulation
import Canon.Lemmas.Skein.Teichmuller.IdealCorners

/-!
# Tests of the triangle decomposition

Cutting an ideally triangulated surface along its edges gives a disjoint union of ideal triangles,
one for each face, and a family of pairs of sides of these triangles; the surface is recovered by
gluing the two sides of each pair.

## The pairs of sides

* `IdealTriangulationSanity.not_isDiag_of_mem_gluedSidePairs`,
  `IdealTriangulationSanity.eq_of_mem_gluedSidePairs`: the pairs have two elements and are
  pairwise disjoint.
* `IdealTriangulationSanity.exists_mem_gluedSidePairs_iff`: a side lies in a pair exactly when its
  edge is interior.
* `IdealTriangulationSanity.gluedSidePairs_folded`: a pair may lie in one triangle.
* `IdealTriangulationSanity.gluedSidePairs_twoFaces`: two triangles with a common side.
* `IdealTriangulationSanity.gluedSidePairs_disjointTriangles`: no pairs on a disjoint union.

## The interior edges

* `IdealTriangulationSanity.isInteriorEdge_iff_exists_ne`: an edge is interior exactly when two
  different sides lie along it.
* `IdealTriangulationSanity.not_isInteriorEdge_iff_existsUnique`: the other edges, those of the
  boundary, are a side of one triangle, once.
* `IdealTriangulationSanity.isInteriorEdge_folded`,
  `IdealTriangulationSanity.isInteriorEdge_twoFaces`,
  `IdealTriangulationSanity.not_isInteriorEdge_disjointTriangles`: the interior edges of the
  folded triangle, of the square with a diagonal and of a disjoint union of triangles.

## The ideal triangles

* `IdealTriangulationSanity.cutSurface_ext`, `IdealTriangulationSanity.cutSurface_ne_vertex`,
  `IdealTriangulationSanity.exists_cutSurface`: a point is a face with a point of the triangle,
  and over each face lies the triangle without its three vertices.
* `IdealTriangulationSanity.exists_cutSurface_triangleEdge`: the open sides belong to it.
* `IdealTriangulationSanity.cutPoint_ne_vertex`,
  `IdealTriangulationSanity.existsUnique_cutPoint_eq`,
  `IdealTriangulationSanity.exists_cutPoint_eq_triangleEdge`: the same read through the face
  `cutFace` and the place `cutPoint` of a point.

## Recovering the surface

* `IdealTriangulationSanity.idealRealization_apply_eq_iff`: on an ideally triangulated surface two
  points of the triangles give the same point exactly when the gluing of the pairs identifies them.
* `IdealTriangulationSanity.exists_isQuotientMap_cutSurface`: the glued surface exists.
* `IdealTriangulationSanity.idealRealization_apply_eq_iff_of_pos`: points inside a triangle are
  glued to nothing.
* `IdealTriangulationSanity.idealRealization_injective`: without pairs nothing is glued.

## The interior edges in the surface

* `IdealTriangulationSanity.mem_interiorEdges_iff_exists_ne`: the interior edges are the part of
  the surface over which two different points of the triangles lie.
* `IdealTriangulationSanity.apply_notMem_interiorEdges_of_pos`,
  `IdealTriangulationSanity.interiorEdges_nonempty`: the inside of a triangle lies off them, and
  an interior edge gives points of them.
* `IdealTriangulationSanity.interiorEdges_twoFaces`,
  `IdealTriangulationSanity.interiorEdges_folded`,
  `IdealTriangulationSanity.interiorEdges_disjointTriangles`: the diagonal of the square, the fold
  of the folded triangle, and nothing on a disjoint union of triangles.

## Split surfaces and corner arcs

* `IdealTriangulationSanity.splitRealization_inl_injective`: splitting along the edges separates the
  triangles.
* `IdealTriangulationSanity.triangleEdge_mem_idealTriangleCornerArc_iff`: an arc that cuts off a
  corner ends at the middles of the two sides at this corner.
-/

namespace IdealTriangulationSanity

open CombinatorialTriangulation Set unitInterval

section Pairs

variable (Δ : CombinatorialTriangulation)

/-- An edge is carried by at most two sides. -/
theorem eq_of_side_eq {p q r : Δ.Face × Fin 3} (hq : Δ.side p.1 p.2 = Δ.side q.1 q.2)
    (hr : Δ.side p.1 p.2 = Δ.side r.1 r.2) (hpq : p ≠ q) (hpr : p ≠ r) : q = r := by
  classical
  by_contra hqr
  have hc := Δ.card_side (Δ.side p.1 p.2)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  have hsub : ({p, q, r} : Finset (Δ.Face × Fin 3)) ⊆
      Finset.univ.filter (fun x => Δ.side x.1 x.2 = Δ.side p.1 p.2) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl | rfl
    · exact ⟨Finset.mem_univ _, rfl⟩
    · exact ⟨Finset.mem_univ _, hq.symm⟩
    · exact ⟨Finset.mem_univ _, hr.symm⟩
  have h3 : ({p, q, r} : Finset (Δ.Face × Fin 3)).card = 3 :=
    Finset.card_eq_three.2 ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  have h := Finset.card_le_card hsub
  rw [h3] at h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
  omega

/-- A pair through a side consists of that side and another one with the same edge. -/
theorem exists_eq_mk_of_mem {s : Sym2 (Δ.Face × Fin 3)} (hs : s ∈ Δ.gluedSidePairs)
    {p : Δ.Face × Fin 3} (hp : p ∈ s) :
    ∃ q, s = s(p, q) ∧ p ≠ q ∧ Δ.side p.1 p.2 = Δ.side q.1 q.2 := by
  obtain ⟨a, b, rfl, hab, h⟩ := hs
  rcases Sym2.mem_iff.1 hp with rfl | rfl
  · exact ⟨b, rfl, hab, h⟩
  · exact ⟨a, Sym2.eq_swap, hab.symm, h.symm⟩

/-- Every pair consists of two different sides. -/
theorem not_isDiag_of_mem_gluedSidePairs {s : Sym2 (Δ.Face × Fin 3)}
    (hs : s ∈ Δ.gluedSidePairs) : ¬ s.IsDiag := by
  obtain ⟨a, b, rfl, hab, -⟩ := hs
  exact fun h => hab (Sym2.mk_isDiag_iff.1 h)

/-- The pairs are pairwise disjoint: a side lies in at most one of them. -/
theorem eq_of_mem_gluedSidePairs {s t : Sym2 (Δ.Face × Fin 3)} (hs : s ∈ Δ.gluedSidePairs)
    (ht : t ∈ Δ.gluedSidePairs) {p : Δ.Face × Fin 3} (hps : p ∈ s) (hpt : p ∈ t) : s = t := by
  obtain ⟨q, rfl, hq, hsq⟩ := exists_eq_mk_of_mem Δ hs hps
  obtain ⟨r, rfl, hr, hsr⟩ := exists_eq_mk_of_mem Δ ht hpt
  rw [eq_of_side_eq Δ hsq hsr hq hr]

/-- A side lies in a pair exactly when its edge is an interior edge, one with two sides; the
sides of the boundary edges are left unglued. -/
theorem exists_mem_gluedSidePairs_iff (p : Δ.Face × Fin 3) :
    (∃ s ∈ Δ.gluedSidePairs, p ∈ s) ↔ Δ.IsInteriorEdge (Δ.side p.1 p.2) := by
  classical
  unfold CombinatorialTriangulation.IsInteriorEdge
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  constructor
  · rintro ⟨s, hs, hp⟩
    obtain ⟨q, -, hq, hsq⟩ := exists_eq_mk_of_mem Δ hs hp
    have hc := Δ.card_side (Δ.side p.1 p.2)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    have hsub : ({p, q} : Finset (Δ.Face × Fin 3)) ⊆
        Finset.univ.filter (fun x => Δ.side x.1 x.2 = Δ.side p.1 p.2) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨Finset.mem_univ _, rfl⟩
      · exact ⟨Finset.mem_univ _, hsq.symm⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_pair hq] at h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    omega
  · intro h
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h
    have hm : ∀ x, x ∈ ({a, b} : Finset (Δ.Face × Fin 3)) ↔
        Δ.side x.1 x.2 = Δ.side p.1 p.2 := fun x => by
      rw [← he, Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ _)
    have ha := (hm a).1 (Finset.mem_insert_self a _)
    have hb := (hm b).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hp := (hm p).2 rfl
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨s(p, b), ⟨p, b, rfl, hab, hb.symm⟩, Sym2.mem_mk_left _ _⟩
    · exact ⟨s(p, a), ⟨p, a, rfl, hab.symm, ha.symm⟩, Sym2.mem_mk_left _ _⟩

end Pairs

section Examples

/-- A triangle folded onto itself: its sides `0` and `1` carry one edge, its side `2` another. -/
abbrev folded : CombinatorialTriangulation where
  Edge := Fin 2
  Face := Unit
  side _ := ![0, 0, 1]
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- Two triangles glued along their sides `2`: a square with a diagonal. -/
abbrev twoFaces : CombinatorialTriangulation where
  Edge := Fin 5
  Face := Fin 2
  side := ![![0, 1, 2], ![3, 4, 2]]
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The two sides of a pair may lie in one triangle: the folded triangle has the single pair made
of its sides `0` and `1`. -/
theorem gluedSidePairs_folded : folded.gluedSidePairs = {s(((), 0), ((), 1))} := by
  have key : ∀ p q : Unit × Fin 3, p ≠ q →
      (![0, 0, 1] : Fin 3 → Fin 2) p.2 = (![0, 0, 1] : Fin 3 → Fin 2) q.2 →
      s(p, q) = s(((), (0 : Fin 3)), ((), (1 : Fin 3))) := by
    decide
  ext s
  constructor
  · rintro ⟨p, q, rfl, hpq, h⟩
    exact key p q hpq h
  · rintro rfl
    exact ⟨((), 0), ((), 1), rfl, by decide, rfl⟩

/-- Two triangles with a common side have one pair, made of the two sides along it. -/
theorem gluedSidePairs_twoFaces : twoFaces.gluedSidePairs = {s((0, 2), (1, 2))} := by
  have key : ∀ p q : Fin 2 × Fin 3, p ≠ q →
      (![![0, 1, 2], ![3, 4, 2]] : Fin 2 → Fin 3 → Fin 5) p.1 p.2 =
        (![![0, 1, 2], ![3, 4, 2]] : Fin 2 → Fin 3 → Fin 5) q.1 q.2 →
      s(p, q) = s(((0 : Fin 2), (2 : Fin 3)), ((1 : Fin 2), (2 : Fin 3))) := by
    decide
  ext s
  constructor
  · rintro ⟨p, q, rfl, hpq, h⟩
    exact key p q hpq h
  · rintro rfl
    exact ⟨(0, 2), (1, 2), rfl, by decide, rfl⟩

/-- A disjoint union of triangles has no pair. -/
theorem gluedSidePairs_disjointTriangles (Φ : Type) [Fintype Φ] [DecidableEq Φ] :
    (disjointTriangles Φ).gluedSidePairs = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro s ⟨p, q, rfl, hpq, h⟩
  exact hpq h

end Examples

section InteriorEdges

variable (Δ : CombinatorialTriangulation)

/-- An edge is interior exactly when two different sides of the triangles lie along it. -/
theorem isInteriorEdge_iff_exists_ne (e : Δ.Edge) :
    Δ.IsInteriorEdge e ↔
      ∃ p q : Δ.Face × Fin 3, p ≠ q ∧ Δ.side p.1 p.2 = e ∧ Δ.side q.1 q.2 = e := by
  classical
  unfold CombinatorialTriangulation.IsInteriorEdge
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  constructor
  · intro h
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h
    have hm : ∀ x, x ∈ ({a, b} : Finset (Δ.Face × Fin 3)) ↔ Δ.side x.1 x.2 = e := fun x => by
      rw [← he, Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ _)
    exact ⟨a, b, hab, (hm a).1 (Finset.mem_insert_self a _),
      (hm b).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
  · rintro ⟨p, q, hpq, hp, hq⟩
    have hc := Δ.card_side e
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    have hsub : ({p, q} : Finset (Δ.Face × Fin 3)) ⊆
        Finset.univ.filter (fun x => Δ.side x.1 x.2 = e) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨Finset.mem_univ _, hp⟩
      · exact ⟨Finset.mem_univ _, hq⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_pair hpq] at h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    omega

/-- An edge which is not interior, an edge of the boundary, is a side of one triangle only, and
only once. -/
theorem not_isInteriorEdge_iff_existsUnique (e : Δ.Edge) :
    ¬ Δ.IsInteriorEdge e ↔ ∃! p : Δ.Face × Fin 3, Δ.side p.1 p.2 = e := by
  classical
  rw [isInteriorEdge_iff_exists_ne]
  constructor
  · intro h
    have hc := Δ.card_side e
    have hpos : 0 < Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      omega
    obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 hpos).1
    refine ⟨p, hp, fun q hq => ?_⟩
    by_contra hqp
    exact h ⟨q, p, hqp, hq, hp⟩
  · rintro ⟨p, -, hu⟩ ⟨a, b, hab, ha, hb⟩
    exact hab ((hu a ha).trans (hu b hb).symm)

/-- In the folded triangle the edge along which the triangle is folded is interior and the third
edge is not. -/
theorem isInteriorEdge_folded :
    folded.IsInteriorEdge (0 : Fin 2) ∧ ¬ folded.IsInteriorEdge (1 : Fin 2) := by
  unfold CombinatorialTriangulation.IsInteriorEdge
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- In the square with a diagonal the diagonal is the only interior edge. -/
theorem isInteriorEdge_twoFaces (e : Fin 5) : twoFaces.IsInteriorEdge e ↔ e = 2 := by
  unfold CombinatorialTriangulation.IsInteriorEdge
  rw [Nat.card_eq_fintype_card]
  revert e
  decide

/-- A disjoint union of triangles has no interior edge. -/
theorem not_isInteriorEdge_disjointTriangles (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (e : (disjointTriangles Φ).Edge) : ¬ (disjointTriangles Φ).IsInteriorEdge e := by
  rw [isInteriorEdge_iff_exists_ne]
  rintro ⟨p, q, hpq, hp, hq⟩
  exact hpq (hp.trans hq.symm)

end InteriorEdges

section Triangles

variable (Δ : CombinatorialTriangulation)

/-- A point of the triangle with a coordinate `1` is a vertex. -/
theorem eq_single_of_apply_eq_one (y : stdSimplex ℝ (Fin 3)) (j : Fin 3) (h : y.1 j = 1) :
    y.1 = Pi.single j 1 := by
  have h0 := y.2.1
  have h1 := y.2.2
  rw [Fin.sum_univ_three] at h1
  have h00 := h0 0
  have h01 := h0 1
  have h02 := h0 2
  funext k
  fin_cases j <;> fin_cases k <;> simp at h ⊢ <;> linarith

/-- A point of the cut surface is given by its face and its point of the triangle: the triangles
over different faces are disjoint. -/
theorem cutSurface_ext {x y : Δ.CutSurface} (hf : x.1 = y.1) (hp : x.2.1 = y.2.1) : x = y := by
  obtain ⟨f, a⟩ := x
  obtain ⟨g, b⟩ := y
  obtain rfl : f = g := hf
  obtain rfl : a = b := Subtype.ext hp
  rfl

/-- No point of the cut surface is a vertex of a triangle. -/
theorem cutSurface_ne_vertex (x : Δ.CutSurface) (j : Fin 3) : x.2.1.1 ≠ Pi.single j 1 :=
  fun h => x.2.2 j (by rw [h, Pi.single_eq_same])

/-- Over each face the cut surface has every point of the triangle but the three vertices: it is
a disjoint union of ideal triangles. -/
theorem exists_cutSurface (f : Δ.Face) (y : stdSimplex ℝ (Fin 3))
    (hy : ∀ j : Fin 3, y.1 ≠ Pi.single j 1) : ∃ x : Δ.CutSurface, x.1 = f ∧ x.2.1 = y :=
  ⟨⟨f, y, fun j h => hy j (eq_single_of_apply_eq_one y j h)⟩, rfl, rfl⟩

/-- The sides of the triangles, without their ends, lie in the cut surface. -/
theorem exists_cutSurface_triangleEdge (f : Δ.Face) (i : Fin 3) (t : I) (h0 : t ≠ 0)
    (h1 : t ≠ 1) : ∃ x : Δ.CutSurface, x.1 = f ∧ x.2.1 = triangleEdge i t := by
  refine exists_cutSurface Δ f _ fun j h => ?_
  have h0' : (t : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
  have h1' : (t : ℝ) ≠ 1 := fun h => h1 (Subtype.ext h)
  have hne : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have hi : (triangleEdge i t).1 i = 1 - (t : ℝ) := by
    simp [triangleEdge, (hne i).symm]
  have hi1 : (triangleEdge i t).1 (i + 1) = (t : ℝ) := by
    simp [triangleEdge, hne i]
  rw [h] at hi hi1
  simp only [Pi.single_apply] at hi hi1
  by_cases hij : i = j
  · rw [if_neg (by rw [← hij]; exact hne i)] at hi1
    exact h0' hi1.symm
  · rw [if_neg hij] at hi
    exact h1' (by linarith)

/-- The triangle in which a point of the cut surface lies. -/
def cutFace {Δ : CombinatorialTriangulation} (x : Δ.CutSurface) : Δ.Face := x.1

/-- The point of the triangle at which a point of the cut surface lies. -/
def cutPoint {Δ : CombinatorialTriangulation} (x : Δ.CutSurface) : stdSimplex ℝ (Fin 3) := x.2.1

/-- The triangles of the cut surface are ideal: no point of it lies at a vertex of its
triangle. -/
theorem cutPoint_ne_vertex (x : Δ.CutSurface) (j : Fin 3) : (cutPoint x).1 ≠ Pi.single j 1 :=
  cutSurface_ne_vertex Δ x j

/-- Over each face, every point of the triangle other than the three vertices is the place of
exactly one point of the cut surface. -/
theorem existsUnique_cutPoint_eq (f : Δ.Face) (y : stdSimplex ℝ (Fin 3))
    (hy : ∀ j : Fin 3, y.1 ≠ Pi.single j 1) :
    ∃! x : Δ.CutSurface, cutFace x = f ∧ cutPoint x = y := by
  obtain ⟨x, hf, hx⟩ := exists_cutSurface Δ f y hy
  refine ⟨x, ⟨hf, hx⟩, fun z hz => ?_⟩
  exact cutSurface_ext Δ (hz.1.trans hf.symm) (hz.2.trans hx.symm)

/-- The sides of the triangles, without their ends, lie in the cut surface: along them the
triangles are glued. -/
theorem exists_cutPoint_eq_triangleEdge (f : Δ.Face) (i : Fin 3) (t : I) (h0 : t ≠ 0)
    (h1 : t ≠ 1) : ∃ x : Δ.CutSurface, cutFace x = f ∧ cutPoint x = triangleEdge i t :=
  exists_cutSurface_triangleEdge Δ f i t h0 h1

/-- The point `(1 / (n + 2), 1 - 1 / (n + 2), 0)` of the triangle. -/
theorem sidePoint_mem (n : ℕ) :
    (![1 / ((n : ℝ) + 2), 1 - 1 / ((n : ℝ) + 2), 0] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) := by
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h3 : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one h2]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j
    · exact (div_pos one_pos h2).le
    · exact sub_nonneg.2 h3
    · exact le_rfl
  · simp [Fin.sum_univ_three]

/-- Each triangle of the cut surface has infinitely many points: of a triangle only the three
vertices are taken away. -/
theorem infinite_cutSurface (f : Δ.Face) : Infinite Δ.CutSurface := by
  have hv : ∀ n : ℕ, ∀ j : Fin 3, (⟨_, sidePoint_mem n⟩ : stdSimplex ℝ (Fin 3)).1 j ≠ 1 := by
    intro n j
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by linarith)]
      exact h2
    have h4 : 0 < 1 / ((n : ℝ) + 2) := div_pos one_pos (by linarith)
    fin_cases j
    · exact h3.ne
    · show 1 - 1 / ((n : ℝ) + 2) ≠ 1
      intro h
      linarith
    · show (0 : ℝ) ≠ 1
      exact zero_ne_one
  refine Infinite.of_injective (fun n : ℕ => (⟨f, ⟨_, sidePoint_mem n⟩, hv n⟩ : Δ.CutSurface))
    fun n m h => ?_
  have h1 : (⟨_, sidePoint_mem n⟩ : stdSimplex ℝ (Fin 3)) = ⟨_, sidePoint_mem m⟩ :=
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
  have h2 := congrFun (congrArg Subtype.val h1) 0
  have h3 : 1 / ((n : ℝ) + 2) = 1 / ((m : ℝ) + 2) := h2
  have h4 : ((n : ℝ) + 2) = (m : ℝ) + 2 := by
    have := congrArg (fun r : ℝ => 1 / r) h3
    simpa using this
  exact_mod_cast add_right_cancel h4

end Triangles

section Surface

variable (Δ : CombinatorialTriangulation) {X : Type*} [TopologicalSpace X]

/-- The gluing of the two sides of a pair: the point at `t` of one side goes to the point at
`1 - t` of the other. -/
def SideGlue (x y : Δ.CutSurface) : Prop :=
  ∃ i j t, s((x.1, i), (y.1, j)) ∈ Δ.gluedSidePairs ∧ x.2.1 = triangleEdge i t ∧
    y.2.1 = triangleEdge j (σ t)

/-- The gluing of the pairs is the gluing of sides with one edge. -/
theorem sideGlue_iff (x y : Δ.CutSurface) :
    SideGlue Δ x y ↔ ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧
      x.2.1 = triangleEdge i t ∧ y.1 = g ∧ y.2.1 = triangleEdge j (σ t) := by
  constructor
  · rintro ⟨i, j, t, ⟨p, q, hs, hpq, h⟩, hx, hy⟩
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x.1, y.1, i, j, t, hpq, h, rfl, hx, rfl, hy⟩
    · exact ⟨x.1, y.1, i, j, t, hpq.symm, h.symm, rfl, hx, rfl, hy⟩
  · rintro ⟨f, g, i, j, t, hne, h, rfl, hx, rfl, hy⟩
    exact ⟨i, j, t, ⟨_, _, rfl, hne, h⟩, hx, hy⟩

/-- The surface is recovered from the cut surface by gluing the two sides of each pair: for an
ideal triangulation of a space, two points of the triangles have the same image exactly when the
gluing of the pairs identifies them. -/
theorem idealRealization_apply_eq_iff (T : Δ.IdealRealization X) (x y : Δ.CutSurface) :
    T.toFun x = T.toFun y ↔ Relation.EqvGen (SideGlue Δ) x y := by
  rw [T.apply_eq_iff, show SideGlue Δ = _ from funext fun x => funext fun y =>
    propext (sideGlue_iff Δ x y)]

/-- The gluing exists: the cut surface has a quotient in which exactly the two sides of each pair
are identified. -/
theorem exists_isQuotientMap_cutSurface :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (q : C(Δ.CutSurface, Y)), Topology.IsQuotientMap q ∧
      ∀ x y, q x = q y ↔ Relation.EqvGen (SideGlue Δ) x y :=
  ⟨LeadTermSanity.GluedSurface Δ, inferInstance, (LeadTermSanity.gluedRealization Δ).toFun,
    (LeadTermSanity.gluedRealization Δ).isQuotientMap,
    idealRealization_apply_eq_iff Δ (LeadTermSanity.gluedRealization Δ)⟩

/-- Points related by the gluing are equal or both lie on sides. -/
theorem eq_or_of_eqvGen {x y : Δ.CutSurface} (h : Relation.EqvGen (SideGlue Δ) x y) :
    x = y ∨ ((∃ j, x.2.1.1 j = 0) ∧ ∃ j, y.2.1.1 j = 0) := by
  have hz : ∀ (i : Fin 3) (t : I), (triangleEdge i t).1 (i + 2) = 0 := fun i t => by
    simp only [triangleEdge, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    fin_cases i <;> simp
  induction h with
  | rel a b hab =>
    obtain ⟨i, j, t, -, ha, hb⟩ := hab
    exact Or.inr ⟨⟨i + 2, by rw [ha]; exact hz i t⟩, ⟨j + 2, by rw [hb]; exact hz j _⟩⟩
  | refl a => exact Or.inl rfl
  | symm a b _ ih => exact ih.imp Eq.symm And.symm
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨ha, hb⟩
    · exact ih₂
    · rcases ih₂ with rfl | ⟨-, hc⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hc⟩

/-- A point inside a triangle, off its sides, is glued to no other point. -/
theorem idealRealization_apply_eq_iff_of_pos (T : Δ.IdealRealization X) (x y : Δ.CutSurface)
    (hx : ∀ j, x.2.1.1 j ≠ 0) : T.toFun x = T.toFun y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rcases eq_or_of_eqvGen Δ ((idealRealization_apply_eq_iff Δ T x y).1 h) with h | ⟨⟨j, hj⟩, -⟩
  · exact h
  · exact absurd hj (hx j)

/-- Without pairs nothing is glued: the surface is the cut surface itself. -/
theorem idealRealization_injective (T : Δ.IdealRealization X) (h : Δ.gluedSidePairs = ∅) :
    Function.Injective T.toFun := by
  have key : ∀ {x y : Δ.CutSurface}, Relation.EqvGen (SideGlue Δ) x y → x = y := by
    intro x y hr
    induction hr with
    | rel a b hab =>
      obtain ⟨i, j, t, hm, -, -⟩ := hab
      rw [h] at hm
      exact absurd hm (Set.notMem_empty _)
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact fun x y hxy => key ((idealRealization_apply_eq_iff Δ T x y).1 hxy)

end Surface

section InteriorEdgesOfSurface

variable {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]

/-- The three coordinates of the point at `t` of the side `i` of the triangle. -/
theorem triangleEdge_apply (i : Fin 3) (t : I) :
    (triangleEdge i t).1 i = 1 - (t : ℝ) ∧ (triangleEdge i t).1 (i + 1) = (t : ℝ) ∧
      (triangleEdge i t).1 (i + 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [triangleEdge, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    fin_cases i <;> simp

/-- A point of the cut surface on a side is not an end of that side. -/
theorem ne_zero_and_ne_one_of_eq_triangleEdge (x : Δ.CutSurface) {i : Fin 3} {t : I}
    (hx : x.2.1 = triangleEdge i t) : t ≠ 0 ∧ t ≠ 1 := by
  obtain ⟨hi, hi1, -⟩ := triangleEdge_apply i t
  rw [← hx] at hi hi1
  refine ⟨fun h => x.2.2 i ?_, fun h => x.2.2 (i + 1) ?_⟩
  · rw [hi, h]
    simp
  · rw [hi1, h]
    simp

/-- On two different sides of a triangle the point at `t` of one and the point at `1 - t`
of the other are different, the ends apart. -/
theorem triangleEdge_ne_of_ne {i j : Fin 3} (hij : i ≠ j) {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    triangleEdge i t ≠ triangleEdge j (σ t) := by
  have key : ∀ i j : Fin 3, i ≠ j → j + 2 = i ∨ j + 2 = i + 1 := by decide
  intro h
  have h0' : (t : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
  have h1' : (t : ℝ) ≠ 1 := fun h => h1 (Subtype.ext h)
  have hj := (triangleEdge_apply j (σ t)).2.2
  rw [← h] at hj
  obtain ⟨hi, hi1, -⟩ := triangleEdge_apply i t
  rcases key i j hij with e | e
  · rw [e] at hj
    rw [hj] at hi
    exact h1' (by linarith)
  · rw [e] at hj
    rw [hj] at hi1
    exact h0' hi1.symm

/-- A point of the surface lies on the interior edges exactly when it lies on an edge which is
interior. -/
theorem mem_interiorEdges_iff (T : Δ.IdealRealization X) (z : X) :
    z ∈ T.interiorEdges ↔ ∃ e, Δ.IsInteriorEdge e ∧ z ∈ T.edge e := by
  simp only [IdealRealization.interiorEdges, Set.mem_iUnion, exists_prop]

/-- Two points identified by the gluing are equal, or each of them lies on a side which
is glued to another side. -/
theorem eq_or_sideGlue_of_eqvGen {x y : Δ.CutSurface}
    (h : Relation.EqvGen (SideGlue Δ) x y) :
    x = y ∨ ((∃ w, SideGlue Δ x w ∨ SideGlue Δ w x) ∧ ∃ w, SideGlue Δ y w ∨ SideGlue Δ w y) := by
  induction h with
  | rel a b hab => exact Or.inr ⟨⟨b, Or.inl hab⟩, ⟨a, Or.inr hab⟩⟩
  | refl a => exact Or.inl rfl
  | symm a b _ ih => exact ih.imp Eq.symm And.symm
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨ha, hb⟩
    · exact ih₂
    · rcases ih₂ with rfl | ⟨-, hc⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hc⟩

/-- A point of a side which is glued to another side lies over an interior edge. -/
theorem apply_mem_interiorEdges_of_sideGlue (T : Δ.IdealRealization X) {x w : Δ.CutSurface}
    (h : SideGlue Δ x w ∨ SideGlue Δ w x) : T.toFun x ∈ T.interiorEdges := by
  rw [mem_interiorEdges_iff]
  rcases h with h | h
  · obtain ⟨f, g, i, j, t, hne, he, rfl, hx, rfl, -⟩ := (sideGlue_iff Δ x w).1 h
    exact ⟨Δ.side x.1 i,
      (isInteriorEdge_iff_exists_ne Δ _).2 ⟨(x.1, i), (w.1, j), hne, rfl, he.symm⟩,
      LeadTermSanity.apply_mem_edge T x i t hx⟩
  · obtain ⟨f, g, i, j, t, hne, he, rfl, -, rfl, hx⟩ := (sideGlue_iff Δ w x).1 h
    exact ⟨Δ.side x.1 j,
      (isInteriorEdge_iff_exists_ne Δ _).2 ⟨(x.1, j), (w.1, i), hne.symm, rfl, he⟩,
      LeadTermSanity.apply_mem_edge T x j (σ t) hx⟩

/-- The interior edges are the part of the surface over which two different points of the
triangles lie: two sides were glued along each interior edge, and nothing else was glued. -/
theorem mem_interiorEdges_iff_exists_ne (T : Δ.IdealRealization X) (z : X) :
    z ∈ T.interiorEdges ↔ ∃ x y : Δ.CutSurface, x ≠ y ∧ T.toFun x = z ∧ T.toFun y = z := by
  constructor
  · intro hz
    obtain ⟨e, he, x, rfl, i, t, hxe, hx⟩ := (mem_interiorEdges_iff T z).1 hz
    obtain ⟨p, q, hpq, hp, hq⟩ := (isInteriorEdge_iff_exists_ne Δ e).1 he
    obtain ⟨h0, h1⟩ := ne_zero_and_ne_one_of_eq_triangleEdge x hx
    obtain ⟨r, hr, hre⟩ : ∃ r : Δ.Face × Fin 3, (x.1, i) ≠ r ∧ Δ.side r.1 r.2 = e := by
      by_cases h : (x.1, i) = p
      · exact ⟨q, by rw [h]; exact hpq, hq⟩
      · exact ⟨p, h, hp⟩
    have hs0 : σ t ≠ 0 := fun h =>
      h1 (by rw [← unitInterval.symm_symm t, h, unitInterval.symm_zero])
    have hs1 : σ t ≠ 1 := fun h =>
      h0 (by rw [← unitInterval.symm_symm t, h, unitInterval.symm_one])
    obtain ⟨y, hy1, hy⟩ := exists_cutSurface_triangleEdge Δ r.1 r.2 (σ t) hs0 hs1
    refine ⟨x, y, fun hxy => ?_, rfl, ?_⟩
    · have hx1 : x.1 = r.1 := by rw [hxy]; exact hy1
      have hx2 : x.2.1 = triangleEdge r.2 (σ t) := by rw [hxy]; exact hy
      have hi : i ≠ r.2 := fun h => hr (Prod.ext hx1 h)
      exact triangleEdge_ne_of_ne hi h0 h1 (hx.symm.trans hx2)
    · exact (LeadTermSanity.apply_eq_of_side_eq T x y i r.2 t (by rw [hy1]; exact hr)
        (by rw [hy1, hxe, hre]) hx hy).symm
  · rintro ⟨x, y, hxy, rfl, hy⟩
    rcases eq_or_sideGlue_of_eqvGen ((idealRealization_apply_eq_iff Δ T x y).1 hy.symm) with
      h | ⟨⟨w, hw⟩, -⟩
    · exact absurd h hxy
    · exact apply_mem_interiorEdges_of_sideGlue T hw

/-- The points inside the triangles lie off the interior edges. -/
theorem apply_notMem_interiorEdges_of_pos (T : Δ.IdealRealization X) (x : Δ.CutSurface)
    (hx : ∀ j, x.2.1.1 j ≠ 0) : T.toFun x ∉ T.interiorEdges := by
  rw [mem_interiorEdges_iff_exists_ne]
  rintro ⟨a, b, hab, ha, hb⟩
  have h1 := (idealRealization_apply_eq_iff_of_pos Δ T x a hx).1 ha.symm
  have h2 := (idealRealization_apply_eq_iff_of_pos Δ T x b hx).1 hb.symm
  exact hab (h1.symm.trans h2)

/-- An interior edge gives points of the surface: the middle of a side along it lies on the
interior edges. -/
theorem interiorEdges_nonempty (T : Δ.IdealRealization X) {e : Δ.Edge}
    (he : Δ.IsInteriorEdge e) : T.interiorEdges.Nonempty := by
  obtain ⟨p, -, -, hp, -⟩ := (isInteriorEdge_iff_exists_ne Δ e).1 he
  have h0 : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    norm_num at this
  have h1 : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    norm_num at this
  obtain ⟨x, hx1, hx⟩ := exists_cutSurface_triangleEdge Δ p.1 p.2 _ h0 h1
  refine ⟨T.toFun x, (mem_interiorEdges_iff T _).2 ⟨e, he, ?_⟩⟩
  have hm := LeadTermSanity.apply_mem_edge T x p.2 _ hx
  rwa [hx1, hp] at hm

/-- In the square with a diagonal the interior edges are the diagonal. -/
theorem interiorEdges_twoFaces (T : twoFaces.IdealRealization X) :
    T.interiorEdges = T.edge 2 := by
  ext z
  rw [mem_interiorEdges_iff]
  constructor
  · rintro ⟨e, he, hz⟩
    rwa [(isInteriorEdge_twoFaces e).1 he] at hz
  · exact fun hz => ⟨2, (isInteriorEdge_twoFaces 2).2 rfl, hz⟩

/-- In the folded triangle the interior edges are the edge of the fold. -/
theorem interiorEdges_folded (T : folded.IdealRealization X) : T.interiorEdges = T.edge 0 := by
  have key : ∀ e : Fin 2, e = 0 ∨ e = 1 := by decide
  ext z
  rw [mem_interiorEdges_iff]
  constructor
  · rintro ⟨e, he, hz⟩
    rcases key e with rfl | rfl
    · exact hz
    · exact absurd he isInteriorEdge_folded.2
  · exact fun hz => ⟨0, isInteriorEdge_folded.1, hz⟩

/-- A disjoint union of triangles has no interior edges. -/
theorem interiorEdges_disjointTriangles (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (T : (disjointTriangles Φ).IdealRealization X) : T.interiorEdges = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨e, he, -⟩ := (mem_interiorEdges_iff T z).1 hz
  exact not_isInteriorEdge_disjointTriangles Φ e he

end InteriorEdgesOfSurface

section PuncturedSurfaces

open TorusTriangulation
open scoped Manifold

/-- Example: the once-punctured torus has an ideal triangulation. -/
theorem nonempty_idealTriangulation_torus :
    ∃ P : PuncturedSurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      P.punctures = {(1, 1)} ∧ Nonempty P.IdealTriangulation :=
  ⟨torusPunctured, rfl, ⟨torusIdealTriangulation⟩⟩

/-- Example: the once-punctured torus, for which `χ = -1` and `d = 0`, has an ideal triangulation,
with `-3χ + 2d = 3` edges, all interior, and `-2χ + d = 2` faces. -/
theorem exists_idealTriangulation_torus :
    ∃ (P : PuncturedSurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (T : P.IdealTriangulation),
      P.punctures = {(1, 1)} ∧
        Nat.card T.1.Edge = 3 ∧ Nat.card T.1.Face = 2 ∧ ∀ e, T.1.IsInteriorEdge e :=
  ⟨torusPunctured, torusIdealTriangulation, rfl, by simp [torusIdealTriangulation],
    by simp [torusIdealTriangulation], fun (e : Fin 3) =>
      (isInteriorEdge_iff_exists_ne torusΔ e).2 ⟨(0, e), (1, e), by simp, rfl, rfl⟩⟩

/-- In an ideal triangulation of a punctured surface no point of the triangles, the three vertices
taken away, goes to a puncture, and every point that is no puncture is reached: the triangles
cover the surface minus its punctures. -/
theorem idealTriangulation_range {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F]
    {S : PuncturedSurface 𝓝 F} (T : S.IdealTriangulation) :
    Subtype.val '' range T.2.toFun = (↑S.punctures : Set F)ᶜ := by
  rw [T.2.isQuotientMap.surjective.range_eq, image_univ, Subtype.range_coe]
  rfl

/-- The faces of a triangle without its vertices form a connected space. -/
theorem preconnectedSpace_idealTriangle :
    PreconnectedSpace {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} := by
  have hc : Convex ℝ {v : Fin 3 → ℝ | v ∈ stdSimplex ℝ (Fin 3) ∧ ∀ j, v j ≠ 1} := by
    intro v ⟨hv, hv1⟩ w ⟨hw, hw1⟩ a b ha hb hab
    refine ⟨convex_stdSimplex ℝ _ hv hw ha hb hab, fun j => ne_of_lt ?_⟩
    have hvj : v j < 1 := lt_of_le_of_ne (by
      calc v j ≤ ∑ i, v i := Finset.single_le_sum (fun i _ => hv.1 i) (Finset.mem_univ j)
        _ = 1 := hv.2) (hv1 j)
    have hwj : w j < 1 := lt_of_le_of_ne (by
      calc w j ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => hw.1 i) (Finset.mem_univ j)
        _ = 1 := hw.2) (hw1 j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · simp_all
    · calc a * v j + b * w j < a * 1 + b * 1 :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hvj ha')
              (mul_le_mul_of_nonneg_left hwj.le hb)
        _ = 1 := by rw [mul_one, mul_one, hab]
  have := Subtype.preconnectedSpace hc.isPreconnected
  exact DenseRange.preconnectedSpace
    (f := fun v : {v : Fin 3 → ℝ | v ∈ stdSimplex ℝ (Fin 3) ∧ ∀ j, v j ≠ 1} =>
      (⟨⟨v.1, v.2.1⟩, v.2.2⟩ : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}))
    (Function.Surjective.denseRange fun x => ⟨⟨x.1.1, x.1.2, x.2⟩, rfl⟩)
    ((continuous_subtype_val.subtype_mk _).subtype_mk _)

/-- Non-example: two triangles with no sides paired do not triangulate the once-punctured torus,
which is connected. -/
theorem isEmpty_disjointTriangles_torus :
    IsEmpty ((disjointTriangles (Fin 2)).IdealRealization torusPunctured.carrier) := by
  refine ⟨fun T => ?_⟩
  have hinj := idealRealization_injective _ T (gluedSidePairs_disjointTriangles (Fin 2))
  have hsurj := T.isQuotientMap.surjective
  let f₀ : (disjointTriangles (Fin 2)).Face := (0 : Fin 2)
  let f₁ : (disjointTriangles (Fin 2)).Face := (1 : Fin 2)
  let V : Set torusPunctured.carrier := T.toFun '' range (Sigma.mk f₀)
  have hpre : T.toFun ⁻¹' V = range (Sigma.mk f₀) := hinj.preimage_image _
  have hV : IsClopen V := by
    refine ⟨T.isQuotientMap.isClosed_preimage.1 ?_, T.isQuotientMap.isOpen_preimage.1 ?_⟩
    · rw [hpre]
      exact isClosed_range_sigmaMk
    · rw [hpre]
      exact isOpen_range_sigmaMk
  let R := torusRealization
  have hU : IsClopen (R.toFun ⁻¹' V) := hV.preimage R.toFun.continuous
  have := preconnectedSpace_idealTriangle
  have key : ∀ (f : Fin 2) (x y : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}),
      R.toFun ⟨f, x⟩ ∈ V ↔ R.toFun ⟨f, y⟩ ∈ V := fun f x y => by
    rcases isClopen_iff.1 (hU.preimage (continuous_sigmaMk (i := f))) with h | h
    · exact iff_of_false (Set.ext_iff.1 h x).1 (Set.ext_iff.1 h y).1
    · exact iff_of_true ((Set.ext_iff.1 h x).2 trivial) ((Set.ext_iff.1 h y).2 trivial)
  let t : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have hm : ∀ s : I, (s : ℝ) = 1 / 2 → ∀ j, (triangleEdge 0 s).1 j ≠ 1 := fun s hs j => by
    fin_cases j <;> simp [triangleEdge, hs]
  let p : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} := ⟨triangleEdge 0 t, hm t rfl⟩
  let q : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
    ⟨triangleEdge 0 (σ t), hm _ (show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num)⟩
  have hglue : R.toFun ⟨0, p⟩ = R.toFun ⟨1, q⟩ := (R.apply_eq_iff _ _).2
    (.rel _ _ ⟨0, 1, 0, 0, t, fun e => zero_ne_one (congrArg Prod.fst e), rfl, rfl, rfl, rfl,
      rfl⟩)
  have all : ∀ z, z ∈ V ↔ R.toFun ⟨0, p⟩ ∈ V := fun z => by
    obtain ⟨⟨f, x⟩, rfl⟩ := R.isQuotientMap.surjective z
    fin_cases f
    · exact key 0 x p
    · rw [hglue]; exact key 1 x q
  have h0 : T.toFun ⟨f₀, p⟩ ∈ V := mem_image_of_mem _ (mem_range_self p)
  obtain ⟨w, ⟨w', rfl⟩, hxe⟩ := (all (T.toFun ⟨f₁, p⟩)).2 ((all _).1 h0)
  exact zero_ne_one (α := Fin 2) (congrArg Sigma.fst (hinj hxe))

section Tetrahedron

open scoped Manifold

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- Example: the sphere less four points is cut by the tetrahedron into four triangles along six
arcs, every arc between two different triangles; here `χ = 2 - 4 = -2` and `d = 0`, so
`n = -3χ + 2d = 6` and `m = -2χ + d = 4`. -/
theorem exists_idealTriangulation_fourPuncturedSphere :
    ∃ (P : PuncturedSurface (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (T : P.IdealTriangulation), P.punctures.card = 4 ∧
        (Nat.card T.1.Edge : ℤ) = -3 * (2 - 4) + 2 * 0 ∧
        (Nat.card T.1.Face : ℤ) = -2 * (2 - 4) + 0 ∧
        (∀ e, T.1.IsInteriorEdge e) ∧
        ∀ f i g j, T.1.side f i = T.1.side g j → f = g → i = j := by
  refine ⟨_, TetrahedronTriangulation.tetraIdealTriangulation,
    TetrahedronTriangulation.card_punctures, ?_, ?_, ?_, ?_⟩
  · change ((Nat.card (Fin 6) : ℕ) : ℤ) = _
    simp
  · change ((Nat.card (Fin 4) : ℕ) : ℤ) = _
    simp
  · intro (e : Fin 6)
    change TetrahedronTriangulation.tetraΔ.IsInteriorEdge e
    rw [IsInteriorEdge, Nat.card_eq_fintype_card]
    revert e
    decide
  · change ∀ (f : Fin 4) (i : Fin 3) (g : Fin 4) (j : Fin 3),
      TetrahedronTriangulation.tetraΔ.side f i = TetrahedronTriangulation.tetraΔ.side g j →
        f = g → i = j
    decide

end Tetrahedron

section General

variable {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} [TopologicalSpace F] [ChartedSpace H F]
  {S : PuncturedSurface 𝓝 F}

/-- The counts: every triangle has three sides, an interior edge takes two of them and a boundary
edge one, so `3 m + (boundary edges) = 2 n`, as `n = -3χ + 2d`, `m = -2χ + d` require. -/
theorem three_mul_card_face_add (T : S.IdealTriangulation) :
    3 * Nat.card T.1.Face + Nat.card {e // ¬ T.1.IsInteriorEdge e} = 2 * Nat.card T.1.Edge := by
  classical
  obtain ⟨Δ, -⟩ := T
  have hc : ∀ e, (Finset.univ.filter fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e).card +
      (if ¬ Δ.IsInteriorEdge e then 1 else 0) = 2 := by
    intro e
    have h := Δ.card_side e
    have hd : Δ.IsInteriorEdge e ↔
        Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2 := Iff.rfl
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> simp [hd, h]
  have hsum := Finset.sum_congr rfl fun e (_ : e ∈ (Finset.univ : Finset Δ.Edge)) => hc e
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
    ← Finset.card_filter, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin] at hsum
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [smul_eq_mul] at hsum
  omega

/-- The source's surfaces are connected: on them the triangles are linked by their glued sides, so
that a set of faces closed under crossing glued sides is empty or everything. -/
theorem faces_linked (T : S.IdealTriangulation) [PreconnectedSpace S.carrier]
    (P : T.1.Face → Prop) (hP : ∀ f i g j, T.1.side f i = T.1.side g j → P f → P g)
    {f₀ : T.1.Face} (h₀ : P f₀) (g : T.1.Face) : P g := by
  obtain ⟨Δ, R⟩ := T
  have key : ∀ a b : Δ.CutSurface, Relation.EqvGen (SideGlue Δ) a b → (P a.1 ↔ P b.1) := by
    intro a b h
    induction h with
    | rel a b hab =>
      obtain ⟨i, j, t, hm, -, -⟩ := hab
      obtain ⟨p, q, hs, -, he⟩ := hm
      rcases Sym2.eq_iff.1 hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst ha hb
        exact ⟨hP _ _ _ _ he, hP _ _ _ _ he.symm⟩
      · subst ha hb
        exact ⟨hP _ _ _ _ he.symm, hP _ _ _ _ he⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  let A : Set Δ.CutSurface := {a | P a.1}
  have hpre : R.toFun ⁻¹' (R.toFun '' A) = A := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro b ⟨a, ha, h⟩
    exact (key a b ((idealRealization_apply_eq_iff Δ R a b).1 h)).1 ha
  have hA : IsClopen A := by
    refine ⟨?_, ?_⟩
    · refine isClosed_sigma_iff.2 fun f => ?_
      by_cases hf : P f <;> simp [A, hf]
    · refine isOpen_sigma_iff.2 fun f => ?_
      by_cases hf : P f <;> simp [A, hf]
  have hU : IsClopen (R.toFun '' A) :=
    ⟨R.isQuotientMap.isClosed_preimage.1 (hpre.symm ▸ hA.1),
      R.isQuotientMap.isOpen_preimage.1 (hpre.symm ▸ hA.2)⟩
  let c : ∀ f : Δ.Face, Δ.CutSurface := fun f =>
    ⟨f, ⟨⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩⟩
  have hne : (R.toFun '' A).Nonempty := ⟨_, mem_image_of_mem _ (show c f₀ ∈ A from h₀)⟩
  have hall := hU.eq_univ hne
  have hg : c g ∈ R.toFun ⁻¹' (R.toFun '' A) := by rw [hall]; trivial
  rw [hpre] at hg
  exact hg

/-- The vertices are punctures: where points inside a triangle tend to one of its corners, their
images cluster at punctures only. -/
theorem mem_punctures_of_tendsto_corner (T : S.IdealTriangulation) (f : T.1.Face) (j : Fin 3)
    (u : ℕ → {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1})
    (hu : ∀ n k, (u n).1.1 k ≠ 0)
    (hlim : Filter.Tendsto (fun n => (u n).1.1 j) Filter.atTop (nhds 1)) (z : F)
    (hz : MapClusterPt z Filter.atTop fun n => (T.2.toFun ⟨f, u n⟩ : F)) :
    z ∈ S.punctures := by
  by_contra hzP
  refine T.2.not_mapClusterPt_of_tendsto_corner f j u hu hlim ⟨z, hzP⟩ ?_
  rw [mapClusterPt_iff_frequently] at hz ⊢
  intro s hs
  rw [nhds_induced, Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  exact (hz t ht).mono fun n hn => hts hn

end General

end PuncturedSurfaces

section Closed

open scoped Manifold

/-- A non-empty compact space has no ideal triangulation: the triangles lose their vertices, so
the corners escape. -/
theorem isEmpty_idealRealization_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (Δ : CombinatorialTriangulation) : IsEmpty (Δ.IdealRealization X) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨⟨f, -⟩, -⟩ := T.isQuotientMap.surjective (Classical.arbitrary X)
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
  have ha : ∀ n, 0 < a n ∧ a n ≤ 1 / 4 := fun n =>
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])⟩
  let u : ℕ → {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} := fun n =>
    ⟨⟨![1 - 2 * a n, a n, a n], fun i => by fin_cases i <;> simp <;> linarith [ha n],
      by simp [Fin.sum_univ_three]; ring⟩,
      fun i => by fin_cases i <;> simp <;> linarith [ha n]⟩
  have hu : ∀ n k, (u n).1.1 k ≠ 0 := fun n k => by
    fin_cases k <;> simp [u] <;> linarith [ha n]
  have h0 : Filter.Tendsto a Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => (ha n).1.le) (fun n => one_div_le_one_div_of_le (by positivity)
      (by linarith)) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Filter.Tendsto (fun n => (u n).1.1 0) Filter.atTop (nhds 1) := by
    simpa [u] using tendsto_const_nhds.sub (h0.const_mul 2)
  obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace
    (Filter.atTop.map fun n => T.toFun ⟨f, u n⟩)
  exact T.not_mapClusterPt_of_tendsto_corner f 0 u hu hlim z hz

/-- The source's `p ≥ 1` is forced: a non-empty surface without punctures has no ideal
triangulation. -/
theorem isEmpty_idealTriangulation_of_punctures_eq_empty {E H F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} [TopologicalSpace F]
    [ChartedSpace H F] [Nonempty F] (S : PuncturedSurface 𝓝 F) (h : S.punctures = ∅) :
    IsEmpty S.IdealTriangulation := by
  have hu : S.carrier = univ := by simp [PuncturedSurface.carrier, h]
  have := S.compactSpace
  have : CompactSpace S.carrier := isCompact_iff_compactSpace.1 (hu ▸ isCompact_univ)
  have : Nonempty S.carrier := ⟨⟨Classical.arbitrary F, by rw [hu]; trivial⟩⟩
  exact ⟨fun T => (isEmpty_idealRealization_of_compactSpace T.1).false T.2⟩

/-- Non-example: the closed torus, without punctures, has no ideal triangulation, although it is
a punctured surface in the wide sense. -/
theorem exists_isEmpty_idealTriangulation_torus :
    ∃ P : PuncturedSurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      P.punctures = ∅ ∧ IsEmpty P.IdealTriangulation :=
  ⟨⟨∅, fun x hx => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx,
    TorusTriangulation.torusPunctured.finrank_eq, inferInstance, inferInstance⟩, rfl,
    isEmpty_idealTriangulation_of_punctures_eq_empty _ rfl⟩

end Closed

section SplitSurface

/-- The arc across a triangle that cuts off the corner opposite to the side `i` ends at the middles of
the two other sides and does not meet the side `i`. -/
theorem triangleEdge_mem_idealTriangleCornerArc_iff (i j : Fin 3) (t : I) :
    triangleEdge j t ∈ idealTriangleCornerArc i ↔ j ≠ i ∧ (t : ℝ) = 1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := triangleEdge_apply j t
  have key : ∀ i j : Fin 3, j = i ∨ j ≠ i ∧ i + 2 = j + 1 ∨ j ≠ i ∧ i + 2 = j := by decide
  change (triangleEdge j t).1 (i + 2) = 1 / 2 ↔ _
  rcases key i j with rfl | ⟨hne, h⟩ | ⟨hne, h⟩
  · rw [h2]
    simp
  · rw [h, h1]
    simp [hne]
  · rw [h, h0]
    constructor
    · exact fun h => ⟨hne, by linarith⟩
    · rintro ⟨-, h⟩
      rw [h]
      norm_num

/-- Away from its ends the boundary of the bigon is passed through once. -/
theorem bigonSideArc_injective {k l : Fin 2} {s t : I} (hs : s ≠ 0) (hs' : s ≠ 1) (ht : t ≠ 0)
    (ht' : t ≠ 1) (h : bigonSideArc k s = bigonSideArc l t) : k = l ∧ s = t := by
  have hI {u : I} (h0 : u ≠ 0) (h1 : u ≠ 1) : 0 < (u : ℝ) ∧ (u : ℝ) < 1 :=
    ⟨lt_of_le_of_ne u.2.1 fun h => h0 (Subtype.ext h.symm),
      lt_of_le_of_ne u.2.2 fun h => h1 (Subtype.ext h)⟩
  obtain ⟨hs, hs'⟩ := hI hs hs'
  obtain ⟨ht, ht'⟩ := hI ht ht'
  have hsin {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [bigonSideArc, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
  have hcos {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
      (h : Real.cos (Real.pi * a) = Real.cos (Real.pi * b)) : a = b := by
    have := Real.injOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ h
    exact mul_left_cancel₀ Real.pi_ne_zero this
  have h1 := hsin hs hs'
  have h2 := hsin ht ht'
  fin_cases k <;> fin_cases l <;>
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, mul_add, mul_one, Real.sin_add_pi,
      Real.cos_add_pi] at hre him
  · exact ⟨rfl, Subtype.ext (hcos hs hs' ht ht' hre)⟩
  · linarith
  · linarith
  · exact ⟨rfl, Subtype.ext (hcos hs hs' ht ht' (neg_injective hre))⟩

variable {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]

/-- Splitting a surface along the edges separates the triangles: between two sides with one edge lies
a bigon, and no two points of the triangles are the same point of the surface. -/
theorem splitRealization_inl_injective (R : Δ.SplitRealization X) :
    Function.Injective fun x : Δ.CutSurface => R.toFun (.inl x) := by
  let r : Δ.CutSurface ⊕ (Σ _ : Δ.Edge, Surface.idealBigon 1 (-1)) →
      Δ.CutSurface ⊕ (Σ _ : Δ.Edge, Surface.idealBigon 1 (-1)) → Prop := fun x y =>
    ∃ f i t p, ∃ q : Surface.idealBigon 1 (-1), x = .inl ⟨f, p⟩ ∧ p.1 = triangleEdge i t ∧
      y = .inr ⟨Δ.side f i, q⟩ ∧ (q : ℂ) = bigonSideArc (R.slot f i) (σ t)
  have hσ {t : I} (h : t ≠ 0 ∧ t ≠ 1) : σ t ≠ 0 ∧ σ t ≠ 1 :=
    ⟨fun e => h.2 (by simpa using congrArg σ e), fun e => h.1 (by simpa using congrArg σ e)⟩
  have hinj {x y z} (h : r x z) (h' : r y z) : x = y := by
    obtain ⟨f, i, t, p, q, rfl, hp, rfl, hq⟩ := h
    obtain ⟨g, j, s, p', q', rfl, hp', he, hq'⟩ := h'
    have ht := hσ (ne_zero_and_ne_one_of_eq_triangleEdge (Δ := Δ) ⟨f, p⟩ hp)
    have hs := hσ (ne_zero_and_ne_one_of_eq_triangleEdge (Δ := Δ) ⟨g, p'⟩ hp')
    obtain ⟨he, hqq⟩ := Sigma.mk.inj (Sum.inr.inj he)
    obtain ⟨hk, hts⟩ := bigonSideArc_injective ht.1 ht.2 hs.1 hs.2
      (hq.symm.trans ((congrArg Subtype.val (eq_of_heq hqq)).trans hq'))
    obtain ⟨rfl, rfl⟩ := R.slot_injective f i g j he hk
    obtain rfl : t = s := by simpa using congrArg σ hts
    rw [Subtype.ext (hp.trans hp'.symm)]
  have hfun {x y z} (h : r x y) (h' : r x z) : y = z := by
    obtain ⟨f, i, t, p, q, rfl, hp, rfl, hq⟩ := h
    obtain ⟨g, j, s, p', q', he, hp', rfl, hq'⟩ := h'
    obtain ⟨rfl, hpp⟩ := Sigma.mk.inj (Sum.inl.inj he)
    obtain rfl := eq_of_heq hpp
    have ht := ne_zero_and_ne_one_of_eq_triangleEdge (Δ := Δ) ⟨f, p⟩ hp
    have e := hp.symm.trans hp'
    obtain ⟨rfl, rfl⟩ : i = j ∧ t = s := by
      have h0 := triangleEdge_apply i t
      have h1 := triangleEdge_apply j s
      rw [← e] at h1
      have ht0 : (t : ℝ) ≠ 0 := fun h => ht.1 (Subtype.ext h)
      have ht1 : (t : ℝ) ≠ 1 := fun h => ht.2 (Subtype.ext h)
      have key : ∀ i j : Fin 3, j = i ∨ j + 2 = i ∨ j + 2 = i + 1 := by decide
      rcases key i j with rfl | h | h
      · exact ⟨rfl, Subtype.ext (h0.2.1.symm.trans h1.2.1)⟩
      · exact absurd (h0.1.symm.trans (h ▸ h1.2.2)) (sub_ne_zero.2 ht1.symm)
      · exact absurd (h0.2.1.symm.trans (h ▸ h1.2.2)) ht0
    rw [Subtype.ext (hq.trans hq'.symm)]
  have hlr {x y z} (h : r x y) (h' : r y z) : False := by
    obtain ⟨f, i, t, p, q, rfl, hp, rfl, hq⟩ := h
    obtain ⟨g, j, s, p', q', he, hp', rfl, hq'⟩ := h'
    cases he
  have key {x y} (h : Relation.EqvGen r x y) : x = y ∨ r x y ∨ r y x := by
    induction h with
    | rel x y h => exact .inr (.inl h)
    | refl x => exact .inl rfl
    | symm x y _ ih => exact ih.elim (fun h => .inl h.symm) fun h => .inr h.symm
    | trans x y z _ _ ih ih' =>
      obtain rfl | h | h := ih
      · exact ih'
      · obtain rfl | h' | h' := ih'
        · exact .inr (.inl h)
        · exact (hlr h h').elim
        · exact .inl (hinj h h')
      · obtain rfl | h' | h' := ih'
        · exact .inr (.inr h)
        · exact .inl (hfun h h')
        · exact (hlr h' h).elim
  intro x y h
  obtain h | h | h := key ((R.apply_eq_iff _ _).1 h)
  · exact Sum.inl.inj h
  · obtain ⟨_, _, _, _, _, _, _, h, _⟩ := h
    cases h
  · obtain ⟨_, _, _, _, _, _, _, h, _⟩ := h
    cases h

end SplitSurface

end IdealTriangulationSanity
