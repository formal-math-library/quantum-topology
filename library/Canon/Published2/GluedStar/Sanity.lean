import Canon.Lemmas.Links2.GluedTetrahedra.OpenStar
import Canon.Lemmas.TuraevViro.EdgewiseGluing
import Canon.Published2.GluedStar

/-!
# Tests for the open star of a vertex

The open star of a vertex is an open neighbourhood of it and contains no other vertex. It is the
whole space if there is no other vertex. In the doubled tetrahedron the star of a vertex consists of
the points outside the opposite face. An ideal vertex has no star.
-/

namespace Published2.GluedStar.Sanity

open TuraevViro hiding truncatedTetrahedron
open GluedTetrahedra

section General

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (p : M)

/-- Property: the star of a vertex is an open neighbourhood of it, and the star of a point that is
no vertex is empty. -/
theorem openStar_mem_nhds_or_eq_empty :
    (corners T p).Nonempty ∧ openStar T p ∈ nhds p ∨ corners T p = ∅ ∧ openStar T p = ∅ := by
  rcases (corners T p).eq_empty_or_nonempty with h | ⟨⟨t, a⟩, h⟩
  · refine .inr ⟨h, Set.eq_empty_of_forall_notMem ?_⟩
    rintro x ⟨t, s, ⟨a, -, ha⟩, -⟩
    exact h.le ha
  · refine .inl ⟨⟨_, h⟩, (isOpen_openStar T p).mem_nhds ?_⟩
    obtain ⟨x, hx, hp⟩ := id h
    have : T.tetrahedronMap t x ∈ openStar T p :=
      (tetrahedronMap_mem_openStar_iff T p).2 ⟨a, h, by rw [hx, Pi.single_eq_same]; exact one_pos⟩
    rwa [hp] at this

/-- Property: the star of a vertex contains no other vertex. -/
theorem eq_of_mem_openStar {q : M} (hq : (corners T q).Nonempty) (h : q ∈ openStar T p) :
    q = p := by
  obtain ⟨⟨t, a⟩, x, hx, rfl⟩ := hq
  obtain ⟨b, ⟨y, hy, rfl⟩, hb⟩ := (tetrahedronMap_mem_openStar_iff T p).1 h
  have hab : b = a := by
    by_contra hne
    rw [hx, Pi.single_eq_of_ne hne] at hb
    exact lt_irrefl _ hb
  exact congrArg _ (Subtype.ext (by rw [hx, hy, hab]))

/-- Property: if all vertices lie at one point, its star is the whole space. -/
theorem openStar_eq_univ (h : ∀ t a, (t, a) ∈ corners T p) : openStar T p = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨⟨t, y⟩, hy⟩ := Quot.exists_rep (T.homeo.symm x)
  obtain rfl : T.tetrahedronMap t y = x := (congrArg T.homeo hy).trans (T.homeo.apply_symm_apply x)
  refine (tetrahedronMap_mem_openStar_iff T p).2 ?_
  by_contra! hy
  have := Finset.sum_nonpos fun a (_ : a ∈ Finset.univ) => hy a (h t a)
  linarith [y.2.1.2]

/-- Property: the interior of an edge, a face or a tetrahedron lies in the star exactly when the
simplex has a vertex at the point. -/
theorem interior_subset_openStar_iff {t : T.Tet} {s : Finset (Fin 4)} (hs : s.Nontrivial) :
    (∀ y : TuraevViro.truncatedTetrahedron (T.ideal t), (∀ a, 0 < (y : Fin 4 → ℝ) a ↔ a ∈ s) →
      T.tetrahedronMap t y ∈ openStar T p) ↔ ∃ a ∈ s, (t, a) ∈ corners T p :=
  GluedStar.interior_subset_openStar_iff T p hs

end General

section Examples

/-- **Values**: in the doubled tetrahedron the star of the first vertex consists of the points
outside the face opposite to it. -/
theorem mem_openStar_doubledTetrahedron (t : Bool)
    (y : TuraevViro.truncatedTetrahedron fun _ => False) :
    (doubledTetrahedron fun _ => False).tetrahedronMap t y ∈
        openStar (doubledTetrahedron fun _ => False)
          ((doubledTetrahedron fun _ => False).tetrahedronMap false
            ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, fun _ h => h.elim⟩) ↔
      0 < (y : Fin 4 → ℝ) 0 := by
  refine (tetrahedronMap_mem_openStar_iff _ _).trans ⟨?_, fun h => ⟨0, ?_, h⟩⟩
  · rintro ⟨a, ⟨x, hx, h⟩, ha⟩
    have h : (Pi.single a 1 : Fin 4 → ℝ) = Pi.single 0 1 :=
      hx.symm.trans (coords_eq_of_pointOf_eq (fun _ => rfl) h)
    obtain rfl : a = 0 := by
      by_contra hne
      have := congrFun h a
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      exact one_ne_zero this
    exact ha
  · have h : (false, 0) ∈ corners (doubledTetrahedron fun _ => False)
        ((doubledTetrahedron fun _ => False).tetrahedronMap false
          ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, fun _ h => h.elim⟩) := ⟨_, rfl, rfl⟩
    cases t
    · exact h
    · exact (corners_perm (doubledTetrahedron fun _ => False) _ (1 : Fin 4) (a := 0)
        (by decide)).2 h

/-- **Values**: in the rotated tetrahedron all four vertices lie at one point, whose star is the
whole space. -/
theorem openStar_rotatedTetrahedron :
    openStar rotatedTetrahedron (rotatedTetrahedron.tetrahedronMap ()
      ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, fun _ h => h.elim⟩) = Set.univ := by
  refine openStar_eq_univ _ _ fun t a => ?_
  have h (a : Fin 4) (ha : a ≠ 0) := corners_perm rotatedTetrahedron
    (rotatedTetrahedron.tetrahedronMap ()
      ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, fun _ h => h.elim⟩) (0 : Fin 2) ha
  have h3 := (h 3 (by decide)).1 ⟨_, rfl, rfl⟩
  have h2 := (h 2 (by decide)).1 h3
  have h1 := (h 1 (by decide)).1 h2
  fin_cases a
  exacts [⟨_, rfl, rfl⟩, h1, h2, h3]

/-- An ideal vertex has no star: if all vertices are ideal, every star is empty. -/
theorem openStar_ideal (p) : openStar (doubledTetrahedron fun _ => True) p = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, ⟨_, _, h⟩, _⟩ => not_ideal_of_mem _ _ h trivial

end Examples

end Published2.GluedStar.Sanity
