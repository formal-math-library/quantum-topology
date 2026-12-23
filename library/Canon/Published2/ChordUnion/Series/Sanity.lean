/-
Tests for the disjoint union of formal series of chord diagrams.
-/
import Canon.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Published2.ChordUnion.Diagram.Sanity
import Canon.Published2.ChordUnion.Series
import Canon.Published2.ChordUnion.Space.Sanity

/-!
# Tests for the disjoint union of series of chord diagrams

* The union extends that of chord diagrams: two series with one term each give a series with one
  term, the union of the two.
* Values: for series that begin with circles without chords, the terms of equal degree are added.
* The series of the diagram without circles is a unit.
* A connected sum with a circle of the first series can be taken before or after the union, as for
  the Kontsevich integral of a split link with an element joined to one component.
* The projection to unframed chord diagrams respects the union.
-/

namespace Published2.ChordUnion.SeriesSanity

open ChordDiagram

open DiagramSanity (diagram_noCircle)

open SpaceSanity (toReduced_union union_connectedSum_left)

variable {a b : ℕ} {R : Type*} [CommRing R]

/-! ### Framed chord diagrams -/

/-- Property. The part of the union with `n` chords collects the unions of the parts with `p` and
with `q` chords, where `p + q = n`. -/
theorem unionSeries_term (x : Space.Completed R a) (y : Space.Completed R b) (n : ℕ) :
    (unionSeries R a b x y).term n =
      ∑ p ∈ Finset.antidiagonal n, union R a b (x.term p.1) (y.term p.2) :=
  rfl

/-- Value. Two series with one term each: their union has one term, the union of the two terms. -/
theorem unionSeries_of_single {m n : ℕ} (x : Space.Completed R a) (y : Space.Completed R b)
    (hx : ∀ d ≠ m, x.term d = 0) (hy : ∀ d ≠ n, y.term d = 0) (d : ℕ) :
    (unionSeries R a b x y).term d =
      if d = m + n then union R a b (x.term m) (y.term n) else 0 := by
  have h : ∀ p ∈ Finset.antidiagonal d, p ≠ (m, n) →
      union R a b (x.term p.1) (y.term p.2) = 0 := fun p _ hp => by
    by_cases h1 : p.1 = m
    · rw [hy p.2 fun h2 => hp (Prod.ext h1 h2), map_zero]
    · rw [hx p.1 h1, LinearMap.map_zero₂]
  rw [unionSeries_term]
  split_ifs with hd
  · exact Finset.sum_eq_single_of_mem (m, n) (Finset.mem_antidiagonal.2 hd.symm) h
  · exact Finset.sum_eq_zero fun p hp => h p hp fun h1 => hd (by
      rw [← Finset.mem_antidiagonal.1 hp, h1])

/-- Value. A series that begins with a circle without chords, followed by a circle with one chord,
next to itself: the part of degree one has the chord on either circle. -/
theorem unionSeries_term_one (x : Space.Completed ℤ 1)
    (h0 : x.term 0 = Space.of ℤ (OnCircles.mk ![[]] (by decide)))
    (h1 : x.term 1 = Space.of ℤ (OnCircles.mk ![[0, 0]] (by decide))) :
    (unionSeries ℤ 1 1 x x).term 1 =
      Space.of ℤ (OnCircles.mk ![[], [0, 0]] (by decide)) +
        Space.of ℤ (OnCircles.mk ![[0, 0], []] (by decide)) := by
  have h (p : ℕ → Space ℤ 1) : ∑ q ∈ Finset.antidiagonal 1, union ℤ 1 1 (p q.1) (p q.2) =
      union ℤ 1 1 (p 0) (p 1) + union ℤ 1 1 (p 1) (p 0) := by
    rw [show Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} from rfl,
      Finset.sum_pair (by decide)]
  rw [unionSeries_term, h, h0, h1, union_of, union_of, diagram_mk, diagram_mk]
  exact congrArg₂ _ (congrArg (Space.of ℤ) (by decide)) (congrArg (Space.of ℤ) (by decide))

/-- Property. The series of the diagram without circles is a unit. -/
theorem unionSeries_noCircle (x : Space.Completed R a) (e : Space.Completed R 0)
    (h0 : e.term 0 = Space.of R (OnCircles.mk (fun _ => []) isCode_empty))
    (h : ∀ d ≠ 0, e.term d = 0) (n : ℕ) : (unionSeries R a 0 x e).term n = x.term n := by
  have h1 (D : OnCircles a) : (union R a 0).flip (Space.of R (OnCircles.mk (fun _ => [])
      isCode_empty)) (Space.of R D) = Space.of R D := by
    rw [LinearMap.flip_apply, union_of, diagram_noCircle]
  have h2 : ∀ p ∈ Finset.antidiagonal n, p ≠ (n, 0) →
      union R a 0 (x.term p.1) (e.term p.2) = 0 := fun p hp hne => by
    rw [h p.2 fun h2 => hne (Prod.ext ?_ h2), map_zero]
    rw [← Finset.mem_antidiagonal.1 hp, h2, add_zero]
  rw [unionSeries_term, Finset.sum_eq_single_of_mem (n, 0) (Finset.mem_antidiagonal.2 (add_zero n))
    h2, h0]
  exact LinearMap.congr_fun (Space.hom_ext (ψ := LinearMap.id) h1) _

/-- Property. A connected sum with a circle of the first series can be taken before or after the
disjoint union. -/
theorem unionSeries_connectedSum_left (i : Fin a) (z : Space.Completed R 1)
    (x : Space.Completed R a) (y : Space.Completed R b) :
    unionSeries R a b (Space.Completed.connectedSum i z x) y =
      Space.Completed.connectedSum (Fin.castAdd b i) z (unionSeries R a b x y) :=
  (GradedBilin.extend_extend_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun z x y => (union_connectedSum_left i z x y).symm) z x y).symm

/-! ### Unframed chord diagrams -/

/-- Property. The part of the union with `n` chords collects the unions of the parts with `p` and
with `q` chords, where `p + q = n`. -/
theorem reducedUnionSeries_term (x : Completed R a) (y : Completed R b) (n : ℕ) :
    (reducedUnionSeries R a b x y).term n =
      ∑ p ∈ Finset.antidiagonal n, reducedUnion R a b (x.term p.1) (y.term p.2) :=
  rfl

/-- Value. A series that begins with a circle without chords, followed by two crossing chords on a
circle, next to itself: the part of degree two has the crossing chords on either circle. -/
theorem reducedUnionSeries_term_two (x : Completed ℤ 1)
    (h0 : x.term 0 = ReducedSpace.of ℤ (OnCircles.mk ![[]] (by decide))) (h1 : x.term 1 = 0)
    (h2 : x.term 2 = ReducedSpace.of ℤ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) :
    (reducedUnionSeries ℤ 1 1 x x).term 2 =
      ReducedSpace.of ℤ (OnCircles.mk ![[], [0, 1, 0, 1]] (by decide)) +
        ReducedSpace.of ℤ (OnCircles.mk ![[0, 1, 0, 1], []] (by decide)) := by
  have h (p : ℕ → ReducedSpace ℤ 1) (h : p 1 = 0) :
      ∑ q ∈ Finset.antidiagonal 2, reducedUnion ℤ 1 1 (p q.1) (p q.2) =
        reducedUnion ℤ 1 1 (p 0) (p 2) + reducedUnion ℤ 1 1 (p 2) (p 0) := by
    rw [show Finset.antidiagonal 2 = {((0 : ℕ), (2 : ℕ)), (1, 1), (2, 0)} from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h,
      map_zero, zero_add]
  rw [reducedUnionSeries_term, h _ h1, h0, h2, reducedUnion_of, reducedUnion_of, diagram_mk,
    diagram_mk]
  exact congrArg₂ _ (congrArg (ReducedSpace.of ℤ) (by decide))
    (congrArg (ReducedSpace.of ℤ) (by decide))

/-- Property. The projection to unframed chord diagrams respects the union of series. -/
theorem toReduced_unionSeries (x : Space.Completed R a) (y : Space.Completed R b) (n : ℕ) :
    (Space.Completed.toReduced R (a + b) (unionSeries R a b x y)).term n =
      (reducedUnionSeries R a b (Space.Completed.toReduced R a x)
        (Space.Completed.toReduced R b y)).term n := by
  rw [reducedUnionSeries_term]
  refine (map_sum (Space.toReduced R (a + b)) (fun p => union R a b (x.term p.1) (y.term p.2))
    (Finset.antidiagonal n)).trans (Finset.sum_congr rfl fun p _ => toReduced_union _ _)

end Published2.ChordUnion.SeriesSanity
