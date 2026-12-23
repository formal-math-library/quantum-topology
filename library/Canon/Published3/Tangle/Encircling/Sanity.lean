import Canon.Lemmas.Links3.Tangle.BundleCrossing
import Canon.Lemmas.Links3.Tangle.IsotopyWrithe
import Canon.Published3.Tangle.Encircling
import Canon.Published3.Tangle.Writhe

/-!
# Tests for a circle round a bundle of strands

* The circle round a single strand is written out; the circle round no strand is a minimum and a
  maximum.
* The linking number of the circle with an upward strand, half the sum of the signs of the
  crossings, is `1` or `-1`, so that the circle cannot be moved off the bundle.
* Every diagram slides through the circle.
-/

namespace Published3.EncirclingSanity

open Diagram.Layered Piece SlicedTangle SlicedWord

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The circle round one strand. -/
theorem encircling_one (over : Bool) (a : TangleEnd I) (i : I) :
    (encircling over [a] i : SlicedTangle bot top _ _).1 =
      [([a], cup (i, true), []), ([], cross a (i, true) over, [(i, false)]),
        ([], cross (i, true) a over, [(i, false)]), ([a], cap (i, false), [])] :=
  rfl

/-- The circle round no strand. -/
theorem encircling_nil (over : Bool) (i : I) :
    (encircling over [] i : SlicedTangle bot top _ _).1 =
      [([], cup (i, true), []), ([], cap (i, false), [])] :=
  rfl

/-- The linking number of the circle with an upward strand, half the writhe, is `1` or `-1`. -/
theorem writhe_encircling_one (over : Bool) (j i : I) :
    (encircling over [(j, true)] i : SlicedTangle bot top _ _).writhe = if over then 2 else -2 := by
  cases over <;> rfl

/-- The circle cannot be moved off the strand: its diagram is not isotopic to that of the strand and
a circle beside it. -/
theorem not_isotopic_encircling [IsEmpty K] (over : Bool) (j i : I) :
    ¬ (encircling over [(j, true)] i : SlicedTangle bot top _ _).Isotopic
      ⟨[([(j, true)], cup (i, true), []), ([(j, true)], cap (i, false), [])], rfl, rfl, rfl⟩ := by
  intro h
  have h1 : (if over then (2 : ℤ) else -2) = 0 :=
    (writhe_encircling_one over j i).symm.trans h.writhe_eq
  cases over <;> simp at h1

/-- Every diagram slides through the circle. -/
theorem isotopic_comp_encircling (over : Bool) (i : I) {s s' : List (TangleEnd I)}
    (T : SlicedTangle bot top s s') :
    (T.comp (encircling over s' i)).Isotopic ((encircling over s i).comp T) := by
  have hI := IsotopyMove.interchange (bot := bot) (top := top)
  have hcup : IsPath TangleEnd.flip bot top [] [([], cup (i, true), [])] [(i, true), (i, false)] :=
    ⟨rfl, rfl⟩
  have hcap : IsPath TangleEnd.flip bot top [(i, true), (i, false)] [([], cap (i, false), [])] [] :=
    ⟨rfl, rfl⟩
  have h1 := WordEquivalent.interchange hI T.2 hcup
  have h2 := (wordEquivalent_crossingWord_left over [(i, true)] T.2).whisker [] [(i, false)]
  have h3 := (wordEquivalent_crossingWord_right over [(i, true)] T.2).whisker [] [(i, false)]
  have h4 := WordEquivalent.interchange hI T.2 hcap
  have hc := isPath_whisker s [] hcup
  have hX := isPath_whisker [] [(i, false)]
    (isPath_crossingWord (bot := bot) (top := top) over s [(i, true)])
  have hY := isPath_whisker [] [(i, false)]
    (isPath_crossingWord (bot := bot) (top := top) over [(i, true)] s)
  have hX' := isPath_whisker [] [(i, false)]
    (isPath_crossingWord (bot := bot) (top := top) over s' [(i, true)])
  have hY' := isPath_whisker [] [(i, false)]
    (isPath_crossingWord (bot := bot) (top := top) over [(i, true)] s')
  have hc' := isPath_whisker s' [] hcap
  simp only [List.map_append, List.map_cons, List.map_nil, map_whisker_map_whisker, map_whisker_nil,
    Layer.whisker, List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
    at h1 h2 h3 h4 hc hX hY hX' hY' hc'
  have k1 := h1.append ((WordEquivalent.refl hX').append ((WordEquivalent.refl hY').append
    (.refl hc')))
  have k2 := (WordEquivalent.refl hc).append (h2.append ((WordEquivalent.refl hY').append
    (.refl hc')))
  have k3 := (WordEquivalent.refl hc).append ((WordEquivalent.refl hX).append (h3.append
    (.refl hc')))
  have k4 := (WordEquivalent.refl hc).append ((WordEquivalent.refl hX).append
    ((WordEquivalent.refl hY).append h4))
  simp only [List.append_assoc, List.cons_append, List.nil_append] at k1 k2 k3 k4
  have k := ((k1.trans k2).trans k3).trans k4
  have e : ∀ x : List (TangleEnd I), encirclingWord (K := K) over x i =
      (x, cup (i, true), []) :: ((crossingWord over x [(i, true)]).map
        (Layer.whisker [] [(i, false)]) ++ ((crossingWord over [(i, true)] x).map
          (Layer.whisker [] [(i, false)]) ++ [(x, cap (i, false), [])])) := fun x => by
    simp [encirclingWord]
  have k' : WordEquivalent (IsotopyMove bot top) bot top s (T.1 ++ encirclingWord over s' i)
      (encirclingWord over s i ++ T.1) s' := by
    simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using k
  exact k'.2.2

end Published3.EncirclingSanity
