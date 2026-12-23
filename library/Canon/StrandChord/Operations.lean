/-
Stacking and liftings of chord diagrams on strands.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Multiset.MapFold
import Canon.Lemmas.StrandChord.Raw
import Canon.StrandChord.Diagram

/-!
# Operations on chord diagrams on strands

* `Diagram.stack D E` puts `D` on top of `E`;
* `Diagram.lifts f D` lists the liftings of `D` along a map of strands.
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The diagram of a valid raw chord set: its heights are renumbered `0, 1, 2, …` on each
strand, in their order.  A raw chord set that is not valid gives the diagram without chords. -/
def ofRaw (T : Finset (Sym2 (ι × ℕ))) : Diagram ι :=
  if h : Raw.IsValid T then
    { chords := Raw.normalize T
      not_isDiag := Raw.normalize_not_isDiag h
      disjoint := Raw.normalize_disjoint_toFinset h
      lower := Raw.normalize_lower_toFinset T }
  else
    { chords := ∅
      not_isDiag := by simp
      disjoint := by simp
      lower := by simp }

/-- The diagram without chords. -/
instance instOne : One (Diagram ι) :=
  ⟨ofRaw ∅⟩

/-- The number of chord end points of a diagram on the strand `i`. -/
def count (D : Diagram ι) (i : ι) : ℕ :=
  ((Raw.points D.chords).filter (fun x => x.1 = i)).card

/-- `stack D E` is the diagram with `D` on top of `E`: the chords of `E`, and the chords of `D`
with each end point raised by the number of end points of `E` on its strand.

See more: cdm-vassiliev-book p.158; cdm-vassiliev-book p.28
Convention: the first factor is on top, as in the product `T₁ · T₂` of tangles that induces this product; strands are oriented upwards; heights of a diagram are `0, 1, 2, …` on each strand, so the chord set formed here is valid and the default of `ofRaw` is not reached. -/
def stack (D E : Diagram ι) : Diagram ι :=
  ofRaw (E.chords ∪ D.chords.image (Sym2.map (fun x => (x.1, x.2 + E.count x.1))))

/-- The product of diagrams is stacking, the first factor on top. -/
instance instMul : Mul (Diagram ι) :=
  ⟨stack⟩

/-- The diagram with one chord, which joins the strands `i` and `j`; for `i = j` both end points
lie on the strand `i`. -/
def chord (i j : ι) : Diagram ι :=
  ofRaw {s((i, 0), (j, 1))}

/-- The chords on the strands `κ` that lie over a chord of `T`, the strand `a` lying over the
strand `j` when `f a = some j`; heights are kept. -/
def chordsOver [Fintype κ] (f : κ → Option ι) (T : Finset (Sym2 (ι × ℕ))) :
    Finset (Sym2 (κ × ℕ)) :=
  ((Finset.univ ×ˢ Finset.univ ×ˢ Raw.points T ×ˢ Raw.points T).filter
    (fun q : κ × κ × (ι × ℕ) × (ι × ℕ) =>
      f (q.1) = some q.2.2.1.1 ∧ f (q.2.1) = some q.2.2.2.1 ∧ s(q.2.2.1, q.2.2.2) ∈ T)).image
    (fun q => s((q.1, q.2.2.1.2), (q.2.1, q.2.2.2.2)))

/-- The sets of chords on the strands `κ` that lie over the raw chord set `T`: the projection
`(a, h) ↦ (f a, h)` maps such a set one-to-one onto `T`. -/
def rawLifts [Fintype κ] (f : κ → Option ι) (T : Finset (Sym2 (ι × ℕ))) :
    Finset (Finset (Sym2 (κ × ℕ))) :=
  (chordsOver f (T)).powerset.filter (fun S =>
    S.card = T.card ∧
      S.image (Sym2.map (Prod.map f id)) = T.image (Sym2.map (Prod.map some id)))

/-- The liftings of a diagram `D` along `f : κ → Option ι`, as a multiset of diagrams on the
strands `κ`.  A lifting moves every end point on a strand `j` to a strand `a` with `f a = some j`,
keeping the order of the end points that come to one strand; it is a set of chords over the
chords of `D` that the projection `(a, h) ↦ (f a, h)` maps one-to-one onto the chords of `D`.
Strands `a` with `f a = none` get no end point.

See more: cdm-vassiliev-book p.273
Convention: `f` is any map of strands into `Option ι`: a strand over `none` gets no end point, and a diagram with an end point on a strand without a copy has no lifting; the multiset lists the terms of the sum of the source, with repetitions; the default of `ofRaw` is not reached. -/
def lifts [Fintype κ] (f : κ → Option ι) (D : Diagram ι) : Multiset (Diagram κ) :=
  (rawLifts f (D.chords)).val.map ofRaw

end Diagram

end StrandChord
