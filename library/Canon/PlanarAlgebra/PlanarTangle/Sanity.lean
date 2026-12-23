/-
Tests for planar tangles without labels.
-/
import Canon.PlanarAlgebra.PlanarTangle
import Canon.PlanarAlgebra.LabelledTangles
import Canon.PlanarAlgebra.Operations.Sanity
import Canon.PlanarAlgebra.Tangle.Sanity
import Canon.Lemmas.PlanarAlgebra.Relabel

/-!
# Tests for planar tangles

The tests check `PlanarAlgebraB.PlanarTangle k` against the planar `k`-tangles of the source.

* The tangles with `k = 0` are the positive networks: the closed tangles with unshaded unbounded
  region.
* Planar tangles are the labelled tangles for sets of labels with one element, as well as the
  labelled tangles with their labels forgotten.
* Examples: the straight string, the source's tangle with two boxes on a string, the tangles
  `E i`, the zigzag, which is isotopic to the straight string.
* The region around the corner `(0,0)` is positively oriented, and a `k`-tangle has `k` end
  points on each of the two edges.
-/

namespace PlanarAlgebraB

namespace PlanarTangleSanity

/-! ### Planar tangles -/

/-- There is a planar tangle with one end point on each edge: the straight string. -/
theorem nonempty_one : Nonempty (PlanarTangle 1) :=
  ⟨1⟩

/-- The planar tangles without end points are the positive planar networks of the source: the
closed tangles without labels, with either orientation of the unbounded region, whose unbounded
region is positively oriented (unshaded). -/
theorem exists_equiv_closed_unshaded :
    ∃ e : PlanarTangle 0 ≃ { N : Σ s : Bool, TangleB Unlabelled s 0 0 // N.1 = false },
      ∀ T, (e T).1 = ⟨false, T⟩ := by
  refine ⟨Equiv.ofBijective (fun T => ⟨⟨false, T⟩, rfl⟩) ⟨fun T T' h => ?_, ?_⟩, fun T => rfl⟩
  · exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨s, T⟩, h⟩
    cases (show s = false from h)
    exact ⟨T, rfl⟩

/-- The planar tangles are the labelled planar tangles for sets of labels with one element, whose
boxes carry no information. -/
theorem relabel_bijective {L : ℕ → Type} [∀ j, Unique (L j)] (k : ℕ) :
    Function.Bijective fun T : PlanarTangle k =>
      (T.relabel fun j _ => (default : L j) : LabelledTangle L k) := by
  refine TangleB.relabel_bijective fun j => ⟨fun _ _ _ => rfl, fun b => ?_⟩
  exact ⟨PUnit.unit, Subsingleton.elim _ _⟩

/-- A labelled tangle with its labels forgotten is a planar tangle, and every planar tangle is
obtained so when each size of box has a label. -/
theorem relabel_unit_surjective {L : ℕ → Type} (hL : ∀ j, Nonempty (L j)) (k : ℕ)
    (T : PlanarTangle k) :
    ∃ X : TangleB L false k k, X.relabel (fun _ _ => PUnit.unit) = T := by
  refine ⟨TangleB.relabel (fun j _ => Classical.choice (hL j)) T, ?_⟩
  rw [TangleB.relabel_relabel]
  exact TangleB.relabel_id T

/-- There is a planar tangle with a box. -/
theorem exists_tangle_labels_ne_zero : ∃ T : PlanarTangle 1, T.labels ≠ 0 :=
  ⟨TangleB.box PUnit.unit, Multiset.singleton_ne_zero _⟩

/-- The source's example of a tangle with two boxes of size one, one above the other on a
string, is a planar tangle and is not the tangle with one box. -/
theorem box_mul_box_ne_box :
    (TangleB.box (PUnit.unit : Unlabelled 1) * TangleB.box (PUnit.unit : Unlabelled 1) :
      PlanarTangle 1) ≠ TangleB.box (PUnit.unit : Unlabelled 1) := by
  intro h
  have hl := congrArg (fun T : PlanarTangle 1 => Multiset.card T.labels) h
  exact absurd hl (by decide)

/-- The two boxes on a string are drawn with two slices. -/
theorem box_mul_box
    (h : Valid false 1 [Slice.box 0 (k := 1) (PUnit.unit : Unlabelled 1),
      Slice.box 0 (k := 1) (PUnit.unit : Unlabelled 1)] 1) :
    (TangleB.box (PUnit.unit : Unlabelled 1) * TangleB.box (PUnit.unit : Unlabelled 1) :
      PlanarTangle 1) = TangleB.ofWord _ h :=
  rfl

/-- The tangles `E i`, a cup above a cap, are planar tangles different from the straight
strings. -/
theorem jonesE_ne_one {k i : ℕ} (hi : 1 ≤ i) (hk : i + 1 ≤ k) :
    ∃ T : PlanarTangle k, T = TangleB.jonesE k i ∧ T ≠ 1 :=
  ⟨_, rfl, OperationsSanity.jonesE_ne_one hi hk⟩

/-- A zigzag is isotopic to the straight string. -/
theorem zigzag (h : Valid false 1 [Slice.cap 0, Slice.cup 1] 1) (T : PlanarTangle 1)
    (hT : T = TangleB.ofWord [Slice.cap 0, Slice.cup 1] h) : T = 1 :=
  hT.trans (TangleSanity.zigzag_left h)

/-- The region around the corner `(0,0)` is positively oriented: a box can be put on the string
of a tangle with nothing on its left. -/
theorem valid_box_zero (x : Unlabelled 1) :
    ∃ (T : PlanarTangle 1) (h : Valid false 1 [Slice.box 0 x] 1),
      T = TangleB.ofWord _ h ∧ T.labels = {⟨1, x⟩} :=
  ⟨TangleB.box x, ⟨⟨Nat.le_refl 1, rfl⟩, rfl⟩, rfl, rfl⟩

/-- In a rectangle whose far left region is negatively oriented, no box can be put on the
string with nothing on its left: such pictures are not planar tangles. -/
theorem not_valid_box_zero (x : Unlabelled 1) : ¬ Valid true 1 [Slice.box 0 x] 1 :=
  fun h => absurd h.1.2 (by decide)

/-- A cap alone is not a planar tangle: it has two more end points on its bottom edge than on
its top edge. -/
theorem not_valid_cap (k : ℕ) (T : PlanarTangle k) :
    ¬ ∃ h : Valid false k [Slice.cap 0] k, T = TangleB.ofWord _ h := by
  rintro ⟨h, -⟩
  have h2 : k + 2 = k := h.2
  omega

/-- A planar `k`-tangle has `k` end points on each edge: there is no tangle between one end
point and none. -/
theorem isEmpty_tangle_one_zero : IsEmpty (TangleB Unlabelled false 1 0) :=
  TangleB.isEmpty_of_mod_two_ne false (by decide)

end PlanarTangleSanity

end PlanarAlgebraB
