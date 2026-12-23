/-
The double of a listed complex along its rim.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.EdgeImage
import Canon.Surface.ConjugacyProblem.Proofs.Double.Complex
import Canon.Surface.ConjugacyProblem.Proofs.Double.Program

/-!
# The double of a listed complex

The faces of a listed complex and those of them that lie in a rim edge (all of them when there is
none) form the two families of the double.

* `listedFamily`, `sharedFamily`, `faceSpace_listed`: the families and their spaces.
* `sideEmb`: the copies of the space of the list in the double.
* `sideEmb_combination`: on a chain of faces a copy is linear.

This file contains lemmas and auxiliary definitions only.
-/

open AbstractSimplicialComplex Manifold3 PLEncoding Canon Set

namespace NormalSurfaces.Conjugacy

variable (c : ℕ × List (List ℕ))

/-- The nonempty sets of labels of one listed simplex. -/
def listedFamily : PreAbstractSimplicialComplex (Fin (c.1 + 1)) where
  faces := {s | s.Nonempty ∧ ∃ m ∈ c.2, ∀ x ∈ s, (x : ℕ) ∈ m}
  isRelLowerSet_faces := fun {_} ⟨hs, m, hm, h⟩ =>
    ⟨hs, fun _ hts ht => ⟨ht, m, hm, fun x hx => h x (hts hx)⟩⟩

/-- The faces in a rim edge, and all faces when there is no rim edge. -/
def sharedFamily : PreAbstractSimplicialComplex (Fin (c.1 + 1)) where
  faces := {s | s ∈ (listedFamily c).faces ∧
    (rimPairs c = [] ∨ ∃ p ∈ rimPairs c, ∀ x ∈ s, (x : ℕ) = p.1 ∨ (x : ℕ) = p.2)}
  isRelLowerSet_faces := fun {_} ⟨hs, h⟩ => ⟨hs.1, fun _ hts ht =>
    ⟨((listedFamily c).isRelLowerSet_faces hs).2 hts ht,
      h.imp id fun ⟨p, hp, hx⟩ => ⟨p, hp, fun x hx' => hx x (hts hx')⟩⟩⟩

/-- The space of the double of the list. -/
abbrev ListedDouble : Type := DoubleSpace (listedFamily c) (sharedFamily c)

/-- A vertex of the double of the list. -/
abbrev ListedVertex : Type := DoubleVertex (listedFamily c) (sharedFamily c)

theorem faceSpace_listed : faceSpace (listedFamily c) = tetrahedraSpace c := by
  ext x
  simp only [faceSpace, mem_iUnion, mem_tetrahedraSpace]
  constructor
  · rintro ⟨s, ⟨-, m, hm, hs⟩, hx⟩
    exact ⟨m, hm, hx.1, fun i hi => hx.2 i fun h => hi (hs i h)⟩
  · rintro ⟨m, hm, hx, h0⟩
    classical
    refine ⟨Finset.univ.filter fun i : Fin (c.1 + 1) => (i : ℕ) ∈ m, ⟨?_, m, hm,
      fun i hi => (Finset.mem_filter.1 hi).2⟩, hx, fun i hi => h0 i (by simpa using hi)⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.2.trans_ne one_ne_zero)
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by_contra fun h => hi (h0 i h)⟩⟩

/-- The space of the list as the space of its family. -/
def listedHomeomorph : tetrahedraSpace c ≃ₜ faceSpace (listedFamily c) :=
  Homeomorph.setCongr (faceSpace_listed c).symm

/-- The copy `k` of the space of the list. -/
noncomputable def sideEmb (k : Bool) : C(tetrahedraSpace c, ListedDouble c) :=
  (doubleEmb (listedFamily c) (sharedFamily c) k).comp (listedHomeomorph c)

variable {c}

theorem sideEmb_eq_iff {k l : Bool} {x y : tetrahedraSpace c} :
    sideEmb c k x = sideEmb c l y ↔
      x = y ∧ (k = l ∨ x.1 ∈ faceSpace (sharedFamily c)) := by
  refine (doubleEmb_eq_iff (x := listedHomeomorph c x) (y := listedHomeomorph c y)).trans ?_
  simp [listedHomeomorph, Homeomorph.setCongr, Subtype.ext_iff]

theorem sideEmb_surjective (y : ListedDouble c) : ∃ k x, sideEmb c k x = y := by
  obtain ⟨k, x, rfl⟩ := doubleEmb_surjective y
  exact ⟨k, (listedHomeomorph c).symm x, by simp [sideEmb]⟩

theorem mem_faceLabels {m : List ℕ} {a : ℕ} : a ∈ faceLabels c m ↔ a ≤ c.1 ∧ a ∈ m := by
  simp [faceLabels, hasLabel]

theorem inCommonFace_iff {a b : ℕ} :
    inCommonFace c a b = true ↔ a ≤ c.1 ∧ b ≤ c.1 ∧ ∃ m ∈ c.2, a ∈ m ∧ b ∈ m := by
  simp only [inCommonFace, hasLabel, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    exists_eq_right, mem_faceLabels]
  exact ⟨fun ⟨m, hm, ⟨ha, ha'⟩, hb, hb'⟩ => ⟨ha, hb, m, hm, ha', hb'⟩,
    fun ⟨ha, hb, m, hm, ha', hb'⟩ => ⟨m, hm, ⟨ha, ha'⟩, hb, hb'⟩⟩

theorem isShared_iff {a b : ℕ} : isShared c a b = true ↔
    rimPairs c = [] ∨ ∃ p ∈ rimPairs c, (a = p.1 ∨ a = p.2) ∧ (b = p.1 ∨ b = p.2) := by
  simp [isShared]

/-- Labels in a shared face are shared. -/
theorem isShared_of_mem {s : Finset (Fin (c.1 + 1))} (hs : s ∈ (sharedFamily c).faces)
    {x y : Fin (c.1 + 1)} (hx : x ∈ s) (hy : y ∈ s) : isShared c x y = true :=
  isShared_iff.2 (hs.2.imp id fun ⟨p, hp, h⟩ => ⟨p, hp, h x hx, h y hy⟩)

/-- An edge whose segment is shared is a shared face. -/
theorem mem_sharedFamily_of_isShared {a b : ℕ} (ha : a ≤ c.1) (hb : b ≤ c.1)
    (hf : inCommonFace c a b = true) (h : isShared c a b = true) :
    ({⟨a, Nat.lt_succ_of_le ha⟩, ⟨b, Nat.lt_succ_of_le hb⟩} : Finset (Fin (c.1 + 1))) ∈
      (sharedFamily c).faces := by
  obtain ⟨-, -, m, hm, ham, hbm⟩ := inCommonFace_iff.1 hf
  refine ⟨⟨Finset.insert_nonempty _ _, m, hm, fun x hx => ?_⟩,
    (isShared_iff.1 h).imp id fun ⟨p, hp, hpa, hpb⟩ => ⟨p, hp, fun x hx => ?_⟩⟩ <;>
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

/-- On a chain of faces on the side `k` the copy `k` is linear: the point with given weights at
the barycentres goes to the point with these weights at the vertices. -/
theorem sideEmb_combination (k : Bool) (x : tetrahedraSpace c) (y : ListedVertex c → ℝ)
    (hy : y ∈ (doubleComplex (listedFamily c) (sharedFamily c)).stdRealization)
    (hside : ∀ v, y v ≠ 0 → OnSide _ _ k v)
    (hx : (x : Fin (c.1 + 1) → ℝ) = foldCoord (listedFamily c) (sharedFamily c) y) :
    sideEmb c k x = ⟨y, hy⟩ := by
  have h : (⟨y, hy⟩ : ListedDouble c) ∈ doubleSide _ _ k := hside
  rw [← doubleEmb_doubleFold h]
  exact congrArg (doubleEmb _ _ k)
    (Subtype.ext hx : listedHomeomorph c x = doubleFold _ _ ⟨y, hy⟩)

end NormalSurfaces.Conjugacy
