/-
Tests of the discs whose boundary meets a link diagram in four points.
-/
import Canon.Lemmas.Homfly.Examples
import Canon.Published3.LinkDiagram.FourPointDisc
import Mathlib.Data.Fin.VecNotation

/-!
# Tests of discs that cut a link diagram in four points

* Examples: a small disc around a crossing, a disc around the two crossings of a clasp of the
  trefoil, and a disc that contains two pieces of one arc and no crossing.
* At most four arcs run out of a disc, so three crossings of the standard diagram of the
  figure-eight knot that have six such arcs do not lie in one; the points are numbered
  counterclockwise; a diagram without crossings has no such disc.
* The complementary disc, and the writhe of the two parts of a diagram.
-/

namespace Published3

namespace FourPointDiscSanity

open Diagram LinkDiagram LinkPoly

/-- A small disc around a crossing: the four arcs at the crossing run out of it. -/
def atCrossing (D : PD) (c : D.Crossing) : FourPointDisc D where
  inside := {c}
  exit k := (c, k)
  balanced d := by
    have h : ∀ e : D.Dart, (Finset.univ.filter fun k => ((c, k) : D.Dart) = e).card =
        if e.1 ∈ ({c} : Finset D.Crossing) then 1 else 0 := by
      intro e
      split_ifs with h
      · rw [Finset.mem_singleton] at h
        exact Finset.card_eq_one.2 ⟨e.2, by ext k; simp [← h, Prod.ext_iff]⟩
      · rw [Finset.mem_singleton] at h
        exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ hk => h (hk ▸ rfl))
    rw [h, h, add_comm]
  region k := by
    rw [regionAt_eq_iff]
    refine ⟨1, ?_⟩
    rw [zpow_one]
    change D.rot (D.edge (D.edge (c, k))) = (c, k + 1)
    rw [D.edge_edge]
    rfl

/-- A disc without crossings that contains two pieces of one arc, which leaves the disc and comes
back to it. -/
def alongArc (D : PD) (d : D.Dart) : FourPointDisc D :=
  have h : ∀ k : ZMod 4, (if k + 1 = 0 ∨ k + 1 = 2 then d else D.edge d) =
      D.edge (if k = 0 ∨ k = 2 then d else D.edge d) := by
    have key : ∀ k : ZMod 4, (k + 1 = 0 ∨ k + 1 = 2) ↔ ¬ (k = 0 ∨ k = 2) := by decide
    intro k
    rw [if_congr (key k) rfl rfl, ite_not]
    split_ifs
    · rfl
    · exact (D.edge_edge d).symm
  { inside := ∅
    exit := fun k => if k = 0 ∨ k = 2 then d else D.edge d
    balanced := fun e => by
      simp only [Finset.notMem_empty, if_false, zero_add]
      refine Finset.card_equiv (Equiv.addRight 1) fun k => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight, h]
      exact ⟨congrArg D.edge, fun h => by rw [← D.edge_edge e, ← h, D.edge_edge]⟩
    region := fun k => congrArg _ (h k).symm }

/-- A disc around the two crossings of a clasp of the trefoil, which are joined by two arcs. -/
theorem exists_clasp : ∃ C : FourPointDisc HomflyExample.trefoilLeft,
    C.inside.card = 2 ∧ Function.Injective C.exit :=
  ⟨{ inside := ({0, 1} : Finset (Fin 3))
     exit := (![(0, 2), (0, 3), (1, 0), (1, 1)] : Fin 4 → Fin 3 × ZMod 4)
     balanced := by decide
     region := by decide }, by decide, by decide⟩

/-- An arc that meets the boundary of the disc only in the point number `k` runs out of the disc
there: it comes from a crossing in the disc and leads to one outside. -/
theorem exit_mem {D : PD} (C : FourPointDisc D) (k : ZMod 4)
    (h : ∀ j, C.exit j = C.exit k ∨ C.exit j = D.edge (C.exit k) → j = k) :
    (C.exit k).1 ∈ C.inside ∧ (D.edge (C.exit k)).1 ∉ C.inside := by
  have h₁ : (Finset.univ.filter fun j => C.exit j = C.exit k).card = 1 :=
    Finset.card_eq_one.2 ⟨k, by ext j; simpa using ⟨fun e => h j (Or.inl e), fun e => e ▸ rfl⟩⟩
  have h₂ : (Finset.univ.filter fun j => C.exit j = D.edge (C.exit k)).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ e =>
      D.edge_ne (C.exit k) (h j (Or.inr e) ▸ e).symm)
  have h₃ := C.balanced (C.exit k)
  rw [h₁, h₂] at h₃
  split_ifs at h₃ with h₄ h₅ h₅ <;> first | exact ⟨h₅, h₄⟩ | omega

/-- **At most four arcs run out of the disc.** -/
theorem card_le_four {D : PD} (C : FourPointDisc D) :
    (Finset.univ.filter fun d : D.Dart => d.1 ∈ C.inside ∧ (D.edge d).1 ∉ C.inside).card ≤ 4 := by
  have h : (Finset.univ.filter fun d : D.Dart => d.1 ∈ C.inside ∧ (D.edge d).1 ∉ C.inside) ⊆
      Finset.univ.image C.exit := by
    intro d hd
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hd).2
    have h := C.balanced d
    rw [if_neg h₂, if_pos h₁] at h
    obtain ⟨k, hk⟩ := Finset.card_pos.1
      (show 0 < (Finset.univ.filter fun k => C.exit k = d).card by omega)
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ k, (Finset.mem_filter.1 hk).2⟩
  exact (Finset.card_le_card h).trans Finset.card_image_le

/-- Two crossings of the standard diagram of the figure-eight knot that are joined by one arc only
have six arcs to other crossings: no disc contains just these two. -/
theorem inside_ne (C : FourPointDisc HomflyExample.figureEight) :
    C.inside ≠ ({0, 2} : Finset (Fin 4)) := by
  intro h
  have h₁ := card_le_four C
  rw [h] at h₁
  exact absurd h₁ (by decide)

/-- A diagram without crossings has no such disc: the boundary meets arcs between crossings. -/
theorem isEmpty_loops (k : ℕ) : IsEmpty (FourPointDisc (HomflyExample.loops k)) :=
  ⟨fun C => (C.exit 0).1.elim0⟩

/-- The points are numbered counterclockwise: a disc around a crossing of the trefoil, but with the
opposite numbering, is none. -/
theorem not_clockwise (C : FourPointDisc HomflyExample.trefoilLeft) :
    C.exit ≠ fun k => ((0 : Fin 3), -k) := by
  intro h
  have h₀ := C.region 0
  rw [h] at h₀
  revert h₀
  decide

/-- The complementary disc of the complementary disc is the disc, with the same numbering. -/
theorem compl_compl {D : PD} (C : FourPointDisc D) : C.compl.compl = C := by
  obtain ⟨S, f, h, h'⟩ := C
  simp only [FourPointDisc.compl, _root_.compl_compl, neg_neg, D.edge_edge]

/-- The arcs that leave a small disc around a crossing `c` enter the complementary disc: they are
the arcs at `c`, in clockwise order, followed towards `c`. -/
theorem compl_atCrossing {D : PD} (c : D.Crossing) (k : ZMod 4) :
    D.edge ((atCrossing D c).compl.exit k) = (c, -k) ∧
      ∀ c', c' ∈ (atCrossing D c).compl.inside ↔ c' ≠ c :=
  ⟨D.edge_edge _, fun c' => by simp [FourPointDisc.compl, atCrossing]⟩

/-- **The writhe of a diagram** is the sum of the writhes of its parts in the disc and in the
complementary disc. -/
theorem insideWrithe_add_compl {D : PD} (C : FourPointDisc D) (o : D.Orientation) :
    C.insideWrithe o + C.compl.insideWrithe o = D.writhe o :=
  Finset.sum_add_sum_compl C.inside _

/-- The part of the diagram in a small disc around a crossing has the sign of this crossing as its
writhe, and that in a disc without crossings has writhe `0`. -/
theorem insideWrithe_atCrossing {D : PD} (c : D.Crossing) (d : D.Dart) (o : D.Orientation) :
    (atCrossing D c).insideWrithe o = D.sign o c ∧ (alongArc D d).insideWrithe o = 0 :=
  ⟨Finset.sum_singleton _ _, Finset.sum_empty⟩

/-- The clasp of the left-handed trefoil has writhe `-2`. -/
theorem insideWrithe_clasp : ∀ C : FourPointDisc HomflyExample.trefoilLeft,
    C.inside = ({0, 1} : Finset (Fin 3)) → C.insideWrithe HomflyExample.trefoilLeftO = -2 := by
  intro C h
  rw [FourPointDisc.insideWrithe, h]
  decide

end FourPointDiscSanity

end Published3
