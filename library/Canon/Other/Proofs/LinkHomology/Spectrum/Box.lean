import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Linarith

/-!
# Boxes and spaces of labelled disjoint sub-boxes

A box is a product of non-degenerate closed intervals in `Fin k → ℝ`. For a map `s : A → X`,
`boxSpace k s` is the space of families of sub-boxes of one unit box for each point of `X`,
labelled by `A`, the box of `a` lying in that of `s a`, disjoint within each unit box;
`BoxSpace k s` is the type of its points.
-/

universe u v

namespace Canon

namespace LinkHomology

/-- A box in `ℝ^k`: a product of closed intervals `[lower i, upper i]` of positive length,
recorded by its two extreme corners.

-/
@[ext]
structure Box (k : ℕ) where
  /-- The least corner. -/
  lower : Fin k → ℝ
  /-- The greatest corner. -/
  upper : Fin k → ℝ
  lower_lt_upper : ∀ i, lower i < upper i

namespace Box

variable {k : ℕ}

/-- The closed subset of `ℝ^k` underlying a box. -/
def toSet (B : Box k) : Set (Fin k → ℝ) :=
  {p | ∀ i, B.lower i ≤ p i ∧ p i ≤ B.upper i}

/-- The interior of a box: the product of the open intervals. -/
def openSet (B : Box k) : Set (Fin k → ℝ) :=
  {p | ∀ i, B.lower i < p i ∧ p i < B.upper i}

/-- The standard unit box `[0, 1]^k`. -/
def unit (k : ℕ) : Box k := ⟨0, 1, fun _ => by simp⟩

/-- Boxes are topologised by their pairs of corners, as a subspace of `ℝ^(2k)`. -/
instance instTopologicalSpace : TopologicalSpace (Box k) :=
  TopologicalSpace.induced (fun B => (B.lower, B.upper)) inferInstance

/-- The standard coordinates on a box, sending it onto the unit box by an increasing affine
map in each coordinate. -/
noncomputable def normalize (B : Box k) (p : Fin k → ℝ) : Fin k → ℝ :=
  fun i => (p i - B.lower i) / (B.upper i - B.lower i)

/-- The box `C` read inside `B` through the standard coordinates of `B`: the preimage of `C`
under `B.normalize`. -/
def comp (B C : Box k) : Box k where
  lower i := B.lower i + (B.upper i - B.lower i) * C.lower i
  upper i := B.lower i + (B.upper i - B.lower i) * C.upper i
  lower_lt_upper i := by nlinarith [B.lower_lt_upper i, C.lower_lt_upper i]

theorem continuous_lower : Continuous (Box.lower : Box k → Fin k → ℝ) :=
  Continuous.fst (f := fun B : Box k => (B.lower, B.upper)) continuous_induced_dom

theorem continuous_upper : Continuous (Box.upper : Box k → Fin k → ℝ) :=
  Continuous.snd (f := fun B : Box k => (B.lower, B.upper)) continuous_induced_dom

theorem lower_mem (B : Box k) : B.lower ∈ B.toSet := fun i => ⟨le_rfl, (B.lower_lt_upper i).le⟩

theorem upper_mem (B : Box k) : B.upper ∈ B.toSet := fun i => ⟨(B.lower_lt_upper i).le, le_rfl⟩

theorem toSet_subset_unit_iff (B : Box k) :
    B.toSet ⊆ (Box.unit k).toSet ↔ ∀ i, 0 ≤ B.lower i ∧ B.upper i ≤ 1 :=
  ⟨fun h i => ⟨(h B.lower_mem i).1, (h B.upper_mem i).2⟩,
    fun h _ hp i => ⟨(h i).1.trans (hp i).1, (hp i).2.trans (h i).2⟩⟩

end Box

/-- For `s : A → X`, take one unit `k`-box for each point of `X`. A point of this space gives
each `a : A` a sub-box of the unit box of `s a` so that two different labels in the same unit
box have disjoint closed boxes. It has the subspace topology from tuples of boxes.


-/
def boxSpace (k : ℕ) {A : Type u} {X : Type v} (s : A → X) : TopCat.{u} :=
  TopCat.of {box : A → Box k // (∀ a, (box a).toSet ⊆ (Box.unit k).toSet) ∧
    ∀ a a', a ≠ a' → s a = s a' → Disjoint (box a).toSet (box a').toSet}

/-- The points of `boxSpace k s`: families of sub-boxes of the unit boxes. -/
abbrev BoxSpace (k : ℕ) {A : Type u} {X : Type v} (s : A → X) : Type u :=
  boxSpace k s

namespace BoxSpace

variable {k : ℕ} {A : Type u} {X : Type v} {s : A → X}

/-- The sub-box of a label, lying in the unit box of its image under `s`. -/
def box (e : BoxSpace k s) : A → Box k := e.1

theorem subset_unit (e : BoxSpace k s) (a : A) : (e.box a).toSet ⊆ (Box.unit k).toSet :=
  e.2.1 a

theorem disjoint (e : BoxSpace k s) (a a' : A) (h : a ≠ a') (hs : s a = s a') :
    Disjoint (e.box a).toSet (e.box a').toSet :=
  e.2.2 a a' h hs

@[ext]
theorem ext {e e' : BoxSpace k s} (h : e.box = e'.box) : e = e' :=
  Subtype.ext h

theorem isInducing_box : Topology.IsInducing (box : BoxSpace k s → A → Box k) :=
  Topology.IsInducing.subtypeVal

theorem continuous_box (a : A) : Continuous fun e : BoxSpace k s => e.box a :=
  (continuous_apply a).comp isInducing_box.continuous

end BoxSpace

end LinkHomology

end Canon
