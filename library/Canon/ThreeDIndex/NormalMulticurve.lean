/-
Oriented normal multicurves on the cusps of an ideal triangulation and their turning numbers.
-/
import Canon.ThreeDIndex.CuspTriangulation
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Normal multicurves

An oriented normal multicurve on the cusp tori is a finite disjoint union of oriented simple closed
curves that meet every truncation triangle in arcs each cutting off one corner.  Up to normal
isotopy it is given by the list, for every corner, of the directions of the arcs that cut it off,
from the corner outwards: `true` for an arc that turns anticlockwise around the corner as seen
from the cusp, so that the corner is on its left, and `false` for the other direction.  The arcs
on the two sides of every face then meet crossing by crossing, with the same directions.

## Main definitions

* `TuraevViro.GluedTetrahedra.NormalMulticurve`: oriented normal multicurves.
* `NormalMulticurve.turningNumber`: the signed numbers of corners of each edge type cut off.
* `NormalMulticurve.homologyClass`: the peripheral homology class.
* `NormalMulticurve.IsEssential`: multicurves without a null-homologous component.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The sum of the signs of a list of directions, `+1` for `true` and `-1` for `false`. -/
def signedCount (l : List Bool) : ℤ :=
  (l.map fun s => if s then (1 : ℤ) else -1).sum

theorem signedCount_reverse_not (l : List Bool) :
    signedCount (l.reverse.map not) = -signedCount l := by
  simp only [signedCount, List.map_map, List.map_reverse, List.sum_reverse]
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ih]
    cases s <;> simp <;> ring

theorem signedCount_append (l l' : List Bool) :
    signedCount (l ++ l') = signedCount l + signedCount l' := by
  simp [signedCount]

/-- The crossings of a family of arcs with the side of the triangle at `π 0` opposite to `π 1`,
in order from the corner `π 2` to the corner `π 3`, for an even ordering `π`; `true` stands for a
crossing out of the triangle. -/
def sideCrossings (arcs : T.Tet → Fin 4 → Fin 4 → List Bool) (t : T.Tet) (π : Perm (Fin 4)) :
    List Bool :=
  arcs t (π 0) (π 2) ++ (arcs t (π 0) (π 3)).reverse.map not

variable (T)

/-- An **oriented normal multicurve** on the induced triangulation of `∂M`, up to normal isotopy:
at each corner of a truncation triangle, that is at each ideal vertex, the directions of the arcs
cutting it off, innermost first, such that on every pair of glued sides the crossings agree in
number, order and direction.

See more: ghrs-1-efficient-triangulations p.18
Convention: `true` is anticlockwise around the corner as seen from the cusp, in the orientation with `b`, `d`, `c` anticlockwise at `a` for even `(a, b, c, d)`, which the gluings must respect (the simplicial one, opposite to that of positive shapes in `CuspLoop`); empty multicurves are included. -/
@[ext]
structure NormalMulticurve where
  /-- The directions of the arcs at the corner `(t, a, c)`, from the corner outwards. -/
  arcs : T.Tet → Fin 4 → Fin 4 → List Bool
  /-- Only corners carry arcs. -/
  arcs_self : ∀ t a, arcs t a a = []
  /-- The boundary consists of the links of the ideal vertices, so only these carry arcs. -/
  arcs_ideal : ∀ t a c, ¬T.ideal t a → arcs t a c = []
  /-- The gluings respect the orientations of the numberings, so left and right agree across the
  faces. -/
  sign_perm : ∀ f, Perm.sign (T.perm f) = -1
  /-- Glued sides are crossed in the same way. -/
  glue : ∀ f (π : Perm (Fin 4)), Perm.sign π = 1 → π 1 = (T.side (f, false)).2 →
    sideCrossings arcs (T.side (f, true)).1 (T.perm f * π * Equiv.swap 2 3) =
      (sideCrossings arcs (T.side (f, false)).1 π).reverse.map not

variable {T}

/-- Two even orderings that begin with the same two vertices are equal. -/
theorem eq_of_sign_eq_one (π σ : Perm (Fin 4)) (hπ : Perm.sign π = 1) (hσ : Perm.sign σ = 1)
    (h0 : π 0 = σ 0) (h1 : π 1 = σ 1) : π = σ := by
  refine Equiv.ext fun x => ?_
  revert x π σ
  decide +kernel

/-- Any two different vertices begin an even ordering. -/
theorem exists_even_ordering : ∀ a b : Fin 4, a ≠ b →
    ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b := by
  decide +kernel

theorem sideFlux_eq (w : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (π : Perm (Fin 4))
    (hπ : Perm.sign π = 1) :
    T.sideFlux w t (π 0) (π 1) = w t (π 0) (π 2) - w t (π 0) (π 3) := by
  classical
  rw [sideFlux, Finset.sum_eq_single π]
  · intro σ hσ hne
    simp only [mem_filter, mem_univ, true_and] at hσ
    exact absurd (eq_of_sign_eq_one σ π hσ.1 hπ hσ.2.1 hσ.2.2) hne
  · simp [hπ]

theorem sum_sideFlux (w : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (a : Fin 4) :
    ∑ b, T.sideFlux w t a b = 0 := by
  classical
  have h : ∑ b, T.sideFlux w t a b =
      ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ π 0 = a, (w t a (π 2) - w t a (π 3)) := by
    rw [← Finset.sum_fiberwise _ (fun π : Perm (Fin 4) => π 1)]
    refine sum_congr rfl fun b _ => ?_
    rw [sideFlux, Finset.filter_filter]
    simp only [and_assoc]
  rw [h, sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_equiv (Equiv.mulRight (Equiv.swap 2 3 * Equiv.swap 1 2)) ?_ fun π _ => ?_
  · clear h
    revert a
    decide +kernel
  · show w t a (π 2) = w t a (π ((Equiv.swap (2 : Fin 4) 3 * Equiv.swap 1 2 : Perm (Fin 4)) 3))
    rw [show (Equiv.swap (2 : Fin 4) 3 * Equiv.swap 1 2 : Perm (Fin 4)) 3 = 2 by decide]

namespace NormalMulticurve

variable (γ : T.NormalMulticurve)

/-- The signed number of arcs cutting off a corner. -/
def cornerTurning (t : T.Tet) (a c : Fin 4) : ℤ :=
  signedCount (γ.arcs t a c)

/-- The **turning number** `w_j(γ, t)`: the signed number of corners on edges of the type `j` of
the tetrahedron `t` that the multicurve cuts off, `+1` when the corner is to its left.

See more: ghrs-1-efficient-triangulations p.18 -/
def turningNumber (t : T.Tet) (j : Fin 3) : ℤ :=
  ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j,
    γ.cornerTurning t (π 0) (π 1)

theorem sideFlux_mem_peripheralCycles :
    T.sideFlux γ.cornerTurning ∈ T.peripheralCycles := by
  classical
  refine ⟨fun t a => ?_, sum_sideFlux _, fun f a ha => ?_, fun t a b h => ?_⟩
  · refine Finset.sum_eq_zero fun π hπ => ?_
    simp only [mem_filter, mem_univ, true_and] at hπ
    exact absurd (π.injective (hπ.2.1.trans hπ.2.2.symm)) (by decide)
  obtain ⟨π, hπ, rfl, hb⟩ := exists_even_ordering a _ ha
  set π' := T.perm f * π * Equiv.swap 2 3 with hπ'
  have h0 : π' 0 = T.perm f (π 0) := by
    simp [hπ', Perm.mul_apply, show (Equiv.swap (2 : Fin 4) 3) 0 = 0 by decide]
  have h1 : π' 1 = (T.side (f, true)).2 := by
    simp [hπ', Perm.mul_apply, show (Equiv.swap (2 : Fin 4) 3) 1 = 1 by decide, hb, T.perm_apex]
  have h' : Perm.sign π' = 1 := by
    rw [hπ', Perm.sign_mul, Perm.sign_mul, hπ, γ.sign_perm f, Perm.sign_swap (by decide)]
    rfl
  have hg := congrArg signedCount (γ.glue f π hπ hb)
  rw [signedCount_reverse_not] at hg
  simp only [sideCrossings, signedCount_append, signedCount_reverse_not, ← hπ'] at hg
  rw [← h0, ← h1, ← hb, sideFlux_eq _ _ _ h', sideFlux_eq _ _ _ hπ]
  · simp only [cornerTurning]
    linarith
  · refine Finset.sum_eq_zero fun π hπ => ?_
    simp only [cornerTurning, γ.arcs_ideal t a _ h, sub_self]

/-- The class of the multicurve in the peripheral homology: that of its flux.

See more: ghrs-1-efficient-triangulations p.20 -/
def homologyClass : T.PeripheralHomology :=
  QuotientAddGroup.mk ⟨T.sideFlux γ.cornerTurning, γ.sideFlux_mem_peripheralCycles⟩

/-- The arcs that cross a side, in order from the corner `π 2` to the corner `π 3`: the corner and
the position of each. -/
def crossingArcs (t : T.Tet) (π : Perm (Fin 4)) : List (Fin 4 × ℕ) :=
  (List.range (γ.arcs t (π 0) (π 2)).length).map (fun i => (π 2, i)) ++
    ((List.range (γ.arcs t (π 0) (π 3)).length).map (fun i => (π 3, i))).reverse

/-- Two arcs, each given by its triangle, its corner and its position, end at one crossing. -/
def ArcLink (x y : T.Tet × Fin 4 × Fin 4 × ℕ) : Prop :=
  ∃ f, ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 1 = (T.side (f, false)).2 ∧
    x.1 = (T.side (f, false)).1 ∧ x.2.1 = π 0 ∧
      y.1 = (T.side (f, true)).1 ∧ y.2.1 = T.perm f (π 0) ∧
        (x.2.2, y.2.2) ∈ List.zip (γ.crossingArcs (T.side (f, false)).1 π)
          (γ.crossingArcs (T.side (f, true)).1 (T.perm f * π * Equiv.swap 2 3)).reverse

/-- Two arcs lie on one component. -/
def SameComponent (x y : T.Tet × Fin 4 × Fin 4 × ℕ) : Prop :=
  Relation.EqvGen γ.ArcLink x y

open Classical in
/-- The signed numbers of arcs at the corners that lie on the component of the arc `x`. -/
def componentTurning (x : T.Tet × Fin 4 × Fin 4 × ℕ) (t : T.Tet) (a c : Fin 4) : ℤ :=
  ∑ i : Fin (γ.arcs t a c).length,
    if γ.SameComponent x (t, a, c, i) then (if (γ.arcs t a c)[i] then 1 else -1) else 0

/-- The multicurve is **essential**: no component is null-homologous in its cusp torus.

See more: ghrs-1-efficient-triangulations p.26
Convention: an empty multicurve is essential. -/
def IsEssential : Prop :=
  ∀ t a c, ∀ i < (γ.arcs t a c).length,
    T.sideFlux (γ.componentTurning (t, a, c, i)) ∉ T.peripheralBoundaries

/-- The multicurve lies on the cusp `h`. -/
def LiesOn (h : T.Cusp) : Prop :=
  ∀ t a c, γ.arcs t a c ≠ [] → T.cuspAt t a = h

end NormalMulticurve

end TuraevViro.GluedTetrahedra

end
