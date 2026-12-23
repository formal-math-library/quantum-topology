import Canon.Published2.LefschetzComplex.Basic
import Canon.Lemmas.Links2.LefschetzComplex
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Lefschetz complexes

The simplices of an ordered simplicial complex form a Lefschetz complex, whose boundary map is the
simplicial one and whose augmentation vanishes on boundaries. The real projective plane, with one
cell in each of the dimensions 0, 1 and 2, has an incidence number 2. The boundary map squares to
zero and is adjoint to the coboundary. Two successive incidence numbers `1` and `1` between single
cells are impossible. The rotations of a polygon respect the incidence numbers; a reflection does
not.
-/

namespace Published2.LefschetzComplexTests

open LefschetzComplex

universe u v

section General

variable {R : Type u} [CommRing R] (K : LefschetzComplex.{u, v} R)

/-- The value of a coboundary at a chain is the value of the cochain at its boundary. -/
theorem linearCombination_coboundary {A : Type*} [AddCommGroup A] [Module R A] (n : ℕ)
    (f : K.Cell n → A) (x : K.Cell (n + 1) →₀ R) :
    Finsupp.linearCombination R (K.coboundary n f) x =
      Finsupp.linearCombination R f (K.boundary n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single a r => simp [coboundary, Finsupp.linearCombination_apply]

/-- The coboundary of a coboundary vanishes. -/
theorem coboundary_coboundary {A : Type*} [AddCommGroup A] [Module R A] (n : ℕ)
    (f : K.Cell n → A) : K.coboundary (n + 1) (K.coboundary n f) = 0 := by
  funext a
  have h := (linearCombination_coboundary K (n + 1) (K.coboundary n f) (Finsupp.single a 1)).trans
    (linearCombination_coboundary K n f _)
  rw [boundary_boundary] at h
  simpa using h

/-- The augmentation of a multiple of one vertex is its coefficient. -/
theorem augmentation_single (a : K.Cell 0) (r : R) : K.augmentation (Finsupp.single a r) = r := by
  simp [augmentation]

end General

/-- The simplices of a simplicial complex with ordered vertices form a Lefschetz complex. -/
noncomputable abbrev simplicial {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V)
    (R : Type v) [CommRing R] : LefschetzComplex.{v, u} R where
  Cell := K.Simplex
  incidence n s := K.simplicialBoundaryMap R n (Finsupp.single s 1)
  sum_incidence n s t := by
    have h := DFunLike.congr_fun (LinearMap.congr_fun (K.simplicialBoundaryMap_comp R n)
      (Finsupp.single s 1)) t
    rw [LinearMap.comp_apply] at h
    conv_lhs at h => rw [← Finsupp.sum_single (K.simplicialBoundaryMap R (n + 1) _), map_finsuppSum,
      Finsupp.sum_apply]
    refine Eq.trans (Finsupp.sum_congr fun u _ => ?_) h
    conv_rhs => rw [← Finsupp.smul_single_one u, map_smul, Finsupp.smul_apply, smul_eq_mul]

section Simplicial

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V) (R : Type v) [CommRing R]

/-- The boundary map of this complex is the simplicial boundary map. -/
theorem boundary_simplicial (n : ℕ) :
    (simplicial K R).boundary n = K.simplicialBoundaryMap R n := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, Finsupp.lsingle_apply, boundary_single, one_smul]
  rfl

/-- In a simplicial complex the augmentation of a boundary vanishes. -/
theorem augmentation_boundary (x : (simplicial K R).Cell 1 →₀ R) :
    (simplicial K R).augmentation ((simplicial K R).boundary 0 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single s r =>
    rw [boundary_single, map_smul]
    simp [AbstractSimplicialComplex.simplicialBoundaryMap, augmentation, Fin.sum_univ_two]

end Simplicial

/-- The real projective plane with one cell in each of the dimensions 0, 1 and 2: the edge is a
loop, and the boundary of the disc runs over it twice. -/
noncomputable abbrev projectivePlane : LefschetzComplex.{0, 0} ℤ where
  Cell n := PLift (n ≤ 2)
  incidence n a := if n = 1 then Finsupp.single ⟨(Nat.le_succ n).trans a.down⟩ 2 else 0
  sum_incidence n a c := by
    obtain rfl : n = 0 := by have := a.down; omega
    simp

/-- The disc of the projective plane is no cycle: its boundary is twice the edge. -/
theorem boundary_disc : projectivePlane.boundary 1 (Finsupp.single ⟨le_refl 2⟩ 1) =
    Finsupp.single ⟨one_le_two⟩ 2 :=
  (boundary_single _ 1 _ 1).trans (one_smul ℤ _)

/-- The edge of the projective plane is a cycle. -/
theorem boundary_edge : projectivePlane.boundary 0 (Finsupp.single ⟨one_le_two⟩ 1) = 0 :=
  (boundary_single _ 0 _ 1).trans (one_smul ℤ _)

/-- If the boundary of a cell is a multiple of one cell `b`, then either the multiple or the
boundary of `b` vanishes: a disc cannot be attached to an arc with two ends. -/
theorem incidence_eq_zero_or {K : LefschetzComplex.{0, v} ℤ} {n : ℕ} {a : K.Cell (n + 2)}
    {b : K.Cell (n + 1)} {r : ℤ} (h : K.incidence (n + 1) a = Finsupp.single b r) :
    r = 0 ∨ K.incidence n b = 0 := by
  have := K.boundary_boundary n (Finsupp.single a 1)
  rw [boundary_single, h, one_smul, boundary_single] at this
  exact smul_eq_zero.1 this

section Automorphisms

open Finsupp (single single_apply)

/-- The polygon with `k` vertices as a complex: the edge `a` runs from the vertex `a` to `a + 1`. -/
noncomputable abbrev polygon (k : ℕ) : LefschetzComplex.{0, 0} ℤ where
  Cell n := {_m : ZMod k // n ≤ 1}
  incidence n a :=
    single ⟨a.1 + 1, by have := a.2; omega⟩ 1 - single ⟨a.1, by have := a.2; omega⟩ 1
  sum_incidence n a _ := absurd a.2 (by omega)

/-- The incidence numbers of the polygon. -/
theorem polygon_incidence (k : ℕ) {n : ℕ} (a : (polygon k).Cell (n + 1)) (b : (polygon k).Cell n) :
    (polygon k).incidence n a b =
      (if a.1 + 1 = b.1 then 1 else 0) - if a.1 = b.1 then 1 else 0 := by
  simp [single_apply, Subtype.ext_iff]

/-- The rotations of the polygon, as an action on its cells. -/
local instance rotation (k n : ℕ) : MulAction (Multiplicative (ZMod k)) ((polygon k).Cell n) where
  smul g a := ⟨g.toAdd + a.1, a.2⟩
  one_smul a := Subtype.ext (zero_add a.1)
  mul_smul g h a := Subtype.ext (add_assoc g.toAdd h.toAdd a.1)

/-- The rotations respect the incidence numbers. -/
theorem rotation_isCellular (k : ℕ) : (polygon k).IsCellular (Multiplicative (ZMod k)) := by
  intro n g a b
  rw [polygon_incidence, polygon_incidence]
  change (if g.toAdd + a.1 + 1 = g.toAdd + b.1 then 1 else 0) -
    (if g.toAdd + a.1 = g.toAdd + b.1 then 1 else 0) = _
  simp only [add_assoc, add_right_inj]

/-- The reflection of the polygon at the vertex `0`, as an action on its cells. -/
local instance reflection (k n : ℕ) : MulAction ℤˣ ((polygon k).Cell n) where
  smul u a := ⟨if u = 1 then a.1 else -a.1 - n, a.2⟩
  one_smul a := Subtype.ext (show (if (1 : ℤˣ) = 1 then a.1 else -a.1 - n) = a.1 from if_pos rfl)
  mul_smul u v a := Subtype.ext (by
    change (if u * v = 1 then a.1 else -a.1 - n) =
      if u = 1 then (if v = 1 then a.1 else -a.1 - n) else -(if v = 1 then a.1 else -a.1 - n) - n
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp)

/-- The reflection turns the edges round, so it does not respect the incidence numbers. -/
theorem reflection_not_isCellular : ¬ (polygon 3).IsCellular ℤˣ := by
  intro h
  have := h 0 (-1) ⟨0, le_rfl⟩ ⟨0, zero_le_one⟩
  have h₁ : ((-1 : ℤˣ) • (⟨0, le_rfl⟩ : (polygon 3).Cell 1)).1 = -1 :=
    show (if (-1 : ℤˣ) = 1 then 0 else -0 - ((1 : ℕ) : ZMod 3)) = -1 by decide
  have h₂ : ((-1 : ℤˣ) • (⟨0, zero_le_one⟩ : (polygon 3).Cell 0)).1 = 0 :=
    show (if (-1 : ℤˣ) = 1 then 0 else -0 - ((0 : ℕ) : ZMod 3)) = 0 by decide
  rw [polygon_incidence, polygon_incidence, h₁, h₂] at this
  exact absurd this (by decide)

end Automorphisms

end Published2.LefschetzComplexTests
