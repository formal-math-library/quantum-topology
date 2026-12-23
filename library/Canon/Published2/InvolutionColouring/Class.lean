/-
Unions of conjugacy classes of a group, and their quandles.
-/
import Canon.Published2.SymmetricQuandle.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Quandles of conjugacy classes

A set of elements of a group that is closed under conjugation is a quandle, with conjugation as its
operation.  If its elements have order two, then acting twice by the same element gives back every
element, so this quandle is a kei, and it colours the diagrams of links without directions.  The
reflections in the dihedral group of a regular polygon form such a set.

As in Mathlib an element `y` acts on `x` from the left, `y ◃ x`; the sources write `x * y`.

## Main definitions

* `Published2.InvolutionColouring.ClassUnion G`: the unions of conjugacy classes of a group `G`.
* `Published2.InvolutionColouring.ClassUnion.instQuandle`: the quandle of such a union.
* `Published2.InvolutionColouring.keiInvolution X`: the identity of a kei, as a good involution.
* `Published2.InvolutionColouring.reflections n`: the reflections in the dihedral group.
-/

open Quandles

namespace Published2.InvolutionColouring

/-- A *union of conjugacy classes* of a group `G`: a set of elements of `G` that contains all
conjugates of its elements.

See more: ohtsuki-problems-invariants p.83
Convention: the source takes a single conjugacy class; here several classes are allowed. -/
structure ClassUnion (G : Type*) [Group G] where
  /-- The elements of the classes. -/
  carrier : Set G
  /-- The conjugates of an element of the union belong to the union. -/
  conj_mem : ∀ g, ∀ s ∈ carrier, g⁻¹ * s * g ∈ carrier

variable {G : Type*} [Group G]

/-- The *quandle of a union of conjugacy classes*, with conjugation as its operation:
`x * y = y⁻¹ x y`.

See more: ohtsuki-problems-invariants p.83
Convention: `x * y` is written `y ◃ x`. -/
instance ClassUnion.instQuandle (S : ClassUnion G) : Quandle S.carrier where
  act y x := ⟨y.1⁻¹ * x.1 * y.1, S.conj_mem y.1 x.1 x.2⟩
  self_distrib := Subtype.ext (by simp [mul_assoc])
  invAct y x := ⟨y.1 * x.1 * y.1⁻¹, by simpa using S.conj_mem y.1⁻¹ x.1 x.2⟩
  left_inv y x := Subtype.ext (by simp [mul_assoc])
  right_inv y x := Subtype.ext (by simp [mul_assoc])
  fix := Subtype.ext (by simp)

/-- The quandle of classes of involutions, elements of order two, is a kei: `(x * y) * y = x`. -/
theorem ClassUnion.isInvolutory (S : ClassUnion G) (hS : ∀ s ∈ S.carrier, orderOf s = 2) :
    Rack.IsInvolutory S.carrier :=
  fun y x => Subtype.ext <| by
    have h : y.1 * y.1 = 1 := by rw [← sq, ← hS y y.2, pow_orderOf_eq_one]
    have h' : y.1⁻¹ * y.1⁻¹ = 1 := by rw [← mul_inv_rev, h, inv_one]
    change y.1⁻¹ * (y.1⁻¹ * x.1 * y.1) * y.1 = x.1
    rw [mul_assoc, mul_assoc, mul_assoc, h, mul_one, ← mul_assoc, h', one_mul]

/-- The identity of a kei `X`, as a good involution.  A kei is a quandle in which `(x * y) * y = x`.
With the identity it is a symmetric quandle, so it colours the diagrams of links without directions.

See more: kamada-knot-invariants-derived p.5
Original citation: Kamada, Quandles with good involutions, their homologies and knot invariants.
See more: standard notion (Kamada, Oshiro, Homology groups of symmetric quandles and cocycle invariants of
links and surface-links, arXiv:0902.4277, Definition 2.1, Proposition 3.4 (after Kamada, 2007);
Carter, A survey of quandle ideas, arXiv:1002.4429) -/
def keiInvolution (X : Type*) [Quandle X] (h : Rack.IsInvolutory X) :
    SymmetricQuandle.GoodInvolution X where
  toFun x := x
  involutive _ := rfl
  map_act _ _ := rfl
  act_map x y := (Rack.involutory_invAct_eq_act h y x).symm

/-- The *reflections* in the dihedral group of order `2 n`, the symmetry group of a regular
polygon with `n` sides, as a union of conjugacy classes.  Their quandle is the dihedral quandle of
order `n`.

See more: kamada-knot-invariants-derived p.3 ; cjkls-quandle-cohomology-state p.14
See more: ohtsuki-problems-invariants p.83
Convention: for `n = 0` these are the reflections in the infinite dihedral group. -/
def reflections (n : ℕ) : ClassUnion (DihedralGroup n) where
  carrier := Set.range DihedralGroup.sr
  conj_mem := by
    rintro (j | j) _ ⟨i, rfl⟩
    · exact ⟨i + j + j, by simp⟩
    · exact ⟨j - (i - j), by simp⟩

end Published2.InvolutionColouring
