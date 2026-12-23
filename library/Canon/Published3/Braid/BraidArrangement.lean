import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic

/-!
# Chambers of the braid arrangement and inversions

The hyperplanes `x i = x j` of `ℝⁿ` form the braid arrangement. They cut `ℝⁿ` into `n!` chambers,
one for each order of the coordinates, and two chambers are separated by the hyperplanes of the
pairs that the two orders arrange oppositely. An order of the labels `0, …, n - 1` is given by a
permutation `α`, in which the label `i` comes before `j` when `α i < α j`.

## Main definitions

* `Published3.braidChamber α`: the chamber of `α`, which consists of the points of `ℝⁿ` whose
  coordinates stand in the order `α` (`Published3.mem_braidChamber_iff`).
* `Published3.inversions α β`: the pairs of labels that `α` and `β` arrange oppositely.
-/

namespace Published3

variable {n : ℕ}

/-- The **chamber of the braid arrangement** of the permutation `α`: the connected component of the
complement of the hyperplanes `x i = x j` in `ℝⁿ` that contains the point `(α 0, …, α (n - 1))`.

See more: paolini-salvetti-proof-k-i p.6
Convention: the source's group is the symmetric group here, and each chamber is named by a permutation. It gives the places of the labels, so that the identity belongs to the chamber `x 0 < x 1 < ⋯`. -/
def braidChamber (α : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  connectedComponentIn {x | ∀ i j, i ≠ j → x i ≠ x j} fun i => ((α i : ℕ) : ℝ)

/-- The chamber of `α` consists of the points whose coordinates stand in the order given by `α`. -/
theorem mem_braidChamber_iff {α : Equiv.Perm (Fin n)} {x : Fin n → ℝ} :
    x ∈ braidChamber α ↔ ∀ i j, α i < α j → x i < x j := by
  let C : Set (Fin n → ℝ) := {x | ∀ i j, α i < α j → x i < x j}
  have hα : (fun i => ((α i : ℕ) : ℝ)) ∈ C := fun i j h => Nat.cast_lt.2 h
  have hsub : C ⊆ {x | ∀ i j, i ≠ j → x i ≠ x j} := fun y hy i j hij => by
    rcases lt_or_gt_of_ne (α.injective.ne hij) with h | h
    exacts [(hy i j h).ne, (hy j i h).ne']
  have hC : Convex ℝ C := convex_iff_forall_pos.2 fun y hy z hz a b ha hb _ i j h =>
    add_lt_add (mul_lt_mul_of_pos_left (hy i j h) ha) (mul_lt_mul_of_pos_left (hz i j h) hb)
  refine ⟨fun hx i j h => ?_, fun hx => hC.isPreconnected.subset_connectedComponentIn hα hsub hx⟩
  by_contra hn
  have hc : ContinuousOn (fun z : Fin n → ℝ => z i - z j) (braidChamber α) := by fun_prop
  obtain ⟨z, hz, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn (hsub hα)) hx hc
    (⟨(sub_neg.2 (hα i j h)).le, sub_nonneg.2 (not_lt.1 hn)⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  exact connectedComponentIn_subset _ _ hz i j (fun e => h.ne (e ▸ rfl)) (sub_eq_zero.1 hz0)

/-- The **inversions** of two arrangements `α` and `β` of a finite ordered set of labels: the pairs
of labels that stand in one order for `α` and in the opposite order for `β`. A pair of labels is
written `(i, j)` with `i < j`. If `α` is the identity, these are the inversions of `β`, the pairs
with `i < j` and `β j < β i`.

See more: lot-bordered-heegaard-floer p.27
Convention: the source's case is that of `α` the identity of a set `S` of numbers and `β` a bijection from `S` onto another set of numbers; as there, a map gives the places of the labels, and two labels with the same place are never inverted. -/
def inversions {ι κ μ : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder κ] [LinearOrder μ]
    (α : ι → κ) (β : ι → μ) : Finset (ι × ι) :=
  {p | p.1 < p.2 ∧ (α p.1 < α p.2 ∧ β p.2 < β p.1 ∨ α p.2 < α p.1 ∧ β p.1 < β p.2)}

end Published3
