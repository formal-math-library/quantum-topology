import Canon.PlanarAlgebra.LabelSet
import Canon.Skein.Planar.Tangle
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Tests for the set of labels

`PlanarAlgebraB.LabelSet L` is the disjoint union of the sets `L i`, `i ≥ 1`.  The tests say so
in three ways: the components embed, with disjoint images that cover; there is a label exactly
when some component is inhabited; and the number of labels is the sum of the numbers of elements
of the components.  A family with `2`, `1`, `0`, `0`, … elements has three labels, and a family
of inhabited sets has infinitely many.  The last test compares with the family indexed from `0`
of `PlanarAlgebra.LabelSet`: the labels here are its labels of positive index.
-/

namespace PlanarAlgebraB.LabelSetSanity

universe u

open PlanarAlgebraB

/-- The set of labels is the sigma type of the family. -/
theorem labelSet_eq_sigma (L : ℕ+ → Type u) : LabelSet L = Σ i, L i :=
  rfl

/-- The set of labels is the disjoint union of the components: each `L i` embeds in it, the
images of different components are disjoint, and every label lies in a component. -/
theorem exists_components (L : ℕ+ → Type u) :
    ∃ ι : ∀ i, L i → LabelSet L, (∀ i, Function.Injective (ι i)) ∧
      (∀ i j (x : L i) (y : L j), ι i x = ι j y → i = j) ∧ ∀ l, ∃ i x, ι i x = l :=
  ⟨fun i x => ⟨i, x⟩, fun _ => sigma_mk_injective, fun _ _ _ _ h => congrArg Sigma.fst h,
    fun ⟨i, x⟩ => ⟨i, x, rfl⟩⟩

/-- There is a label exactly when some component has an element. -/
theorem nonempty_iff (L : ℕ+ → Type u) : Nonempty (LabelSet L) ↔ ∃ i, Nonempty (L i) :=
  nonempty_sigma

/-- There is no label exactly when every component is empty. -/
theorem isEmpty_iff (L : ℕ+ → Type u) : IsEmpty (LabelSet L) ↔ ∀ i, IsEmpty (L i) :=
  isEmpty_sigma

/-- If the components are finite and empty outside a finite set `s` of indices, the number of
labels is the sum over `s` of the numbers of elements of the components. -/
theorem card_eq_sum (L : ℕ+ → Type u) [∀ i, Finite (L i)] (s : Finset ℕ+)
    (h : ∀ i ∉ s, IsEmpty (L i)) : Nat.card (LabelSet L) = ∑ i ∈ s, Nat.card (L i) := by
  have e : LabelSet L ≃ Σ i : s, L i :=
    { toFun := fun x => ⟨⟨x.1, by_contra fun hx => (h x.1 hx).false x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_coe_sort s fun i => Nat.card (L i)]

/-- A family with two labels of size `1`, one label of size `2` and no other has three labels. -/
theorem card_example : Nat.card (LabelSet fun i : ℕ+ => Fin (3 - i)) = 3 := by
  have h : ∀ i : ℕ+, i ∉ ({1, 2} : Finset ℕ+) → IsEmpty (Fin (3 - i)) := by
    intro i hi
    have h1 : i ≠ 1 := fun h => hi (by simp [h])
    have h2 : i ≠ 2 := fun h => hi (by simp [h])
    have h3 : (3 : ℕ) - i = 0 := by
      have h1' : (i : ℕ) ≠ 1 := fun h => h1 (PNat.eq (by simpa using h))
      have h2' : (i : ℕ) ≠ 2 := fun h => h2 (PNat.eq (by simpa using h))
      have := i.pos
      omega
    rw [h3]
    infer_instance
  rw [card_eq_sum _ {1, 2} h, Finset.sum_pair (by decide)]
  simp

/-- A family of inhabited sets has infinitely many labels. -/
theorem infinite_of_forall_nonempty (L : ℕ+ → Type u) (h : ∀ i, Nonempty (L i)) :
    Infinite (LabelSet L) :=
  Infinite.of_injective (fun i => (⟨i, (h i).some⟩ : LabelSet L)) fun _ _ hij =>
    congrArg Sigma.fst hij

/-- For a family `L 0, L 1, L 2, …` indexed from `0`, the labels of `L 1, L 2, …` are the
elements of positive index of `PlanarAlgebra.LabelSet L`, the disjoint union of the whole
family. -/
theorem nonempty_equiv_subtype_labelSet (L : ℕ → Type u) :
    Nonempty (LabelSet (fun i : ℕ+ => L i) ≃ {x : PlanarAlgebra.LabelSet L // 0 < x.1}) :=
  ⟨{ toFun := fun x => ⟨⟨x.1, x.2⟩, x.1.pos⟩
     invFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
     left_inv := fun ⟨_, _⟩ => rfl
     right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }⟩

end PlanarAlgebraB.LabelSetSanity
