import Mathlib.Algebra.Field.Subfield.Defs
import Canon.Lemmas.Links2.MalcevNeumann.Inverse

/-!
# The division ring of Malcev–Neumann series

The Malcev–Neumann series of a bi-ordered group with coefficients in a division ring form a
division ring. For a subgroup the series that involve only its elements form a division subring.

## See more

* A. I. Malcev, *On the embedding of group algebras in division algebras*, 1948.
* B. H. Neumann, *On ordered division rings*, Trans. Amer. Math. Soc. 66 (1949).
-/

namespace Published2.MalcevNeumann

open Function

variable {G : Type*} [Group G] {r : G → G → Prop} {h : Group.IsBiOrdering r} {k : Type*}
  [DivisionRing k]

noncomputable instance : DivisionRing (Series h k) :=
  have : Nontrivial (Series h k) := ⟨⟨1, 0, fun e => one_ne_zero (α := k) <|
    (Set.indicator_of_mem (Set.mem_singleton (1 : G)) (1 : G → k)).symm.trans
      (congrFun (congrArg Series.coeff e) 1)⟩⟩
  DivisionRing.ofIsUnitOrEqZero fun x => or_iff_not_imp_right.2 (isUnit_of_ne_zero x)

private theorem mem_of_mul {H : Subgroup G} {x y : Series h k} (hx : support x.coeff ⊆ H)
    (hy : support y.coeff ⊆ H) : support (x * y).coeff ⊆ H := fun g hg => by
  obtain ⟨a, ha⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hg)
  simpa using H.mul_mem (hx (left_ne_zero_of_mul ha)) (hy (right_ne_zero_of_mul ha))

private theorem mem_of_inv {H : Subgroup G} {x : Series h k} (hx : support x.coeff ⊆ H) :
    support (x⁻¹).coeff ⊆ H := by
  rcases eq_or_ne x 0 with rfl | hx'
  · rw [inv_zero]
    exact hx
  set z : Series h k := ⟨Set.indicator H (x⁻¹).coeff, (x⁻¹).wellFoundedOn_support.subset <|
    Set.support_indicator.subset.trans Set.inter_subset_right⟩
  have hz : support z.coeff ⊆ H := Set.support_indicator_subset
  have : x * z = 1 := by
    ext g
    by_cases hg : g ∈ H
    · rw [← mul_inv_cancel₀ hx']
      refine finsum_congr fun a => ?_
      by_cases ha : x.coeff a = 0
      · rw [ha, zero_mul, zero_mul]
      · rw [show z.coeff (a⁻¹ * g) = _ from
          Set.indicator_of_mem (H.mul_mem (H.inv_mem (hx ha)) hg) _]
    · rw [notMem_support.1 fun e => hg (mem_of_mul hx hz e)]
      exact (Set.indicator_of_notMem (fun e : g = 1 => hg (e ▸ H.one_mem)) (1 : G → k)).symm
  rwa [inv_eq_of_mul_eq_one_right this]

/-- For a subgroup `H` of a bi-ordered group, the division subring of the series in which only
elements of `H` occur: the Malcev–Neumann series of `H` within those of the group.

See more: standard textbooks -/
def subfield (h : Group.IsBiOrdering r) (k : Type*) [DivisionRing k] (H : Subgroup G) :
    Subfield (Series h k) where
  carrier := {x | support x.coeff ⊆ H}
  mul_mem' := mem_of_mul
  one_mem' := (Set.support_indicator_subset (s := {1})).trans (by simp)
  add_mem' hx hy := (support_add _ _).trans (Set.union_subset hx hy)
  zero_mem' := by
    change support (0 : G → k) ⊆ H
    simp
  neg_mem' {x} hx := by
    change support (-x.coeff) ⊆ H
    rwa [support_neg]
  inv_mem' _ := mem_of_inv

end Published2.MalcevNeumann
