/-
Tests for direct sums of weight representations.
-/
import Canon.Published3.QuantumGroup.WeightRepDirectSum
import Canon.Published3.QuantumGroup.WeightRepSum.Sanity
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Direct sums of weight representations, tested

* The inclusions make the direct sum a coproduct.
* A summand is included and projected back identically, and projected to zero in other summands; for
  finite families the projections followed by the inclusions add up to the identity.  So the direct
  sum of a finite family is a biproduct.
-/

namespace Published3.QuantumGroup.WeightRep.DirectSumSanity

universe u

open CategoryTheory DirectSum _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}
  {ι : Type} [DecidableEq ι] (M : ι → WeightRep D k q)

/-- Including a summand and projecting back is the identity. -/
theorem incl_proj_self (j : ι) : directSumIncl M j ≫ directSumProj M j = 𝟙 (M j) :=
  hom_ext (component_comp_lof_same (M := fun j => (M j).V) k j)

/-- Including a summand and projecting to another one is zero. -/
theorem incl_proj_of_ne {j l : ι} (hjl : j ≠ l) : directSumIncl M j ≫ directSumProj M l = 0 :=
  hom_ext (LinearMap.ext fun v => of_eq_of_ne (β := fun j => (M j).V) j l v hjl.symm)

/-- For a finite family the projections followed by the inclusions add up to the identity. -/
theorem sum_proj_incl [Fintype ι] :
    ∑ j, directSumProj M j ≫ directSumIncl M j = 𝟙 (directSum M) := by
  refine hom_ext ((map_sum (homSubmodule (directSum M) (directSum M)).subtype _ _).trans ?_)
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.sum_apply]
  exact DirectSum.sum_univ_of (β := fun j => (M j).V) v

/-- **The inclusions make the direct sum a coproduct** of weight representations. -/
theorem nonempty_isColimit :
    Nonempty (Limits.IsColimit (Limits.Cofan.mk (directSum M) (directSumIncl M))) := by
  have h (s : Limits.Cofan M) :=
    SumSanity.existsUnique_of_incl M (directSumIncl M) (fun _ => rfl) s.pt s.inj
  exact ⟨Limits.Cofan.IsColimit.mk _ (fun s => (h s).choose) (fun s => (h s).choose_spec.1)
    fun s m hm => (h s).choose_spec.2 m hm⟩

end Published3.QuantumGroup.WeightRep.DirectSumSanity
