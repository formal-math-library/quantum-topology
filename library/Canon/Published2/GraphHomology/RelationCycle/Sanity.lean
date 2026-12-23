import Canon.Published2.GraphHomology.RelationCycle
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the cycles of the relations of a group
-/

namespace Published2.GraphHomology.RelationCycleSanity

open Graph

variable {ι G : Type*} [Group G] {ν : ι → G}

/-- A relation goes to the cycle of the edge path that starts at the unit and reads a word for it.
-/
theorem relationCycle_mk {w : List (ι × Bool)} (hw : FreeGroup.mk w ∈ (FreeGroup.lift ν).ker) :
    (relationCycle ν (.ofMul ⟨.mk w, hw⟩)).1 = (pathChain ℤ (cayley ν) (cayleyPath ν 1 w)).1 :=
  congrArg Subtype.val (cayleyChain_mk ν 1 w)

/-- The conjugate of a relation by `v` goes to the cycle of the relation, translated by the value of
`v`. -/
theorem relationCycle_conj (v : FreeGroup ι) {r s : (FreeGroup.lift ν).ker}
    (h : s.1 = v * r.1 * v⁻¹) (e : G × ι × Bool) :
    (relationCycle ν (.ofMul s)).1 (FreeGroup.lift ν v * e.1, e.2) =
      (relationCycle ν (.ofMul r)).1 e := by
  have h1 : cayleyChain ν 1 s.1 = cayleyChain ν (FreeGroup.lift ν v * 1) r.1 := by
    have h2 := cayleyChain_inv ν 1 v
    rw [h, cayleyChain_mul, cayleyChain_mul, map_mul, MonoidHom.mem_ker.1 r.2, mul_one, h2, one_mul,
      add_neg_cancel_comm]
  exact (congrFun (congrArg Subtype.val h1) _).trans (cayleyChain_translate ν 1 _ _ _)

/-- In the cyclic group of order three with its generator `a`, the relation `a³` goes to the cycle
that runs once over every edge. -/
theorem relationCycle_zmod_three
    {r : (FreeGroup.lift fun _ : Unit => Multiplicative.ofAdd (1 : ZMod 3)).ker}
    (hr : r.1 = .of () ^ 3) (g : Multiplicative (ZMod 3)) :
    (relationCycle _ (.ofMul r)).1 (g, (), true) = 1 := by
  obtain ⟨r, h⟩ := r
  obtain rfl : r = .mk [((), true), ((), true), ((), true)] := hr
  rw [relationCycle_mk, pathChain_apply]
  revert g
  decide

end Published2.GraphHomology.RelationCycleSanity
