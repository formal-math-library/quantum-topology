import Canon.Topology.Knot.Polynomial.Existence.Final

namespace Khovanov.Code.Params

/-- All the axioms of an oriented skein value hold for `Params.value`. -/
theorem isVal_value {S : Type*} [CommRing S]
    (Q : Params S) :
    Q.IsVal Q.value := by
  have ind := Q.ih_all
  refine ⟨fun s t hs ht ⟨e⟩ => Q.value_oiso ind s t hs ht e,
    fun s hs k => Q.value_skein s hs k,
    fun s p k hs hk hp => Q.value_curl ind s p k hs hk hp,
    fun s p q k l hs hk hpq hp hq hkl =>
      Q.value_bigon ind s p q k l hs hk hpq hp hq hkl,
    fun s t ht hs hst => Q.value_r3 ind s t ht hs hst,
    ?_, ?_⟩
  all_goals
    intro s hs hfree
    refine (Q.value_of_card_zero s hs).trans ?_
    rw [hfree, pow_zero]

end Khovanov.Code.Params

namespace Khovanov.PlaneDiagram

open Code LinkCode OCode Params

/-- The code of a diagram without crossings has no crossings either, and its free circles
are counted by the components of the diagram. -/
theorem code_of_crossings_eq_empty
    {E : PlaneDiagram} (hE : E.crossings = ∅) :
    IsEmpty (code E).C ∧
      (code E).free = E.n := by
  have hC : IsEmpty E.crossings := by
    rw [hE]
    infer_instance
  have hP : IsEmpty (Pass E) := ⟨fun p => hC.false p.cross⟩
  refine ⟨hC, ?_⟩
  show freeCount E = E.n
  unfold freeCount
  rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
  intro _ _ p
  exact (hP.false p).elim

variable {S : Type*} [CommRing S]

/-- Without crossings, the normalised value of a diagram is `δ^{n-1}`; for the empty diagram
`n = 0` this reads as `1`. -/
theorem wval_of_crossings_eq_empty
    (Q : Params S) (v : Sˣ) {E : PlaneDiagram}
    (hE : E.crossings = ∅) :
    wval Q.value v (ocode E) =
      Q.δ ^ (E.n - 1) := by
  obtain ⟨hC, hcount⟩ := code_of_crossings_eq_empty hE
  have hval := Q.value_of_card_zero (ocode E) hC
  have hwr : (ocode E).wr = 0 := by
    haveI : IsEmpty (ocode E).M.C := hC
    simp [OCode.wr]
  rw [wval, hwr, zpow_zero, Units.val_one, one_mul, hval]
  exact congrArg (fun k => Q.δ ^ (k - 1)) hcount

end Khovanov.PlaneDiagram
