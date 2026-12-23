import Canon.Topology.Knot.ColoredJones.QuantumTrace
import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.Lift
import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.GeneratorBraidRelation


noncomputable section

namespace QuantumSlTwo.QuantumTraceFurtherChecks

open QuantumSlTwo

theorem sigma_braidWord {n : ℕ} (i j : Fin (n - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map
        (BraidGroup.sigma (n := n))).prod =
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map
        (BraidGroup.sigma (n := n))).prod := by
  have := PresentedGroup.one_of_mem (rels := (CoxeterMatrix.A (n - 1)).braidRelationsSet)
    ⟨(i, j), rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    map_list_prod, List.map_map] at this
  exact mul_inv_eq_one.1 this

theorem sigma_commute_of_far {n : ℕ} (i j : Fin (n - 1))
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Commute (BraidGroup.sigma i) (BraidGroup.sigma j) := by
  have hm : ∀ a b : Fin (n - 1), (a : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ a →
      CoxeterMatrix.A (n - 1) a b = 2 := by
    intro a b hab
    show (if a = b then 1 else _) = 2
    rw [if_neg (by rintro rfl; omega), if_neg (by omega)]
  have := sigma_braidWord i j
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hm i j h, hm j i h.symm] at this
  have h' :
      BraidGroup.sigma i * BraidGroup.sigma j = BraidGroup.sigma j * BraidGroup.sigma i := by
    simpa only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      using this
  exact h'

theorem sigma_braid {n : ℕ} (i j : Fin (n - 1)) (h : (j : ℕ) = i + 1) :
    BraidGroup.sigma i * (BraidGroup.sigma j * BraidGroup.sigma i) =
      BraidGroup.sigma j * (BraidGroup.sigma i * BraidGroup.sigma j) := by
  have hm : ∀ a b : Fin (n - 1), (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a →
      CoxeterMatrix.A (n - 1) a b = 3 := by
    intro a b hab
    show (if a = b then 1 else _) = 3
    rw [if_neg (by rintro rfl; omega), if_pos (by omega)]
  have := sigma_braidWord i j
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hm i j (.inl h.symm),
    hm j i (.inr h.symm)] at this
  simpa only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    using this.symm

theorem heq_of_directSum_of {m : ℕ} {c c₁ c₂ : Fin m → ℕ} (hc : c₁ = c₂)
    (A : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₁)
    (B : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₂)
    (h : ∀ x, (DirectSum.of (fun d : Fin m → ℕ => TensorRep (RatFunc ℚ) d) c₁ (A x) :
        SlTwoBraidRep.ColoredTensor m) = DirectSum.of _ c₂ (B x)) : A ≍ B := by
  subst hc
  exact heq_of_eq (LinearMap.ext fun x =>
    DirectSum.of_injective (β := fun d : Fin m → ℕ => TensorRep (RatFunc ℚ) d) c₁ (h x))

theorem braidWordRep_eq_of_wordBraid_eq {m : ℕ} {u v : List (Fin (m - 1) × Bool)}
    (h : SlTwoBraidRep.wordBraid u = SlTwoBraidRep.wordBraid v) (c : Fin m → ℕ) :
    braidWordColoring c u = braidWordColoring c v ∧
      matrixCoord (RatFunc ℚ) (braidWordRep c u) = matrixCoord (RatFunc ℚ) (braidWordRep c v) := by
  have hcol : braidWordColoring c u = braidWordColoring c v := by
    rw [BraidWordColoring.coloring m c u, BraidWordColoring.coloring m c v, h]
  refine ⟨hcol, BraidWordCoordinates.matrixCoord_congr_heq hcol ?_⟩
  have hR := ColoredBraidLift.gen_relators BraidRelation.generatorBraidRel m
  have hE : ColoredGenerator.wordEquiv u = ColoredGenerator.wordEquiv v := by
    rw [← ColoredBraidLift.toHomOf_wordBraid m hR u, ← ColoredBraidLift.toHomOf_wordBraid m hR v,
      h]
  refine heq_of_directSum_of hcol _ _ fun x => ?_
  rw [← ColoredGenerator.wordEquiv_of, ← ColoredGenerator.wordEquiv_of, hE]

theorem braidWordRep_eq_of_braidMoves {m : ℕ} {u v : List (Fin (m - 1) × Bool)}
    (h : Relation.EqvGen (fun x y : List (Fin (m - 1) × Bool) =>
      ∃ p q a b : List (Fin (m - 1) × Bool), x = p ++ a ++ q ∧ y = p ++ b ++ q ∧
        ((∃ i ε, a = [(i, ε), (i, !ε)] ∧ b = []) ∨
         (∃ i j : Fin (m - 1), ∃ ε η, ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) ∧
            a = [(i, ε), (j, η)] ∧ b = [(j, η), (i, ε)]) ∨
         (∃ i j : Fin (m - 1), (j : ℕ) = i + 1 ∧
            a = [(i, true), (j, true), (i, true)] ∧ b = [(j, true), (i, true), (j, true)])))
      u v)
    (c : Fin m → ℕ) :
    braidWordColoring c u = braidWordColoring c v ∧
      matrixCoord (RatFunc ℚ) (braidWordRep c u) = matrixCoord (RatFunc ℚ) (braidWordRep c v) := by
  have hw : SlTwoBraidRep.wordBraid u = SlTwoBraidRep.wordBraid v := by
    induction h with
    | rel x y hxy =>
      obtain ⟨p, q, a, b, rfl, rfl, hab⟩ := hxy
      rw [BraidWordColoring.wordBraid_append, BraidWordColoring.wordBraid_append,
        BraidWordColoring.wordBraid_append, BraidWordColoring.wordBraid_append]
      congr 2
      rcases hab with ⟨i, ε, rfl, rfl⟩ | ⟨i, j, ε, η, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
      · cases ε <;>
          simp only [SlTwoBraidRep.wordBraid, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, mul_one, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true,
            if_false, inv_mul_cancel, mul_inv_cancel]
      · have hc := sigma_commute_of_far (n := m) i j hij
        cases ε <;> cases η <;>
          simp only [SlTwoBraidRep.wordBraid, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, mul_one, Bool.false_eq_true, if_true, if_false]
        · exact hc.inv_inv.eq
        · exact hc.inv_left.eq
        · exact hc.inv_right.eq
        · exact hc.eq
      · simp only [SlTwoBraidRep.wordBraid, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, if_true]
        exact sigma_braid i j hij
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact braidWordRep_eq_of_wordBraid_eq hw c

theorem fPlus_two_two_one_zero_one :
    fPlus 2 2 1 0 1 =
      -((RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) -
        (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))) := by
  have h1 : qFalling 1 1 = qBracket 1 := by norm_num [qFalling]
  have hb : qBinom 1 1 = 1 := by
    rw [qBinom, div_self]
    rw [h1]
    exact QBinomial.qBracket_ne_zero one_ne_zero
  rw [fPlus]
  norm_num [hb, h1, qBracket]

theorem fMinus_two_two_zero_one_one :
    fMinus 2 2 0 1 1 =
      (RatFunc.X : RatFunc ℚ) ^ (-1 : ℤ) * ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) -
        (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ)) := by
  have h1 : qFalling 1 1 = qBracket 1 := by norm_num [qFalling]
  have hb : qBinom 1 1 = 1 := by
    rw [qBinom, div_self]
    rw [h1]
    exact QBinomial.qBracket_ne_zero one_ne_zero
  rw [fMinus]
  norm_num [hb, h1, qBracket]

end QuantumSlTwo.QuantumTraceFurtherChecks
