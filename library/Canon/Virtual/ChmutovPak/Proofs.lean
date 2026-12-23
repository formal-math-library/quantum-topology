import Canon.Lemmas.RibbonGraph.BoundaryBound
import Canon.Lemmas.RibbonGraph.SignedTerm
import Canon.Lemmas.Virtual.StateBands
import Canon.Virtual.ChmutovPak.Statements

/-!
# Proof of the theorem of Chmutov and Pak
-/

namespace Virtual.LinkDiagram

open Combinatorics

/-- The theorem of Chmutov and Pak for the three-variable bracket of a checkerboard colourable
virtual link diagram.

Route: the standard state sum proof, one spanning subgraph for each state.  The edges are the
classical crossings (`Virtual.LinkDiagram.exists_ribbonGraph_edgeEquiv`); a subgraph goes to the
state that joins the black corners exactly at its edges, and its boundary circles are the curves
of that state (`Virtual.LinkDiagram.numBoundary_ribbonGraph`, by the cycle count
`Equiv.Perm.card_cycles_mul_of_first_return`); the two terms then agree
(`Combinatorics.RibbonGraph.signedTerm_eq`), the exponent of `z` being no negative number
(`Combinatorics.RibbonGraph.numBoundary_le`).  No published lemma is used. -/
theorem bracketABd_eq_signedBollobasRiordan_proved (D : LinkDiagram)
    (χ : Fin D.code.numCrossings × ZMod 4 → Bool)
    (hχ : D.IsCheckerboardColouring χ) (K : Type*) [Field K] (a b c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    let G := D.ribbonGraph χ hχ
    let A := a ^ 2
    let B := b ^ 2
    let d := c ^ 2
    (D.bracketABd.coeff.sum fun e m => (m : K) * (A ^ e.1.1 * B ^ e.1.2 * d ^ e.2)) =
      A ^ G.underlyingGraph.rank Set.univ * B ^ G.underlyingGraph.nullity Set.univ *
        d ^ ((G.underlyingGraph.numComponentsB : ℤ) - 1) *
        ((G.signedBollobasRiordan (D.negativeEdges χ hχ)).coeff.sum fun e m =>
          (m : K) * ((b * c / a) ^ e.1.1 * (a * c / b) ^ e.1.2 * (1 / d) ^ e.2)) := by
  classical
  intro G A B d
  have hA : A ≠ 0 := pow_ne_zero 2 ha
  have hB : B ≠ 0 := pow_ne_zero 2 hb
  have hd : d ≠ 0 := pow_ne_zero 2 hc
  let _ : Fintype G.Edge := Fintype.ofFinite _
  obtain ⟨e, he⟩ := exists_ribbonGraph_edgeEquiv hχ
  let base : D.ClassicalCrossing → Bool := fun x => D.code.isOver (x.1, 0) == χ (x.1, 0)
  let Φ : Finset G.Edge ≃ D.State :=
    { toFun := fun F x => base x == decide (e.symm x ∈ F)
      invFun := fun s => Finset.univ.filter fun x => s (e x) = base (e x)
      left_inv := fun F => by
        ext x
        simp only [Finset.mem_filter, e.symm_apply_apply]
        by_cases hx : x ∈ F <;> simp [hx]
      right_inv := fun s => by
        funext x
        show (base x == decide (e.symm x ∈ Finset.univ.filter fun y => s (e y) = base (e y))) = s x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
        cases base x <;> cases s x <;> rfl }
  set N := D.negativeEdges χ hχ with hN
  have hneg : ∀ x, base (e x) = decide (x ∈ N) := by
    intro x
    obtain ⟨h, rfl⟩ : ∃ h, G.edgeOf h = x := Quotient.exists_rep x
    rw [he h]
    show (D.code.isOver (h.1.1, 0) == χ (h.1.1, 0)) = _
    rw [hχ.isOver_black h]
    have := mem_negativeEdges_iff hχ h
    by_cases ho : D.code.isOver h.1 = true
    · rw [ho, decide_eq_true (this.2 ho)]
    · rw [Bool.not_eq_true] at ho
      rw [ho, decide_eq_false fun hm => by simp [this.1 hm] at ho]
  have hmem : ∀ F x, Φ F (e x) = (decide (x ∈ N) == decide (x ∈ F)) := fun F x => by
    show (base (e x) == decide (e.symm (e x) ∈ F)) = _
    rw [e.symm_apply_apply, hneg]
  have hcount : ∀ F v, (Finset.univ.filter fun x => Φ F x = v).card =
      (Finset.univ.filter fun x : G.Edge => (decide (x ∈ N) == decide (x ∈ F)) = v).card :=
    fun F v => Finset.card_equiv e.symm fun x => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hmem F (e.symm x), e.apply_symm_apply]
  rw [bracketABd, RibbonGraph.signedBollobasRiordan, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_sum, ← Finsupp.sum_finsetSum_index (fun _ => by simp)
      (fun _ _ _ => by push_cast; ring),
    ← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
    Finset.mul_sum]
  refine (Fintype.sum_equiv Φ _ _ fun F => ?_).symm
  simp only [AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [Int.cast_one, one_mul]
  have hbc : G.numBoundary ↑F = D.numCircles (Φ F) := by
    refine numBoundary_ribbonGraph hχ _ _ fun h => ?_
    have hb : base ⟨h.1.1, h.2.1⟩ = D.code.isOver h.1 := hχ.isOver_black h
    show G.edgeOf h ∈ (↑F : Set G.Edge) ↔
      (base ⟨h.1.1, h.2.1⟩ == decide (e.symm ⟨h.1.1, h.2.1⟩ ∈ F)) = D.code.isOver h.1
    rw [← he h, e.symm_apply_apply, he h, hb, Finset.mem_coe]
    by_cases hh : (D.ribbonGraph χ hχ).edgeOf h ∈ F <;> cases D.code.isOver h.1 <;> simp [G, hh]
  rw [hcount, hcount, ← hbc]
  -- the numbers of positive and negative edges inside and outside `F`
  set ep := (F.filter fun x => x ∉ N).card with hep
  set em := (F.filter fun x => x ∈ N).card with hem
  set fp := (Fᶜ.filter fun x => x ∉ N).card with hfp
  set fm := (Fᶜ.filter fun x => x ∈ N).card with hfm
  have hF : F.card = ep + em := by
    rw [hep, hem, add_comm, Finset.card_filter_add_card_filter_not]
  have hFc : Fᶜ.card = fp + fm := by
    rw [hfp, hfm, add_comm, Finset.card_filter_add_card_filter_not]
  have hα : (Finset.univ.filter fun x : G.Edge =>
      (decide (x ∈ N) == decide (x ∈ F)) = false).card = ep + fm := by
    rw [hep, hfm, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter disjoint_compl_right)]
    congr 1
    ext x
    by_cases h1 : x ∈ N <;> by_cases h2 : x ∈ F <;> simp [h1, h2]
  have hβ : (Finset.univ.filter fun x : G.Edge =>
      (decide (x ∈ N) == decide (x ∈ F)) = true).card = em + fp := by
    rw [hem, hfp, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter disjoint_compl_right)]
    congr 1
    ext x
    by_cases h1 : x ∈ N <;> by_cases h2 : x ∈ F <;> simp [h1, h2]
  have hm : (↑F ∩ N).ncard = em := by
    rw [hem, ← Set.ncard_coe_finset, Finset.coe_filter]
    rfl
  have hm' : (N \ ↑F).ncard = fm := by
    rw [hfm, ← Set.ncard_coe_finset, Finset.coe_filter]
    congr 1
    ext x
    simp [and_comm]
  have h1 := G.rank_add_numComponentsOn ↑F
  have h2 := G.rank_add_numComponentsOn Set.univ
  have h3 := G.nullity_add_rank ↑F
  have h4 := G.nullity_add_rank Set.univ
  have h5 := G.numBoundary_le F
  have h6 : (Set.univ : Set G.Edge).ncard = F.card + Fᶜ.card := by
    rw [Finset.card_add_card_compl, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [Set.ncard_coe_finset] at h3
  rw [hα, hβ, hm, hm', RibbonGraph.numComponentsB_underlyingGraph]
  simp only [← zpow_natCast, one_div]
  push_cast [Nat.cast_sub h5]
  rw [← sub_add_eq_add_sub]
  exact RibbonGraph.signedTerm_eq (A := A) (B := B) (d := d) (u := b * c / a) (w := a * c / b)
    (V := (Nat.card (BlackRegion hχ) : ℤ)) (rG := (G.underlyingGraph.rank Set.univ : ℤ))
    (r := (G.underlyingGraph.rank ↑F : ℤ)) (ep := (ep : ℤ)) (em := (em : ℤ)) (fp := (fp : ℤ))
    (fm := (fm : ℤ)) (kG := (G.numComponentsOn Set.univ : ℤ))
    (nG := (G.underlyingGraph.nullity Set.univ : ℤ)) (j := (G.numComponentsOn ↑F : ℤ))
    (n := (G.underlyingGraph.nullity ↑F : ℤ)) (b := (G.numBoundary ↑F : ℤ))
    hA hB hd (by simp only [A, B, d]; field_simp) (by simp only [d]; field_simp)
    (by omega) (by omega) (by omega) (by omega)

end Virtual.LinkDiagram
