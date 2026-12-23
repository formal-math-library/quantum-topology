/-
Tests for the coefficients of the Kauffman bracket of a virtual tangle diagram.
-/
import Canon.Published3.VirtualTangle.BracketCoeff
import Canon.Published3.VirtualTangle.StateWeight.Sanity

/-!
# The coefficients of the Kauffman bracket of a tangle, tested

* The coefficients add up to the sum over all states, only matchings have a coefficient, and for
  diagrams in the disk only those without crossings.  Two records of one diagram have the same
  coefficients.
* The coefficients of a crossing, of a strand with a curl, and of two strands with two crossings
  that the second Reidemeister move removes.
-/

namespace Published3.VirtualTangleDiagram.BracketCoeffSanity

open BarNatan BarNatan.TangleDiagram

variable {k : ℕ} {R : Type*}

/-! ### Properties -/

/-- The coefficients add up to the sum over all states. -/
theorem sum_bracketCoeff [CommSemiring R] (D : VirtualTangleDiagram k) (u v δ : R) :
    ∑ σ, bracketCoeff D u v δ σ = ∑ s, stateWeight D u v δ s :=
  Finset.sum_fiberwise _ _ _

/-- Only matchings have a coefficient. -/
theorem bracketCoeff_eq_zero [CommSemiring R] (D : VirtualTangleDiagram k) (u v δ : R)
    (σ : Fin k → Fin k) (q : Fin k) (h : σ (σ q) ≠ q ∨ σ q = q) : bracketCoeff D u v δ σ = 0 := by
  refine Finset.sum_eq_zero fun s hs => ?_
  obtain rfl := (Finset.mem_filter.1 hs).2
  have := Sanity.stateMatching_stateMatching D s q
  tauto

/-- For a diagram in the disk only crossingless matchings have a coefficient. -/
theorem bracketCoeff_eq_zero_of_crossing [CommSemiring R] (D : VirtualTangleDiagram k)
    (h : D.arcs.IsDrawable) (u v δ : R) (σ : Fin k → Fin k) (p q : Fin k) (h1 : p < q)
    (h2 : q < σ p) (h3 : σ p ≤ σ q) : bracketCoeff D u v δ σ = 0 := by
  refine Finset.sum_eq_zero fun s hs => ?_
  obtain rfl := (Finset.mem_filter.1 hs).2
  exact absurd (Sanity.stateMatching_crossingless D h s p q h1 h2) h3.not_gt

/-- Two records of one diagram have the same coefficients. -/
theorem bracketCoeff_eq_of_isIso [CommSemiring R] {D D' : VirtualTangleDiagram k} (h : IsIso D D')
    (u v δ : R) (σ : Fin k → Fin k) : bracketCoeff D' u v δ σ = bracketCoeff D u v δ σ := by
  obtain ⟨e, he⟩ := Sanity.exists_stateMatching_eq_of_isIso h
  have key : ∀ (s : Fin D'.numCrossings → Bool) (b : Bool),
      (Finset.univ.filter fun c => s c = b).card =
        (Finset.univ.filter fun c => (s ∘ e) c = b).card := fun s b =>
    (Finset.card_equiv e fun c => by simp).symm
  refine Finset.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) (fun s => ?_) fun s _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, (he s).1]
    rfl
  · unfold stateWeight
    rw [key, key, (he s).2]
    rfl

/-! ### Diagrams with one crossing -/

/-- The coefficients of a diagram with one crossing. -/
theorem bracketCoeff_one [CommSemiring R] (arcs : ArcDiagram (Fin 1) (fun _ => 4) k)
    (o : Fin 1 → Bool) (u v δ : R) (σ : Fin k → Fin k) : bracketCoeff ⟨1, arcs, o⟩ u v δ σ =
      (if stateMatching ⟨1, arcs, o⟩ (fun _ => false) = σ then
        u * δ ^ (resolution ⟨1, arcs, o⟩ fun _ => false).loops else 0) +
      if stateMatching ⟨1, arcs, o⟩ (fun _ => true) = σ then
        v * δ ^ (resolution ⟨1, arcs, o⟩ fun _ => true).loops else 0 := by
  unfold bracketCoeff
  rw [Finset.sum_filter, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  have hf : (Equiv.funUnique (Fin 1) Bool).symm false = fun _ => false := rfl
  have ht : (Equiv.funUnique (Fin 1) Bool).symm true = fun _ => true := rfl
  rw [hf, ht]
  simp [stateWeight]

/-- The `A`-smoothing of a crossing turns right when one enters along the under strand. -/
theorem bracketCoeff_crossing [CommSemiring R] (o : Bool) (u v δ : R) :
    bracketCoeff ⟨1, ArcDiagram.radial 4, fun _ => o⟩ u v δ ![3, 2, 1, 0] = (if o then v else u) ∧
      bracketCoeff ⟨1, ArcDiagram.radial 4, fun _ => o⟩ u v δ ![1, 0, 3, 2] =
        if o then u else v := by
  have hm : ∀ o b : Bool, stateMatching ⟨1, ArcDiagram.radial 4, fun _ => o⟩ (fun _ => b) =
      if o = b then ![3, 2, 1, 0] else ![1, 0, 3, 2] := by decide +kernel
  have hl : ∀ o b : Bool,
      (resolution ⟨1, ArcDiagram.radial 4, fun _ => o⟩ fun _ => b).loops = 0 := by decide +kernel
  have hn : (![3, 2, 1, 0] : Fin 4 → Fin 4) ≠ ![1, 0, 3, 2] := by decide
  rw [bracketCoeff_one, bracketCoeff_one, hm, hm, hl, hl]
  cases o <;> simp [hn, hn.symm]

/-- In the Kauffman bracket a curl in a strand counts as the factor `-A ^ 3` or as its inverse. -/
theorem bracketCoeff_curl [CommRing R] (A : Rˣ) (o : Bool) :
    bracketCoeff ⟨1, tableArcs 2 1 ![2, 5, 0, 4, 3, 1] (by decide) (by decide), fun _ => o⟩
      (A : R) (↑A⁻¹ : R) (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ![1, 0] =
        -(if o then (↑A⁻¹ : R) else A) ^ 3 := by
  have hm : ∀ o b : Bool, stateMatching ⟨1, tableArcs 2 1 ![2, 5, 0, 4, 3, 1] (by decide)
      (by decide), fun _ => o⟩ (fun _ => b) = ![1, 0] := by decide +kernel
  have hl : ∀ o b : Bool, (resolution ⟨1, tableArcs 2 1 ![2, 5, 0, 4, 3, 1] (by decide) (by decide),
      fun _ => o⟩ fun _ => b).loops = if o = b then 1 else 0 := by decide +kernel
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  rw [bracketCoeff_one, hm, hm, hl, hl]
  cases o
  · simp only [if_true, Bool.false_eq_true, if_false, pow_one, pow_zero, mul_one]
    linear_combination (-(↑A⁻¹ : R)) * hA
  · simp only [if_true, Bool.true_eq_false, if_false, pow_one, pow_zero, mul_one]
    linear_combination (-(A : R)) * hA

/-! ### The second Reidemeister move -/

/-- Two crossings of two vertical strands, one on top of the other, at which the same strand is
over. In the Kauffman bracket the vertical strands have the coefficient `1` and the two arcs that
turn back have the coefficient `0`. -/
theorem bracketCoeff_bigon [CommRing R] (A : Rˣ) :
    bracketCoeff ⟨2, tableArcs 4 2 ![8, 9, 6, 7, 11, 10, 2, 3, 0, 1, 5, 4] (by decide) (by decide),
        ![true, false]⟩ (A : R) (↑A⁻¹ : R) (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ![3, 2, 1, 0] = 1 ∧
      bracketCoeff ⟨2, tableArcs 4 2 ![8, 9, 6, 7, 11, 10, 2, 3, 0, 1, 5, 4] (by decide)
        (by decide), ![true, false]⟩ (A : R) (↑A⁻¹ : R) (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)
        ![1, 0, 3, 2] = 0 := by
  have hm : ∀ b b' : Bool, stateMatching ⟨2, tableArcs 4 2 ![8, 9, 6, 7, 11, 10, 2, 3, 0, 1, 5, 4]
      (by decide) (by decide), ![true, false]⟩ ![b, b'] =
        if b = true ∧ b' = false then ![3, 2, 1, 0] else ![1, 0, 3, 2] := by decide +kernel
  have hl : ∀ b b' : Bool, (resolution ⟨2, tableArcs 4 2 ![8, 9, 6, 7, 11, 10, 2, 3, 0, 1, 5, 4]
      (by decide) (by decide), ![true, false]⟩ ![b, b']).loops =
        if b = false ∧ b' = true then 1 else 0 := by decide +kernel
  have hn : (![3, 2, 1, 0] : Fin 4 → Fin 4) ≠ ![1, 0, 3, 2] := by decide
  have hc : ∀ b b' x : Bool, (Finset.univ.filter fun c : Fin 2 => ![b, b'] c = x).card =
      (if b = x then 1 else 0) + if b' = x then 1 else 0 := by decide
  have hs : ∀ f : (Fin 2 → Bool) → R, ∑ s, f s =
      f ![true, true] + f ![true, false] + (f ![false, true] + f ![false, false]) := fun f => by
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp
  unfold bracketCoeff
  rw [Finset.sum_filter, Finset.sum_filter, hs, hs, hm, hm, hm, hm]
  unfold stateWeight
  rw [hl, hl, hl, hl]
  constructor
  · simp [hn.symm, hc]
  · simp [hn, hc]
    ring

end Published3.VirtualTangleDiagram.BracketCoeffSanity
