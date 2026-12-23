import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.KnotCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.IrreducibleBraiding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.ModuleSide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Sign

/-!
# The coloured Jones function of a closed braid as a trace of letters

The Kauffman brackets of the cables of an ascending closed braid, combined into the framed coloured
Jones function, are the trace of the matrices of its letters against the pivotal weights, the
variable `A` being the square root of the quantum parameter.

## Main results

* `Canon.RankOneBridge.framedColoredJones_closureDiagram`
-/

noncomputable section

open Finset

namespace Canon.RankOneBridge

open BraidGroup BraidWord MelvinMorton QHolonomicity

variable {J : Type*} {g : J → ℕ} {n : ℕ} {w : BraidWord n}
  {hw : ∀ p, IsTouched w p} {colour : Fin n → J} {nC : w.closureDiagram.Component → ℕ}

section Colours

variable (hcol : ∀ p q, (toPerm (ofWord w)).SameCycle p q → colour p = colour q)
include hcol

include hw in
/-- The colour of the strand of a visit does not change on the way round the link. -/
theorem colour_visitTop_nextVisit (v : Fin w.length × Bool) :
    colour (visitTop w (w.closureDiagram.nextVisit v)) = colour (visitTop w v) :=
  hcol _ _ (sameCycle_visitTop_nextVisit hw v)

/-- The edge round the axis in a position has the colour of that position. -/
theorem colour_visitTop_edgeAt (p : Fin n) : colour (visitTop w (edgeAt hw 0 p)) = colour p := by
  have h := sameCycle_visitTop_edgeAt hw (Nat.zero_le w.length) p
  rw [topOf_zero] at h
  exact hcol _ _ h

end Colours

/-- The colour of the component of a visit. -/
theorem colours_componentAt (hnC : ∀ p, nC (axisComponent hw p) = g (colour p) + 1)
    (v : Fin w.length × Bool) :
    nC (w.closureDiagram.componentAt v) = g (colour (visitTop w v)) + 1 := by
  rw [componentAt_eq_axisComponent hw, hnC]

/-- A closed braid in which every position is touched has no free circle. -/
theorem numFreeCircles_closureDiagram (hw : ∀ p, IsTouched w p) :
    w.closureDiagram.numFreeCircles = 0 := by
  show (univ.filter fun p => ∀ c, ¬ w.Touches c p).card = 0
  exact card_eq_zero.2 <| filter_eq_empty_iff.2 fun p _ hp => (hw p).elim hp

variable (hw) in
/-- The signs of the normalisation of the framed function and of the pivots cancel. -/
theorem prod_negOnePow_mul (nC : w.closureDiagram.Component → ℕ) :
    (∏ i, (((nC i : ℤ) - 1) * (w.closureDiagram.selfWrithe i + 1)).negOnePow) *
      ∏ q, ((nC (axisComponent hw q) : ℤ) - 1).negOnePow = 1 := by
  classical
  have hsurj : ∀ i : w.closureDiagram.Component, ∃ p, axisComponent hw p = i := by
    rintro (x | k)
    · obtain ⟨v, hv⟩ := w.closureDiagram.exists_componentAt_eq x
      exact ⟨visitTop w v, (componentAt_eq_axisComponent hw v).symm.trans hv⟩
    · exact (Fin.cast (numFreeCircles_closureDiagram hw) k).elim0
  rw [← prod_fiberwise univ (axisComponent hw)
      fun q => ((nC (axisComponent hw q) : ℤ) - 1).negOnePow,
    ← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  rw [prod_congr rfl fun q hq => by rw [(mem_filter.1 hq).2], prod_const, Int.negOnePow_def,
    Int.negOnePow_def, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← mul_add]
  exact Even.neg_one_zpow ((even_selfWrithe_add hw i (hsurj i)).mul_left _)

variable [Fintype J] [DecidableEq J]

variable (g) in
/-- The labelling of the edges by divided lowerings that a labelling by lowerings on the
components gives, counted from the other end. -/
def labelOf (hnC : ∀ p, nC (axisComponent hw p) = g (colour p) + 1)
    (x : ∀ v, Fin (nC (w.closureDiagram.componentAt v))) (v : Fin w.length × Bool) : Label g :=
  ⟨colour (visitTop w v), (Fin.cast (colours_componentAt hnC v) (x v)).rev⟩

omit [Fintype J] [DecidableEq J] in
/-- The label of a visit counts the lowerings from the other end. -/
theorem val_labelOf (hnC : ∀ p, nC (axisComponent hw p) = g (colour p) + 1)
    (x : ∀ v, Fin (nC (w.closureDiagram.componentAt v))) (v : Fin w.length × Bool) :
    ((labelOf g hnC x v).2 : ℕ) = g (colour (visitTop w v)) - (x v : ℕ) ∧
      (x v : ℕ) ≤ g (colour (visitTop w v)) := by
  have := (x v).isLt
  have := colours_componentAt (g := g) hnC v
  refine ⟨?_, by omega⟩
  show ((Fin.cast (colours_componentAt hnC v) (x v)).rev : ℕ) = _
  rw [Fin.val_rev, Fin.val_cast]
  omega

omit [Fintype J] in
/-- The crossings of a labelling are those of the bracket state sum, for `A` of infinite order. -/
theorem prod_colouredEntry_labelOf {A : (RatFunc ℚ)ˣ} (hA : ∀ k : ℤ, A ^ k = 1 → k = 0)
    (hcol : ∀ p q, (toPerm (ofWord w)).SameCycle p q → colour p = colour q)
    (hnC : ∀ p, nC (axisComponent hw p) = g (colour p) + 1)
    (x : ∀ v, Fin (nC (w.closureDiagram.componentAt v))) :
    ∏ c, colouredEntry g A (w.get c).2 (labelOf g hnC x (c, true)) (labelOf g hnC x (c, false))
        (labelOf g hnC x (edgeAt hw (c + 1) (visitPos w (c, false))))
        (labelOf g hnC x (edgeAt hw (c + 1) (visitPos w (c, true)))) =
      ∏ c, WeightModule.braiding A (w.closureDiagram.isPositive c)
        (WeightModule.irreducible A _) (WeightModule.irreducible A _) (x (c, true)) (x (c, false))
        (after (D := w.closureDiagram) (X := fun i => Fin (nC i)) x (c, true))
        (after (D := w.closureDiagram) (X := fun i => Fin (nC i)) x (c, false)) := by
  set l := labelOf g hnC x
  set L : Fin w.length × Bool → ℕ := fun v => (l v).2
  set h : Fin w.length × Bool → RatFunc ℚ := fun v => qFactorial (quantumUnit A) (L v)
  have hv := colours_componentAt (hw := hw) (g := g) (colour := colour) hnC
  have hrev : ∀ v, L v = g (colour (visitTop w v)) - (x v : ℕ) := fun v =>
    (val_labelOf hnC x v).1
  have hx : ∀ v, (x v : ℕ) ≤ g (colour (visitTop w v)) := fun v => (val_labelOf hnC x v).2
  have hafter : ∀ v, ((after (X := fun i => Fin (nC i)) x v : ℕ)) =
      (x (w.closureDiagram.nextVisit v) : ℕ) := fun v => by
    have key : ∀ {i i' : w.closureDiagram.Component} (e : i = i') (y : Fin (nC i)),
        ((e ▸ y : Fin (nC i')) : ℕ) = y := by
      rintro i _ rfl y
      rfl
    exact key _ _
  refine mul_right_cancel₀ (b := ∏ v, h v)
    (prod_ne_zero_iff.2 fun v _ => qFactorial_quantumUnit_ne_zero hA _) ?_
  have hpair : ∀ f : Fin w.length × Bool → RatFunc ℚ,
      ∏ v, f v = ∏ c, (f (c, true) * f (c, false)) := fun f => by
    rw [Fintype.prod_prod_type]; simp
  have hperm : ∏ v, h (w.closureDiagram.nextVisit v) = ∏ v, h v :=
    Equiv.prod_comp w.closureDiagram.nextVisit h
  have hnext := hperm.symm.trans (hpair fun v => h (w.closureDiagram.nextVisit v))
  conv_lhs => rw [hnext, ← prod_mul_distrib]
  rw [hpair h]
  refine (prod_congr rfl fun c _ => ?_).trans prod_mul_distrib
  have e₁ : edgeAt hw (c + 1) (visitPos w (c, false)) = w.closureDiagram.nextVisit (c, true) :=
    edgeAt_succ hw (c, true)
  have e₂ : edgeAt hw (c + 1) (visitPos w (c, true)) = w.closureDiagram.nextVisit (c, false) :=
    edgeAt_succ hw (c, false)
  rw [e₁, e₂]
  have c₁ := colour_visitTop_nextVisit (hw := hw) hcol (c, true)
  have c₂ := colour_visitTop_nextVisit (hw := hw) hcol (c, false)
  set N := g (colour (visitTop w (c, true)))
  set M := g (colour (visitTop w (c, false)))
  have b₁ : ∀ v, L v < g (colour (visitTop w v)) + 1 := fun v => by rw [hrev]; omega
  have key := crossingEntry_mul_gauge hA (w.get c).2 (N := N) (M := M)
    ⟨L (c, true), b₁ _⟩ ⟨L (w.closureDiagram.nextVisit (c, true)),
      lt_of_lt_of_eq (b₁ _) (congrArg (g · + 1) c₁)⟩
    ⟨L (c, false), b₁ _⟩ ⟨L (w.closureDiagram.nextVisit (c, false)),
      lt_of_lt_of_eq (b₁ _) (congrArg (g · + 1) c₂)⟩
  rw [colouredEntry, if_pos ⟨c₁.symm, c₂.symm⟩]
  refine key.trans ((congrArg₂ (· * ·) rfl ?_).trans (mul_comm _ _))
  rw [WeightModule.braiding_irreducible hA, hafter, hafter]
  have k₁ : ∀ v (N' : ℕ) (_ : g (colour (visitTop w v)) = N') (p : L v < N' + 1),
      ((⟨L v, p⟩ : Fin (N' + 1)).rev : ℕ) = (x v : ℕ) := fun v N' hN p => by
    have := hrev v
    have := hx v
    simp only [Fin.val_rev]
    omega
  have k₀ : ∀ v, (g (colour (visitTop w v)) : ℤ) =
      (nC (w.closureDiagram.componentAt v) : ℤ) - 1 := fun v => by
    have := hv v
    omega
  have hcong : ∀ {b : Bool} {N₁ M₁ a₁ b₁ a₂ b₂ N₁' M₁' a₁' b₁' a₂' b₂' : ℤ}, N₁ = N₁' →
      M₁ = M₁' → a₁ = a₁' → b₁ = b₁' → a₂ = a₂' → b₂ = b₂' →
        transitionEntry A b N₁ M₁ a₁ b₁ a₂ b₂ = transitionEntry A b N₁' M₁' a₁' b₁' a₂' b₂' := by
    intros
    subst_vars
    rfl
  exact hcong (k₀ (c, true)) (k₀ (c, false)) (congrArg Nat.cast (k₁ _ _ rfl _))
    (congrArg Nat.cast (k₁ _ _ rfl _)) (congrArg Nat.cast (k₁ _ _ (congrArg g c₁) _))
    (congrArg Nat.cast (k₁ _ _ (congrArg g c₂) _))

omit [Fintype J] in
/-- The edge weights of a labelling are the pivotal weights with the signs of the colours. -/
theorem prod_axis_labelOf {A : (RatFunc ℚ)ˣ}
    (hcol : ∀ p q, (toPerm (ofWord w)).SameCycle p q → colour p = colour q)
    (hnC : ∀ p, nC (axisComponent hw p) = g (colour p) + 1)
    (x : ∀ v, Fin (nC (w.closureDiagram.componentAt v))) :
    ∏ v, (((-A ^ 2) ^ (axisTurning w v * (WeightModule.irreducible A
        (nC (w.closureDiagram.componentAt v))).wt (x v)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((∏ q, (-1 : ℤˣ) ^ g (colour q) : ℤˣ) : ℤ) * pivotWeight g A colour
        (fun q => labelOf g hnC x (edgeAt hw 0 q)) := by
  classical
  set l := labelOf g hnC x
  have hv := colours_componentAt (hw := hw) (g := g) (colour := colour) hnC
  let κ : Label g → RatFunc ℚ := fun y =>
    (((-A ^ 2) ^ ((g y.1 : ℤ) - 2 * (y.2 : ℕ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)
  have hκ := prod_axisWeight w hw κ l univ
  simp only [mem_univ, if_true] at hκ
  refine Eq.trans ?_ (hκ.trans ?_)
  · refine prod_congr rfl fun v _ => ?_
    by_cases hf : IsFirst w v.1 (visitPos w v)
    · rw [axisWeight, if_pos hf, axisTurning, if_pos hf]
      simp only [κ, WeightModule.irreducible]
      congr 2
      have := hv v; obtain ⟨h₁, h₂⟩ := val_labelOf hnC x v
      show (-1 : ℤ) * _ = (g (colour (visitTop w v)) : ℤ) - 2 * ((labelOf g hnC x v).2 : ℕ)
      omega
    · simp [axisWeight, axisTurning, hf]
  · rw [Units.coe_prod, Int.cast_prod, pivotWeight, ← prod_mul_distrib]
    refine prod_congr rfl fun q _ => ?_
    have hq : (l (edgeAt hw 0 q)).1 = colour q := colour_visitTop_edgeAt (hw := hw) hcol q
    rw [if_pos hq]
    simp only [κ]
    set a := ((l (edgeAt hw 0 q)).2 : ℕ)
    rw [hq, show (-A ^ 2 : (RatFunc ℚ)ˣ) = -1 * A ^ (2 : ℤ) by rw [neg_one_mul, zpow_ofNat],
      mul_zpow, ← zpow_mul, Units.val_mul, zpow_sub, zpow_natCast, zpow_mul (-1 : (RatFunc ℚ)ˣ)]
    simp

/-- The framed coloured Jones function of an ascending closed braid is the trace of its letters. -/
theorem framedColoredJones_closureDiagram (hn : 0 < n) (hasc : IsAscending w)
    (hcol : ∀ p q, (toPerm (ofWord w)).SameCycle p q → colour p = colour q)
    (hnC : ∀ p, nC (axisComponent hw p) = g (colour p) + 1) :
    w.closureDiagram.framedColoredJones nC = wordTrace g laurentVariable w colour := by
  classical
  apply intLaurentToRatFunc_injective
  set A := QHolonomicity.bracketUnit
  have hA : ∀ k : ℤ, A ^ k = 1 → k = 0 := bracketUnit_zpow_inj
  rw [map_wordTrace, show Units.map intLaurentToRatFunc.toMonoidHom laurentVariable = A from
      map_laurentVariable, LinkDiagram.framedColoredJones, map_mul, wordTrace,
    ← sum_crossings_mul_eq w hw (colouredEntry g A) (pivotWeight g A colour),
    intLaurentToRatFunc_coloredBracket w.closureDiagram (axisTurning w)
      (kauffmanBracket_cable_closureDiagram hw hn hasc) nC]
  unfold QHolonomicity.network
  have hfree : IsEmpty (Fin w.closureDiagram.numFreeCircles) := by
    rw [numFreeCircles_closureDiagram hw]
    infer_instance
  rw [univ_eq_empty (α := Fin w.closureDiagram.numFreeCircles), prod_empty, mul_one, mul_sum]
  set hv := colours_componentAt (hw := hw) (g := g) (colour := colour) hnC
  refine Fintype.sum_of_injective (labelOf g hnC) (fun x y h => funext fun v => ?_) _ _ ?_
    fun x => ?_
  · have e := (Sigma.mk.inj (congrFun h v)).2
    simpa using eq_of_heq e
  · -- a labelling that gives a strand another colour counts for nothing
    intro l hl
    by_contra hne
    rw [mul_eq_zero, not_or] at hne
    have hcr := prod_ne_zero_iff.1 hne.1
    have hpv := prod_ne_zero_iff.1 hne.2
    have hstep : ∀ v, (l (w.closureDiagram.nextVisit v)).1 = (l v).1 := by
      rintro ⟨c, o⟩
      have h := hcr c (mem_univ _)
      rw [colouredEntry] at h
      have h' := of_not_not fun hh => h (if_neg hh)
      cases o
      · exact (congrArg (fun u => (l u).1) (edgeAt_succ hw (c, false)).symm).trans h'.2.symm
      · exact (congrArg (fun u => (l u).1) (edgeAt_succ hw (c, true)).symm).trans h'.1.symm
    have hl' : ∀ v, (l v).1 = colour (visitTop w v) := fun v => by
      rw [eq_of_componentAt_eq (f := fun v => (l v).1) hstep
        (componentAt_eq_axisComponent hw v)]
      exact of_not_not fun hh => hpv _ (mem_univ (visitTop w v)) (if_neg hh)
    refine hl ⟨fun v => Fin.cast ((congrArg (g · + 1) (hl' v)).trans (hv v).symm) (l v).2.rev,
      funext fun v => ?_⟩
    refine Sigma.ext (hl' v).symm ?_
    refine (Fin.heq_ext_iff (congrArg (g · + 1) (hl' v).symm)).2 ?_
    show ((Fin.cast _ (Fin.cast _ (l v).2.rev)).rev : ℕ) = _
    have := (l v).2.isLt
    have := congrArg g (hl' v)
    simp only [Fin.val_rev, Fin.val_cast]
    omega
  -- the terms
  unfold QHolonomicity.networkTerm
  beta_reduce
  refine (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (prod_colouredEntry_labelOf hA hcol hnC x).symm
    (prod_axis_labelOf hcol hnC x))).trans ?_
  rw [eq_intCast, map_intCast]
  have hs := prod_negOnePow_mul hw nC
  rw [prod_congr (s₁ := (univ : Finset (Fin n))) rfl fun q _ =>
    show ((nC (axisComponent hw q) : ℤ) - 1).negOnePow = (-1 : ℤˣ) ^ g (colour q) by
      rw [hnC]; simp [Int.negOnePow_def]] at hs
  have hsign := congrArg (fun u : ℤˣ => ((u : ℤ) : RatFunc ℚ)) hs
  simp only [Units.val_mul, Units.coe_prod, Int.cast_mul, Int.cast_prod, Units.val_one,
    Int.cast_one] at hsign ⊢
  linear_combination ((∏ c, colouredEntry g A (w.get c).2 (labelOf g hnC x (c, true))
      (labelOf g hnC x (c, false))
      (labelOf g hnC x (edgeAt hw (c + 1) (visitPos w (c, false))))
      (labelOf g hnC x (edgeAt hw (c + 1) (visitPos w (c, true))))) *
    pivotWeight g A colour (fun q => labelOf g hnC x (edgeAt hw 0 q))) * hsign

end Canon.RankOneBridge

end
