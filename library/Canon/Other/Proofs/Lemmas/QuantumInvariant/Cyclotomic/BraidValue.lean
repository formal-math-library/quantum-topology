import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Bracket

/-!
# The coloured Jones function of a closed braid as a state sum in integral colours

For an ascending word that touches every position the framed coloured Jones function of the closure
is the state sum of the word, the positions at its top coloured by the components of the closure.
The signs of the framed function and of the pivots cancel.

## Main results

* `Canon.BraidWord.map_braidValue`
* `Canon.BraidWord.framedColoredJones_eq_braidValue`
-/

noncomputable section

open Finset

namespace Canon.BraidWord

open BraidGroup MelvinMorton QHolonomicity RankOneBridge

/-- The state sum commutes with homomorphisms. -/
theorem map_braidValue {R S C : Type*} [CommRing R] [CommRing S] [Fintype C] (φ : R →+* S)
    (A : Rˣ) {m : ℕ} (w : BraidWord m) (c : Fin m → C) (n : C → ℕ) :
    φ (braidValue A w c n) = braidValue (Units.map (φ : R →* S) A) w c n := by
  simp only [braidValue, closedSum, pivot, map_sum, map_mul, map_prod, apply_ite φ, map_zero,
    map_stateTerm, ← map_pow, ← map_zpow]
  rfl

variable {m : ℕ} {w : BraidWord m} (hw : ∀ p, IsTouched w p)

/-- The framed coloured Jones function of an ascending closed braid is its state sum. -/
theorem framedColoredJones_eq_braidValue (hm : 0 < m) (hasc : IsAscending w)
    (n : w.closureDiagram.Component → ℕ) :
    w.closureDiagram.framedColoredJones n =
      braidValue laurentVariable w (axisComponent hw) n := by
  classical
  apply intLaurentToRatFunc_injective
  set A := bracketUnit
  set c := axisComponent hw
  have hA : ∀ k : ℤ, A ^ k = 1 → k = 0 := bracketUnit_zpow_inj
  have hc : c ∘ toPerm (ofWord w) = c :=
    funext fun p => (axisComponent_eq_iff hw).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  rw [map_braidValue, map_laurentVariable, LinkDiagram.framedColoredJones, map_mul,
    intLaurentToRatFunc_coloredBracket w.closureDiagram (axisTurning w)
      (kauffmanBracket_cable_closureDiagram hw hm hasc) n]
  unfold QHolonomicity.network
  have hfree : IsEmpty (Fin w.closureDiagram.numFreeCircles) := by
    rw [numFreeCircles_closureDiagram hw]
    infer_instance
  rw [univ_eq_empty (α := Fin w.closureDiagram.numFreeCircles), prod_empty, mul_one, braidValue,
    ← sum_mul_wordMatrix_colourWeight hA w c hc (fun x => ∏ q, pivot A (n (c q)) (x q)),
    ← sum_crossings_mul_eq w hw (colourWeight A n)]
  rw [mul_sum]
  have hout : ∀ l : Fin w.length × Bool → Σ i, Fin (n i),
      (∏ k, colourWeight A n (w.get k).2 (l (k, true)) (l (k, false))
          (l (edgeAt hw (k + 1) (visitPos w (k, false))))
          (l (edgeAt hw (k + 1) (visitPos w (k, true))))) *
        (if (fun q => (l (edgeAt hw 0 q)).1) = c then
          ∏ q, pivot A (n (c q)) ((l (edgeAt hw 0 q)).2 : ℕ) else 0) ≠ 0 →
      ∀ v, (l v).1 = w.closureDiagram.componentAt v := by
    intro l hne
    rw [mul_ne_zero_iff] at hne
    have hcr := prod_ne_zero_iff.1 hne.1
    have hax : (fun q => (l (edgeAt hw 0 q)).1) = c := of_not_not fun h => hne.2 (if_neg h)
    have hstep : ∀ v, (l (w.closureDiagram.nextVisit v)).1 = (l v).1 := by
      rintro ⟨k, o⟩
      have h := hcr k (mem_univ _)
      rw [colourWeight_apply hA] at h
      have h' := of_not_not fun hh => h (if_neg hh)
      cases o
      · exact (congrArg (fun u => (l u).1) (edgeAt_succ hw (k, false)).symm).trans h'.2.1
      · exact (congrArg (fun u => (l u).1) (edgeAt_succ hw (k, true)).symm).trans h'.1
    intro v
    rw [eq_of_componentAt_eq (f := fun v => (l v).1) hstep (componentAt_eq_axisComponent hw v)]
    exact (congrFun hax _).trans (componentAt_eq_axisComponent hw v).symm
  refine Fintype.sum_of_injective
    (fun x v => (⟨w.closureDiagram.componentAt v, x v⟩ : Σ i, Fin (n i)))
    (fun x y h => funext fun v => ?_)
    _ _ ?_ fun x => ?_
  · exact eq_of_heq (Sigma.mk.inj (congrFun h v)).2
  · -- a labelling with a strange colour counts for nothing
    intro l hl
    by_contra hne
    have hl' := hout l hne
    exact hl ⟨fun v => Fin.cast (congrArg n (hl' v)) (l v).2, funext fun v => Sigma.ext (hl' v).symm
      ((Fin.heq_ext_iff (congrArg n (hl' v).symm)).2 rfl)⟩
  -- the terms
  unfold QHolonomicity.networkTerm
  beta_reduce
  have key : ∀ (pos : Bool) {i i' j j' : w.closureDiagram.Component} (e : i' = i) (e' : j' = j)
      (a : Fin (n i)) (b : Fin (n j)) (a' : Fin (n i')) (b' : Fin (n j')),
      colourWeight A n pos ⟨i, a⟩ ⟨j, b⟩ ⟨i', a'⟩ ⟨j', b'⟩ =
        WeightModule.braiding A pos (WeightModule.irreducible A (n i))
          (WeightModule.irreducible A (n j)) a b (e ▸ a') (e' ▸ b') := by
    rintro pos i _ j _ rfl rfl a b a' b'
    rw [colourWeight, WeightModule.braiding_sum, dif_pos ⟨rfl, rfl⟩]
  have hcross : ∀ k : Fin w.length,
      colourWeight A n (w.get k).2 ⟨_, x (k, true)⟩ ⟨_, x (k, false)⟩
          ⟨_, x (edgeAt hw (k + 1) (visitPos w (k, false)))⟩
          ⟨_, x (edgeAt hw (k + 1) (visitPos w (k, true)))⟩ =
        WeightModule.braiding A (w.closureDiagram.isPositive k) (WeightModule.irreducible A _)
          (WeightModule.irreducible A _) (x (k, true)) (x (k, false))
          (after (D := w.closureDiagram) (X := fun i => Fin (n i)) x (k, true))
          (after (D := w.closureDiagram) (X := fun i => Fin (n i)) x (k, false)) := fun k => by
    have e₁ : edgeAt hw (k + 1) (visitPos w (k, false)) = w.closureDiagram.nextVisit (k, true) :=
      edgeAt_succ hw (k, true)
    have e₂ : edgeAt hw (k + 1) (visitPos w (k, true)) = w.closureDiagram.nextVisit (k, false) :=
      edgeAt_succ hw (k, false)
    rw [e₁, e₂]
    exact key _ (w.closureDiagram.componentAt_nextVisit _)
      (w.closureDiagram.componentAt_nextVisit _) _ _ _ _
  have hpiv := prod_axisWeight w hw
    (fun y : Σ i, Fin (n i) => (((-A ^ 2) ^ (-(((n y.1 : ℤ) - 1) - 2 * (y.2 : ℕ))) :
      (RatFunc ℚ)ˣ) : RatFunc ℚ))
    (fun v => (⟨w.closureDiagram.componentAt v, x v⟩ : Σ i, Fin (n i))) univ
  simp only [mem_univ, if_true] at hpiv
  have hax : ∏ v, (((-A ^ 2) ^ (axisTurning w v * (WeightModule.irreducible A
      (n (w.closureDiagram.componentAt v))).wt (x v)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ∏ q, (((-A ^ 2) ^ (-(((n (c q) : ℤ) - 1) - 2 * (x (edgeAt hw 0 q) : ℕ))) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    refine Eq.trans (prod_congr rfl fun v _ => ?_) hpiv
    by_cases hf : IsFirst w v.1 (visitPos w v)
    · rw [axisWeight, if_pos hf, axisTurning, if_pos hf]
      simp [WeightModule.irreducible]
    · simp [axisWeight, axisTurning, hf]
  refine ((congrArg₂ (· * ·) rfl (congrArg₂ (· * ·)
    (prod_congr rfl fun k _ => (hcross k).symm) hax)).trans ?_).trans
      (congrArg₂ (· * ·) rfl (if_pos (show (fun q => w.closureDiagram.componentAt
        (edgeAt hw 0 q)) = c from rfl)).symm)
  have hsign := congrArg (fun u : ℤˣ => ((u : ℤ) : RatFunc ℚ)) (prod_negOnePow_mul hw n)
  have hv : ∀ q, (((-A ^ 2) ^ (-(((n (c q) : ℤ) - 1) - 2 * (x (edgeAt hw 0 q) : ℕ))) :
      (RatFunc ℚ)ˣ) : RatFunc ℚ) = (((((n (c q) : ℤ) - 1).negOnePow : ℤˣ) : ℤ) : RatFunc ℚ) *
        pivot A (n (c q)) ((x (edgeAt hw 0 q) : ℕ) : ℤ) := fun q => by
    rw [pivot, show (-A ^ 2 : (RatFunc ℚ)ˣ) = -1 * A ^ 2 by rw [neg_one_mul], mul_zpow,
      Units.val_mul]
    refine congrArg (· * _) ?_
    rcases Int.even_or_odd ((n (c q) : ℤ) - 1) with he | he
    · rw [Int.negOnePow_even _ he, Even.neg_one_zpow (he.sub (even_two_mul _)).neg]
      simp
    · rw [Int.negOnePow_odd _ he, Odd.neg_one_zpow (he.sub_even (even_two_mul _)).neg]
      simp
  simp only [hv, prod_mul_distrib, Units.val_mul, Units.coe_prod, Int.cast_mul, Int.cast_prod,
    Units.val_one, Int.cast_one, eq_intCast, map_intCast, map_prod, c] at hsign ⊢
  refine (mul_left_comm _ _ _).trans (congrArg₂ (· * ·) rfl ?_)
  rw [← mul_assoc, hsign, one_mul]

end Canon.BraidWord

end
