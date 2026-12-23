import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Layout
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Rotate

/-!
# Changes of a layout that keep its value

Renumbering the crossings, moving the starting points of the circles by periods and reversing
circles, with the signs of their crossings, keep the value of a layout.

## Main results

* `CodeValue.Layout.value_comap_equiv`: renumbering;
* `CodeValue.Layout.value_eq_of_int_shift`: other starting points;
* `CodeValue.Layout.value_eq_of_reversal`: other directions.
-/

noncomputable section

open Module

namespace Canon.CodeValue.Layout

universe u

variable {k : Type u} [Field k] {E : CodeValue k}
  {n m g g' : ℕ} {L : Layout g g' n}

/-- The lists of a layout name every crossing once. -/
theorem existsUnique_mem_upperList (L : Layout g g' n) (p : Fin n) : ∃! i, p ∈ L.upperList i :=
  ⟨L.upperCircle p, mem_circleList.2 rfl, fun _ hi => (mem_circleList.1 hi).symm⟩

/-- The crossings may be numbered in any order. -/
theorem value_comap_equiv (hL : L.IsSimple) (e : Fin m ≃ Fin n) :
    (L.comap e).value E = L.value E := by
  refine E.value_equiv L.code (L.comap e).code e.symm (Equiv.refl _) (Equiv.refl _)
    (isSimple_code L) (fun i => ?_) (fun j => ?_) fun p => congrArg L.isPositive
        (e.apply_symm_apply p)
  · exact (eq_circleList (fun p => by simp [upperList, Layout.comap, e.symm_apply_eq])
      (List.pairwise_map.2 ((pairwise_upperList hL i).imp fun h => by simpa [Layout.comap]))).symm
  · exact (eq_circleList (fun p => by simp [lowerList, Layout.comap, e.symm_apply_eq])
      (List.pairwise_map.2 ((pairwise_lowerList hL j).imp fun h => by simpa [Layout.comap]))).symm

/-- Moving the starting points by periods rotates the lists of the code. -/
theorem isRotated_code_of_int_shift (hL : L.IsSimple) {L' : Layout g g' n}
    (hu : L'.upperCircle = L.upperCircle) (hl : L'.lowerCircle = L.lowerCircle)
    (hs : L'.isPositive = L.isPositive)
    (hku : ∀ p, ∃ z : ℤ, L'.upperTime p = L.upperTime p + z)
    (hkl : ∀ p, ∃ z : ℤ, L'.lowerTime p = L.lowerTime p + z)
    (hut : ∀ p q, L.upperCircle p = L.upperCircle q → |L.upperTime p - L.upperTime q| < 1)
    (hut' : ∀ p q, L.upperCircle p = L.upperCircle q → |L'.upperTime p - L'.upperTime q| < 1)
    (hlt : ∀ p q, L.lowerCircle p = L.lowerCircle q → |L.lowerTime p - L.lowerTime q| < 1)
    (hlt' : ∀ p q, L.lowerCircle p = L.lowerCircle q → |L'.lowerTime p - L'.lowerTime q| < 1) :
    (∀ i, L.code.upper i ~r L'.code.upper i) ∧ (∀ j, L.code.lower j ~r L'.code.lower j) ∧
      L'.code.isPositive = L.code.isPositive := by
  refine ⟨fun i => ?_, fun j => ?_, hs⟩
  · show circleList L.upperCircle L.upperTime i ~r circleList L'.upperCircle L'.upperTime i
    rw [hu]
    exact isRotated_circleList (fun p q hp hq => hL.1 p q (hp.trans hq.symm))
      (fun p q hp hq => hut p q (hp.trans hq.symm)) (fun p q hp hq => hut' p q (hp.trans hq.symm))
      hku
  · show circleList L.lowerCircle L.lowerTime j ~r circleList L'.lowerCircle L'.lowerTime j
    rw [hl]
    exact isRotated_circleList (fun p q hp hq => hL.2 p q (hp.trans hq.symm))
      (fun p q hp hq => hlt p q (hp.trans hq.symm)) (fun p q hp hq => hlt' p q (hp.trans hq.symm))
      hkl

/-- The starting points on the circles may be moved by periods. -/
theorem value_eq_of_int_shift (hL : L.IsSimple) {L' : Layout g g' n}
    (hu : L'.upperCircle = L.upperCircle) (hl : L'.lowerCircle = L.lowerCircle)
    (hs : L'.isPositive = L.isPositive)
    (hku : ∀ p, ∃ z : ℤ, L'.upperTime p = L.upperTime p + z)
    (hkl : ∀ p, ∃ z : ℤ, L'.lowerTime p = L.lowerTime p + z)
    (hut : ∀ p q, L.upperCircle p = L.upperCircle q → |L.upperTime p - L.upperTime q| < 1)
    (hut' : ∀ p q, L.upperCircle p = L.upperCircle q → |L'.upperTime p - L'.upperTime q| < 1)
    (hlt : ∀ p q, L.lowerCircle p = L.lowerCircle q → |L.lowerTime p - L.lowerTime q| < 1)
    (hlt' : ∀ p q, L.lowerCircle p = L.lowerCircle q → |L'.lowerTime p - L'.lowerTime q| < 1) :
    L'.value E = L.value E :=
  have h := isRotated_code_of_int_shift hL hu hl hs hku hkl hut hut' hlt hlt'
  E.value_isRotated L.code L'.code (isSimple_code L) h.1 h.2.1 h.2.2

/-- Circles may be traversed backwards, if the signs of their crossings are changed. -/
theorem value_eq_of_reversal (hL : L.IsSimple) {L' : Layout g g' n}
    (hu : L'.upperCircle = L.upperCircle) (hl : L'.lowerCircle = L.lowerCircle)
    (R : Fin g → Bool) (R' : Fin g' → Bool)
    (hs : ∀ p, L'.isPositive p =
      (L.isPositive p ^^ (R (L.upperCircle p) ^^ R' (L.lowerCircle p))))
    (hut : ∀ p q, L.upperCircle p = L.upperCircle q → L.upperTime p < L.upperTime q →
      if R (L.upperCircle p) then L'.upperTime q < L'.upperTime p
      else L'.upperTime p < L'.upperTime q)
    (hlt : ∀ p q, L.lowerCircle p = L.lowerCircle q → L.lowerTime p < L.lowerTime q →
      if R' (L.lowerCircle p) then L'.lowerTime q < L'.lowerTime p
      else L'.lowerTime p < L'.lowerTime q) :
    L'.value E = L.value E := by
  classical
  let up : Finset (Fin g) → Fin g → List (Fin n) := fun S i =>
    if i ∈ S then (L.upperList i).reverse else L.upperList i
  let low : Finset (Fin g') → Fin g' → List (Fin n) := fun T j =>
    if j ∈ T then (L.lowerList j).reverse else L.lowerList j
  let sgn : Finset (Fin g) → Finset (Fin g') → Fin n → Bool := fun S T p =>
    L.isPositive p ^^ (decide (L.upperCircle p ∈ S) ^^ decide (L.lowerCircle p ∈ T))
  have mup : ∀ S i p, p ∈ up S i ↔ L.upperCircle p = i := fun S i p => by
    by_cases h : i ∈ S <;> simp [up, h, upperList]
  have mlow : ∀ T j p, p ∈ low T j ↔ L.lowerCircle p = j := fun T j p => by
    by_cases h : j ∈ T <;> simp [low, h, lowerList]
  have hsimple : ∀ S T, CrossingCode.IsSimple ⟨up S, low T, sgn S T⟩ := fun S T =>
    { nodup_upper := fun i => by by_cases h : i ∈ S <;> simp [up, h, upperList, nodup_circleList]
      nodup_lower := fun j => by by_cases h : j ∈ T <;> simp [low, h, lowerList, nodup_circleList]
      existsUnique_upper := fun p =>
        ⟨L.upperCircle p, (mup _ _ _).2 rfl, fun i hi => ((mup _ _ _).1 hi).symm⟩
      existsUnique_lower := fun p =>
        ⟨L.lowerCircle p, (mlow _ _ _).2 rfl, fun j hj => ((mlow _ _ _).1 hj).symm⟩ }
  have hupper : ∀ S, E.value ⟨up S, low ∅, sgn S ∅⟩ = L.value E := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [up, low, sgn, value, code]
    | insert a S ha ih =>
      rw [← ih, ← E.value_reverseUpper _ a (hsimple S ∅)]
      simp only [CrossingCode.reverseUpper]
      congr 2
      · funext i
        rcases eq_or_ne i a with rfl | h <;> simp [up, *]
      · funext p
        by_cases h : L.upperCircle p = a <;> simp [mup, sgn, ha, h]
  have hlower : ∀ S T, E.value ⟨up S, low T, sgn S T⟩ = L.value E := by
    intro S T
    induction T using Finset.induction_on with
    | empty => exact hupper S
    | insert a T ha ih =>
      rw [← ih, ← E.value_reverseLower _ a (hsimple S T)]
      simp only [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper]
      congr 2
      · funext j
        rcases eq_or_ne j a with rfl | h <;> simp [low, *]
      · funext p
        by_cases h : L.lowerCircle p = a <;> simp [mlow, sgn, ha, h]
  rw [← hlower (Finset.univ.filter fun i => R i = true) (Finset.univ.filter fun j => R' j = true),
    value, code_eq (upper := up (Finset.univ.filter fun i => R i = true))
      (lower := low (Finset.univ.filter fun j => R' j = true)) (fun i p =>
          (mup _ i p).trans (by rw [hu]))
      (fun i => ?_) (fun j p => (mlow _ j p).trans (by rw [hl])) fun j => ?_]
  · congr 2
    funext p
    simp [sgn, hs p]
  · have h := (pairwise_upperList hL i).imp_of_mem fun {p q} hp hq h => by
      have := hut p q ((mem_circleList.1 hp).trans (mem_circleList.1 hq).symm) h
      rw [mem_circleList.1 hp] at this
      exact this
    cases hR : R i <;> simp [up, hR, List.pairwise_reverse] at h ⊢ <;> exact h
  · have h := (pairwise_lowerList hL j).imp_of_mem fun {p q} hp hq h => by
      have := hlt p q ((mem_circleList.1 hp).trans (mem_circleList.1 hq).symm) h
      rw [mem_circleList.1 hp] at this
      exact this
    cases hR : R' j <;> simp [low, hR, List.pairwise_reverse] at h ⊢ <;> exact h

end Canon.CodeValue.Layout

end
