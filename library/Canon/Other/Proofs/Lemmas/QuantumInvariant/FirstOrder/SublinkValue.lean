import Canon.Other.Proofs.Lemmas.Knot.SublinkCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.AlexanderFactor
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.FlatPlanar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.JonesValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.AlternatingSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.SelfSwitch
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesThree

/-!
# The alternating sum of a diagram as one of skein values

Deleting components of a planar diagram and turning their crossings into markers give the same
skein value up to a circle for each component deleted. So for components without linking the
alternating sum in colour two is, up to a power of the value of a circle, the alternating sum of
the skein function of the state of the diagram.

## Main results

* `Canon.LinkDiagram.altSum_eq_circleSeries_pow_mul_altTwo`
-/

noncomputable section

open Finset LaurentPolynomial Canon.KnotPolynomial Canon.SkeinState
open Canon.MelvinMorton (visitFlip visitFlip_apply visitPerm_visitFlip)
open scoped PowerSeries

namespace Canon.LinkDiagram

variable (D : LinkDiagram)

/-- The component of a visit of the state of a diagram. -/
def stateComponent (w : Fin D.numCrossings × Bool) : D.Component := D.componentOf (D.visitIn w)

theorem stateComponent_visitFlip (v : Fin D.numCrossings × Bool) :
    D.stateComponent (visitFlip D v) = D.componentAt v := by
  obtain ⟨c, b⟩ := v
  simp [stateComponent, componentAt, visitFlip_apply, visitIn]

theorem stateComponent_eq_componentAt (w : Fin D.numCrossings × Bool) :
    D.stateComponent w = D.componentAt (w.1, xor w.2 (D.isPositive w.1)) := rfl

theorem stateComponent_visitPerm (w : Fin D.numCrossings × Bool) :
    D.stateComponent (D.visitPerm w) = D.stateComponent w := by
  rw [stateComponent, stateComponent, D.visitIn_visitPerm, D.componentOf_edge,
    D.visitOut_eq_opposite, D.componentOf_opposite]

theorem iterate_visitPerm_visitFlip (k : ℕ) (v : Fin D.numCrossings × Bool) :
    D.visitPerm^[k] (visitFlip D v) = visitFlip D (D.nextVisit^[k] v) :=
  ((show Function.Semiconj (visitFlip D) D.nextVisit D.visitPerm from
    fun u => (visitPerm_visitFlip D u).symm).iterate_right k v).symm

/-- Visits on one component are on one cycle. -/
theorem sameCycle_of_stateComponent_eq {v w : Fin D.numCrossings × Bool}
    (h : D.stateComponent v = D.stateComponent w) : D.visitPerm.SameCycle v w := by
  obtain ⟨v, rfl⟩ := (visitFlip D).surjective v
  obtain ⟨w, rfl⟩ := (visitFlip D).surjective w
  rw [stateComponent_visitFlip, stateComponent_visitFlip] at h
  obtain ⟨k, rfl⟩ := D.exists_iterate_nextVisit h
  rw [← iterate_visitPerm_visitFlip, ← Equiv.Perm.coe_pow]
  exact ⟨k, by simp⟩

/-- The successor of a cable with at most one parallel follows that of the diagram. -/
theorem isReturn_cable {j : D.Component → ℕ} (hj : ∀ i, j i ≤ 1) :
    IsReturn D.visitPerm (D.cable j).visitPerm (D.cableBase j) := by
  intro w
  obtain ⟨v, rfl⟩ := (visitFlip (D.cable j)).surjective w
  have hflip : ∀ u : Fin (D.cable j).numCrossings × Bool,
      Prod.map (D.cableBase j) id (visitFlip (D.cable j) u) =
        visitFlip D (Prod.map (D.cableBase j) id u) := fun u => rfl
  obtain ⟨t, ht, htk⟩ := D.exists_cableBase_nextVisit hj v
  rw [visitPerm_visitFlip, hflip]
  refine ⟨List.iterate D.visitPerm
    (D.visitPerm (visitFlip D (Prod.map (D.cableBase j) id v))) t, ?_, fun a ha => ?_⟩
  · convert isPath_iterate D.visitPerm
      (D.visitPerm (visitFlip D (Prod.map (D.cableBase j) id v))) t using 1
    rw [hflip, ← Function.iterate_succ_apply, iterate_visitPerm_visitFlip]
    exact congrArg (visitFlip D) ht.symm
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    rw [List.length_iterate] at hk
    rw [List.getElem_iterate, ← Function.iterate_succ_apply, iterate_visitPerm_visitFlip]
    rintro ⟨y, hy⟩
    have h0 := htk k hk
    have hpos := D.strandCopies_cableBase_pos j y
      (!(D.nextVisit^[k + 1] (Prod.map (D.cableBase j) id v)).2)
    rw [hy] at hpos
    exact hpos.ne' h0

/-- The skein function of the state of a diagram for the Jones parameters. -/
def jonesSkein : Equiv.Perm (Fin D.numCrossings × Bool) → Finset (Fin D.numCrossings) →
    (Fin D.numCrossings → Bool) → ℚ⟦X⟧ :=
  skeinFunction (g := fun c => (1 : ℚ⟦X⟧) * circleSeries ^ c)
    (fun c _ => smoothingSeries_rule 1 c) D.numCrossings D.numFreeCircles

theorem isSkeinFunction_jonesSkein :
    IsSkeinFunction (expUnit (-4)) smoothingSeries
      (fun c => circleSeries ^ D.numFreeCircles * circleSeries ^ c) D.numCrossings
      D.jonesSkein := by
  have h := isSkeinFunction_skeinFunction (g := fun c => (1 : ℚ⟦X⟧) * circleSeries ^ c)
    (fun c _ => smoothingSeries_rule 1 c) D.numCrossings D.numFreeCircles
  have e : (fun c => circleSeries ^ D.numFreeCircles * circleSeries ^ c) =
      fun c => 1 * circleSeries ^ (c + D.numFreeCircles) := by
    funext c
    rw [one_mul, pow_add, mul_comm]
  rw [e]
  exact h

theorem expSubst_one_bracketQInt_two : expSubst 1 (bracketQInt 2) = circleSeries := by
  have h : bracketQInt 2 = (T 2 + T (-2) : ℤ[T;T⁻¹]) := by
    have hinv : ((((isUnit_T (R := ℤ) 2).unit)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-2) :=
      Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add]; simp)
    simp [bracketQInt, qInt, qNat, Finset.sum_range_succ, hinv]
  rw [h, map_add, expSubst_T, expSubst_T, circleSeries]
  norm_num

/-- The signs of the crossings between two components add up to twice their linking number. -/
theorem pairWrithe_stateComponent {i k : D.Component} (h : i ≠ k) :
    pairWrithe D.stateComponent Finset.univ D.upperVisit i k = D.doubledLinkingMatrix i k := by
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show crossingSign D.upperVisit c = D.sign c by
      cases h : D.isPositive c <;> simp [crossingSign, upperVisit, sign, h],
    stateComponent_eq_componentAt, stateComponent_eq_componentAt]
  set f := D.componentAt (c, false)
  set t := D.componentAt (c, true)
  have hsym : s(D.componentAt (c, xor false (D.isPositive c)),
      D.componentAt (c, xor true (D.isPositive c))) = s(f, t) := by
    cases D.isPositive c <;> simp [f, t, Sym2.eq_swap]
  rw [hsym]
  simp only [Sym2.eq_iff]
  by_cases h₁ : f = i ∧ t = k
  · rw [if_pos (Or.inl h₁), if_neg (fun h' => h (h'.1.symm.trans h₁.2)), if_pos ⟨h₁.2, h₁.1⟩]
    ring
  · by_cases h₂ : f = k ∧ t = i
    · rw [if_pos (Or.inr h₂), if_pos ⟨h₂.2, h₂.1⟩, if_neg (fun h' => h₁ ⟨h'.2, h'.1⟩)]
      ring
    · rw [if_neg (not_or.2 ⟨h₁, h₂⟩), if_neg (fun h' => h₂ ⟨h'.2, h'.1⟩),
        if_neg (fun h' => h₁ ⟨h'.2, h'.1⟩)]
      ring

variable {D}

/-- Without linking, the crossings of the kept components have the writhe of these components
each with itself. -/
theorem writhe_cable_eq_sum_selfWrithe {U : Finset D.Component}
    (hU : ∀ i ∈ U, ∀ k ∈ U, i ≠ k → D.doubledLinkingMatrix i k = 0) :
    (D.cable fun i => if i ∈ U then 1 else 0).writhe = ∑ i ∈ U, D.selfWrithe i := by
  have h0 := mixedWrithe_liveIn_eq_zero (cl := D.stateComponent) (S := Finset.univ)
    (o := D.upperVisit) (U := U) fun i hi k hk hik => by
      rw [pairWrithe_stateComponent D hik, hU i hi k hk hik]
  rw [mixedWrithe, liveIn, Finset.sum_filter] at h0
  rw [writhe_cable_eq_sum]
  simp only [selfWrithe, Finset.sum_filter]
  rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h0
  rw [show crossingSign D.upperVisit c = D.sign c by
      cases h : D.isPositive c <;> simp [crossingSign, upperVisit, sign, h],
    stateComponent_eq_componentAt, stateComponent_eq_componentAt]
  set f := D.componentAt (c, false)
  set t := D.componentAt (c, true)
  have e : (∑ i ∈ U, if f = i ∧ t = i then D.sign c else 0) =
      if f ∈ U ∧ f = t then D.sign c else 0 := by
    by_cases hft : f = t
    · simp [hft]
    · simp only [hft, and_false, if_false]
      exact Finset.sum_eq_zero fun i _ => if_neg fun h => hft (h.1.trans h.2.symm)
  rw [e]
  have h₁ : D.componentAt (c, xor false (D.isPositive c)) ∈ U ∧
      D.componentAt (c, xor true (D.isPositive c)) ∈ U ↔ f ∈ U ∧ t ∈ U := by
    cases D.isPositive c <;> simp [f, t, and_comm]
  have h₂ : D.componentAt (c, xor false (D.isPositive c)) =
      D.componentAt (c, xor true (D.isPositive c)) ↔ f = t := by
    cases D.isPositive c <;> simp [f, t, eq_comm]
  simp only [h₁, h₂]
  by_cases hft : f = t
  · by_cases ht : t ∈ U <;> simp [hft, ht]
  · by_cases hf : f ∈ U <;> by_cases ht : t ∈ U <;> simp [hft, hf, ht]

/-- Deleting components or making their crossings markers: the skein values differ by a circle
for each component deleted. -/
theorem term_jonesSkein (hD : D.IsPlanar) {U : Finset D.Component}
    (hU : ∀ i ∈ U, ∀ k ∈ U, i ≠ k → D.doubledLinkingMatrix i k = 0) :
    term D.jonesSkein D.visitPerm Finset.univ D.upperVisit D.stateComponent U =
      circleSeries ^ (Fintype.card D.Component - U.card) *
        expSubst 1 (D.cable fun i => if i ∈ U then 1 else 0).jonesBracket := by
  classical
  set j : D.Component → ℕ := fun i => if i ∈ U then 1 else 0 with hjdef
  have hj : ∀ i, j i ≤ 1 := fun i => by simp only [j]; split_ifs <;> omega
  set E := D.cable j
  set ι := D.cableBase j
  have hι : Function.Injective ι := D.cableBase_injective hj
  have hret := D.isReturn_cable hj
  obtain ⟨R, hR, hnd, hav, hhit⟩ := hret.exists_avoiding
  have hN := hret.numCycles_eq hι hR hnd hav hhit
  have hflat := (D.isFlat_visitPerm hD).liveIn (cl := D.stateComponent)
    D.stateComponent_visitPerm U
  have hlive : liveIn D.stateComponent Finset.univ U = Finset.univ.map ⟨ι, hι⟩ := by
    ext y
    have hiff : (D.stateComponent (y, false) ∈ U ∧ D.stateComponent (y, true) ∈ U) ↔
        D.componentAt (y, false) ∈ U ∧ D.componentAt (y, true) ∈ U := by
      cases h : D.isPositive y <;> simp [stateComponent_eq_componentAt, h, and_comm]
    simp only [mem_liveIn, Finset.mem_univ, true_and, hiff, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨h₁, h₂⟩ => ?_, ?_⟩
    · have hp : ∀ b, 0 < D.strandCopies j (y, b) := fun b => by
        cases b <;> simp [strandCopies, j, h₁, h₂]
      exact ⟨D.cableNumbering j ⟨y, ⟨0, hp false⟩, ⟨0, hp true⟩⟩, by simp [ι, cableBase]⟩
    · rintro ⟨x, rfl⟩
      have hp := D.strandCopies_cableBase_pos j x
      constructor <;> by_contra h
      · have := hp false; simp [strandCopies, j, ι, h] at this
      · have := hp true; simp [strandCopies, j, ι, h] at this
  have hflat' : IsFlat E.visitPerm Finset.univ :=
    IsFlat.restrict_of_isReturn hret hι (S' := Finset.univ) (hlive ▸ hflat)
  have hE : E.IsPlanar := isPlanar_of_isFlat hflat'
  have hcard : U.card + R.length + D.numFreeCircles =
      Fintype.card D.Component + E.numFreeCircles := by
    have h₂ : ∑ i, j i = U.card := by simp [j]
    have h₁ : E.numComponents = U.card := (D.numComponents_cable_of_le_one hj).trans h₂
    have hcc : Fintype.card D.Component = D.numComponents := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      rfl
    have hN' : numCycles D.visitPerm = numCycles E.visitPerm + R.length := hN
    rw [hcc, D.numComponents_eq_numCycles, hN']
    have h₃ := E.numComponents_eq_numCycles
    omega
  have hle : U.card ≤ Fintype.card D.Component := U.card_le_univ
  set k := Fintype.card D.Component - U.card with hk
  have hval := (D.isSkeinFunction_jonesSkein).eq_of_isReturn
    ((isSkeinFunction_skeinFunction (g := fun c => (1 : ℚ⟦X⟧) * circleSeries ^ c)
      (fun c _ => smoothingSeries_rule 1 c) E.numCrossings E.numFreeCircles).const_mul
        (circleSeries ^ k)) hι (S' := Finset.univ) (fun c => by
      rw [one_mul, ← pow_add, ← pow_add]; congr 1; omega) hR hnd hav hhit hret
    (hlive ▸ hflat) hflat' (by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective ι hι) (by simp) D.upperVisit
  have hmix : mixedWrithe D.stateComponent (liveIn D.stateComponent Finset.univ U) D.upperVisit =
      0 := mixedWrithe_liveIn_eq_zero fun i hi k hk hik => by
    rw [pairWrithe_stateComponent D hik, hU i hi k hk hik]
  rw [term, hmix, hlive, hval]
  rw [map_jonesBracket_eq_skeinValue (expSubst 1) (v := expUnit (-4)) (z := smoothingSeries)
    (by rw [expSubst_T]; norm_num)
    (by
      rw [show (expUnit (-4))⁻¹ = expUnit 4 from
        inv_eq_of_mul_eq_one_right (by rw [expUnit_mul]; norm_num [expUnit_zero]), expSubst_T]
      norm_num)
    (by rw [map_sub, expSubst_T, expSubst_T, smoothingSeries]; norm_num)
    (g := fun c => (1 : ℚ⟦X⟧) * circleSeries ^ c) (fun c _ => smoothingSeries_rule 1 c)
    (fun c => by
      rw [one_mul, map_pow, map_add, expSubst_T, expSubst_T, circleSeries]; norm_num) hE]
  simp only [skeinValue, mul_zero, Int.cast_zero, expUnit_zero, Units.val_one, mul_one]
  rfl

/-- A summand of the alternating sum in colour two is a signed bracket. -/
theorem expSubst_altTwo_summand {S U : Finset D.Component} (hUS : U ⊆ S)
    (hU : ∀ i ∈ U, ∀ k ∈ U, i ≠ k → D.doubledLinkingMatrix i k = 0) :
    expSubst 1 ((-bracketQInt 2) ^ #(S \ U) * (T (-3 * ∑ i ∈ U, D.selfWrithe i) *
        D.framedColoredJones fun i => if i ∈ U then 2 else 1)) =
      (-1) ^ #(S \ U) * circleSeries ^ (S.card - U.card) *
        expSubst 1 (D.cable fun i => if i ∈ U then 1 else 0).jonesBracket := by
  classical
  set j : D.Component → ℕ := fun i => if i ∈ U then 1 else 0 with hjdef
  have hj : ∀ i, j i ≤ 1 := fun i => by simp only [j]; split_ifs <;> omega
  have hJ : T (-3 * ∑ i ∈ U, D.selfWrithe i) *
      (D.framedColoredJones fun i => if i ∈ U then 2 else 1) = (D.cable j).jonesBracket := by
    have hcol : (fun i => (((if i ∈ U then 2 else 1 : ℕ) : ℤ) - 1)) = fun i => (j i : ℤ) := by
      funext i; simp only [j]; split_ifs <;> simp
    have hsign : (∏ i, ((((if i ∈ U then 2 else 1 : ℕ) : ℤ) - 1) *
        (D.selfWrithe i + 1)).negOnePow : ℤˣ) = (∑ i ∈ U, (D.selfWrithe i + 1)).negOnePow := by
      have h₁ : ∀ s : Finset D.Component, ∏ i ∈ s, (D.selfWrithe i + 1).negOnePow =
          (∑ i ∈ s, (D.selfWrithe i + 1)).negOnePow := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, ← Int.negOnePow_add]
      rw [← h₁ U]
      refine (Finset.prod_subset_one_on_sdiff (subset_univ U) (fun i hi => ?_) fun i hi => ?_).symm
      · simp [(mem_sdiff.1 hi).2]
      · simp [hi]
    have hc : ((D.cable j).numComponents : ℤ) = U.card := by
      rw [D.numComponents_cable_of_le_one hj]; simp [j]
    rw [framedColoredJones, hcol, D.coloredBracket_of_le_one hj, jonesBracket, hc,
      writhe_cable_eq_sum_selfWrithe hU, ← Units.coe_prod,
      hsign, Finset.sum_add_distrib, Finset.sum_const, nsmul_one, add_comm (U.card : ℤ)]
    ring
  rw [hJ, map_mul, map_pow, map_neg, expSubst_one_bracketQInt_two,
    ← Finset.card_sdiff_of_subset hUS, neg_pow]

/-- For components without linking the alternating sum of the skein values of the state is the
alternating sum in colour two times a circle for each other component. -/
theorem altSum_eq_circleSeries_pow_mul_altTwo (hD : D.IsPlanar) {S : Finset D.Component}
    (hS : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → D.doubledLinkingMatrix i k = 0) :
    altSum D.jonesSkein D.visitPerm Finset.univ D.upperVisit D.stateComponent S =
      circleSeries ^ (Fintype.card D.Component - S.card) * D.altTwo S := by
  rw [altTwo, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUS := Finset.mem_powerset.1 hU
  have hU' : ∀ i ∈ U, ∀ k ∈ U, i ≠ k → D.doubledLinkingMatrix i k = 0 :=
    fun i hi k hk => hS i (hUS hi) k (hUS hk)
  rw [term_jonesSkein hD hU', expSubst_altTwo_summand hUS hU']
  have h₁ := Finset.card_le_card hUS
  have h₂ : S.card ≤ Fintype.card D.Component := S.card_le_univ
  rw [show Fintype.card D.Component - U.card =
    (Fintype.card D.Component - S.card) + (S.card - U.card) by omega, pow_add]
  ring

end Canon.LinkDiagram
