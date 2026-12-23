/-
Tests for the ordering of power series in non-commuting variables.
-/
import Canon.Published.GroupTheory.MagnusSeriesOrder
import Canon.GroupTheory.MagnusOrder
import Canon.Lemmas.RingTheory.FreeSeriesCoeff

/-!
# Tests for the ordering of power series in non-commuting variables

* The ordering is a strict total order, invariant under addition and reversed by `-1`; on series of
  constant term `1` it is invariant under multiplication from the left and from the right.
* On the Magnus expansions of two elements of a free group it is the Magnus ordering
  `FreeGroup.MagnusLT`.
* Values: of two variables the one with the greater subscript is the smaller, and a product of two
  variables is smaller than every variable.
-/

namespace Published.GroupTheory

open FreeAlgebra GradedCompletion FreeGroup

variable {X : Type*}

/-- The coefficient of a monomial in a sum of two series. -/
theorem wordCoeff_add (w : List X) (f g : GradedCompletion (gradedPart ℤ X)) :
    wordCoeff ℤ w (f + g) = wordCoeff ℤ w f + wordCoeff ℤ w g :=
  map_add (wordCoeffL ℤ (FreeMonoid.ofList w)) f g

/-- The coefficient of a monomial in a product of two series. -/
theorem wordCoeff_mul (w : List X) (f g : GradedCompletion (gradedPart ℤ X)) :
    wordCoeff ℤ w (f * g) =
      ∑ i ∈ Finset.range (w.length + 1), wordCoeff ℤ (w.take i) f * wordCoeff ℤ (w.drop i) g :=
  wordCoeffL_mul (R := ℤ) (FreeMonoid.ofList w) f g

/-- The coefficient of a monomial in a single variable. -/
theorem wordCoeff_magnusVar [DecidableEq X] (x : X) (w : List X) :
    wordCoeff ℤ w (magnusVar ℤ X x) = if w = [x] then 1 else 0 := by
  classical
  exact (wordCoeffL_magnusVar ℤ (FreeMonoid.ofList w) x).trans (if_congr Iff.rfl rfl rfl)

variable [LinearOrder X] {f g k : GradedCompletion (gradedPart ℤ X)}

/-- The Magnus ordering of the free group is the ordering of the Magnus expansions. -/
theorem magnusLT_iff_magnusSeriesLT (u v : FreeGroup X) :
    MagnusLT u v ↔ MagnusSeriesLT (magnus ℤ X u).val (magnus ℤ X v).val :=
  Iff.rfl

/-- No series precedes itself. -/
theorem magnusSeriesLT_irrefl (f : GradedCompletion (gradedPart ℤ X)) : ¬ MagnusSeriesLT f f :=
  fun ⟨_, _, h⟩ => lt_irrefl _ h

/-- The ordering is transitive. -/
theorem magnusSeriesLT_trans (h : MagnusSeriesLT f g) (h' : MagnusSeriesLT g k) :
    MagnusSeriesLT f k := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨b, hb, hb'⟩ := h'
  have tr : ∀ {p q r : List X}, List.Shortlex (· < ·) p q → List.Shortlex (· < ·) q r →
      List.Shortlex (· < ·) p r := by
    intro p q r hpq hqr
    rw [List.shortlex_def] at *
    rcases hpq with hpq | ⟨e, hpq⟩ <;> rcases hqr with hqr | ⟨e', hqr⟩
    · exact Or.inl (hpq.trans hqr)
    · exact Or.inl (e' ▸ hpq)
    · exact Or.inl (e ▸ hqr)
    · exact Or.inr ⟨e.trans e', lt_trans (α := List X) hpq hqr⟩
  rcases trichotomous_of (List.Shortlex (α := X) (· < ·)) a b with hab | rfl | hba
  · exact ⟨a, fun w hw => (ha w hw).trans (hb w (tr hw hab)), (hb a hab) ▸ ha'⟩
  · exact ⟨a, fun w hw => (ha w hw).trans (hb w hw), ha'.trans hb'⟩
  · exact ⟨b, fun w hw => (ha w (tr hw hba)).trans (hb w hw), (ha b hba).symm ▸ hb'⟩

/-- Of two distinct series one precedes the other. -/
theorem magnusSeriesLT_total (h : f ≠ g) : MagnusSeriesLT f g ∨ MagnusSeriesLT g f := by
  classical
  have hex : ∃ d, component (gradedPart ℤ X) d f ≠ component (gradedPart ℤ X) d g := by
    by_contra hc
    push Not at hc
    exact h (GradedCompletion.ext hc)
  let d := Nat.find hex
  let p := (basisFreeMonoid ℤ X).repr (component (gradedPart ℤ X) d f -
    component (gradedPart ℤ X) d g)
  have hp : p.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff, ne_eq, LinearEquiv.map_eq_zero_iff, sub_eq_zero]
    exact Nat.find_spec hex
  let S : Finset (List X) := p.support.map ⟨FreeMonoid.toList, fun _ _ e => e⟩
  have hS : S.Nonempty := hp.map
  let w := S.min' hS
  have hwS : p (FreeMonoid.ofList w) ≠ 0 := by
    obtain ⟨z, hz, hzw⟩ := Finset.mem_map.mp (S.min'_mem hS)
    rw [show FreeMonoid.ofList w = z from hzw.symm]
    exact Finsupp.mem_support_iff.mp hz
  have hlen : w.length = d := by
    by_contra hne
    apply hwS
    simp only [p, map_sub, Finsupp.sub_apply]
    rw [repr_component_eq_zero (w := FreeMonoid.ofList w) hne,
      repr_component_eq_zero (w := FreeMonoid.ofList w) hne, sub_zero]
  have hlow : ∀ w' : List X, List.Shortlex (· < ·) w' w → wordCoeff ℤ w' f = wordCoeff ℤ w' g := by
    intro w' hw'
    rcases List.shortlex_def.mp hw' with hl | ⟨hl, hlx⟩
    · have hd : w'.length < d := by omega
      rw [wordCoeff, wordCoeff, not_not.mp (Nat.find_min hex hd)]
    · by_contra hne
      have hm : w' ∈ S := Finset.mem_map.mpr ⟨FreeMonoid.ofList w', Finsupp.mem_support_iff.mpr (by
        simpa [p, sub_eq_zero, wordCoeff, hl.trans hlen] using hne), rfl⟩
      exact absurd (S.min'_le w' hm) (not_le.mpr hlx)
  have hne : wordCoeff ℤ w f ≠ wordCoeff ℤ w g := fun e => by
    apply hwS
    simpa [p, sub_eq_zero, wordCoeff, hlen] using e
  rcases hne.lt_or_gt with hlt | hlt
  · exact Or.inl ⟨w, hlow, hlt⟩
  · exact Or.inr ⟨w, fun w' hw' => (hlow w' hw').symm, hlt⟩

/-- The ordering is invariant under addition. -/
theorem magnusSeriesLT_add_right (k : GradedCompletion (gradedPart ℤ X)) (h : MagnusSeriesLT f g) :
    MagnusSeriesLT (f + k) (g + k) := by
  obtain ⟨w, hlow, hlt⟩ := h
  refine ⟨w, fun w' hw' => ?_, ?_⟩
  · rw [wordCoeff_add, wordCoeff_add, hlow w' hw']
  · rw [wordCoeff_add, wordCoeff_add]
    exact add_lt_add_left hlt _

/-- The ordering is reversed by a change of sign, so it is not invariant under multiplication. -/
theorem magnusSeriesLT_neg (h : MagnusSeriesLT f g) : MagnusSeriesLT (-g) (-f) := by
  have hneg (w : List X) (k : GradedCompletion (gradedPart ℤ X)) :
      wordCoeff ℤ w (-k) = -wordCoeff ℤ w k := map_neg (wordCoeffL ℤ (FreeMonoid.ofList w)) k
  obtain ⟨w, hlow, hlt⟩ := h
  exact ⟨w, fun w' hw' => by rw [hneg, hneg, hlow w' hw'], by rw [hneg, hneg]; exact neg_lt_neg hlt⟩

/-- Multiplication on the left by a series of constant term `1` preserves the ordering. -/
theorem magnusSeriesLT_mul_left (hk : wordCoeff ℤ [] k = 1) (h : MagnusSeriesLT f g) :
    MagnusSeriesLT (k * f) (k * g) := by
  obtain ⟨w, hlow, hlt⟩ := h
  have key : ∀ w' : List X, w'.length ≤ w.length →
      wordCoeff ℤ w' (k * g) - wordCoeff ℤ w' (k * f) = wordCoeff ℤ w' g - wordCoeff ℤ w' f := by
    intro w' hle
    rw [wordCoeff_mul, wordCoeff_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
    · simp [hk]
    · intro i hi h0
      rw [Finset.mem_range] at hi
      rw [hlow (w'.drop i) (List.Shortlex.of_length_lt (by simp; omega)), sub_self]
    · simp
  refine ⟨w, fun w' hw' => ?_, ?_⟩
  · have hle : w'.length ≤ w.length := by
      rcases List.shortlex_def.mp hw' with h | ⟨h, -⟩ <;> omega
    linarith [key w' hle, hlow w' hw']
  · linarith [key w le_rfl]

/-- Multiplication on the right by a series of constant term `1` preserves the ordering. -/
theorem magnusSeriesLT_mul_right (hk : wordCoeff ℤ [] k = 1) (h : MagnusSeriesLT f g) :
    MagnusSeriesLT (f * k) (g * k) := by
  obtain ⟨w, hlow, hlt⟩ := h
  have key : ∀ w' : List X, w'.length ≤ w.length →
      wordCoeff ℤ w' (g * k) - wordCoeff ℤ w' (f * k) = wordCoeff ℤ w' g - wordCoeff ℤ w' f := by
    intro w' hle
    rw [wordCoeff_mul, wordCoeff_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single w'.length]
    · simp [hk]
    · intro i hi h0
      rw [Finset.mem_range] at hi
      rw [hlow (w'.take i) (List.Shortlex.of_length_lt (by simp; omega)), sub_self]
    · simp
  refine ⟨w, fun w' hw' => ?_, ?_⟩
  · have hle : w'.length ≤ w.length := by
      rcases List.shortlex_def.mp hw' with h | ⟨h, -⟩ <;> omega
    linarith [key w' hle, hlow w' hw']
  · linarith [key w le_rfl]

/-- Of two variables the one with the greater subscript is the smaller. -/
theorem magnusVar_lt_magnusVar {x y : X} (h : x < y) :
    MagnusSeriesLT (magnusVar ℤ X y) (magnusVar ℤ X x) := by
  refine ⟨[x], fun w hw => ?_, ?_⟩
  · have h1 : w ≠ [x] := fun e => by
      subst e
      rcases List.shortlex_def.mp hw with h | ⟨-, h⟩
      · exact lt_irrefl _ h
      · exact lt_irrefl (α := List X) _ h
    have h2 : w ≠ [y] := fun e => by
      subst e
      rcases List.shortlex_def.mp hw with h' | ⟨-, h'⟩
      · simp at h'
      · simp [h.le.not_gt] at h'
    rw [wordCoeff_magnusVar, wordCoeff_magnusVar, if_neg h1, if_neg h2]
  · rw [wordCoeff_magnusVar, wordCoeff_magnusVar, if_pos rfl, if_neg (by simpa using h.ne)]
    exact one_pos

/-- The degree is compared first: a product of two variables is smaller than every variable. -/
theorem magnusVar_mul_lt_magnusVar (x y z : X) :
    MagnusSeriesLT (magnusVar ℤ X x * magnusVar ℤ X y) (magnusVar ℤ X z) := by
  have h2 (a : X) : wordCoeff ℤ [a] (magnusVar ℤ X x * magnusVar ℤ X y) = 0 := by
    simp [wordCoeff_mul, wordCoeff_magnusVar, Finset.sum_range_succ]
  refine ⟨[z], fun w hw => ?_, ?_⟩
  · rcases List.shortlex_def.mp hw with h | ⟨hl, h⟩
    · obtain rfl : w = [] := List.length_eq_zero_iff.mp (by simpa using h)
      simp [wordCoeff_mul, wordCoeff_magnusVar]
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
      have ha : a ≠ z := fun e => lt_irrefl (α := List X) _ (e ▸ h)
      rw [h2, wordCoeff_magnusVar, if_neg (by simpa using ha)]
  · rw [h2, wordCoeff_magnusVar, if_pos rfl]
    exact one_pos

/-- In two variables `X₁ < X₀` and `X₀ X₁ < X₁`. -/
theorem magnusSeriesLT_two_variables :
    MagnusSeriesLT (magnusVar ℤ (Fin 2) 1) (magnusVar ℤ (Fin 2) 0) ∧
      MagnusSeriesLT (magnusVar ℤ (Fin 2) 0 * magnusVar ℤ (Fin 2) 1) (magnusVar ℤ (Fin 2) 1) :=
  ⟨magnusVar_lt_magnusVar (by decide), magnusVar_mul_lt_magnusVar 0 1 1⟩

end Published.GroupTheory
