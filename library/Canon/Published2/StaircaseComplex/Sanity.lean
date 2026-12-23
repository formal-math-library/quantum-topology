/-
Tests for staircase complexes.
-/
import Canon.FloerAnalysis.HatSurgeryComplex.Sanity
import Canon.GridConcordance.HatComplex.Sanity
import Canon.Lemmas.GridConcordance.Algebra.ShiftCongr
import Canon.Lemmas.Links2.StaircaseComplex.Hooks
import Canon.Lemmas.Links2.StaircaseComplex.Steps
import Canon.Published2.KnotComplex.Column.Sanity
import Canon.Published2.StaircaseComplex

/-!
# Tests for staircase complexes

* There is a staircase complex with steps of any lengths.
* The staircase complex with one corner is that of the right-handed trefoil: its column `i = 0` is
  the filtered hat complex of this knot.
* The hooks of a staircase complex have homology of rank one, as for a knot with a positive L-space
  surgery.  So the dual complex, that of the left-handed trefoil, is no staircase complex.
-/

namespace Published2.StaircaseComplexSanity

open Finsupp FloerAnalysis FloerAnalysis.HatSurgeryComplexTests

/-- Example. There is a staircase complex with steps of any positive lengths. -/
theorem isStaircaseComplex_staircase {n : ℕ} (S : Staircase n)
    (h : ∀ k, S.upper k < S.lower k.castSucc ∧ S.lower k.succ < S.upper k) :
    IsStaircaseComplex S.knotComplex := by
  refine ⟨n, .inl, .inr, ?_, fun k => (linearCombination_single _ _ _).trans (one_smul _ _),
    fun k => ⟨(h k).2, (S.lower k.castSucc - S.upper k).toNat, ?_, ?_,
      (linearCombination_single _ _ _).trans (one_smul _ _)⟩⟩
  · rw [Sum.elim_inl_inr]
    exact Function.bijective_id
  · have := (h k).1
    omega
  · have := S.upper_le k
    change S.lower k.castSucc = S.upper k + _
    omega

/-- Property. If a complex with two steps is a staircase complex, then none of the steps has length
zero. -/
theorem isStaircaseComplex_two_steps_iff (S : Staircase 1) : IsStaircaseComplex S.knotComplex ↔
    S.upper 0 < S.lower 0 ∧ S.lower 1 < S.upper 0 := by
  refine ⟨?_, fun h => isStaircaseComplex_staircase S fun k => by fin_cases k; exact h⟩
  rintro ⟨n, x, y, hb, hx, hy⟩
  have hn := Fintype.card_congr (Equiv.ofBijective _ hb)
  simp only [Fintype.card_sum, Fintype.card_fin] at hn
  obtain rfl : n = 1 := by omega
  have h0 : y 0 = .inr 0 := by
    obtain ⟨k | k, hk⟩ := hb.2 (.inr 0)
    · have h := hx k
      rw [show x k = .inr 0 from hk] at h
      have h' := DFunLike.congr_fun
        (((linearCombination_single _ _ _).trans (one_smul _ _)).symm.trans h) (.inl 1)
      simp [Staircase.boundary] at h'
    · rwa [Subsingleton.elim k 0] at hk
  obtain ⟨h1, p, hp, h2, -⟩ := hy 0
  have h3 (k : Fin 2) : ∃ j, x k = .inl j := by
    rcases hk : x k with j | j
    · exact ⟨j, rfl⟩
    · rw [Subsingleton.elim j 0, ← h0] at hk
      exact absurd (hb.1 (a₁ := .inl k) (a₂ := .inr 0) hk) Sum.inl_ne_inr
  obtain ⟨i, hi⟩ := h3 0
  obtain ⟨j, hj⟩ := h3 1
  have hij : i ≠ j := fun h => absurd (hb.1 (a₁ := .inl 0) (a₂ := .inl 1)
    (hi.trans ((congrArg Sum.inl h).trans hj.symm))) (by decide)
  have h4 : S.lower j < S.upper 0 := by
    rwa [h0, show (0 : Fin 1).succ = 1 from rfl, hj] at h1
  have h5 : S.lower i = S.upper 0 + p := by
    rwa [h0, show (0 : Fin 1).castSucc = 0 from rfl, hi] at h2
  have h6 : S.lower 1 ≤ S.upper 0 := S.lower_le 0
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨by change S.lower 0 = _ at h5; omega, h4⟩
  · change S.lower 1 = _ at h5
    omega
  · exact absurd rfl hij

/-- Property. The hooks of a staircase complex have homology of rank one. -/
theorem finrank_hook {G : Type*} {C : KnotFloer.KnotComplex G} (hC : IsStaircaseComplex C) (s : ℤ) :
    Module.finrank (ZMod 2) (hatSurgeryHomology C s) = 1 :=
  hC.finrank_hook s

/-- The column of the staircase of the trefoil is its hat complex. -/
private theorem equivalent_trefoil :
    GridConcordance.trefoilComplex.Equivalent
      (KnotComplex.column Staircase.trefoil.knotComplex) := by
  obtain ⟨e, hM, hA, hd⟩ := KnotComplex.ColumnSanity.exists_equiv Staircase.trefoil.knotComplex
  let τ : Fin 3 ≃ Fin 2 ⊕ Fin 1 :=
    ⟨![.inl 0, .inr 0, .inl 1], Sum.elim ![0, 2] ![1], by decide, by decide⟩
  refine GridConcordance.equivalent_of_entries (τ.trans e) (fun x => (hM (τ x)).trans ?_)
    (fun x => (hA (τ x)).trans ?_) fun x y => (hd (τ x) (τ y)).trans (Eq.symm ?_)
  · change Fin 3 at x
    fin_cases x <;> rfl
  · change Fin 3 at x
    fin_cases x <;> rfl
  · change Fin 3 at x y
    change GridConcordance.trefoilD (single x 1) y = _
    have h0 : ∀ j, Staircase.trefoil.knotComplex.differential (single (.inl j) 1) = 0 := fun j =>
      (linearCombination_single _ _ _).trans (one_smul _ _)
    have h1 : Staircase.trefoil.knotComplex.differential (single (.inr 0) 1) =
        Staircase.trefoil.boundary (.inr 0) :=
      (linearCombination_single _ _ _).trans (one_smul _ _)
    rw [GridConcordance.trefoilD_single]
    fin_cases x
    · exact (congrArg (fun v => MvPolynomial.coeff 0 (v (τ y))) (h0 0)).symm
    · refine Eq.trans ?_ (congrArg (fun v => MvPolynomial.coeff 0 (v (τ y))) h1).symm
      fin_cases y <;> simp [τ, Staircase.trefoil, Staircase.boundary]
    · exact (congrArg (fun v => MvPolynomial.coeff 0 (v (τ y))) (h0 1)).symm

/-- Example. The staircase complex with one corner is that of the right-handed trefoil. -/
theorem isHatKnotComplex_trefoil : IsStaircaseComplex Staircase.trefoil.knotComplex ∧
    GridConcordance.IsHatKnotComplex Knot.rightTrefoil.toSphere
      (KnotComplex.column Staircase.trefoil.knotComplex) :=
  ⟨isStaircaseComplex_staircase _ (by decide),
    (GridConcordance.HatComplexTest.equivalent_and_of_equivalent
      GridConcordance.HatComplexTest.rightTrefoil.1).2 equivalent_trefoil⟩

/-- Non-example. The dual complex, that of the left-handed trefoil, is no staircase complex. -/
theorem not_isStaircaseComplex_mirrorTrefoil : ¬ IsStaircaseComplex mirrorTrefoil := fun h =>
  absurd ((h.finrank_hook 0).symm.trans finrank_mirrorTrefoil) (by decide)

end Published2.StaircaseComplexSanity
