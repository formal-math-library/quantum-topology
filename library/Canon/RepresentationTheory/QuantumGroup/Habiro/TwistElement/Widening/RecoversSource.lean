import Canon.RepresentationTheory.QuantumGroup.Habiro.TwistElement.Sanity

noncomputable section
open Polynomial
namespace QuantumSl2
variable {𝕜 : Type*} [Field 𝕜]

/-- The hypothesis `a_n ∈ P_n` of `pCompletionSum` is forced, not added: if the classes of the
partial sums `Σ_{n<k} a_n` of a series in `P` form an element `y` of `P̂ = lim P/P_k`, then
`a_n ∈ P_n` for every `n` and `y` is `pCompletionSum` of that series.
See more: habiro-unified-wrt, §8.1, p. 28, prose.
See more: habiro-unified-wrt, §9.1, unnumbered.
Catalogue: qt-def-ribbon-twist-element. -/
theorem eq_pCompletionSum_of_partialSums (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (a : ℕ → 𝕜[X])
    (hP : ∀ n, a n ∈ pSubmodule v) (y : pCompletion v hv)
    (hy : ∀ k, y.1 k = Ideal.Quotient.mk (pIdeal v hv k)
      (⟨∑ n ∈ Finset.range k, a n, Submodule.sum_mem _ fun n _ => hP n⟩ : pSubalgebra v hv)) :
    ∃ ha : ∀ n, a n ∈ pFiltration v n, y = pCompletionSum v hv a ha := by
  have ha : ∀ n, a n ∈ pFiltration v n := by
    intro n
    have h := y.2 n (n + 1) (Nat.le_succ n)
    rw [hy, hy] at h
    have h' : ∑ i ∈ Finset.range (n + 1), a i - ∑ i ∈ Finset.range n, a i ∈ pFiltration v n :=
      Ideal.Quotient.eq.1 h
    simpa [Finset.sum_range_succ] using h'
  refine ⟨ha, Subtype.ext (funext fun k => ?_)⟩
  rw [hy]
  rfl

/-- Every element of `P̂` is `pCompletionSum` of a series with `a_n ∈ P_n` (Habiro: each
`x ∈ P̂` is an infinite sum `Σ_k x_k P̃_k'`, whose `k`-th term lies in `P_k`), so the hypothesis
of `pCompletionSum` leaves out no element of `P̂`.
See more: habiro-unified-wrt, §8.1, p. 28, prose.
See more: habiro-unified-wrt, §9.1, unnumbered.
Catalogue: qt-def-ribbon-twist-element. -/
theorem exists_pCompletionSum_eq (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (y : pCompletion v hv) :
    ∃ (a : ℕ → 𝕜[X]) (ha : ∀ n, a n ∈ pFiltration v n), pCompletionSum v hv a ha = y := by
  have h0 : pFiltration v 0 = pSubmodule v := by
    have h : habiroPTilde v '' Set.Ici 0 = Set.range (habiroPTilde v) := by
      ext p
      simp
    rw [pFiltration, h]
    rfl
  have hmk0 : ∀ p q : pSubalgebra v hv, (Ideal.Quotient.mk (pIdeal v hv 0) p : pQuotient v hv 0) =
      Ideal.Quotient.mk (pIdeal v hv 0) q := by
    intro p q
    refine Ideal.Quotient.eq.2 ?_
    show ((p - q : pSubalgebra v hv) : 𝕜[X]) ∈ pFiltration v 0
    rw [h0]
    exact (p - q).2
  choose z hz using fun k => Ideal.Quotient.mk_surjective (I := pIdeal v hv k) (y.1 k)
  let f : ℕ → pSubalgebra v hv := fun k => if k = 0 then 0 else z k
  have hf : ∀ k, Ideal.Quotient.mk (pIdeal v hv k) (f k) = y.1 k := by
    intro k
    rcases k with _ | k
    · rw [← hz 0]
      exact hmk0 _ _
    · simp only [f, Nat.succ_ne_zero, if_false]
      exact hz _
  have hf0 : f 0 = 0 := if_pos rfl
  have ha : ∀ n, ((f (n + 1) : 𝕜[X]) - f n) ∈ pFiltration v n := by
    intro n
    have h := y.2 n (n + 1) (Nat.le_succ n)
    rw [← hf, ← hf] at h
    exact Ideal.Quotient.eq.1 h
  refine ⟨fun n => (f (n + 1) : 𝕜[X]) - f n, ha, Subtype.ext (funext fun k => ?_)⟩
  rw [← hf k]
  show Ideal.Quotient.mk (pIdeal v hv k) _ = _
  congr 1
  apply Subtype.ext
  show ∑ n ∈ Finset.range k, ((f (n + 1) : 𝕜[X]) - f n) = f k
  rw [Finset.sum_range_sub (fun n => (f n : 𝕜[X])), hf0, ZeroMemClass.coe_zero, sub_zero]

/-- Probe outside the hypothesis: the series `1 + 1 + 1 + ⋯`, whose terms lie in `P` but not in
`P_1`, has no sum in `P̂` by partial sums (the class of `Σ_{n<2} 1 = 2` in `P/P_1` is not that
of `Σ_{n<1} 1 = 1`), so dropping `a_n ∈ P_n` would not give an element of `P̂`.
See more: habiro-unified-wrt, §8.1, p. 28, prose.
See more: habiro-unified-wrt, §9.1, unnumbered.
Catalogue: qt-def-ribbon-twist-element. -/
theorem not_exists_pCompletion_partialSums_one (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    ¬ ∃ y : pCompletion v hv, ∀ k, y.1 k = Ideal.Quotient.mk (pIdeal v hv k)
      (⟨∑ _n ∈ Finset.range k, (1 : 𝕜[X]),
        Submodule.sum_mem _ fun _ _ => one_mem_pSubmodule_of_habiroPPrime v⟩ :
          pSubalgebra v hv) := by
  rintro ⟨y, hy⟩
  obtain ⟨ha, -⟩ := eq_pCompletionSum_of_partialSums v hv (fun _ => 1)
    (fun _ => one_mem_pSubmodule_of_habiroPPrime v) y hy
  simpa using eval_eq_zero_of_mem_pFiltration_one v (ha 1)

end QuantumSl2
end
