import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Code

/-!
# One more pair of curves crossing once

A lower and an upper curve crossing once and missing all the others add one crossing to a
crossing code, so they multiply the value by the factor of a handle.

## Main results

* `Kuperberg.IsCrossingCode.cons`: the code of the larger families;
* `CodeValue.IsCurveValue.cons_meetsOnce`: their value.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.CodeValue

open Kuperberg

universe u

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {m m' n : ℕ}
  {a : Fin m → SimpleClosedCurve (𝓡 2) F} {b : Fin m' → SimpleClosedCurve (𝓡 2) F}
  {a₀ b₀ : SimpleClosedCurve (𝓡 2) F}

/-- A pair of curves crossing once, at the times `t₀` and `s₀`, and missing all the others adds
one crossing. -/
theorem _root_.Canon.Kuperberg.IsCrossingCode.cons {upper : Fin m' → List (Fin n)}
    {lower : Fin m → List (Fin n)}
    {s : Fin n → Bool} {tA tB : Fin n → ℝ} (h : IsCrossingCode o a b upper lower s tA tB)
    {t₀ s₀ : ℝ} (ht : t₀ ∈ Ico (0 : ℝ) 1) (hs : s₀ ∈ Ico (0 : ℝ) 1) (hmeet : b₀ s₀ = a₀ t₀)
    (honly : ∀ s' ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, b₀ s' = a₀ t' → s' = s₀ ∧ t' = t₀)
    (hb : ∀ i, Disjoint a₀.range (b i).range) (ha : ∀ j, Disjoint (a j).range b₀.range) :
    ∃ σ : Bool, IsCrossingCode o
      (Fin.cons a₀ a : Fin (m + 1) → SimpleClosedCurve (𝓡 2) F)
      (Fin.cons b₀ b : Fin (m' + 1) → SimpleClosedCurve (𝓡 2) F)
      (Fin.cons [Fin.last n] fun i => (upper i).map Fin.castSucc)
      (Fin.cons [Fin.last n] fun j => (lower j).map Fin.castSucc)
      (Fin.snoc s σ) (Fin.snoc tA t₀) (Fin.snoc tB s₀) := by
  classical
  refine ⟨decide (IsPositiveFrame (o.orient (a₀ t₀))
    (![a₀.velocity t₀, b₀.velocity s₀] ∘ Fin.cast finrank_euclideanSpace_fin)),
    fun p => ?_, fun p => ?_, fun p => ?_, fun i => ?_, fun j => ?_, fun i j p hi hj => ?_,
    fun i j s' hs' t' ht' hst => ?_, fun i j p hi hj => ?_⟩
  · cases p using Fin.lastCases with
    | last => simp [ht.1, ht.2, hs.1, hs.2]
    | cast p => simpa using h.mem_Ico p
  · cases p using Fin.lastCases with
    | last =>
      refine ⟨0, by simp, fun i hi => ?_⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [Fin.castSucc_ne_last] at hi
    | cast p =>
      obtain ⟨i, hi, huniq⟩ := h.existsUnique_upper p
      refine ⟨i.succ, by simpa using hi, fun i' hi' => ?_⟩
      cases i' using Fin.cases with
      | zero => simp [Fin.castSucc_ne_last] at hi'
      | succ i' => exact congrArg Fin.succ (huniq i' (by simpa using hi'))
  · cases p using Fin.lastCases with
    | last =>
      refine ⟨0, by simp, fun i hi => ?_⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [Fin.castSucc_ne_last] at hi
    | cast p =>
      obtain ⟨i, hi, huniq⟩ := h.existsUnique_lower p
      refine ⟨i.succ, by simpa using hi, fun i' hi' => ?_⟩
      cases i' using Fin.cases with
      | zero => simp [Fin.castSucc_ne_last] at hi'
      | succ i' => exact congrArg Fin.succ (huniq i' (by simpa using hi'))
  · cases i using Fin.cases with
    | zero => simp
    | succ i => simpa [List.pairwise_map] using h.pairwise_upper i
  · cases j using Fin.cases with
    | zero => simp
    | succ j => simpa [List.pairwise_map] using h.pairwise_lower j
  · cases p using Fin.lastCases with
    | last =>
      cases i using Fin.cases with
      | succ i => simp [Fin.castSucc_ne_last] at hi
      | zero =>
        cases j using Fin.cases with
        | succ j => simp [Fin.castSucc_ne_last] at hj
        | zero => simpa using hmeet
    | cast p =>
      cases i using Fin.cases with
      | zero => simp [Fin.castSucc_ne_last] at hi
      | succ i =>
        cases j using Fin.cases with
        | zero => simp [Fin.castSucc_ne_last] at hj
        | succ j => simpa using h.eq_point i j p (by simpa using hi) (by simpa using hj)
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        obtain ⟨rfl, rfl⟩ := honly s' hs' t' ht' (by simpa using hst)
        refine ⟨Fin.last n, by simp, fun p hp => ?_⟩
        simpa using hp.1
      | succ j =>
        simp only [Fin.cons_zero, Fin.cons_succ] at hst
        exact absurd ⟨s', hst⟩ (disjoint_left.1 (ha j) (mem_range_self t'))
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ] at hst
        exact absurd ⟨s', hst⟩ (disjoint_left.1 (hb i) (mem_range_self t'))
      | succ j =>
        obtain ⟨p, ⟨hpu, hpl, hps, hpt⟩, huniq⟩ :=
          h.existsUnique_crossing i j s' hs' t' ht' (by simpa using hst)
        refine ⟨p.castSucc, by simp [hpu, hpl, hps, hpt], fun p' hp' => ?_⟩
        cases p' using Fin.lastCases with
        | last => simp [Fin.castSucc_ne_last] at hp'
        | cast p' => exact congrArg Fin.castSucc (huniq p' (by simpa using hp'))
  · cases p using Fin.lastCases with
    | last =>
      cases i using Fin.cases with
      | succ i => simp [Fin.castSucc_ne_last] at hi
      | zero =>
        cases j using Fin.cases with
        | succ j => simp [Fin.castSucc_ne_last] at hj
        | zero => simp
    | cast p =>
      cases i using Fin.cases with
      | zero => simp [Fin.castSucc_ne_last] at hi
      | succ i =>
        cases j using Fin.cases with
        | zero => simp [Fin.castSucc_ne_last] at hj
        | succ j => simpa using h.isPositive_iff i j p (by simpa using hi) (by simpa using hj)

variable {k : Type u} [Field k] {E : CodeValue k}

/-- A pair of curves meeting once and missing all the others multiplies the value by the
factor of a handle. -/
theorem IsCurveValue.cons_meetsOnce {z : k} (h : IsCurveValue E o a b z)
    (hab : a₀.MeetsOnce b₀) (hb : ∀ i, Disjoint a₀.range (b i).range)
    (ha : ∀ j, Disjoint (a j).range b₀.range) :
    IsCurveValue E o (Fin.cons a₀ a : Fin (m + 1) → SimpleClosedCurve (𝓡 2) F)
      (Fin.cons b₀ b : Fin (m' + 1) → SimpleClosedCurve (𝓡 2) F) (E.handleFactor * z) := by
  obtain ⟨n, upper, lower, s, tA, tB, hc, rfl⟩ := h
  obtain ⟨x, hx⟩ := ncard_eq_one.1 hab.2
  obtain ⟨⟨t, rfl⟩, ⟨u, hu⟩⟩ := hx.ge (mem_singleton x)
  have hfract : ∀ (γ : SimpleClosedCurve (𝓡 2) F) r, γ (Int.fract r) = γ r := fun γ r => by
    conv_rhs => rw [← Int.fract_add_floor r, apply_add_int]
  have huniq : ∀ (γ : SimpleClosedCurve (𝓡 2) F), ∀ p ∈ Ico (0 : ℝ) 1, ∀ q ∈ Ico (0 : ℝ) 1,
      γ p = γ q → p = q := fun γ p hp q hq e => by
    obtain ⟨N, rfl⟩ := γ.injective_mod p q e
    have h1 : (N : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hp.1, hq.2]
    have h2 : (((-1 : ℤ)) : ℝ) < N := by push_cast; linarith [hp.2, hq.1]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : N = 0 := by omega
    simp
  have hI : ∀ r : ℝ, Int.fract r ∈ Ico (0 : ℝ) 1 := fun r =>
      ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩
  obtain ⟨σ, hσ⟩ := hc.cons (b₀ := b₀) (hI t) (hI u)
    ((hfract b₀ u).trans (hu.trans (hfract a₀ t).symm)) (fun s' hs' t' ht' e => by
      have hp : a₀ t' ∈ ({a₀.toFun t} : Set F) := hx ▸ ⟨mem_range_self t', s', e⟩
      have h1 : a₀ t' = a₀ t := hp
      refine ⟨huniq b₀ s' hs' _ (hI u) ?_, huniq a₀ t' ht' _ (hI t) (h1.trans (hfract a₀ t).symm)⟩
      exact e.trans (h1.trans (hu.symm.trans (hfract b₀ u).symm))) hb ha
  exact ⟨_, _, _, _, _, _, hσ,
    E.value_addHandle ⟨upper, lower, s⟩ σ (hc.isSimple (c := ⟨upper, lower, s⟩))⟩

end Canon.CodeValue

end
