import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FrameCut
import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Cuts exist at a crossing frame

The two strands of a crossing frame use disjoint parameters, so their centres keep a distance of
`π ρ`, also after translations by periods. With bases just after the middle intervals and centres
translated into the periods that start there, a frame whose centres move little has a cut.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {n : ℕ} {isArc : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
  {I : Set ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier} {k : Fin 2 → Fin n}
  {a : Fin 2 → ℝ → ℝ} {ρ : ℝ}

/-- A translation by periods of a curve of a transverse multicurve does not move its points. -/
lemma IsTransverseMulticurve.apply_add_int {c : Fin n → ℝ → S.carrier}
    (hT : IsTransverseMulticurve S isArc c) {i : Fin n} {z : ℤ} (hz : isArc i = true → z = 0)
    (t : ℝ) : c i (t + z) = c i t := by
  cases hi : isArc i
  · simpa using (hT.periodic hi).int_mul z t
  · simp [hz hi]

namespace IsCrossingFrame

variable (hF : IsCrossingFrame isArc Φ I φ k a ρ)
  (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s) {s : ℝ} (hs : s ∈ I)

include hF hT hs

/-- The parameters of the two axes of a frame are distinct modulo the periods. -/
lemma axis_param_unique {m m' : Fin 2} (hk : k m = k m') {p q : ℝ} {z : ℤ}
    (hz : isArc (k m) = true → z = 0)
    (e : a m s + ρ * Real.arctan p + z = a m' s + ρ * Real.arctan q) :
    m = m' ∧ p = q ∧ z = 0 := by
  have hinj := (hF.isPlanarWindow s hs).2.1
  have hpq : axisPoint m p = axisPoint m' q := hinj (by
    rw [hF.axis_eq s hs, hF.axis_eq s hs, ← e, ← hk, (hT s).apply_add_int hz])
  by_cases hm : m = m'
  · subst hm
    obtain rfl : p = q := by simpa [axisPoint] using congrArg (fun v => v m) hpq
    exact ⟨rfl, rfl, by simpa using e⟩
  · -- both strands would be one
    have hp : p = 0 := by simpa [axisPoint, hm] using congrArg (fun v => v m) hpq
    have hq : q = 0 := by simpa [axisPoint, Ne.symm hm] using (congrArg (fun v => v m') hpq).symm
    subst hp hq
    have h1 : axisPoint m 1 = axisPoint m' 1 := hinj (by
      rw [hF.axis_eq s hs, hF.axis_eq s hs, ← hk, ← (hT s).apply_add_int hz]
      congr 1
      linarith)
    simpa [axisPoint, hm] using congrArg (fun v => v m) h1

/-- The centres keep a distance of `π ρ`, also after translations by periods. -/
lemma pi_mul_le {m m' : Fin 2} (hk : k m = k m') {z : ℤ} (hz : isArc (k m) = true → z = 0)
    (hne : ¬(m = m' ∧ z = 0)) : Real.pi * ρ ≤ |a m s + z - a m' s| := by
  by_contra h
  rw [not_le] at h
  set d := a m s + z - a m' s
  have hρ := hF.radius_pos
  obtain ⟨hd1, hd2⟩ := abs_lt.1 h
  have hd : -(Real.pi / 2) < d / (2 * ρ) ∧ d / (2 * ρ) < Real.pi / 2 :=
    ⟨by rw [lt_div_iff₀ (by positivity)]; linarith, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  obtain ⟨hm, -, hz0⟩ := hF.axis_param_unique hT hs hk (p := Real.tan (-(d / (2 * ρ))))
    (q := Real.tan (d / (2 * ρ))) hz (by
      rw [Real.arctan_tan (by linarith) (by linarith), Real.arctan_tan hd.1 hd.2]
      field_simp
      simp only [d]
      ring)
  exact hne ⟨hm, hz0⟩

end IsCrossingFrame

/-- A frame stays one when its centres are translated by periods. -/
lemma IsCrossingFrame.add_int (hF : IsCrossingFrame isArc Φ I φ k a ρ)
    (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s) {z : Fin 2 → ℤ}
    (hz : ∀ m, isArc (k m) = true → z m = 0) :
    IsCrossingFrame isArc Φ I φ k (fun m s => a m s + z m) ρ where
  radius_pos := hF.radius_pos
  contMDiffOn := hF.contMDiffOn
  contDiffOn m := (hF.contDiffOn m).add contDiffOn_const
  isPlanarWindow := hF.isPlanarWindow
  mem_innerDomain s hs m r hr := by
    cases hi : isArc (k m)
    · trivial
    · rw [← hi]
      exact hF.mem_innerDomain s hs m r (by simpa [hz m hi] using hr)
  axis_eq s hs m p := by
    rw [hF.axis_eq s hs, add_right_comm, (hT s).apply_add_int (hz m)]
  exists_axis s hs i r hr hmem := by
    obtain ⟨m, p, w, rfl, hw, e⟩ := hF.exists_axis s hs i r hr hmem
    exact ⟨m, p, w + z m, rfl, fun h => by simp [hw h, hz m h], by push_cast; linarith⟩

/-- **Cuts exist**: there is a bound such that centres that move within it from those of a frame
have, after translations by periods, a cut. -/
theorem IsCrossingFrame.exists_frameCut (hF : IsCrossingFrame isArc Φ I φ k a ρ)
    (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ δ > 0, ∀ b : Fin 2 → ℝ → ℝ, (∀ m, b m 0 = a m s₀) → (∀ s m, |b m s - b m 0| ≤ δ) →
      ∃ z : Fin 2 → ℤ, (∀ m, isArc (k m) = true → z m = 0) ∧
        Nonempty (FrameCut isArc k (fun m s => b m s + z m) ρ) := by
  classical
  have hρ := hF.radius_pos
  have hπ := Real.two_le_pi
  set c := fun m => a m s₀
  set R := coreWidth ρ
  set A := ρ * Real.arctan 2
  have hR0 : 0 < R := mul_pos hρ (Real.arctan_pos.2 (by norm_num))
  have hR : R < ρ * (Real.pi / 4) := (mul_lt_mul_iff_right₀ hρ).2
    (Real.arctan_one ▸ Real.arctan_strictMono (by norm_num))
  have hA : ρ * (Real.pi / 4) < A :=
    (mul_lt_mul_iff_right₀ hρ).2 (Real.arctan_one ▸ Real.arctan_strictMono (by norm_num))
  have hA' : A < ρ * (Real.pi / 2) := (mul_lt_mul_iff_right₀ hρ).2 (Real.arctan_lt_pi_div_two 2)
  have hρπ : ρ * 2 ≤ ρ * Real.pi := mul_le_mul_of_nonneg_left hπ hρ.le
  -- facts about the centres at the time `s₀`
  have hperiod : ∀ m, isArc (k m) = false → Real.pi * ρ ≤ 1 := fun m hm => by
    simpa using hF.pi_mul_le hT hs₀ (z := 1) (m := m) (m' := m) rfl
      (fun h => absurd h (by simp [hm])) (by simp)
  have harc : ∀ m, isArc (k m) = true → 3 / 2 * ρ < c m ∧ c m < 1 - 3 / 2 * ρ := fun m hm => by
    have h : ∀ r, |r - c m| < 2 * ρ → 0 < r ∧ r < 1 := fun r hr => by
      have := hF.mem_innerDomain s₀ hs₀ m r hr
      rwa [hm] at this
    constructor
    · have := (h (c m - 3 / 2 * ρ) (by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith)).1
      linarith
    · have := (h (c m + 3 / 2 * ρ) (by
        rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)).2
      linarith
  -- translations and bases
  let z : Fin 2 → ℤ := fun m => if isArc (k m) then 0 else
    if k 0 = k 1 ∧ m = 1 then ⌊c 0 - c 1⌋ + 1 else 1
  let base : Fin n → ℝ := fun i => if isArc i then 0 else
    if k 0 = i then c 0 + A else if k 1 = i then c 1 + A else 0
  have hz : ∀ m, isArc (k m) = true → z m = 0 := fun m h => by simp [z, h]
  -- the margins of the translated centres
  let ε := min (A - R) (ρ / 2) / 2
  have hε : 0 < ε := half_pos (lt_min (by linarith) (half_pos hρ))
  have hε₁ : 2 * ε ≤ A - R := by
    linarith [min_le_left (A - R) (ρ / 2), show ε = min (A - R) (ρ / 2) / 2 from rfl]
  have hε₂ : 2 * ε ≤ ρ / 2 := by
    linarith [min_le_right (A - R) (ρ / 2), show ε = min (A - R) (ρ / 2) / 2 from rfl]
  have hmargin : ∀ m, base (k m) + R + ε < c m + z m ∧ c m + z m + R + ε < base (k m) + 1 := by
    intro m
    cases hm : isArc (k m)
    · have hp := hperiod m hm
      have hfl := Int.floor_le (c 0 - c 1)
      have hfl' := Int.lt_floor_add_one (c 0 - c 1)
      have hdist : ∀ w : ℤ, k 0 = k 1 → Real.pi * ρ ≤ |c 1 + w - c 0| := fun w h01 =>
        hF.pi_mul_le hT hs₀ h01.symm (fun h => absurd h (by
          fin_cases m <;> simp_all)) (fun h => absurd h.1 (by decide))
      fin_cases m
      · simp only [Fin.zero_eta] at hm ⊢
        simp only [base, z, hm]
        constructor <;> simp <;> linarith
      · simp only [Fin.mk_one] at hm ⊢
        by_cases h01 : k 0 = k 1
        · simp only [base, z, hm, h01]
          simp only [Bool.false_eq_true, and_self, ↓reduceIte, Int.cast_add, Int.cast_one]
          have h1 := hdist (⌊c 0 - c 1⌋ + 1) h01
          have h2 := hdist ⌊c 0 - c 1⌋ h01
          push_cast at h1
          rw [abs_of_nonneg (by linarith)] at h1
          rw [abs_of_nonpos (by linarith)] at h2
          constructor <;> linarith
        · simp only [base, z, hm, h01]
          constructor <;> simp <;> linarith
    · obtain ⟨h1, h2⟩ := harc m hm
      simp only [base, z, hm, ↓reduceIte, Int.cast_zero]
      have h3 : ρ * (Real.pi / 4) ≤ ρ * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.pi_le_four]) hρ.le
      constructor <;> linarith
  have hapart : k 0 = k 1 → 2 * R + 2 * ε < |c 0 + z 0 - (c 1 + z 1)| := fun h01 => by
    have h := hF.pi_mul_le hT hs₀ (m := 0) (m' := 1) h01 (z := z 0 - z 1)
      (fun h => by rw [hz 0 h, hz 1 (h01 ▸ h), sub_zero]) (fun h => absurd h.1 (by decide))
    push_cast at h
    rw [show c 0 + z 0 - (c 1 + z 1) = c 0 + ((z 0 : ℝ) - z 1) - c 1 by ring]
    linarith
  -- the layout at the time `s₀`
  let L : CutLayout isArc k :=
    { base := base
      centre := fun m => c m + z m
      radius := R
      radius_pos := hR0
      base_eq_zero := fun i hi => by simp [base, hi]
      centre_mem := fun m => ⟨by linarith [(hmargin m).1], by linarith [(hmargin m).2]⟩
      apart := fun h => by linarith [hapart h] }
  choose δ' hδ' hslide using fun o => Canon.exists_slide_deriv_pos (L.start_lt_stop o)
  let δ := Finset.univ.inf' Finset.univ_nonempty (fun o => min (δ' o) ε)
  refine ⟨δ, (Finset.lt_inf'_iff _).2 fun o _ => lt_min (hδ' o) hε, fun b hb0 hb => ⟨z, hz, ?_⟩⟩
  have hle : ∀ o, δ ≤ min (δ' o) ε := fun o => Finset.inf'_le _ (Finset.mem_univ o)
  have hδε : δ ≤ ε := (hle (.inr 0)).trans (min_le_right _ _)
  have hmove : ∀ s m, |b m s + z m - (c m + z m)| ≤ δ := fun s m => by
    rw [add_sub_add_right_eq_sub]
    show |b m s - a m s₀| ≤ δ
    exact hb0 m ▸ hb s m
  let M : ℝ → CutLayout isArc k := fun s =>
    { base := base
      centre := fun m => b m s + z m
      radius := R
      radius_pos := hR0
      base_eq_zero := fun i hi => by simp [base, hi]
      centre_mem := fun m => by
        obtain ⟨h1, h2⟩ := abs_le.1 (hmove s m)
        exact ⟨by linarith [(hmargin m).1], by linarith [(hmargin m).2]⟩
      apart := fun h => by
        have h0 := abs_le.1 (hmove s 0)
        have h1 := abs_le.1 (hmove s 1)
        rcases lt_abs.1 (hapart h) with hc | hc
        · exact lt_abs.2 (.inl (by linarith))
        · exact lt_abs.2 (.inr (by linarith)) }
  have hmark : ∀ s, (M s).mark = L.mark := fun s => (L.mark_congr (M s) fun h => by
    have h0 := abs_le.1 (hmove s 0)
    have h1 := abs_le.1 (hmove s 1)
    show c 0 + z 0 < c 1 + z 1 ↔ b 0 s + z 0 < b 1 s + z 1
    rcases lt_abs.1 (hapart h) with hc | hc <;> constructor <;> intro <;> linarith).1
  have hM0 : M 0 = L := by
    simp only [M, L, hb0]
    rfl
  refine ⟨⟨M, fun s => rfl, fun s m => rfl, fun s => rfl,
    fun s => (hmark s).trans (hmark 0).symm, fun s o t => ?_⟩⟩
  rw [hM0]
  refine hslide o _ _ ?_ ?_ t
  · rcases o with i | m
    · simpa [CutLayout.start, M, L] using (hδ' (.inl i)).le
    · simp only [CutLayout.start, M, L]
      rw [add_sub_add_right_eq_sub]
      exact (hmove s m).trans ((hle _).trans (min_le_left _ _))
  · rw [CutLayout.stop, CutLayout.stop, hmark s]
    rcases h : L.mark o with _ | m
    · simpa [M, L] using (hδ' o).le
    · simp only [Option.elim_some, M, L]
      refine ((le_of_eq ?_).trans ((hmove s m).trans (hle o))).trans (min_le_left _ _)
      ring_nf

end Canon.MarkedSurface

end
