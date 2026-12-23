import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Germ
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Forward vectors of oriented regular paths

An orientation of finitely many regular paths singles out at each of their points the forward
vectors. Along a regular path that lies on them, and where no two of them are tangent, exactly one
of the velocity and its negative is forward, and which one is locally constant.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {ι : Type*}

/-- The sign of a direction along a path. -/
def signOf (b : Bool) : ℝ := bif b then 1 else -1

@[simp] lemma signOf_true : signOf true = 1 := rfl
@[simp] lemma signOf_false : signOf false = -1 := rfl

lemma signOf_ne_zero (b : Bool) : signOf b ≠ 0 := by cases b <;> norm_num

lemma signOf_mul_self (b : Bool) : signOf b * signOf b = 1 := by cases b <;> norm_num

/-- `u` is a forward vector at `x` of the paths `c`, path `i` being run forwards if `ε i`. -/
def IsForward (S : MarkedSurface) (c : ι → ℝ → S.carrier) (ε : ι → Bool) (x : S.carrier)
    (u : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ,
    c i t = x ∧ u = r • curveVelocityWithin S true (c i) t ∧ 0 < r * signOf (ε i)

/-- No two of the paths are tangent at `x`, and none is tangent there to itself backwards. -/
def IsSeparatedAt (S : MarkedSurface) (c : ι → ℝ → S.carrier) (x : S.carrier) : Prop :=
  ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, c i s = x → c j t = x →
    curveVelocityWithin S true (c i) s = r • curveVelocityWithin S true (c j) t → i = j ∧ 0 < r

/-- The path `γ` runs on the paths `c` near the parameter `s`. -/
def IsCoveredNear (S : MarkedSurface) (γ : ℝ → S.carrier) (c : ι → ℝ → S.carrier) (s : ℝ) : Prop :=
  ∀ᶠ u in 𝓝[Icc 0 1 \ {s}] s, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, γ u = c i t

variable {c : ι → ℝ → S.carrier} {ε : ι → Bool} {x : S.carrier} {u : EuclideanSpace ℝ (Fin 2)}
  {γ : ℝ → S.carrier} {s : ℝ}

lemma IsForward.smul (h : IsForward S c ε x u) {r : ℝ} (hr : 0 < r) :
    IsForward S c ε x (r • u) := by
  obtain ⟨i, t, ht, q, hx, hu, hq⟩ := h
  exact ⟨i, t, ht, r * q, hx, by rw [hu, smul_smul], by rw [mul_assoc]; exact mul_pos hr hq⟩

lemma IsSeparatedAt.not_isForward_neg (h : IsSeparatedAt S c x) (hu : IsForward S c ε x u) :
    ¬IsForward S c ε x (-u) := by
  rintro ⟨j, t', ht', r', hx', hu', hr'⟩
  obtain ⟨i, t, ht, r, hx, hu, hr⟩ := hu
  have hr0 : r ≠ 0 := left_ne_zero_of_mul hr.ne'
  obtain ⟨rfl, hneg⟩ := h i j t ht t' ht' (-r' / r) hx hx' (by
    rw [div_eq_inv_mul, mul_smul, neg_smul, ← hu', neg_neg, hu, inv_smul_smul₀ hr0])
  have h' : 0 < -r' / r * (r * signOf (ε i)) := mul_pos hneg hr
  rw [← mul_assoc, div_mul_cancel₀ _ hr0, neg_mul] at h'
  linarith

lemma IsSeparatedAt.isForward_iff (h : IsSeparatedAt S c x) {i : ι} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : c i t = x) :
    IsForward S c ε x (curveVelocityWithin S true (c i) t) ↔ ε i = true := by
  refine ⟨fun hu => ?_, fun hi => ⟨i, t, ht, 1, hx, (one_smul _ _).symm, by simp [hi]⟩⟩
  by_contra hi
  exact h.not_isForward_neg hu ⟨i, t, ht, -1, hx, by simp, by simp [hi]⟩

/-- Points of the unit interval other than `s` accumulate at `s`. -/
lemma neBot_punctured (hs : s ∈ Icc (0 : ℝ) 1) : (𝓝[Icc (0 : ℝ) 1 \ {s}] s).NeBot := by
  have h : ∀ a b : ℝ, a < b → s = a ∨ s = b → Ioo a b ⊆ Icc (0 : ℝ) 1 \ {s} →
      (𝓝[Icc (0 : ℝ) 1 \ {s}] s).NeBot := fun a b hab hs' hsub => by
    refine mem_closure_iff_nhdsWithin_neBot.1 (closure_mono hsub ?_)
    rw [closure_Ioo hab.ne]
    rcases hs' with rfl | rfl
    exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le]
  rcases lt_or_ge s 1 with h1 | h1
  · exact h s 1 h1 (.inl rfl) fun y hy => ⟨⟨hs.1.trans hy.1.le, hy.2.le⟩, hy.1.ne'⟩
  · exact h 0 s (by linarith) (.inr rfl) fun y hy => ⟨⟨hy.1.le, hy.2.le.trans hs.2⟩, hy.2.ne⟩

variable [Finite ι]

/-- Witnesses along a sequence of parameters have a convergent subsequence on one path. -/
lemma exists_subseq_witness {P : ℕ → ι → ℝ → Prop}
    (hP : ∀ n, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, P n i t) :
    ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : ℕ → ℝ,
      (∀ n, τ n ∈ Icc (0 : ℝ) 1) ∧ Tendsto τ atTop (𝓝 t) ∧ ∀ n, P (φ n) i (τ n) := by
  choose j t ht hp using hP
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber j
  have hinf : (j ⁻¹' {i}).Infinite := Set.infinite_coe_iff.1 hi
  obtain ⟨ψ, hψm, hψi⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (show {n | j n = i}.Infinite from hinf))
  obtain ⟨t₀, ht₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n => ht (ψ n)
  refine ⟨i, t₀, ht₀, ψ ∘ φ, hψm.comp hφ, fun n => t (ψ (φ n)), fun n => ht _, hlim, fun n => ?_⟩
  simpa [hψi] using hp (ψ (φ n))

variable (hc : ∀ i, IsRegularPath S (c i))
include hc

/-- The velocity at `s` of a path covered near `s` is forward or backward. -/
theorem isForward_or_neg (hγ : IsRegularPath S γ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hcov : IsCoveredNear S γ c s) :
    IsForward S c ε (γ s) (curveVelocityWithin S true γ s) ∨
      IsForward S c ε (γ s) (-curveVelocityWithin S true γ s) := by
  have := neBot_punctured hs
  obtain ⟨σ, hσ, hσe⟩ := exists_seq_forall_of_frequently
      (hcov.and eventually_mem_nhdsWithin).frequently
  obtain ⟨i, t, ht, φ, hφ, τ, hτ, hτt, hp⟩ := exists_subseq_witness fun n => (hσe n).1
  obtain ⟨hx, ρ, hρ, hv, -, -⟩ := hγ.exists_smul_velocity (hc i)
    (fun n => (hσe (φ n)).2.1) hτ (fun n => (hσe (φ n)).2.2)
    ((tendsto_nhdsWithin_iff.1 hσ).1.comp hφ.tendsto_atTop) hτt hp
  rcases lt_trichotomy (ρ * signOf (ε i)) 0 with h | h | h
  · exact .inr ⟨i, t, ht, -ρ, hx.symm, by rw [hv, neg_smul], by rw [neg_mul]; linarith⟩
  · exact absurd h (mul_ne_zero hρ (signOf_ne_zero _))
  · exact .inl ⟨i, t, ht, ρ, hx.symm, hv, h⟩

/-- A limit of forward velocities is forward, and its witness has the limit of the quotients of
the parameters as factor. -/
theorem exists_forward_limit (hγ : IsRegularPath S γ) {σ : ℕ → ℝ}
    (hσ : ∀ n, σ n ∈ Icc (0 : ℝ) 1) (hσs : ∀ n, σ n ≠ s) (hs : Tendsto σ atTop (𝓝 s)) {k : ℝ}
    (hk : k ≠ 0)
    (hf : ∀ n, IsForward S c ε (γ (σ n)) (k • curveVelocityWithin S true γ (σ n))) :
    ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ, c i t = γ s ∧
      curveVelocityWithin S true γ s = ρ • curveVelocityWithin S true (c i) t ∧
      0 < k * ρ * signOf (ε i) ∧ ∃ τ : ℕ → ℝ, ∃ φ : ℕ → ℕ, (∀ n, τ n ∈ Icc (0 : ℝ) 1) ∧
        Tendsto (fun n => (τ n - t) / (σ (φ n) - s)) atTop (𝓝 ρ) := by
  obtain ⟨i, t, ht, φ, hφ, τ, hτ, hτt, hp⟩ := exists_subseq_witness hf
  have hp' : ∀ n, ∃ r, c i (τ n) = γ (σ (φ n)) ∧ k • curveVelocityWithin S true γ (σ (φ n)) =
      r • curveVelocityWithin S true (c i) (τ n) ∧ 0 < r * signOf (ε i) := hp
  choose r hr hrv hrp using hp'
  obtain ⟨hx, ρ, -, hv, hq, hpos⟩ := hγ.exists_smul_velocity (hc i)
    (fun n => hσ (φ n)) hτ (fun n => hσs (φ n)) (hs.comp hφ.tendsto_atTop) hτt fun n => (hr n).symm
  refine ⟨i, t, ht, ρ, hx.symm, hv, ?_, τ, φ, hτ, hq⟩
  rw [mul_comm k, mul_assoc, mul_comm]
  refine hpos (k * signOf (ε i)) fun n => ⟨k⁻¹ * r n, ?_, ?_⟩
  · rw [show k * signOf (ε i) * (k⁻¹ * r n) = r n * signOf (ε i) by field_simp]
    exact hrp n
  · rw [mul_smul, ← hrv, inv_smul_smul₀ hk]

/-- Where the paths are separated, being forward is locally constant along a covered path. -/
theorem eventually_isForward_iff (hγ : IsRegularPath S γ)
    (hsep : IsSeparatedAt S c (γ s)) (hcov : IsCoveredNear S γ c s) :
    ∀ᶠ y in 𝓝[Icc 0 1] s, (IsForward S c ε (γ y) (curveVelocityWithin S true γ y) ↔
      IsForward S c ε (γ s) (curveVelocityWithin S true γ s)) := by
  have hcov' : ∀ᶠ y in 𝓝[Icc 0 1 \ {s}] s, IsCoveredNear S γ c y := by
    have h := eventually_nhdsWithin_iff.1 hcov
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [eventually_eventually_nhds.2 h] with y hy hys
    have h' : ∀ᶠ z in 𝓝[Icc 0 1 \ {y}] y, z ≠ s :=
      (isOpen_ne.mem_nhds hys.2 |> mem_nhdsWithin_of_mem_nhds)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hy, h', self_mem_nhdsWithin] with z hz hzs hz1
    exact hz ⟨hz1.1, hzs⟩
  by_contra hcon
  have hfr : ∃ᶠ y in 𝓝[Icc 0 1 \ {s}] s, ¬(IsForward S c ε (γ y)
      (curveVelocityWithin S true γ y) ↔
        IsForward S c ε (γ s) (curveVelocityWithin S true γ s)) := by
    refine fun h => hcon ?_
    have h' := eventually_nhdsWithin_iff.1 h
    refine eventually_nhdsWithin_iff.2 (h'.mono fun y hy hyI => ?_)
    by_cases e : y = s
    · rw [e]
    · exact not_not.1 (hy ⟨hyI, e⟩)
  obtain ⟨σ, hσ, hσe⟩ := exists_seq_forall_of_frequently
    (hfr.and_eventually (hcov'.and eventually_mem_nhdsWithin))
  have hlim := (tendsto_nhdsWithin_iff.1 hσ).1
  by_cases hg : IsForward S c ε (γ s) (curveVelocityWithin S true γ s)
  · have hneg : ∀ n, IsForward S c ε (γ (σ n))
        ((-1 : ℝ) • curveVelocityWithin S true γ (σ n)) := fun n => by
      rw [neg_one_smul]
      exact (isForward_or_neg hc hγ (hσe n).2.2.1 (hσe n).2.1).resolve_left
        fun h => (hσe n).1 (iff_of_true h hg)
    obtain ⟨i, t, ht, ρ, hx, hv, hpos, -⟩ := exists_forward_limit hc hγ (fun n => (hσe n).2.2.1)
      (fun n => (hσe n).2.2.2) hlim (neg_ne_zero.2 one_ne_zero) hneg
    exact hsep.not_isForward_neg hg ⟨i, t, ht, -ρ, hx, by rw [hv, neg_smul], by linarith⟩
  · have hpos' : ∀ n, IsForward S c ε (γ (σ n))
        ((1 : ℝ) • curveVelocityWithin S true γ (σ n)) := fun n => by
      rw [one_smul]
      exact not_not.1 fun h => (hσe n).1 (iff_of_false h hg)
    obtain ⟨i, t, ht, ρ, hx, hv, hpos, -⟩ := exists_forward_limit hc hγ (fun n => (hσe n).2.2.1)
      (fun n => (hσe n).2.2.2) hlim one_ne_zero hpos'
    exact hg ⟨i, t, ht, ρ, hx, hv, by simpa using hpos⟩

omit hc [Finite ι] in
/-- A locally constant property is constant on a connected set. -/
lemma iff_of_isPreconnected {P : ℝ → Prop} {J : Set ℝ} (hJ : IsPreconnected J)
    (h : ∀ y ∈ J, ∀ᶠ z in 𝓝[J] y, (P z ↔ P y)) {y z : ℝ} (hy : y ∈ J) (hz : z ∈ J) :
    P y ↔ P z := by
  classical
  have hcont : ContinuousOn (fun y => decide (P y)) J := fun w hw => by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [h w hw] with v hv
    simp [hv]
  simpa using hJ.constant hcont hy hz

/-- Where the paths are separated, being forward is constant along a connected piece of a covered
path. -/
theorem isForward_iff_of_isPreconnected (hγ : IsRegularPath S γ) {J : Set ℝ}
    (hJ : IsPreconnected J) (hJI : J ⊆ Icc 0 1) (hsep : ∀ y ∈ J, IsSeparatedAt S c (γ y))
    (hcov : ∀ y ∈ J, IsCoveredNear S γ c y) {y z : ℝ} (hy : y ∈ J) (hz : z ∈ J) :
    IsForward S c ε (γ y) (curveVelocityWithin S true γ y) ↔
      IsForward S c ε (γ z) (curveVelocityWithin S true γ z) :=
  iff_of_isPreconnected hJ (fun w hw => (eventually_isForward_iff hc hγ (hsep w hw)
    (hcov w hw)).filter_mono (nhdsWithin_mono _ hJI)) hy hz

/-- At an end of a path, a forward velocity near the end has as witness a path that leaves or
reaches the point in the same sense, if the point is an end of that path. -/
theorem exists_forward_end (hγ : IsRegularPath S γ) (b g : Bool)
    (hf : ∀ᶠ y in 𝓝[Icc 0 1 \ {endParam b}] endParam b,
      IsForward S c ε (γ y) (signOf g • curveVelocityWithin S true γ y)) :
    ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ, c i t = γ (endParam b) ∧
      curveVelocityWithin S true γ (endParam b) = ρ • curveVelocityWithin S true (c i) t ∧
      0 < signOf g * ρ * signOf (ε i) ∧
      ∀ a : Bool, t = endParam a → 0 < signOf (!b) * ρ * signOf (!a) := by
  have := neBot_punctured (endParam_mem_paramDomain b : endParam b ∈ Icc (0 : ℝ) 1)
  obtain ⟨σ, hσ, hσe⟩ :=
    exists_seq_forall_of_frequently (hf.and eventually_mem_nhdsWithin).frequently
  obtain ⟨i, t, ht, ρ, hx, hv, hpos, τ, φ, hτ, hq⟩ := exists_forward_limit hc hγ
    (fun n => (hσe n).2.1) (fun n => (hσe n).2.2) (tendsto_nhdsWithin_iff.1 hσ).1
    (signOf_ne_zero g) fun n => (hσe n).1
  refine ⟨i, t, ht, ρ, hx, hv, hpos, fun a ha => lt_of_le_of_ne ?_ ?_⟩
  · refine ge_of_tendsto ((hq.const_mul (signOf (!b))).mul_const (signOf (!a)))
        (.of_forall fun n => ?_)
    obtain ⟨h0, h1⟩ := hτ n
    obtain ⟨h2, h3⟩ := (hσe (φ n)).2.1
    have h4 : σ (φ n) ≠ endParam b := (hσe (φ n)).2.2
    subst ha
    cases a <;> cases b <;> simp only [endParam, Bool.cond_true, Bool.cond_false, Bool.not_true,
      Bool.not_false, signOf_true, signOf_false] at h4 ⊢
    · rw [one_mul, mul_one]; exact div_nonneg (by linarith) (by linarith)
    · rw [mul_one, neg_one_mul]
      exact neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    · rw [one_mul, mul_neg_one]
      exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · rw [neg_one_mul, mul_neg_one, neg_neg]
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · have hρ : ρ ≠ 0 := fun h => by simp [h] at hpos
    exact (mul_ne_zero (mul_ne_zero (signOf_ne_zero _) hρ) (signOf_ne_zero _)).symm

end Canon.MarkedSurface
