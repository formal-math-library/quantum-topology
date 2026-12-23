import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HitFree
import Canon.Other.Proofs.Lemmas.Skein.Torus.Corner
import Mathlib.Algebra.Order.Round

/-!
# Clocks of the components of a family

Near a crossing time of a family, at which one strand passes through a static one, the members
whose first strand runs ahead of or behind time by a periodic copy of the bump of the crossing
model are framed links for small delays off that time, and those on one side are isotopic.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The periodic copy of the bump of the crossing model of width `δ` around `t₀`. -/
def crossingBump (δ t₀ t : ℝ) : ℝ :=
  Torus.periodize (-1 / 2) one_pos (fun x => bend ((x / δ) ^ 2)) (t - t₀)

lemma crossingBump_add (δ t₀ : ℝ) {b : ℝ} (hb : |b| < 1 / 2) (k : ℤ) :
    crossingBump δ t₀ (t₀ + b + k) = bend ((b / δ) ^ 2) := by
  rw [crossingBump, show t₀ + b + (k : ℝ) - t₀ = b + (k : ℝ) * 1 by ring,
    (Torus.periodic_periodize _ one_pos _).int_mul]
  exact Torus.periodize_of_mem _ _ _
    ⟨by linarith [(abs_lt.1 hb).1], by linarith [(abs_lt.1 hb).2]⟩

lemma periodic_crossingBump (δ t₀ : ℝ) : Periodic (crossingBump δ t₀) 1 := fun t => by
  simp only [crossingBump, show t + 1 - t₀ = t - t₀ + 1 by ring]
  exact Torus.periodic_periodize _ one_pos _ (t - t₀)

lemma contDiff_crossingBump {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2) (t₀ : ℝ) :
    ContDiff ℝ ∞ (crossingBump δ t₀) := by
  have hz : ∀ x : ℝ, 1 / 4 ≤ |x| → bend ((x / δ) ^ 2) = 0 := fun x hx => bend_eq_zero (by
    rw [← sq_abs, abs_div, abs_of_pos hδ]
    have : 1 / 2 ≤ |x| / δ := by rw [le_div_iff₀ hδ]; linarith
    nlinarith)
  refine (Torus.contDiff_periodize one_pos ?_ ?_).comp (contDiff_id.sub contDiff_const)
  · exact ((Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
      ((contDiff_id.div_const δ).pow 2)))).div_const _)
  · filter_upwards [Ioo_mem_nhds (show (-3 / 4 : ℝ) < -1 / 2 by norm_num)
      (show (-1 / 2 : ℝ) < -1 / 4 by norm_num)] with x hx
    rw [hz x (by rw [abs_of_neg] <;> linarith [hx.2]),
      hz (x + 1) (by rw [abs_of_pos] <;> linarith [hx.1])]

lemma crossingBump_nonneg (δ t₀ t : ℝ) : 0 ≤ crossingBump δ t₀ t :=
  bend_nonneg _

lemma crossingBump_le_one (δ t₀ t : ℝ) : crossingBump δ t₀ t ≤ 1 :=
  (bend_le _).trans (by norm_num)

lemma crossingBump_centre_pos (δ t₀ : ℝ) (k : ℤ) : 0 < crossingBump δ t₀ (t₀ + k) := by
  have h := crossingBump_add δ t₀ (b := 0) (by norm_num) k
  rw [add_zero, zero_div] at h
  rw [h]
  exact bend_pos (by norm_num)

/-- The bump vanishes except near the periodic copies of its centre. -/
lemma crossingBump_cases {δ : ℝ} (hδ : 0 < δ) (t₀ t : ℝ) :
    crossingBump δ t₀ t = 0 ∨ ∃ (b : ℝ) (k : ℤ), |b| < δ / 2 ∧ t = t₀ + b + k ∧
      crossingBump δ t₀ t = bend ((b / δ) ^ 2) := by
  set b := toIcoMod one_pos (-1 / 2 : ℝ) (t - t₀) with hb
  have he : crossingBump δ t₀ t = bend ((b / δ) ^ 2) := rfl
  rcases lt_or_ge |b| (δ / 2) with hlt | hge
  · refine .inr ⟨b, toIcoDiv one_pos (-1 / 2 : ℝ) (t - t₀), hlt, ?_, he⟩
    rw [hb, toIcoMod]
    simp; ring
  · refine .inl (he.trans (bend_eq_zero ?_))
    rw [← sq_abs, abs_div, abs_of_pos hδ]
    have : 1 / 2 ≤ |b| / δ := by rw [le_div_iff₀ hδ]; linarith
    nlinarith

/-- A number that is no integer has positive distance from the integers. -/
lemma exists_pos_le_abs_sub_int {P : Prop} {d : ℝ} (h : P → ∀ k : ℤ, d ≠ k) :
    ∃ g > 0, P → ∀ k : ℤ, g ≤ |d - k| := by
  by_cases hP : P
  · exact ⟨|d - round d|, abs_pos.2 (sub_ne_zero.2 (h hP _)), fun _ k => round_le d k⟩
  · exact ⟨1, one_pos, fun h' => absurd h' hP⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

open FramedLink (IsSmoothFamily)

/-- The family read at time `s₀ + θ.1`, the component `i₀` delayed by `θ.2` times `B`. -/
def clock (Φ : Fin n → ℝ × ℝ → TangentBundle I M) (i₀ : Fin n) (s₀ : ℝ) (B : ℝ → ℝ) (θ : ℝ × ℝ)
    (i : Fin n) (t : ℝ) : TangentBundle I M :=
  Φ i (s₀ + θ.1 + if i = i₀ then θ.2 * B t else 0, t)

variable {Φ : Fin n → ℝ × ℝ → TangentBundle I M} {i₀ : Fin n} {s₀ : ℝ} {B : ℝ → ℝ}

omit [IsManifold I ∞ M] in
lemma clock_zero (i : Fin n) (t : ℝ) : clock Φ i₀ s₀ B 0 i t = Φ i (s₀, t) := by simp [clock]

omit [IsManifold I ∞ M] in
lemma clock_fst (c : ℝ) (i : Fin n) (t : ℝ) :
    clock Φ i₀ s₀ B (c, 0) i t = Φ i (s₀ + c, t) := by simp [clock]

lemma contMDiff_clock (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) (hB : ContDiff ℝ ∞ B)
    (i : Fin n) :
    ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I.tangent ∞ fun r : (ℝ × ℝ) × ℝ => clock Φ i₀ s₀ B r.1 i r.2 := by
  refine (hΦ i).comp
    (f := fun r : (ℝ × ℝ) × ℝ => (s₀ + r.1.1 + if i = i₀ then r.1.2 * B r.2 else 0, r.2)) ?_
  refine (ContDiff.prodMk ?_ contDiff_snd).contMDiff
  split_ifs
  · exact (contDiff_const.add (contDiff_fst.comp contDiff_fst)).add
      ((contDiff_snd.comp contDiff_fst).mul (hB.comp contDiff_snd))
  · exact (contDiff_const.add (contDiff_fst.comp contDiff_fst)).add contDiff_const

omit [IsManifold I ∞ M] in
lemma periodic_clock (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) (hB : Periodic B 1)
    (θ : ℝ × ℝ) (i : Fin n) : Periodic (clock Φ i₀ s₀ B θ i) 1 := fun t => by
  simp only [clock, hB t]
  exact hper i _ t

/-- The link read with a delay. -/
def clockLink {θ : ℝ × ℝ} (h : IsFramedLinkBand (clock Φ i₀ s₀ B θ)) : FramedLink I M :=
  ⟨n, clock Φ i₀ s₀ B θ, h⟩

variable [FiniteDimensional ℝ E] [T2Space M] {j₀ : Fin n} {t₀ u₀ ε r : ℝ}

/-- When a family has one crossing time with a static second strand, small delays that keep the
first strand off that time there give framed links. -/
lemma exists_clock_isFramedLinkBand (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) (hB : ContDiff ℝ ∞ B) (hBper : Periodic B 1)
    (hind : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![curveVelocity I (fun u => (Φ i (s₀, u)).proj) t, (Φ i (s₀, t)).2])
    (hε : 0 < ε) (hr : 0 < r)
    (hstatic : ∀ s u, |s - s₀| ≤ ε → |u - u₀| < r →
      (Φ j₀ (s, u)).proj = (Φ j₀ (s₀, u)).proj)
    (hne : i₀ = j₀ → ∀ k : ℤ, u₀ ≠ t₀ + k)
    (honly : ∀ i j s t u, |s - s₀| ≤ ε → (Φ i (s, t)).proj = (Φ j (s, u)).proj →
      (i = j ∧ ∃ k : ℤ, u = t + k) ∨ (s = s₀ ∧
        ((i = i₀ ∧ (∃ k : ℤ, t = t₀ + k) ∧ j = j₀ ∧ ∃ k : ℤ, u = u₀ + k) ∨
         (i = j₀ ∧ (∃ k : ℤ, t = u₀ + k) ∧ j = i₀ ∧ ∃ k : ℤ, u = t₀ + k)))) :
    ∃ β > 0, ∀ θ : ℝ × ℝ, ‖θ‖ < β → θ.1 + θ.2 * B t₀ ≠ 0 →
      IsFramedLinkBand (clock Φ i₀ s₀ B θ) := by
  obtain ⟨g, hg0, hgap⟩ := exists_pos_le_abs_sub_int (d := u₀ - t₀) (P := i₀ = j₀)
    fun h k e => hne h k (by linarith)
  set G : Fin n → (ℝ × ℝ) × ℝ → TangentBundle I M := fun i q => clock Φ i₀ s₀ B q.1 i q.2
  have hG : ∀ i, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) I.tangent ∞ (G i) (univ ×ˢ univ) := fun i =>
    (contMDiff_clock hΦ hB i).contMDiffOn
  have hGper : ∀ i, ∀ θ ∈ (univ : Set (ℝ × ℝ)), Periodic (fun t => G i (θ, t)) 1 :=
    fun i θ _ => periodic_clock hper hBper θ i
  have hG0 : ∀ i, (fun u => (G i ((0 : ℝ × ℝ), u)).proj) = fun u => (Φ i (s₀, u)).proj :=
    fun i => funext fun u => congrArg TotalSpace.proj (clock_zero i u)
  have hind' : ∀ᶠ θ in 𝓝 (0 : ℝ × ℝ), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![curveVelocity I (fun u => (G i (θ, u)).proj) t, (G i (θ, t)).2] :=
    eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      eventually_independent isOpen_univ (hG i) trivial (by
        rw [hG0, show G i ((0 : ℝ × ℝ), t) = Φ i (s₀, t) from clock_zero i t]
        exact hind i t ht)
  -- near the crossing the static strand can be read at the time of the other one
  have pair : ∀ k₁ k₂ : ℤ, ∀ᶠ q : (ℝ × ℝ) × ℝ × ℝ in 𝓝 (0, t₀ + k₁, u₀ + k₂),
      (G i₀ (q.1, q.2.1)).proj = (G j₀ (q.1, q.2.2)).proj → q.1.1 + q.1.2 * B t₀ = 0 := by
    intro k₁ k₂
    have hBc := hB.continuous
    have near : ∀ {f : (ℝ × ℝ) × ℝ × ℝ → ℝ} {c : ℝ}, Continuous f →
        f (0, t₀ + k₁, u₀ + k₂) < c → ∀ᶠ q in 𝓝 (0, t₀ + k₁, u₀ + k₂), f q < c :=
      fun hf hc => (hf.tendsto _).eventually_lt_const hc
    have e1 := near (f := fun q => |q.1.1 + q.1.2 * B q.2.1|) (c := ε) (by fun_prop)
      (by simpa using hε)
    have e2 := near (f := fun q => |q.1.1 + if j₀ = i₀ then q.1.2 * B q.2.2 else 0|) (c := ε)
      (by split_ifs <;> fun_prop) (by simpa using hε)
    have e3 := near (f := fun q => |q.2.1 - k₁ - t₀|) (c := g / 2) (by fun_prop)
      (by simpa using half_pos hg0)
    have e4 := near (f := fun q => |q.2.2 - k₂ - u₀|) (c := min r (g / 2)) (by fun_prop)
      (by simpa using ⟨hr, hg0⟩)
    filter_upwards [e1, e2, e3, e4] with ⟨θ, a, b⟩ h1 h2 h3 h4 he
    simp only [G, clock, if_true, add_assoc] at he h1 h2
    set s := s₀ + (θ.1 + θ.2 * B a)
    have hs : |s - s₀| ≤ ε := by simpa [s] using h1.le
    have hb : ∀ c, |c - s₀| ≤ ε → (Φ j₀ (c, b)).proj = (Φ j₀ (s₀, b - k₂)).proj := fun c hc => by
      have hp : Φ j₀ (c, b) = Φ j₀ (c, b - k₂) := by
        simpa using ((hper j₀ c).sub_int_mul_eq (x := b) k₂).symm
      rw [hp]
      exact hstatic c _ hc (h4.trans_le (min_le_left _ _))
    rw [hb _ (by simpa using h2.le), ← hb s hs] at he
    have h3' := abs_lt.1 h3
    have h4' := abs_lt.1 (h4.trans_le (min_le_right _ _))
    rcases honly i₀ j₀ s a b hs he with ⟨hij, k, hk⟩ | ⟨hs0, ⟨-, ⟨k, hk⟩, -⟩ | ⟨hij, ⟨k, hk⟩, -⟩⟩
    · refine absurd (hgap hij (k + k₁ - k₂)) (not_le.2 ?_)
      push_cast
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · have hBk : B a = B t₀ := by simpa [hk] using hBper.int_mul k t₀
      rw [← hBk]
      linarith
    · refine absurd (hgap hij (k₁ - k)) (not_le.2 ?_)
      push_cast
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hinj : ∀ᶠ θ in 𝓝 (0 : ℝ × ℝ), ∀ i j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (G i (θ, p.1)).proj = (G j (θ, p.2)).proj →
        (i = j ∧ ∃ k : ℤ, p.2 = p.1 + k) ∨ θ.1 + θ.2 * B t₀ = 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
    rintro ⟨t, u⟩ ⟨ht, -⟩
    by_cases he : (Φ i (s₀, t)).proj = (Φ j (s₀, u)).proj
    · rcases honly i j s₀ t u (by simpa using hε.le) he with
        ⟨rfl, k, rfl⟩ | ⟨-, ⟨rfl, ⟨k₁, rfl⟩, rfl, k₂, rfl⟩ | ⟨rfl, ⟨k₂, rfl⟩, rfl, k₁, rfl⟩⟩
      · have hv : curveVelocity I (fun v => (G i ((0 : ℝ × ℝ), v)).proj) t ≠ 0 := by
          rw [hG0]
          exact fun e => (hind i t ht).ne_zero 0 e
        filter_upwards [eventually_eq_add_int isOpen_univ (hG i) (hGper i) trivial hv k]
          with q h hab using .inl ⟨rfl, k, h hab⟩
      · filter_upwards [pair k₁ k₂] with q h hab using .inr (h hab)
      · have hswap : Continuous fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1, q.2.2, q.2.1) := by fun_prop
        filter_upwards [(hswap.tendsto' _ _ rfl).eventually (pair k₁ k₂)] with q h hab
          using .inr (h hab.symm)
    · have hc : ∀ l, Continuous fun q : (ℝ × ℝ) × ℝ => (G l q).proj := fun l =>
        (FiberBundle.continuous_proj E _).comp (contMDiff_clock hΦ hB l).continuous
      have h2 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ =>
          ((G i (q.1, q.2.1)).proj, (G j (q.1, q.2.2)).proj)) (0, t, u) :=
        (((hc i).comp (by fun_prop)).prodMk ((hc j).comp (by fun_prop))).continuousAt
      filter_upwards [h2.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds
        (show ((G i ((0 : ℝ × ℝ), t)).proj, (G j ((0 : ℝ × ℝ), u)).proj) ∈ (diagonal M)ᶜ by
          simpa [G, clock_zero] using he))] with q hq h using absurd h hq
  obtain ⟨β, hβ, h⟩ := Metric.eventually_nhds_iff.1 (hind'.and hinj)
  refine ⟨β, hβ, fun θ hθ hne => ?_⟩
  obtain ⟨hi, hj⟩ := h (show dist θ 0 < β by rwa [dist_zero_right])
  exact IsBandOn.isFramedLinkBand
    (fun i => (contMDiff_clock hΦ hB i).comp (contDiff_const.prodMk contDiff_id).contMDiff)
    (periodic_clock hper hBper θ)
    ⟨hi, fun i j a ha c hc e => (hj i j (a, c) ⟨ha, hc⟩ e).resolve_right hne⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Small delays that keep the first strand on the same side of the crossing time are joined by a
smooth family with the same numbering, keeping the points of components at rest. -/
lemma exists_isSmoothFamily_clock (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hB : ContDiff ℝ ∞ B) {β : ℝ}
    (hband : ∀ θ : ℝ × ℝ, ‖θ‖ < β → θ.1 + θ.2 * B t₀ ≠ 0 →
      IsFramedLinkBand (clock Φ i₀ s₀ B θ))
    {θ₁ θ₂ : ℝ × ℝ} (h₁ : ‖θ₁‖ < β) (h₂ : ‖θ₂‖ < β)
    (hside : 0 < (θ₁.1 + θ₁.2 * B t₀) * (θ₂.1 + θ₂.2 * B t₀)) :
    ∃ Γ : Fin n → ℝ × ℝ → TangentBundle I M, IsSmoothFamily Γ ∧
      (∀ i t, Γ i (0, t) = clock Φ i₀ s₀ B θ₁ i t) ∧
      (∀ i t, Γ i (1, t) = clock Φ i₀ s₀ B θ₂ i t) ∧
      ∀ i, (∀ s t, (Φ i (s, t)).proj = (Φ i (s₀, t)).proj) →
        ∀ p, (Γ i p).proj = (Φ i (s₀, p.2)).proj := by
  set γ : ℝ → ℝ × ℝ := fun r =>
    (1 - Real.smoothTransition r) • θ₁ + Real.smoothTransition r • θ₂
  have hnorm : ∀ r, ‖γ r‖ < β := fun r => by
    simpa [γ] using convex_ball (0 : ℝ × ℝ) β (x := θ₁) (by simpa using h₁) (y := θ₂)
      (by simpa using h₂) (sub_nonneg.2 (Real.smoothTransition.le_one r))
      (Real.smoothTransition.nonneg r) (by ring)
  have hne : ∀ r, (γ r).1 + (γ r).2 * B t₀ ≠ 0 := fun r h0 => by
    simp only [γ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0
    have hl1 := Real.smoothTransition.le_one r
    have hl0 := Real.smoothTransition.nonneg r
    generalize Real.smoothTransition r = l at h0 hl0 hl1
    rcases mul_pos_iff.1 hside with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases hl0.eq_or_lt with e | e
    · rw [← e] at h0; linarith
    · nlinarith [mul_pos e b, mul_nonneg (sub_nonneg.2 hl1) a.le]
    · rw [← e] at h0; linarith
    · nlinarith [mul_neg_of_pos_of_neg e b, mul_nonneg (sub_nonneg.2 hl1) (neg_nonneg.2 a.le)]
  set Γ : Fin n → ℝ × ℝ → TangentBundle I M := fun i p => clock Φ i₀ s₀ B (γ p.1) i p.2
  have hγs : ContDiff ℝ ∞ γ :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
      (Real.smoothTransition.contDiff.smul contDiff_const)
  have hΓ : IsSmoothFamily Γ := ⟨fun i => (contMDiff_clock hΦ hB i).comp
    (f := fun p : ℝ × ℝ => (γ p.1, p.2)) ((hγs.comp contDiff_fst).prodMk contDiff_snd).contMDiff,
    fun s => hband (γ s) (hnorm s) (hne s)⟩
  have e0 : γ 0 = θ₁ := by simp [γ, Real.smoothTransition.zero]
  have e1 : γ 1 = θ₂ := by simp [γ, Real.smoothTransition.one]
  exact ⟨Γ, hΓ, fun i t => by simp only [Γ, e0], fun i t => by simp only [Γ, e1],
    fun i hi p => hi _ p.2⟩

end Canon.Skein
