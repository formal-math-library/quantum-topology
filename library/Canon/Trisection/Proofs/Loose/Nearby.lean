/-
Nearby loose systems have related markings.
-/
import Canon.Trisection.Proofs.Loose.Cutoff
import Canon.Trisection.Proofs.Loose.Perturb
import Canon.Trisection.Proofs.Loose.Spot

/-!
# Nearby systems

Loose systems whose curves of one colour lie close enough to the cores of disjoint bands, and
whose other curves are the same, have related markings.  One curve goes to the other piece by
piece, through curves made general by a common small shift.

## Main definitions and results

* `HandleCalculus.MarkingsRelated`: the markings of two systems are related.
* `HandleCalculus.exists_markingsRelated_one`: nearby systems have related markings.
-/

open Set Function Filter Canon Canon.CodeValue
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

/-- A combination of two small lifts along a cutoff is small. -/
theorem IsSmallLift.combine {δ K : ℝ} {ξ η ξ' η' C : ℝ → ℝ} (h : IsSmallLift δ ξ η)
    (h' : IsSmallLift δ ξ' η') (hC : ContDiff ℝ ∞ C) (hCp : Periodic C 1)
    (hCI : ∀ t, 0 ≤ C t ∧ C t ≤ 1) (hK : ∀ t, |deriv C t| ≤ K) :
    IsSmallLift ((3 + 2 * K) * δ) (fun t => ξ t + C t * (ξ' t - ξ t))
      fun t => η t + C t * (η' t - η t) := by
  have hδ : 0 ≤ δ := ((abs_nonneg _).trans_lt (h.abs_lt 0).1).le
  have key : ∀ u v : ℝ → ℝ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      (∀ t, |u t| < δ ∧ |deriv u t| < δ) → (∀ t, |v t| < δ ∧ |deriv v t| < δ) → ∀ t,
      |u t + C t * (v t - u t)| < (3 + 2 * K) * δ ∧
        |deriv (fun s => u s + C s * (v s - u s)) t| < (3 + 2 * K) * δ := by
    intro u v hu hv bu bv t
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK t)
    have hC1 : |C t| ≤ 1 := abs_le.2 ⟨by linarith [(hCI t).1], (hCI t).2⟩
    have hd : deriv (fun s => u s + C s * (v s - u s)) t =
        deriv u t + (deriv C t * (v t - u t) + C t * (deriv v t - deriv u t)) :=
      (((hu.differentiable (by simp) t).hasDerivAt).fun_add
        (((hC.differentiable (by simp) t).hasDerivAt).fun_mul
          ((hv.differentiable (by simp) t).hasDerivAt.fun_sub
            (hu.differentiable (by simp) t).hasDerivAt))).deriv
    obtain ⟨u1, u2⟩ := bu t
    obtain ⟨v1, v2⟩ := bv t
    have d1 : |v t - u t| ≤ 2 * δ := (abs_sub _ _).trans (by linarith)
    have d2 : |deriv v t - deriv u t| ≤ 2 * δ := (abs_sub _ _).trans (by linarith)
    have p1 : |C t * (v t - u t)| ≤ 1 * (2 * δ) := by
      rw [abs_mul]
      exact mul_le_mul hC1 d1 (abs_nonneg _) zero_le_one
    have p2 : |deriv C t * (v t - u t)| ≤ K * (2 * δ) := by
      rw [abs_mul]
      exact mul_le_mul (hK t) d1 (abs_nonneg _) hK0
    have p3 : |C t * (deriv v t - deriv u t)| ≤ 1 * (2 * δ) := by
      rw [abs_mul]
      exact mul_le_mul hC1 d2 (abs_nonneg _) zero_le_one
    refine ⟨(abs_add_le _ _).trans_lt (by nlinarith), ?_⟩
    rw [hd]
    refine (abs_add_le _ _).trans_lt ?_
    have := abs_add_le (deriv C t * (v t - u t)) (C t * (deriv v t - deriv u t))
    nlinarith
  have kx := key ξ ξ' h.contDiff_shift h'.contDiff_shift
    (fun t => ⟨(h.abs_lt t).1, (h.abs_lt t).2.2.1⟩)
    fun t => ⟨(h'.abs_lt t).1, (h'.abs_lt t).2.2.1⟩
  have ky := key η η' h.contDiff_height h'.contDiff_height
    (fun t => ⟨(h.abs_lt t).2.1, (h.abs_lt t).2.2.2⟩)
    fun t => ⟨(h'.abs_lt t).2.1, (h'.abs_lt t).2.2.2⟩
  exact ⟨h.contDiff_shift.add (hC.mul (h'.contDiff_shift.sub h.contDiff_shift)),
    h.contDiff_height.add (hC.mul (h'.contDiff_height.sub h.contDiff_height)),
    fun t => by simp only [h.periodic_shift t, h'.periodic_shift t, hCp t],
    fun t => by simp only [h.periodic_height t, h'.periodic_height t, hCp t],
    fun t => ⟨(kx t).1, (ky t).1, (kx t).2, (ky t).2⟩⟩

variable {I : Type*} {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [Finite I]
  {o : ManifoldOrientation (𝓡 2) F} {col : I → Fin 3}
  {γ γ' γ'' : I → SimpleClosedCurve (𝓡 2) F}

/-- The markings of the two systems are related. -/
def MarkingsRelated (o : ManifoldOrientation (𝓡 2) F) (col : I → Fin 3)
    (γ γ' : I → SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∀ ⦃X Y : Type⦄ (M : Marking col X) (N : Marking col Y) (pt : X → F) (pt' : Y → F),
    IsMarkingOf o γ M pt → IsMarkingOf o γ' N pt' → M.Related N

omit [T2Space F] [Finite I] in
theorem MarkingsRelated.refl (hl : IsLooseSystem col γ) : MarkingsRelated o col γ γ :=
  fun _ _ _ _ _ _ h h' => h.related hl h'

omit [T2Space F] [Finite I] in
theorem MarkingsRelated.symm (h : MarkingsRelated o col γ γ') : MarkingsRelated o col γ' γ :=
  fun _ _ M N pt pt' hM hN => (h N M pt' pt hN hM).symm

theorem MarkingsRelated.trans (h : MarkingsRelated o col γ γ') (hl : IsLooseSystem col γ')
    (h' : MarkingsRelated o col γ' γ'') : MarkingsRelated o col γ γ'' :=
  fun _ _ M N pt pt' hM hN => by
    obtain ⟨Z, -, L, q, hL, -⟩ := hl.exists_isMarkingOf o 0
    exact (h M L pt q hM hL).trans (h' L N q pt' hL hN)

/-- Loose systems that differ in one curve, near the core of a band, have related markings. -/
theorem exists_markingsRelated_one (o : ManifoldOrientation (𝓡 2) F) {i : I}
    {base : I → SimpleClosedCurve (𝓡 2) F} {f : ℝ × ℝ → F} (hf : IsAnnularBand (𝓡 2) f)
    (hbd : ∀ j k, col j ≠ col i → col j = col k → j ≠ k →
      Disjoint (base j).range (base k).range)
    (hbt : ∀ j k, col j ≠ col i → col k ≠ col i → col j ≠ col k →
      (base j).IsTransverse (base k)) :
    ∃ δ > 0, δ ≤ 1 / 8 ∧ ∀ γ γ' : I → SimpleClosedCurve (𝓡 2) F, IsLooseSystem col γ →
      IsLooseSystem col γ' → (∀ j, j ≠ i → γ' j = γ j) → (∀ j, col j ≠ col i → γ j = base j) →
      (∀ j, j ≠ i → col j = col i → Disjoint (Set.range f) (γ j).range) →
      IsNearCore f δ (γ i) → IsNearCore f δ (γ' i) → MarkingsRelated o col γ γ' := by
  classical
  choose δτ hδτ hδ8 hflex using exists_isFlexible o hf hbd hbt
  obtain ⟨d, hd, hcover⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun τ => Metric.ball τ (δτ τ)) (fun _ => Metric.isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hδτ x)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / d) 2)
  have hN2 : 2 ≤ N := by exact_mod_cast ((le_max_right _ _).trans hN.le : (2 : ℝ) ≤ N)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hNd : 2 / (N : ℝ) < d := by
    rw [div_lt_iff₀ hN0, ← div_lt_iff₀' hd]
    exact (le_max_left _ _).trans_lt hN
  choose! τ hτ using fun j (hj : j < N) => hcover ((j : ℝ) / N)
    ⟨by positivity, (div_le_one hN0).2 (Nat.cast_le.2 hj.le)⟩
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  set δ₀ := (Finset.range N).inf' hne fun j => δτ (τ j) with hδ₀
  have hδ₀0 : 0 < δ₀ := (Finset.lt_inf'_iff _).2 fun j _ => hδτ _
  have hδ₀le : ∀ j < N, δ₀ ≤ δτ (τ j) := fun j hj =>
    Finset.inf'_le _ (Finset.mem_range.2 hj)
  have hδ₀8 : δ₀ ≤ 1 / 8 := (hδ₀le 0 (by omega)).trans (hδ8 _)
  obtain ⟨C, hC, hC0, hCN, hCI, ⟨K, hK⟩, hstep⟩ := exists_cutoffs hN2
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (by omega) 0)
  set ε := δ₀ / (2 * (3 + 2 * K)) with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : (3 + 2 * K) * (2 * ε) ≤ δ₀ := le_of_eq (by rw [hε]; field_simp)
  have hε8 : 2 * ε ≤ δ₀ := le_trans (by nlinarith) hεδ
  refine ⟨ε, hε0, by linarith, fun γ γ' hl hl' heq hbase hdisj hnc hnc' => ?_⟩
  -- one piece after another
  have chain : ∀ (ξ₀ η₀ ξ₁ η₁ : ℝ → ℝ), IsSmallLift (2 * ε) ξ₀ η₀ → IsSmallLift (2 * ε) ξ₁ η₁ →
      ∀ G : ℕ → SimpleClosedCurve (𝓡 2) F, (∀ j ≤ N, ∀ t,
        G j t = f (t + (ξ₀ t + C j t * (ξ₁ t - ξ₀ t)), η₀ t + C j t * (η₁ t - η₀ t))) →
      (∀ j ≤ N, IsLooseSystem col (Function.update γ i (G j))) →
      MarkingsRelated o col (Function.update γ i (G 0)) (Function.update γ i (G N)) := by
    intro ξ₀ η₀ ξ₁ η₁ h₀ h₁ G hG hloose
    suffices ∀ j ≤ N, MarkingsRelated o col (Function.update γ i (G 0))
        (Function.update γ i (G j)) from this N le_rfl
    intro j
    induction j with
    | zero => exact fun h => MarkingsRelated.refl (hloose 0 h)
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans (hloose j (by omega)) fun X Y M M' pt pt' hM hM' => ?_
      have hnear : ∀ m ≤ N, IsNearCore f (δτ (τ j)) (G m) := fun m hm =>
        ⟨_, _, ((h₀.combine h₁ (hC m).1 (hC m).2 (hCI m hm) (hK m hm)).mono hεδ).mono
          (hδ₀le j hj), hG m hm⟩
      have hball : ∀ x : ℝ, |x - j / N| < 2 / N → τ j - δτ (τ j) < x ∧ x < τ j + δτ (τ j) :=
        fun x hx => by
        have hmem := hτ j hj (show x ∈ Metric.ball ((j : ℝ) / N) d by
          rw [Metric.mem_ball, Real.dist_eq]
          linarith)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
        exact ⟨by linarith, by linarith⟩
      have h32 : (3 / 2 : ℝ) / N < 2 / N := div_lt_div_of_pos_right (by norm_num) hN0
      have h320 : 0 < (3 / 2 : ℝ) / N := by positivity
      have h1N : 1 / (N : ℝ) < 3 / 2 / N := div_lt_div_of_pos_right (by norm_num) hN0
      refine hflex (τ j) (j / N - 3 / 2 / N) (j / N + 3 / 2 / N)
        (hball _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos h320]; exact h32)).1
        (by linarith)
        (hball _ (by rw [add_sub_cancel_left, abs_of_pos h320]; exact h32)).2
        _ _ (hloose j (by omega)) (hloose (j + 1) hj)
        (fun k hk => by rw [update_of_ne hk, update_of_ne hk])
        (fun k hk => by rw [update_of_ne (fun h => hk (by rw [h])), hbase k hk])
        (fun k hk hck => by rw [update_of_ne hk]; exact hdisj k hk hck)
        (by rw [update_self]; exact hnear j (by omega))
        (by rw [update_self]; exact hnear (j + 1) hj) (fun t ht => ?_) M M' pt pt' hM hM'
      rw [update_self, update_self]
      filter_upwards [hstep j hj t (by linarith [ht.1]) (by linarith [ht.2])] with u hu
      show G (j + 1) u = G j u
      rw [hG _ hj, hG _ (by omega), hu]
  obtain ⟨ξ₀, η₀, h₀, hg₀⟩ := hnc
  obtain ⟨ξ₁, η₁, h₁, hg₁⟩ := hnc'
  have hγ' : γ' = Function.update γ i (γ' i) := funext fun j => by
    by_cases hj : j = i
    · rw [hj, update_self]
    · rw [update_of_ne hj, heq j hj]
  have hdisj' : ∀ g : SimpleClosedCurve (𝓡 2) F, g.range ⊆ Set.range f →
      ∀ j, j ≠ i → col j = col i → Disjoint g.range (γ j).range := fun g hg j hj hc =>
    (hdisj j hj hc).mono_left hg
  -- the bands of the hybrids
  have hcomb : ∀ j, j ≤ N → IsSmallLift δ₀ (fun t => ξ₀ t + C j t * (ξ₁ t - ξ₀ t))
      fun t => η₀ t + C j t * (η₁ t - η₀ t) := fun j hj =>
    ((h₀.mono (by linarith)).combine (h₁.mono (by linarith)) (hC j).1 (hC j).2 (hCI j hj)
      (hK j hj)).mono hεδ
  have hbands : ∀ j : Fin (N + 1), ∃ S : Set ℝ, MeasureTheory.volume S = 0 ∧ ∀ r, r ∉ S →
      ∀ g : SimpleClosedCurve (𝓡 2) F, (∀ t, g t = f (t + (ξ₀ t + C j t * (ξ₁ t - ξ₀ t)),
        η₀ t + C j t * (η₁ t - η₀ t) + r)) → IsLooseSystem col (Function.update γ i g) := by
    intro j
    have hs := hcomb j (Nat.lt_succ_iff.1 j.2)
    have he := hs.exists_band (by linarith) hf hs.contDiff_height hs.periodic_height
    obtain ⟨S, hS, hSl⟩ := hl.exists_null o he fun k hk hc =>
      (hdisj k hk hc).mono_left (range_subset_iff.2 fun q => mem_range_self _)
    refine ⟨S, hS, fun r hr g hg => ?_⟩
    rw [show g = he.parallel r from SimpleClosedCurve.ext_toFun (funext hg)]
    exact hSl r hr
  choose S hS hSl using hbands
  -- the shifted ends
  have hshift : ∀ (ξ η : ℝ → ℝ), IsSmallLift ε ξ η → ∀ γe : I → SimpleClosedCurve (𝓡 2) F,
      IsLooseSystem col γe → (∀ k, k ≠ i → γe k = γ k) → (∀ t, γe i t = f (t + ξ t, η t)) →
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j : Fin (N + 1), ∀ g : SimpleClosedCurve (𝓡 2) F,
        (∀ t, g t = f (t + ξ t, η t + C j t * r)) →
          IsLooseSystem col (Function.update γ i g) := by
    intro ξ η hs γe hle hγe hgi
    refine eventually_all.2 fun j => ?_
    choose B hB using fun r : ℝ => hs.exists_curve (by linarith) hf
      (ζ := fun t => η t + C j t * r)
      (hs.contDiff_height.add ((hC j).1.mul contDiff_const))
      (fun t => by simp only [hs.periodic_height t, (hC j).2 t])
    have hBs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ => B z.1 z.2 := by
      rw [show (fun z : ℝ × ℝ => B z.1 z.2) =
        fun z : ℝ × ℝ => f (z.2 + ξ z.2, η z.2 + C j z.2 * z.1) from funext fun z => hB z.1 z.2]
      exact hf.contMDiff.comp ((contDiff_snd.add (hs.contDiff_shift.comp contDiff_snd)).prodMk
        ((hs.contDiff_height.comp contDiff_snd).add
          (((hC j).1.comp contDiff_snd).mul contDiff_fst))).contMDiff
    have h0' : B 0 = γe i := SimpleClosedCurve.ext_toFun (funext fun t => by
      rw [hB, hgi]
      simp)
    filter_upwards [hle.eventually_update o hBs h0' (.of_forall fun r k hk hc => by
      rw [hγe k hk]
      exact hdisj' _ (range_subset_iff.2 fun t => ⟨_, (hB r t).symm⟩) k hk hc)] with r hr g hg
    rw [show g = B r from SimpleClosedCurve.ext_toFun (funext fun t => (hg t).trans (hB r t).symm)]
    rwa [show Function.update γe i (B r) = Function.update γ i (B r) from funext fun k => by
      by_cases hk : k = i
      · rw [hk, update_self, update_self]
      · rw [update_of_ne hk, update_of_ne hk, hγe k hk]] at hr
  have hA₀ := hshift ξ₀ η₀ h₀ γ hl (fun _ _ => rfl) hg₀
  have hA₁ := hshift ξ₁ η₁ h₁ γ' hl' heq hg₁
  obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff.1
    ((hA₀.and hA₁).and (Metric.ball_mem_nhds (0 : ℝ) hε0))
  obtain ⟨r, hra, hrS⟩ : ∃ r ∈ Metric.ball (0 : ℝ) a, r ∉ ⋃ j, S j := by
    by_contra! hsub
    have := MeasureTheory.measure_mono_null hsub
      (MeasureTheory.measure_iUnion_null hS)
    rw [Real.volume_ball, ENNReal.ofReal_eq_zero] at this
    linarith
  obtain ⟨⟨hr₀, hr₁⟩, hrε⟩ := hball hra
  rw [Real.dist_eq, sub_zero] at hrε
  have hrle : |r| ≤ 2 * ε - ε := by linarith
  have hs₀ := h₀.add_const hrle
  have hs₁ := h₁.add_const hrle
  choose G₀ hG₀ using fun j : ℕ => h₀.exists_curve (by linarith) hf
    (ζ := fun t => η₀ t + C j t * r) (h₀.contDiff_height.add ((hC j).1.mul contDiff_const))
    (fun t => by simp only [h₀.periodic_height t, (hC j).2 t])
  choose G₁ hG₁ using fun j : ℕ => h₁.exists_curve (by linarith) hf
    (ζ := fun t => η₁ t + C j t * r) (h₁.contDiff_height.add ((hC j).1.mul contDiff_const))
    (fun t => by simp only [h₁.periodic_height t, (hC j).2 t])
  have hm : ∀ j, j ≤ N → IsLooseSystem col (Function.update γ i (G₀ j)) ∧
      IsLooseSystem col (Function.update γ i (G₁ j)) := fun j hj =>
    ⟨hr₀ ⟨j, Nat.lt_succ_iff.2 hj⟩ _ (hG₀ j), hr₁ ⟨j, Nat.lt_succ_iff.2 hj⟩ _ (hG₁ j)⟩
  have hA := chain ξ₀ η₀ ξ₀ (fun t => η₀ t + r) (h₀.mono (by linarith)) hs₀ G₀
    (fun j _ t => by rw [hG₀]; ring_nf) fun j hj => (hm j hj).1
  have hB := chain ξ₁ η₁ ξ₁ (fun t => η₁ t + r) (h₁.mono (by linarith)) hs₁ G₁
    (fun j _ t => by rw [hG₁]; ring_nf) fun j hj => (hm j hj).2
  have : Nonempty (SimpleClosedCurve (𝓡 2) F) := ⟨γ i⟩
  choose! Gm hGm using fun (j : ℕ) (hj : j ≤ N) => (hcomb j hj).exists_curve (by linarith) hf
    (ζ := fun t => η₀ t + C j t * (η₁ t - η₀ t) + r)
    ((hcomb j hj).contDiff_height.add contDiff_const)
    (fun t => by simp only [(hcomb j hj).periodic_height t])
  have hmid : MarkingsRelated o col (Function.update γ i (G₀ N)) (Function.update γ i (G₁ N)) := by
    have e0 : G₀ N = Gm 0 := SimpleClosedCurve.ext_toFun (funext fun t => by
      rw [hG₀, hGm 0 (Nat.zero_le _), hC0, hCN]
      simp)
    have e1 : G₁ N = Gm N := SimpleClosedCurve.ext_toFun (funext fun t => by
      rw [hG₁, hGm N le_rfl, hCN]
      simp)
    rw [e0, e1]
    exact chain ξ₀ (fun t => η₀ t + r) ξ₁ (fun t => η₁ t + r) hs₀ hs₁ Gm
      (fun j hj t => by rw [hGm j hj]; ring_nf) fun j hj =>
        hSl ⟨j, Nat.lt_succ_iff.2 hj⟩ r (fun h => hrS (mem_iUnion.2 ⟨_, h⟩)) _ (hGm j hj)
  have e0 : Function.update γ i (G₀ 0) = γ := by
    rw [show G₀ 0 = γ i from SimpleClosedCurve.ext_toFun (funext fun t => by
      rw [hG₀, hg₀, hC0]
      simp), update_eq_self]
  have e1 : Function.update γ i (G₁ 0) = γ' := by
    rw [hγ', show G₁ 0 = γ' i from SimpleClosedCurve.ext_toFun (funext fun t => by
      rw [hG₁, hg₁, hC0]
      simp)]
  rw [e0] at hA
  rw [e1] at hB
  exact (hA.trans (hm N le_rfl).1 hmid).trans (hm N le_rfl).2 hB.symm

end HandleCalculus

end
