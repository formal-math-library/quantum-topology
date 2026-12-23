import Canon.Other.Proofs.Lemmas.Knot.MarkedCrossings
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The radius of a family of tubular maps

A smooth periodic family of maps of a curve parameter and normal coordinates whose middles are
disjoint closed curves and whose differentials at the middle are injective is, on a common thin
tube and for parameters in `[0, 1]`, jointly injective modulo the period and immersive.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative of a member of a family is the restriction of the derivative of the family. -/
lemma differential_member {G : (ℝ × ℝ) × W → M}
    (hG : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × W) I ∞ G) (u : ℝ) (q v : ℝ × W) :
    differential 𝓘(ℝ, ℝ × W) I (fun q => G ((u, q.1), q.2)) q v =
      differential 𝓘(ℝ, (ℝ × ℝ) × W) I G ((u, q.1), q.2) (((0 : ℝ), v.1), v.2) := by
  have hc := (hG.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    (((hasFDerivAt_const u q).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd).hasMFDerivAt
  show mfderiv 𝓘(ℝ, ℝ × W) I _ q v = _
  rw [show (fun q : ℝ × W => G ((u, q.1), q.2)) = G ∘ fun q => ((u, q.1), q.2) from rfl, hc.mfderiv]
  rfl

/-- The differential of a member at the middle: the velocity of the middle along the curve and the
derivative across it. -/
lemma differential_member_middle {G : (ℝ × ℝ) × W → M}
    (hG : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × W) I ∞ G) (u t : ℝ) (v : ℝ × W) :
    differential 𝓘(ℝ, ℝ × W) I (fun q => G ((u, q.1), q.2)) (t, 0) v =
      v.1 • differential 𝓘(ℝ) I (fun t => G ((u, t), 0)) t 1 +
        differential 𝓘(ℝ, W) I (fun w => G ((u, t), w)) 0 v.2 := by
  set D : (ℝ × ℝ) × W →L[ℝ] E := differential 𝓘(ℝ, (ℝ × ℝ) × W) I G ((u, t), 0) with hD
  have h₁ := (hG.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (((hasFDerivAt_const u t).prodMk (hasFDerivAt_id t)).prodMk
      (hasFDerivAt_const (0 : W) t)).hasMFDerivAt
  have h₂ := (hG.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : W)
    ((hasFDerivAt_const (u, t) (0 : W)).prodMk (hasFDerivAt_id (0 : W))).hasMFDerivAt
  have e₁ : differential 𝓘(ℝ) I (fun t => G ((u, t), 0)) t 1 = D (((0 : ℝ), 1), 0) := by
    show mfderiv 𝓘(ℝ) I _ t (1 : ℝ) = _
    rw [show (fun t => G ((u, t), (0 : W))) = G ∘ fun t => ((u, id t),
        (0 : W)) from rfl, h₁.mfderiv]
    rfl
  have e₂ : differential 𝓘(ℝ, W) I (fun w => G ((u, t), w)) 0 v.2 = D (((0 : ℝ), 0), v.2) := by
    show mfderiv 𝓘(ℝ, W) I _ 0 v.2 = _
    rw [show (fun w => G ((u, t), w)) = G ∘ fun w => ((u, t), id w) from rfl, h₂.mfderiv]
    rfl
  rw [differential_member hG, e₁, e₂, ← map_smul, ← map_add]
  simp [hD]

variable [FiniteDimensional ℝ W] [IsManifold I ∞ M]

/-- Near a point of injective differential each member is immersed and the family is injective. -/
theorem eventually_member_injective {G : (ℝ × ℝ) × W → M}
    (hG : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × W) I ∞ G) {u t : ℝ}
    (hinj : Injective (differential 𝓘(ℝ, ℝ × W) I (fun q => G ((u, q.1), q.2)) (t, 0))) :
    (∀ᶠ z in 𝓝 ((u, t), (0 : W)),
      Injective (differential 𝓘(ℝ, ℝ × W) I (fun q => G ((z.1.1, q.1), q.2)) (z.1.2, z.2))) ∧
    ∃ N ∈ 𝓝 ((u, t), (0 : W)), InjOn (fun z => (z.1.1, G z)) N := by
  set φ := extChartAt I (G ((u, t), 0))
  have hx : G ((u, t), (0 : W)) ∈ φ.source := mem_extChartAt_source _
  have hmem : G ⁻¹' φ.source ∈ 𝓝 ((u, t), (0 : W)) :=
    hG.continuous.continuousAt (extChartAt_source_mem_nhds (I := I) _)
  have hF : ContDiffAt ℝ ∞ (φ ∘ G) ((u, t), 0) :=
    ((contMDiffAt_extChartAt (n := ∞)).comp _ (hG _)).contDiffAt
  have hslice : ∀ z, G z ∈ φ.source → ∀ v : ℝ × W,
      fderiv ℝ (φ ∘ G) z (((0 : ℝ), v.1), v.2) = mfderiv I 𝓘(ℝ, E) φ (G z)
        (differential 𝓘(ℝ, ℝ × W) I (fun q => G ((z.1.1, q.1), q.2)) (z.1.2, z.2) v) := by
    intro z hz v
    have hφ : MDifferentiableAt I 𝓘(ℝ, E) φ (G z) :=
      mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hz)
    let D : (ℝ × ℝ) × W →L[ℝ] E :=
      (differential I 𝓘(ℝ, E) φ (G z)).comp (differential 𝓘(ℝ, (ℝ × ℝ) × W) I G z)
    have h' : HasFDerivAt (φ ∘ G) D z := hasMFDerivAt_iff_hasFDerivAt.1
      (hφ.hasMFDerivAt.comp z (hG.mdifferentiableAt (by simp)).hasMFDerivAt)
    rw [h'.fderiv]
    exact congrArg (mfderiv I 𝓘(ℝ, E) φ (G z)) (differential_member hG _ (z.1.2, z.2) v).symm
  have hφi : ∀ z, G z ∈ φ.source → Injective (mfderiv I 𝓘(ℝ, E) φ (G z)) := fun z hz =>
    (isInvertible_mfderiv_extChartAt (I := I) hz).injective
  let A : (ℝ × ℝ) × W → ((ℝ × ℝ) × W →L[ℝ] ℝ × E) := fun z =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) W)).prod
      (fderiv ℝ (φ ∘ G) z)
  have hA : Injective (A ((u, t), 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨⟨α, a⟩, w⟩ := z
    obtain rfl : α = 0 := congrArg Prod.fst hz
    have h₂ := (hslice _ hx (a, w)).symm.trans (congrArg Prod.snd hz)
    have h₄ : ((a, w) : ℝ × W) = 0 :=
      hinj ((hφi _ hx (h₂.trans (ContinuousLinearMap.map_zero _).symm)).trans
        (ContinuousLinearMap.map_zero _).symm)
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h₄
    rfl
  have hcont : ContinuousAt A ((u, t), 0) :=
    ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt).comp
      (continuousAt_const.prodMk (hF.continuousAt_fderiv (by simp)))
  refine ⟨?_, ?_⟩
  · filter_upwards [hmem, hcont.preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hA)] with z hz hzi
    intro v v' hvv
    have e : fderiv ℝ (φ ∘ G) z (((0 : ℝ), v.1), v.2) =
        fderiv ℝ (φ ∘ G) z (((0 : ℝ), v'.1), v'.2) :=
      (hslice z hz v).trans ((congrArg _ hvv).trans (hslice z hz v').symm)
    have := hzi (a₁ := (((0 : ℝ), v.1), v.2)) (a₂ := (((0 : ℝ), v'.1), v'.2)) (Prod.ext rfl e)
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1.2 this.2
  · obtain ⟨N, hN, hNi⟩ := injOn_nhds_of_hasStrictFDerivAt (G := fun z => (z.1.1, φ (G z)))
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) W)
        ).hasStrictFDerivAt).prodMk (hF.hasStrictFDerivAt (by simp))) hA
    refine ⟨N, hN, fun z hz z' hz' e => hNi hz hz' ?_⟩
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by rw [e.2]⟩

variable [T2Space M]

/-- Tubular maps of disjoint closed curves are jointly injective immersions on a common tube. -/
theorem exists_radius {n : ℕ} {G : Fin n → (ℝ × ℝ) × W → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, (ℝ × ℝ) × W) I ∞ (G i))
    (hper : ∀ i p w, G i (p + (0, 1), w) = G i (p, w))
    (hmid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, G i ((u, s), 0) = G j ((u, t), 0) →
      i = j ∧ ∃ k : ℤ, t = s + k)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
      Injective (differential 𝓘(ℝ, ℝ × W) I (fun q => G i ((u, q.1), q.2)) (t, 0))) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ i t w, ‖w‖ ≤ ε →
        Injective (differential 𝓘(ℝ, ℝ × W) I (fun q => G i ((u, q.1), q.2)) (t, w))) ∧
      ∀ i j t t' w w', ‖w‖ ≤ ε → ‖w'‖ ≤ ε → G i ((u, t), w) = G j ((u, t'), w') →
        i = j ∧ w = w' ∧ ∃ k : ℤ, t' = t + k := by
  have hk : ∀ i u t (k : ℤ) w, G i ((u, t + k), w) = G i ((u, t), w) := fun i u t k w => by
    have h : Periodic (fun t => G i ((u, t), w)) 1 := fun t => by simpa using hper i (u, t) w
    simpa using h.int_mul k t
  have hI : ∀ᶠ w in 𝓝 (0 : W), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, Injective
      (differential 𝓘(ℝ, ℝ × W) I (fun x => G i ((q.1, x.1), x.2)) (q.2, w)) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
    rw [eventually_all]
    exact fun i => (Continuous.tendsto' (f := fun z : W × ℝ × ℝ => (z.2, z.1)) (by fun_prop) (0, q)
      _ rfl).eventually (eventually_member_injective (hG i) (himm q.1 hq.1 i q.2)).1
  have hS : ∀ᶠ σ in 𝓝 ((0 : W), (0 : W)),
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ i j,
        G i ((q.1, q.2.1), σ.1) = G j ((q.1, q.2.1 + q.2.2), σ.2) →
          i = j ∧ σ.1 = σ.2 ∧ q.2.2 = 0 := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      ).eventually_forall_of_forall_eventually fun q hq => ?_
    simp only [eventually_all]
    intro i j
    obtain ⟨u, t, h⟩ := q
    obtain ⟨hu, -, h₁, h₂⟩ := hq
    by_cases e : G i ((u, t), 0) = G j ((u, t + h), 0)
    · obtain ⟨rfl, k, hk'⟩ := hmid u hu i j t (t + h) e
      obtain rfl : h = 0 := by
        have hh : h = k := by linarith
        have h₃ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
        have h₄ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
        have := Int.cast_lt.1 h₃
        have := Int.cast_lt.1 h₄
        rw [hh, show k = 0 by omega, Int.cast_zero]
      obtain ⟨N, hN, hNi⟩ := (eventually_member_injective (hG i) (himm u hu i t)).2
      have k₁ : ∀ᶠ z : (W × W) × ℝ × ℝ × ℝ in 𝓝 (((0 : W), (0 : W)), u, t, (0 : ℝ)),
          ((z.2.1, z.2.2.1), z.1.1) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ rfl).eventually_mem hN
      have k₂ : ∀ᶠ z : (W × W) × ℝ × ℝ × ℝ in 𝓝 (((0 : W), (0 : W)), u, t, (0 : ℝ)),
          ((z.2.1, z.2.2.1 + z.2.2.2), z.1.2) ∈ N :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_mem hN
      filter_upwards [k₁, k₂] with z hz hz' e'
      have := hNi hz hz' (Prod.ext rfl e')
      simp only [Prod.mk.injEq] at this
      exact ⟨rfl, this.2, by linarith [this.1.2]⟩
    · have hne : ∀ᶠ z : (W × W) × ℝ × ℝ × ℝ in 𝓝 (((0 : W), (0 : W)), u, t, h),
          G i ((z.2.1, z.2.2.1), z.1.1) ≠ G j ((z.2.1, z.2.2.1 + z.2.2.2), z.1.2) :=
        (isOpen_ne_fun ((hG i).continuous.comp (by fun_prop))
          ((hG j).continuous.comp (by fun_prop))).mem_nhds e
      filter_upwards [hne] with z hz e' using absurd e' hz
  obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.1 hI
  obtain ⟨b, hb, hb'⟩ := Metric.eventually_nhds_iff.1 hS
  refine ⟨min a b / 2, by positivity, fun u hu => ?_⟩
  have hlt : ∀ w : W, ‖w‖ ≤ min a b / 2 → dist w 0 < a ∧ dist w 0 < b := fun w hw => by
    rw [dist_zero_right]
    constructor <;> linarith [min_le_left a b, min_le_right a b, lt_min ha hb]
  refine ⟨fun i t w hw => ?_, fun i j t t' w w' hw hw' e => ?_⟩
  · have h := ha' (hlt w hw).1 (u, Int.fract t) ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ i
    have hc := ((hG i).comp (f := fun q : ℝ × W => ((u, q.1), q.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contMDiff).mdifferentiableAt
        (by simp) (x := (Int.fract t, w))
    have hs := ((hasFDerivAt_id (𝕜 := ℝ) (t, w)).add_const ((-⌊t⌋ : ℝ), (0 : W))).hasMFDerivAt
    have e' : (fun x : ℝ × W => id x + ((-⌊t⌋ : ℝ), (0 : W))) (t, w) = (Int.fract t, w) := by
      simp [Int.fract, sub_eq_add_neg]
    have hd := (e' ▸ hc.hasMFDerivAt).comp (t, w) hs
    have heq : ((G i ∘ fun q : ℝ × W => ((u, q.1), q.2)) ∘
        fun x : ℝ × W => id x + ((-⌊t⌋ : ℝ), (0 : W))) = fun q => G i ((u, q.1), q.2) :=
      funext fun q => by
        simpa using hk i u q.1 (-⌊t⌋) q.2
    rw [heq] at hd
    intro v v' hvv
    unfold differential at hvv h
    rw [hd.mfderiv] at hvv
    rw [e'] at hvv
    exact h hvv
  · set t₀ := Int.fract t
    set h := t' - t₀ - round (t' - t₀) with hh
    have e₁ : G i ((u, t₀), w) = G i ((u, t), w) := by
      rw [← hk i u t₀ ⌊t⌋ w, Int.fract_add_floor]
    have e₂ : G j ((u, t₀ + h), w') = G j ((u, t'), w') := by
      rw [← hk j u (t₀ + h) (round (t' - t₀)) w',
        show t₀ + h + (round (t' - t₀) : ℤ) = t' by rw [hh]; ring]
    obtain ⟨hc, hww, h0⟩ := hb' (y := (w, w')) (by
      rw [Prod.dist_eq]; exact max_lt (hlt w hw).2 (hlt w' hw').2) (u, t₀, h)
      ⟨hu, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, abs_le.1 (abs_sub_round (t' - t₀))⟩ i j
      (e₁.trans (e.trans e₂.symm))
    refine ⟨hc, hww, round (t' - t₀) - ⌊t⌋, ?_⟩
    rw [Int.cast_sub]
    linarith [Int.fract_add_floor t]

end Canon.Skein

end
