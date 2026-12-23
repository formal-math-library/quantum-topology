import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AngleData
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Data slid in gates

On a gated site every strand has a gate of places and a logarithm of the part of its vector across
it. Its data slide by a cut-off to targets in the gates and to turned upright vectors, linearly in
the place and in the logarithm.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

/-- A complex function without zeros on an interval has a smooth logarithm there. -/
lemma exists_contDiff_log {W : ℝ → ℂ} (hW : ContDiff ℝ ∞ W) {a c : ℝ} (hac : a ≤ c)
    (h0 : ∀ x ∈ Icc a c, W x ≠ 0) :
    ∃ L : ℝ → ℂ, ContDiff ℝ ∞ L ∧ ∀ x ∈ Icc a c, Complex.exp (L x) = W x := by
  have hopen : IsOpen {x | W x ≠ 0} := isOpen_ne.preimage hW.continuous
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hopen h0
  set m := (a + c) / 2
  set χ : ContDiffBump m := ⟨(c - a) / 2 + δ / 2, (c - a) / 2 + δ, by linarith, by linarith⟩
  set g : ℝ → ℂ := fun x => χ x • (deriv W x / W x)
  have hd : ContDiff ℝ ∞ (deriv W) := (contDiff_infty_iff_deriv.1 hW).2
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : W x = 0
    · have hout : x ∉ tsupport (χ : ℝ → ℝ) := fun hm => by
        rw [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hm
        obtain ⟨h₁, h₂⟩ : -((c - a) / 2 + δ) ≤ x - m ∧ x - m ≤ (c - a) / 2 + δ := hm
        have hm' : m = (a + c) / 2 := rfl
        have hnear : ∀ z ∈ Icc a c, |x - z| ≤ δ → False := fun z hz hd =>
          hsub (Metric.mem_cthickening_of_dist_le x z δ _ hz (by rwa [Real.dist_eq])) hx
        rcases lt_or_ge x a with h | h
        · exact hnear a ⟨le_rfl, hac⟩ (abs_le.2 ⟨by linarith, by linarith⟩)
        rcases lt_or_ge c x with h' | h'
        · exact hnear c ⟨hac, le_rfl⟩ (abs_le.2 ⟨by linarith, by linarith⟩)
        · exact h0 x ⟨h, h'⟩ hx
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.eventually_mem hout] with z hz
      simp [g, image_eq_zero_of_notMem_tsupport hz]
    · exact χ.contDiffAt.smul ((hd.contDiffAt.mul (hW.contDiffAt.inv hx)).congr_of_eventuallyEq
        (.of_forall fun _ => div_eq_mul_inv _ _))
  set L : ℝ → ℂ := fun x => Complex.log (W a) + ∫ u in a..x, g u
  have hL : ∀ x, HasDerivAt L (g x) x := fun x =>
    ((hg.continuous.integral_hasStrictDerivAt a x).hasDerivAt).const_add _
  refine ⟨L, contDiff_infty_iff_deriv.2 ⟨fun x => (hL x).differentiableAt, ?_⟩, ?_⟩
  · rwa [funext fun x => (hL x).deriv]
  set f : ℝ → ℂ := fun x => W x * Complex.exp (-L x)
  have hf : ∀ x ∈ Icc a c, HasDerivWithinAt f 0 (Icc a c) x := fun x hx => by
    have h₁ : (χ x : ℝ) = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      show -((c - a) / 2 + δ / 2) ≤ x - m ∧ x - m ≤ (c - a) / 2 + δ / 2
      constructor <;> simp only [m] <;> linarith [hx.1, hx.2])
    refine (((hW.differentiable (by simp) x).hasDerivAt.mul (hL x).neg.cexp).congr_deriv
      ?_).hasDerivWithinAt
    simp only [g, h₁, one_smul]
    field_simp [h0 x hx]
    ring
  intro x hx
  have hfa : f x = f a := constant_of_derivWithin_zero
    (fun y hy => (hf y hy).differentiableWithinAt) (fun y hy => (hf y
      (Ico_subset_Icc_self hy)).derivWithin (uniqueDiffOn_Icc (hy.1.trans_lt hy.2) y
      (Ico_subset_Icc_self hy))) x hx
  have ha : f a = 1 := by
    simp [f, L, Complex.exp_neg, Complex.exp_log (h0 a ⟨le_rfl, hac⟩), h0 a ⟨le_rfl, hac⟩]
  rw [ha] at hfa
  calc Complex.exp (L x) = f x * Complex.exp (L x) := by rw [hfa, one_mul]
    _ = W x := by rw [mul_assoc, ← Complex.exp_add]; simp

/-- The derivative in the second variable of a smooth family is smooth. -/
lemma contDiff_deriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (fun x => f (q.1, x)) q.2 := by
  refine Eq.mp (congrArg (ContDiff ℝ ∞) (funext fun q => ?_)) ((hf.fderiv_right (m := ∞)
    le_rfl).clm_apply (contDiff_const (c := ((0 : ℝ), (1 : ℝ)))))
  exact ((hf.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt (f := fun x => (q.1, x)) q.2
    (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2))).deriv.symm

namespace GraphData

variable {N : ℕ}

/-- The places slid by `β` to the targets `Q`. -/
def slidPlaces (G : GraphData N) (β : ℝ → ℝ) (Q : Fin N → ℝ → ℂ) (j : Fin N) (x : ℝ) : ℂ :=
  (1 - β x) • G.place j x + β x • Q j x

/-- The vectors slid by `β` to the upright vector turned by `Θ`, the logarithm being `L`. -/
def slidVectors (G : GraphData N) (L : Fin N → ℝ → ℂ) (β : ℝ → ℝ) (Q : Fin N → ℝ → ℂ)
    (Θ : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) : ℝ × ℂ :=
  ((1 - β x) * (G.vector j x).1,
    ((1 - β x) * (G.vector j x).1) • deriv (G.slidPlaces β Q j) x +
      Complex.exp ((1 - β x) • L j x + β x • ((π / 2 + Θ j x : ℝ) * Complex.I)))

/-- The upright vector turned by an angle as an exponential. -/
lemma turnedUp_eq_exp (θ : ℝ) :
    turnedUp θ = (0, Complex.exp ((π / 2 + θ : ℝ) * Complex.I)) := by
  rw [turnedUp]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, mul_comm]

end GraphData

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*}

/-- A site with a convex gate for the places of each strand and a logarithm of the part of its
vector across it. -/
structure GatedSite (b : ι → LevelBand F) (e : ι) (N : ℕ) extends GraphSite b e N where
  /-- The gates. -/
  gate : Fin N → Set ℂ
  convex_gate : ∀ j, Convex ℝ (gate j)
  disjoint_gate : Pairwise (Disjoint on gate)
  gate_height : ∀ j, ∀ P ∈ gate j, P.im ∈ Ioo (0 : ℝ) 1
  place_mem : ∀ j, ∀ x ∈ Icc a' c', data.place j x ∈ gate j
  /-- The logarithms. -/
  lift : Fin N → ℝ → ℂ
  contDiff_lift : ∀ j, ContDiff ℝ ∞ (lift j)
  exp_lift : ∀ j, ∀ x ∈ Icc a c,
    Complex.exp (lift j x) = residual 1 (deriv (data.place j) x) (data.vector j x)

/-- A cut-off, targets and angles to slide data by. -/
structure SlideData (N : ℕ) where
  /-- The cut-off. -/
  weight : ℝ → ℝ
  /-- The targets. -/
  target : Fin N → ℝ → ℂ
  /-- The angles. -/
  angle : Fin N → ℝ → ℝ

/-- The slide data part way from `σ` to `τ`. -/
def SlideData.mix {N : ℕ} (σ τ : SlideData N) (l : ℝ) : SlideData N :=
  ⟨fun x => (1 - l) * σ.weight x + l * τ.weight x,
    fun j x => (1 - l) • σ.target j x + l • τ.target j x,
    fun j x => (1 - l) * σ.angle j x + l * τ.angle j x⟩

namespace GatedSite

variable {b : ι → LevelBand F} {e : ι} {N : ℕ} (T : GatedSite b e N)

/-- Slide data on a gated site that act inside the levels in `Icc u v`. -/
structure Fits (u v : ℝ) (σ : SlideData N) : Prop where
  contDiff_weight : ContDiff ℝ ∞ σ.weight
  contDiff_target : ∀ j, ContDiff ℝ ∞ (σ.target j)
  contDiff_angle : ∀ j, ContDiff ℝ ∞ (σ.angle j)
  weight_mem : ∀ x, σ.weight x ∈ Icc (0 : ℝ) 1
  weight_outside : ∀ x ∉ Icc u v, σ.weight x = 0
  target_mem : ∀ j x, σ.target j x ∈ T.gate j

/-- The data slid. -/
def slid (σ : SlideData N) : GraphData N :=
  T.data.patch ⟨T.data.slidPlaces σ.weight σ.target,
    T.data.slidVectors T.lift σ.weight σ.target σ.angle⟩ T.a' T.c'

variable {T} {u v : ℝ} (hu : T.a' < u) (hv : v < T.c') {σ : SlideData N}
include hu hv

omit hu hv in
/-- A mixture of fitting slide data fits. -/
lemma Fits.mix {τ : SlideData N} (h : T.Fits u v σ) (h' : T.Fits u v τ) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) : T.Fits u v (σ.mix τ l) where
  contDiff_weight :=
    (contDiff_const.mul h.contDiff_weight).add (contDiff_const.mul h'.contDiff_weight)
  contDiff_target j :=
    ((h.contDiff_target j).const_smul _).add ((h'.contDiff_target j).const_smul _)
  contDiff_angle j :=
    (contDiff_const.mul (h.contDiff_angle j)).add (contDiff_const.mul (h'.contDiff_angle j))
  weight_mem x := (convex_Icc (0 : ℝ) 1) (h.weight_mem x) (h'.weight_mem x)
    (by linarith [hl.2] : 0 ≤ 1 - l) hl.1 (by ring)
  weight_outside x hx := by simp [SlideData.mix, h.weight_outside x hx, h'.weight_outside x hx]
  target_mem j x := T.convex_gate j (h.target_mem j x) (h'.target_mem j x)
    (by linarith [hl.2] : 0 ≤ 1 - l) hl.1 (by ring)

omit hu hv in
/-- Near the ends of the changes the slide does nothing. -/
lemma slid_agree (h : ∀ x ∉ Icc u v, σ.weight x = 0) (j : Fin N) {x : ℝ}
    (hx : x ∈ Icc T.a' T.c') (hx' : x ∉ Icc u v) :
    T.data.slidPlaces σ.weight σ.target j x = T.data.place j x ∧
      T.data.slidVectors T.lift σ.weight σ.target σ.angle j x = T.data.vector j x := by
  have hev : T.data.slidPlaces σ.weight σ.target j =ᶠ[𝓝 x] T.data.place j := by
    filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem hx'] with z hz
    simp [GraphData.slidPlaces, h z hz]
  refine ⟨hev.self_of_nhds, ?_⟩
  have hm : x ∈ Icc T.a T.c :=
    ⟨T.lt_lower.le.trans hx.1, hx.2.trans T.lt_upper.le⟩
  simp only [GraphData.slidVectors, hev.deriv_eq, h x hx', sub_zero, one_smul, zero_smul, add_zero,
    one_mul, T.exp_lift j x hm, residual, div_one]
  exact Prod.ext rfl (add_sub_cancel _ _)

/-- Slid data are allowed. -/
lemma Fits.allows (h : T.Fits u v σ) : T.Allows (T.slid σ) := by
  have hout : ∀ {x}, x ∉ Icc T.a' T.c' → ∀ j, (T.slid σ).place j x = T.data.place j x ∧
      (T.slid σ).vector j x = T.data.vector j x := fun hx j =>
    GraphData.patch_of_notMem _ _ hx j
  have hP : ∀ j, ContDiff ℝ ∞ (T.data.slidPlaces σ.weight σ.target j) := fun j =>
    ((contDiff_const.sub h.contDiff_weight).smul (T.isProper.contDiff_place j)).add
      (h.contDiff_weight.smul (h.contDiff_target j))
  have hV : ∀ j, ContDiff ℝ ∞ (T.data.slidVectors T.lift σ.weight σ.target σ.angle j) := fun j => by
    have hc : ContDiff ℝ ∞ fun x => (1 - σ.weight x) * (T.data.vector j x).1 :=
      (contDiff_const.sub h.contDiff_weight).mul (T.isProper.contDiff_vector j).fst
    exact hc.prodMk ((hc.smul (contDiff_infty_iff_deriv.1 (hP j)).2).add
      (Complex.contDiff_exp.comp (((contDiff_const.sub h.contDiff_weight).smul
        (T.contDiff_lift j)).add (h.contDiff_weight.smul ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.add (h.contDiff_angle j))).mul contDiff_const)))))
  refine ⟨⟨fun j => GraphData.contDiff_patch (T.isProper.contDiff_place j) (hP j) hu hv
      fun x hx hx' => (slid_agree h.weight_outside j hx hx').1,
    fun j => GraphData.contDiff_patch (T.isProper.contDiff_vector j) (hV j) hu hv
      fun x hx hx' => (slid_agree h.weight_outside j hx hx').2,
    fun x hx => ?_, fun j x hx => ?_, fun j x hx => ?_⟩, fun j x hx => ?_⟩
  · by_cases hm : x ∈ Icc T.a' T.c'
    · intro i j he
      simp only [slid, (GraphData.patch_of_mem _ _ hm _).1, GraphData.slidPlaces] at he
      have key : ∀ i, (1 - σ.weight x) • T.data.place i x + σ.weight x • σ.target i x ∈ T.gate i :=
        fun i => T.convex_gate i (T.place_mem i x hm) (h.target_mem i x)
          (by linarith [(h.weight_mem x).2]) (h.weight_mem x).1 (by ring)
      exact by_contra fun hne =>
        (T.disjoint_gate hne).notMem_of_mem_left (key i) (he ▸ key j)
    · simpa only [(hout hm _).1] using T.isProper.injective x hx
  · by_cases hm : x ∈ Icc T.a' T.c'
    · simp only [slid, (GraphData.patch_of_mem _ _ hm _).1, GraphData.slidPlaces]
      exact T.gate_height j _ (T.convex_gate j (T.place_mem j x hm) (h.target_mem j x)
        (by linarith [(h.weight_mem x).2]) (h.weight_mem x).1 (by ring))
    · rw [(hout hm j).1]
      exact T.isProper.height_mem j x hx
  · by_cases hm : x ∈ Icc T.a' T.c'
    · have hev : (T.slid σ).place j =ᶠ[𝓝 x] T.data.slidPlaces σ.weight σ.target j := by
        by_cases hx' : x ∈ Icc u v
        · filter_upwards [isOpen_Ioo.eventually_mem
            (show x ∈ Ioo T.a' T.c' from ⟨hu.trans_le hx'.1, hx'.2.trans_lt hv⟩)] with z hz
          exact (GraphData.patch_of_mem _ _ (Ioo_subset_Icc_self hz) j).1
        · filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem hx'] with z hz
          by_cases hz' : z ∈ Icc T.a' T.c'
          · exact (GraphData.patch_of_mem _ _ hz' j).1
          · simp [(hout hz' j).1, GraphData.slidPlaces, h.weight_outside z hz]
      rw [hev.deriv_eq, slid, (GraphData.patch_of_mem _ _ hm j).2]
      simp only [residual, GraphData.slidVectors, div_one, add_sub_cancel_left]
      exact Complex.exp_ne_zero _
    · rw [(show (T.slid σ).place j =ᶠ[𝓝 x] T.data.place j from
        (isClosed_Icc.isOpen_compl.eventually_mem hm).mono fun z hz => (hout hz j).1).deriv_eq,
        (hout hm j).2]
      exact T.isProper.residual_ne j x hx
  · simp only [GraphData.coordsAt, (hout hx j).1, (hout hx j).2]

/-- Slid data have one value at a level where both slides end at the same upright configuration,
or the first does nothing and the data are in it. -/
theorem value_slid_eq [Finite ι] [DecidableEq ι] {V : Type*}
    {hb : Pairwise (Disjoint on fun e => (b e).range)} {f : StatedTangle F → V}
    (hP : IsStepInvariant b f) {τ : SlideData N} (h : T.Fits u v σ) (h' : T.Fits u v τ) {y : ℝ}
    (hy : y ∈ Icc u v) (hyτ : τ.weight y = 1) (hheights : Injective fun j => (τ.target j y).im)
    (hend : ∀ j, σ.target j y = τ.target j y ∧ σ.angle j y = τ.angle j y ∧
      ∃ k : ℤ, τ.angle j y = 2 * π * k ∧ (σ.weight y = 1 ∨ T.data.place j y = τ.target j y ∧
        (T.data.vector j y).1 = 0 ∧ (T.lift j y).im = π / 2 + 2 * π * k)) :
    T.value hb f y (T.slid σ) = T.value hb f y (T.slid τ) := by
  have hy' : y ∈ Icc T.a' T.c' := ⟨hu.le.trans hy.1, hy.2.trans hv.le⟩
  have h0 : σ.mix τ 0 = σ := by cases σ; simp [SlideData.mix]
  have h1 : σ.mix τ 1 = τ := by cases τ; simp [SlideData.mix]
  have hout : ∀ l x, x ∉ Icc u v → (σ.mix τ l).weight x = 0 := fun l x hx => by
    simp [SlideData.mix, h.weight_outside x hx, h'.weight_outside x hx]
  set β : ℝ × ℝ → ℝ := fun q => (σ.mix τ q.1).weight q.2
  have hβ : ContDiff ℝ ∞ β :=
    ((contDiff_const.sub contDiff_fst).mul (h.contDiff_weight.comp contDiff_snd)).add
      (contDiff_fst.mul (h'.contDiff_weight.comp contDiff_snd))
  have hQ : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => (σ.mix τ q.1).target j q.2 := fun j =>
    ((contDiff_const.sub contDiff_fst).smul ((h.contDiff_target j).comp contDiff_snd)).add
      (contDiff_fst.smul ((h'.contDiff_target j).comp contDiff_snd))
  have hΘ : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => (σ.mix τ q.1).angle j q.2 := fun j =>
    ((contDiff_const.sub contDiff_fst).mul ((h.contDiff_angle j).comp contDiff_snd)).add
      (contDiff_fst.mul ((h'.contDiff_angle j).comp contDiff_snd))
  have hp : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      T.data.slidPlaces (σ.mix τ q.1).weight (σ.mix τ q.1).target j q.2 := fun j =>
    ((contDiff_const.sub hβ).smul ((T.isProper.contDiff_place j).comp contDiff_snd)).add
      (hβ.smul (hQ j))
  have hw : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => T.data.slidVectors T.lift (σ.mix τ q.1).weight
      (σ.mix τ q.1).target (σ.mix τ q.1).angle j q.2 := fun j => by
    have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - β q) * (T.data.vector j q.2).1 :=
      (contDiff_const.sub hβ).mul ((T.isProper.contDiff_vector j).fst.comp contDiff_snd)
    exact hc.prodMk ((hc.smul (contDiff_deriv_snd (hp j))).add
      (Complex.contDiff_exp.comp (((contDiff_const.sub hβ).smul
        ((T.contDiff_lift j).comp contDiff_snd)).add (hβ.smul ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.add (hΘ j))).mul contDiff_const)))))
  suffices H : T.value hb f y (T.slid (σ.mix τ 0)) = T.value hb f y (T.slid (σ.mix τ 1)) by
    rwa [h0, h1] at H
  refine GraphSite.value_eq_of_family T.toGraphSite hb hP (H := fun l => T.slid (σ.mix τ l))
    ⟨T.lt_lower.le.trans hy'.1, hy'.2.trans T.lt_upper.le⟩ (fun j => ?_) (fun j => ?_)
    (fun l hl => ((h.mix h' hl).allows hu hv).proper) (fun l j x hx => ?_) fun l hl => ?_
  · exact GraphData.contDiff_patch_family (T.isProper.contDiff_place j) (hp j) hu hv
      fun l x hx hx' => (slid_agree (hout l) j hx hx').1
  · exact GraphData.contDiff_patch_family (T.isProper.contDiff_vector j) (hw j) hu hv
      fun l x hx hx' => (slid_agree (hout l) j hx hx').2
  · simp [GraphData.coordsAt, slid, GraphData.patch_of_notMem _ _ hx]
  have key : ∀ j, (T.slid (σ.mix τ l)).place j y = τ.target j y ∧
      ((T.slid (σ.mix τ l)).vector j y).1 = 0 ∧ ((T.slid (σ.mix τ l)).vector j y).2.re = 0 ∧
      0 < ((T.slid (σ.mix τ l)).vector j y).2.im := fun j => by
    obtain ⟨hq, ha, k, hk, hc⟩ := hend j
    simp only [slid, (GraphData.patch_of_mem _ _ hy' j).1, (GraphData.patch_of_mem _ _ hy' j).2,
      GraphData.slidPlaces, GraphData.slidVectors]
    have hQy : (σ.mix τ l).target j y = τ.target j y := by
      simp only [SlideData.mix, hq, ← add_smul, sub_add_cancel, one_smul]
    have hΘy : (σ.mix τ l).angle j y = 2 * π * k := by
      simp only [SlideData.mix, ha, hk]; ring
    rw [hQy, hΘy]
    set s := (σ.mix τ l).weight y with hs
    have hzero : (1 - s) * (T.data.vector j y).1 = 0 ∧
        (1 - s) • T.data.place j y + s • τ.target j y = τ.target j y ∧
        ((1 - s) • T.lift j y + s • ((π / 2 + 2 * π * k : ℝ) * Complex.I : ℂ)).im =
          π / 2 + 2 * π * k := by
      simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, 
        Complex.im_ofReal_mul, Complex.I_im, mul_one]
      rcases hc with hc | ⟨hc, hd, he⟩
      · have : s = 1 := by simp [hs, SlideData.mix, hc, hyτ]
        simp [this]
      · refine ⟨by rw [hd, mul_zero], by rw [hc, ← add_smul]; simp, by rw [he]; ring⟩
    obtain ⟨h₁, h₂, h₃⟩ := hzero
    simp only [h₁, zero_smul, zero_add, h₂, Complex.exp_re, Complex.exp_im, h₃]
    have hcos : Real.cos (π / 2 + 2 * π * k) = 0 := by
      rw [show π / 2 + 2 * π * k = π / 2 + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi,
        Real.cos_pi_div_two]
    have hsin : Real.sin (π / 2 + 2 * π * k) = 1 := by
      rw [show π / 2 + 2 * π * k = π / 2 + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi,
        Real.sin_pi_div_two]
    simp [hcos, hsin, Real.exp_pos]
  refine ⟨fun j => (key j).2, fun i j he => hheights ?_⟩
  simpa only [(key _).1] using he

end GatedSite

end Canon.Skein
