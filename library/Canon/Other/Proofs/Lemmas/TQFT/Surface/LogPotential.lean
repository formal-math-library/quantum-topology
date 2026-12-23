import Canon.Other.Proofs.Lemmas.Analysis.SecondDerivativeTest
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Potential
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Potentials with two critical points

A sum of logarithms of distances to points of the plane is a potential. Its differential is the
real part of multiplication by a rational function, so a critical point where the derivative of
that function does not vanish is a non-degenerate saddle. A potential with two critical points
gives, on discs with small holes and a big radius, an adapted Morse function with the two critical
values on either side of a regular one.
-/

open Metric Set Filter Canon.TQFT Complex
open scoped Manifold Topology ContDiff

noncomputable section

namespace Canon.Manifold

/-! ### Sums of logarithms -/

variable {n : ℕ}

/-- The weighted sum of the logarithms of the distances to the given points. -/
def logSum (a : Fin n → ℂ) (w : Fin n → ℝ) (z : ℂ) : ℝ :=
  ∑ i, w i * Real.log ‖z - a i‖

/-- The rational function whose real part after multiplication is the differential of `logSum`. -/
def logSumSlope (a : Fin n → ℂ) (w : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ i, (w i : ℂ) / (z - a i)

/-- A logarithm of a distance is differentiable away from the point. -/
theorem hasFDerivAt_log_norm_sub (a : ℂ) {z : ℂ} (hz : z ≠ a) :
    HasFDerivAt (fun x ↦ Real.log ‖x - a‖)
      (reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (z - a)⁻¹)) z := by
  have hne : z - a ≠ 0 := sub_ne_zero.2 hz
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a).norm_sq).sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))).log (by
      rw [Real.sqrt_sq (norm_nonneg _)]; exact norm_ne_zero_iff.2 hne)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq
    (.of_forall fun x ↦ by simp [Real.sqrt_sq (norm_nonneg _)])
  ext v
  have hn : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.2 hne
  simp [Complex.inner, Real.sqrt_sq (norm_nonneg _), Complex.inv_re, Complex.inv_im,
    ← Complex.sq_norm]
  field_simp
  ring

/-- The differential of a sum of logarithms. -/
theorem hasFDerivAt_logSum {a : Fin n → ℂ} {w : Fin n → ℝ} {z : ℂ} (hz : z ∉ range a) :
    HasFDerivAt (logSum a w) (reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (logSumSlope a w z))) z := by
  refine (HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_log_norm_sub (a i)
    fun h ↦ hz ⟨i, h.symm⟩).const_mul (w i)).congr_fderiv ?_
  ext v
  simp [logSumSlope, div_eq_mul_inv, mul_assoc]

/-- The second differential of a sum of logarithms. -/
theorem fderiv_fderiv_logSum {a : Fin n → ℂ} {w : Fin n → ℝ} {z : ℂ} (hz : z ∉ range a)
    {G : ℂ} (hG : HasDerivAt (logSumSlope a w) G z) (u v : ℂ) :
    fderiv ℝ (fderiv ℝ (logSum a w)) z u v = (G * u * v).re := by
  have hev : fderiv ℝ (logSum a w) =ᶠ[𝓝 z]
      fun x ↦ reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (logSumSlope a w x)) := by
    filter_upwards [(finite_range a).isClosed.isOpen_compl.mem_nhds hz] with x hx
    exact (hasFDerivAt_logSum hx).fderiv
  have h : HasFDerivAt (fun x ↦ reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (logSumSlope a w x))) _ z :=
    (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ reCLM).hasFDerivAt.comp z
      ((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z (hG.hasFDerivAt.restrictScalars ℝ))
  rw [hev.fderiv_eq, h.fderiv]
  simp [mul_comm G u]

/-- A sum of logarithms is smooth away from the points. -/
theorem contDiffAt_logSum {a : Fin n → ℂ} {w : Fin n → ℝ} {z : ℂ} (hz : z ∉ range a) :
    ContDiffAt ℝ ∞ (logSum a w) z :=
  ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
    (((contDiffAt_norm ℝ (sub_ne_zero.2 fun h ↦ hz ⟨i, h.symm⟩)).comp z
      (contDiffAt_id.sub contDiffAt_const)).log
        (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h ↦ hz ⟨i, h.symm⟩)))

/-- The potential of a sum of logarithms. -/
def logPotential (a : Fin n → ℂ) (w : Fin n → ℝ) (ha : Function.Injective a)
    (hw : ∀ i, w i ≠ 0) (htot : ∑ i, w i ≠ 0) : Potential n where
  centre := a
  weight := w
  total := ∑ i, w i
  toFun := logSum a w
  injective_centre := ha
  weight_ne := hw
  total_ne := htot
  contDiffAt _ hz := contDiffAt_logSum hz
  near i := by
    classical
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (((finite_range a).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (show a i ∈ (range a \ {a i})ᶜ from fun h ↦ h.2 rfl))
    refine ⟨δ, hδ, fun z ↦ ∑ j ∈ Finset.univ.erase i, w j * Real.log ‖z - a j‖,
      fun z hz ↦ (ContDiffAt.sum fun j hj ↦ ?_).contDiffWithinAt, fun z _ _ ↦ ?_⟩
    · have hne : z ≠ a j := fun h ↦ hball hz
        ⟨⟨j, h.symm⟩, fun h' ↦ (Finset.mem_erase.1 hj).1 (ha (h.symm.trans h'))⟩
      exact contDiffAt_const.mul (((contDiffAt_norm ℝ (sub_ne_zero.2 hne)).comp z
        (contDiffAt_id.sub contDiffAt_const)).log (norm_ne_zero_iff.2 (sub_ne_zero.2 hne)))
    · exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  far := by
    obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ u ∈ ball (0 : ℂ) δ, ∀ i, (1 : ℂ) - a i * u ≠ 0 :=
      Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun i ↦
        ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne
          (show (1 : ℂ) - a i * 0 ≠ 0 by simp)))
    refine ⟨δ, hδ, fun u ↦ ∑ i, w i * Real.log ‖1 - a i * u‖,
      fun u hu ↦ (ContDiffAt.sum fun i _ ↦ ?_).contDiffWithinAt, fun z hz ↦ ?_⟩
    · have hne : 1 - a i * u ≠ 0 := hball u hu i
      exact contDiffAt_const.mul (((contDiffAt_norm ℝ hne).comp u
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).log
          (norm_ne_zero_iff.2 hne))
    · have hz0 : z ≠ 0 := fun h ↦ by
        rw [h, norm_zero] at hz
        exact absurd hz (inv_pos.2 hδ).le.not_gt
      have hu : z⁻¹ ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, norm_inv]
        exact (inv_lt_comm₀ hδ (norm_pos_iff.2 hz0)).1 hz
      rw [logSum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_add, ← Real.log_mul (norm_ne_zero_iff.2 hz0)
        (norm_ne_zero_iff.2 (hball _ hu i)), ← norm_mul]
      congr 3
      field_simp

/-- The critical points of a sum of logarithms are the zeros of its slope. -/
theorem isCrit_logPotential_iff {a : Fin n → ℂ} {w : Fin n → ℝ} {ha hw htot} {z : ℂ} :
    (logPotential a w ha hw htot).IsCrit z ↔ z ∉ range a ∧ logSumSlope a w z = 0 := by
  refine and_congr_right fun hz' ↦ ?_
  have hz : z ∉ range a := hz'
  show fderiv ℝ (logSum a w) z = 0 ↔ _
  rw [(hasFDerivAt_logSum hz).fderiv]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h I
  simp at h1 h2
  exact Complex.ext h1 h2

/-- A critical point of a sum of logarithms where the derivative of the slope does not vanish is
non-degenerate and neither a local maximum nor a local minimum. -/
theorem logSum_saddle {a : Fin n → ℂ} {w : Fin n → ℝ} {z : ℂ} (hz : z ∉ range a)
    (h0 : logSumSlope a w z = 0) {G : ℂ} (hG : HasDerivAt (logSumSlope a w) G z) (hG0 : G ≠ 0) :
    (∀ u, (∀ v, fderiv ℝ (fderiv ℝ (logSum a w)) z u v = 0) → u = 0) ∧
      ¬ IsLocalMax (logSum a w) z ∧ ¬ IsLocalMin (logSum a w) z := by
  have hd : fderiv ℝ (logSum a w) z = 0 := by
    rw [(hasFDerivAt_logSum hz).fderiv, h0]; simp
  have h2 : ContDiffAt ℝ 2 (logSum a w) z :=
    (contDiffAt_logSum hz).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq G⁻¹ zero_lt_two
  refine ⟨fun u hu ↦ ?_, not_isLocalMax_of_hessian_pos (v := v) h2 hd ?_,
    not_isLocalMin_of_hessian_neg (v := I * v) h2 hd ?_⟩
  · have h1 := hu 1
    have h2 := hu I
    simp only [fderiv_fderiv_logSum hz hG, mul_one, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_sub, neg_eq_zero] at h1 h2
    refine (mul_eq_zero.1 (Complex.ext (z := G * u) (w := 0) ?_ ?_)).resolve_left hG0
    · simpa using h1
    · simpa using h2
  · rw [fderiv_fderiv_logSum hz hG, mul_assoc, ← sq, hv, mul_inv_cancel₀ hG0]
    norm_num
  · rw [fderiv_fderiv_logSum hz hG, show G * (I * v) * (I * v) = I * I * (G * v ^ 2) by ring, hv,
      mul_inv_cancel₀ hG0, Complex.I_mul_I]
    norm_num

/-! ### Two critical points -/

/-- Holes of any given smallness about given distinct points in an arbitrarily big disc. -/
theorem exists_holedDisc {a : Fin n → ℂ} (ha : Function.Injective a) {r : ℝ} (hr : 0 < r) :
    ∃ D : HoledDisc n, D.centre = a ∧ D.radius < r ∧ 1 / r < D.outer := by
  have hev : ∀ᶠ x : ℝ in 𝓝 0, x < r ∧ ∀ i j, i ≠ j → 4 * x ≤ ‖a i - a j‖ := by
    refine (gt_mem_nhds hr).and (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_)
    rcases eq_or_ne i j with hij | hij
    · exact .of_forall fun x hne ↦ absurd hij hne
    · have hpos : 0 < ‖a i - a j‖ := norm_pos_iff.2 (sub_ne_zero.2 (ha.ne hij))
      exact ((continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds (show (4 : ℝ) * 0 < _ by simpa using hpos))).mono fun x hx _ ↦ hx.le
  obtain ⟨x, ⟨hxr, hsep⟩, hx⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨⟨a, x, 1 / r + 1 + ∑ i, 2 * (‖a i‖ + 2 * x), hx, ?_, hsep, fun i ↦ ?_⟩, rfl, hxr, ?_⟩
  · have : 0 ≤ ∑ i, 2 * (‖a i‖ + 2 * x) := Finset.sum_nonneg fun i _ ↦ by
      nlinarith [norm_nonneg (a i), show (0 : ℝ) < x from hx]
    positivity
  · have h := Finset.single_le_sum (f := fun j ↦ 2 * (‖a j‖ + 2 * x))
      (fun j _ ↦ by nlinarith [norm_nonneg (a j), show (0 : ℝ) < x from hx]) (Finset.mem_univ i)
    have : 0 < 1 / r := by positivity
    linarith
  · have : 0 ≤ ∑ i, 2 * (‖a i‖ + 2 * x) := Finset.sum_nonneg fun i _ ↦ by
      nlinarith [norm_nonneg (a i), show (0 : ℝ) < x from hx]
    linarith

namespace Potential

variable {p q : ℕ} (P : Potential n)

/-- A point of the disc less the holes as a point of the bordism. -/
def point {D : HoledDisc n} {c : Fin p → Option (Fin n)} {d : Fin q → Option (Fin n)}
    {h : Function.Bijective (Sum.elim c d)} (z : ℂ) (hz : z ∈ D.carrier) :
    (D.bordism c d h).carrier :=
  (⟨z, hz⟩ : (D.domain (HoledDisc.boundary c d h)).Surface)

/-- A potential with two critical points gives on small holes in big discs an adapted Morse
function with two critical points on either side of a regular value, with the extrema only where
the potential has them. -/
theorem exists_two_point_function {z₁ z₂ : ℂ} {t₀ lo hi : ℝ}
    (hcrit : ∀ z, P.IsCrit z ↔ z = z₁ ∨ z = z₂)
    (h₁ : P.toFun z₁ < t₀) (h₂ : t₀ < P.toFun z₂) (hlo : lo < P.toFun z₁) (hhi : P.toFun z₂ < hi)
    (hnd : ∀ z, P.IsCrit z → ∀ u, (∀ v, fderiv ℝ (fderiv ℝ P.toFun) z u v = 0) → u = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₁ > 0, ∀ D : HoledDisc n, D.centre = P.centre → D.radius < r₁ → 1 / r₁ < D.outer →
      ∀ (c : Fin p → Option (Fin n)) (d : Fin q → Option (Fin n))
        (h : Function.Bijective (Sum.elim c d)),
        (∀ i, 0 < P.side (c i)) → (∀ j, P.side (d j) < 0) →
        ∃ (f : (D.bordism c d h).carrier → ℝ) (α β : ℝ), 0 < α ∧
          IsAdaptedMorseFunction (collarModel 1) f (D.bordism c d h).inBoundary
            (D.bordism c d h).outBoundary ∧
          α * t₀ + β ∈ Ioo (0 : ℝ) 1 ∧
          (∀ x, IsCriticalPoint (collarModel 1) f x → f x ≠ α * t₀ + β) ∧
          (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f x} = {x₁, x₂} ∧
            f x₁ < α * t₀ + β ∧ α * t₀ + β < f x₂) ∧
          (∀ x, IsCriticalPoint (collarModel 1) f x →
            P.IsCrit ((D.domain (HoledDisc.boundary c d h)).val x) ∧
            (IsLocalMax f x →
              IsLocalMax P.toFun ((D.domain (HoledDisc.boundary c d h)).val x)) ∧
            (IsLocalMin f x →
              IsLocalMin P.toFun ((D.domain (HoledDisc.boundary c d h)).val x))) ∧
          ∀ x, f x = α * P.toFun ((D.domain (HoledDisc.boundary c d h)).val x) + β ∨
            ∃ e, (e.elim (1 < ε * ‖(D.domain (HoledDisc.boundary c d h)).val x‖)
              fun i ↦ ‖(D.domain (HoledDisc.boundary c d h)).val x - P.centre i‖ < ε) ∧
              (0 < P.side e ∧ f x < α * lo + β ∨ P.side e < 0 ∧ α * hi + β < f x) := by
  have hC : {z | P.IsCrit z} = {z₁, z₂} := Set.ext fun z ↦ hcrit z
  have hfin : {z | P.IsCrit z}.Finite := by rw [hC]; exact toFinite _
  obtain ⟨ε', hε', hε'ε, hcore⟩ : ∃ ε' > (0 : ℝ), ε' ≤ ε ∧ ∀ z, P.IsCrit z →
      (∀ i, ε' < ‖z - P.centre i‖) ∧ ε' * ‖z‖ < 1 := by
    have hev : ∀ᶠ x : ℝ in 𝓝 0, x ≤ ε ∧ ∀ z ∈ {z | P.IsCrit z},
        (∀ i, x < ‖z - P.centre i‖) ∧ x * ‖z‖ < 1 := by
      refine (ge_mem_nhds hε).and (hfin.eventually_all.2 fun z hz ↦
        (eventually_all.2 fun i ↦ gt_mem_nhds
          (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hz.1 ⟨i, h.symm⟩))).and
        ((continuous_id.mul continuous_const).continuousAt.eventually
          (gt_mem_nhds (show (0 : ℝ) * ‖z‖ < 1 by simp))))
    obtain ⟨x, ⟨hxε, hx⟩, hx0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨x, hx0, hxε, hx⟩
  have hinj : InjOn P.toFun {z | P.IsCrit z} := by
    rw [hC]
    rintro x (rfl | rfl) y (rfl | rfl) he
    exacts [rfl, absurd he (h₁.trans h₂).ne, absurd he (h₁.trans h₂).ne', rfl]
  obtain ⟨r₁, hr₁, key⟩ := P.exists_function (p := p) (q := q) hε' hfin
    (fun z hz ↦ ⟨fun i ↦ ((hcore z hz).1 i).le, (hcore z hz).2.le⟩) (lo := lo) (hi := hi)
    (by linarith)
    (fun z hz ↦ by rcases (hcrit z).1 hz with rfl | rfl <;> constructor <;> linarith) hinj hnd
  refine ⟨r₁, hr₁, fun D hD hr hR c d h hc hd ↦ ?_⟩
  obtain ⟨f, α, β, hα, hf, hfc, hin, haff, hzone⟩ := key D hD hr hR c d h hc hd
  set Ω := D.domain (HoledDisc.boundary c d h)
  have hmem : ∀ z, P.IsCrit z → z ∈ D.carrier := fun z hz ↦
    ⟨fun i ↦ ((hin z hz).1 i).le, (hin z hz).2.le⟩
  set x₁ : (D.bordism c d h).carrier := point z₁ (hmem _ ((hcrit _).2 (.inl rfl)))
  set x₂ : (D.bordism c d h).carrier := point z₂ (hmem _ ((hcrit _).2 (.inr rfl)))
  have hval : ∀ x, IsCriticalPoint (collarModel 1) f x → f x = α * P.toFun (Ω.val x) + β :=
    fun x hx ↦ haff x (fun i ↦ ((hcore _ ((hfc x).1 hx)).1 i).le) (hcore _ ((hfc x).1 hx)).2.le
  have hx₁ : IsCriticalPoint (collarModel 1) f x₁ := (hfc x₁).2 ((hcrit _).2 (.inl rfl))
  have hx₂ : IsCriticalPoint (collarModel 1) f x₂ := (hfc x₂).2 ((hcrit _).2 (.inr rfl))
  have hv₁ : f x₁ < α * t₀ + β := by rw [hval _ hx₁]; gcongr; exact h₁
  have hv₂ : α * t₀ + β < f x₂ := by rw [hval _ hx₂]; gcongr; exact h₂
  refine ⟨f, α, β, hα, hf, ⟨(hf.mem_Icc x₁).1.trans_lt hv₁, hv₂.trans_le (hf.mem_Icc x₂).2⟩,
    fun x hx ↦ ?_, ⟨x₁, x₂, ?_, hv₁, hv₂⟩, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rcases (hcrit _).1 ((hfc x).1 hx) with e | e <;> rw [hval x hx, e]
    · exact (by gcongr : α * P.toFun z₁ + β < α * t₀ + β).ne
    · exact (by gcongr : α * t₀ + β < α * P.toFun z₂ + β).ne'
  · ext x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rcases (hcrit _).1 ((hfc x).1 hx) with e | e
      exacts [.inl (Ω.val_injective e), .inr (Ω.val_injective e)]
    · rintro (rfl | rfl) <;> assumption
  · have hP := (hfc x).1 hx
    have hnz : x ∉ Ω.collar '' {y | y.2 = 0} := fun he ↦
      ((D.carrier_diff _).symm.subset (hin _ hP)).2 (Ω.val_mem_image_zero_iff.2 he)
    have hmap : map Ω.val (𝓝 x) = 𝓝 (Ω.val x) := by
      obtain ⟨e, he, heq⟩ := Ω.isLocalDiffeomorphAt_val hnz
      rw [heq he]
      show map Ω.val (𝓝 x) = 𝓝 (e.toOpenPartialHomeomorph x)
      rw [← e.toOpenPartialHomeomorph.map_nhds_eq he]
      exact Filter.map_congr
        (Filter.eventually_of_mem (e.open_source.mem_nhds he) fun y hy ↦ heq hy)
    have haff' : ∀ᶠ y in 𝓝 x, f y = α * P.toFun (Ω.val y) + β := by
      have h1 : ∀ i, ∀ᶠ y in 𝓝 x, ε' < ‖Ω.val y - P.centre i‖ := fun i ↦
        (continuous_norm.comp
          ((continuous_sub_right _).comp Ω.continuous_val)).continuousAt.eventually
          (lt_mem_nhds ((hcore _ hP).1 i))
      have h2 : ∀ᶠ y in 𝓝 x, ε' * ‖Ω.val y‖ < 1 :=
        (continuous_const.mul (continuous_norm.comp Ω.continuous_val)).continuousAt.eventually
          (gt_mem_nhds (hcore _ hP).2)
      filter_upwards [eventually_all.2 h1, h2] with y hy hy'
      exact haff y (fun i ↦ (hy i).le) hy'.le
    refine ⟨hP, fun hmax ↦ ?_, fun hmin ↦ ?_⟩
    · show ∀ᶠ z in 𝓝 (Ω.val x), P.toFun z ≤ P.toFun (Ω.val x)
      rw [← hmap, Filter.eventually_map]
      filter_upwards [hmax, haff'] with y (hy : f y ≤ f x) hy'
      rw [hy', hval x hx] at hy
      exact le_of_mul_le_mul_left (by linarith) hα
    · show ∀ᶠ z in 𝓝 (Ω.val x), P.toFun (Ω.val x) ≤ P.toFun z
      rw [← hmap, Filter.eventually_map]
      filter_upwards [hmin, haff'] with y (hy : f x ≤ f y) hy'
      rw [hy', hval x hx] at hy
      exact le_of_mul_le_mul_left (by linarith) hα
  · refine (hzone x).imp_right ?_
    rintro ⟨e, he, hv⟩
    refine ⟨e, ?_, hv⟩
    rcases e with _ | i
    · exact (show 1 < ε' * _ from he).trans_le (mul_le_mul_of_nonneg_right hε'ε (norm_nonneg _))
    · exact (show _ < ε' from he).trans_le hε'ε

end Potential

end Canon.Manifold
