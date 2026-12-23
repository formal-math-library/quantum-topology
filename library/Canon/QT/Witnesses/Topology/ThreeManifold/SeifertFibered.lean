import Canon.Topology.ThreeManifold.SeifertFibered
import Canon.Topology.ThreeManifold.SeifertFibered.Sanity
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Log



open Set Topology Filter TopologicalSpace

namespace QT.Witnesses.Topology.ThreeManifold.SeifertFibered


section LocalModel

variable (q : ℕ)

noncomputable def rootBranch (b w : ℂ) : ℂ :=
  Complex.exp (Complex.log b / q) * Complex.exp (Complex.log (w / b) / q)

theorem rootBranch_ne_zero (b w : ℂ) : rootBranch q b w ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem rootBranch_pow (hq : q ≠ 0) {b w : ℂ} (hb : b ≠ 0) (hw : w ≠ 0) :
    rootBranch q b w ^ q = w := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  rw [rootBranch, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ hq', mul_div_cancel₀ _ hq', Complex.exp_log hb,
    Complex.exp_log (div_ne_zero hw hb), mul_div_cancel₀ _ hb]

theorem ne_zero_of_mem_ball {b w : ℂ} (hw : w ∈ Metric.ball b ‖b‖) : w ≠ 0 := by
  rintro rfl
  rw [Metric.mem_ball, dist_zero_left] at hw
  exact lt_irrefl _ hw

theorem div_mem_slitPlane {b w : ℂ} (hb : b ≠ 0) (hw : w ∈ Metric.ball b ‖b‖) :
    w / b ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have h1 : ‖w / b - 1‖ < 1 := by
    rw [div_sub_one hb, norm_div, div_lt_one hb', ← dist_eq_norm]
    exact hw
  have h2 := Complex.abs_re_le_norm (w / b - 1)
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith [(abs_le.1 h2).1]

theorem continuousOn_rootBranch {b : ℂ} (hb : b ≠ 0) :
    ContinuousOn (rootBranch q b) (Metric.ball b ‖b‖) := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp ?_)
  exact ((continuousAt_id.div_const b).clog (div_mem_slitPlane hb hw)).div_const _

end LocalModel

section LocalModel

variable (p : ℤ) (q : ℕ)

theorem continuous_circle_coe : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val

theorem continuous_localModel : Continuous (SeifertFibration.localModel p q) := by
  have h : Continuous fun x : ℂ × Circle => x.2 ^ (-p) :=
    (continuous_snd : Continuous (Prod.snd : ℂ × Circle → Circle)).zpow (-p)
  exact (continuous_fst.pow q).mul (continuous_circle_coe.comp h)

theorem localModel_apply (z : ℂ) (u : Circle) :
    SeifertFibration.localModel p q (z, u) = z ^ q * (u : ℂ) ^ (-p) := by
  rw [SeifertFibration.localModel, Circle.coe_zpow]

theorem localModel_apply' (x : ℂ × Circle) :
    SeifertFibration.localModel p q x = x.1 ^ q * (x.2 : ℂ) ^ (-p) :=
  localModel_apply p q x.1 x.2

theorem norm_localModel (x : ℂ × Circle) : ‖SeifertFibration.localModel p q x‖ = ‖x.1‖ ^ q := by
  rw [SeifertFibration.localModel, norm_mul, norm_pow, Circle.norm_coe, mul_one]

end LocalModel

theorem bezout_zpow {G : Type*} [CommGroup G] {r u : G} {a c p q : ℤ} (h : a * p + c * q = 1)
    (hr : r ^ q = u ^ p) : (r ^ a * u ^ c) ^ p = r ∧ (r ^ a * u ^ c) ^ q = u := by
  constructor
  · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm c p, zpow_mul u p c, ← hr, ← zpow_mul,
      ← zpow_add, mul_comm q c, h, zpow_one]
  · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a q, zpow_mul r q a, hr, ← zpow_mul,
      ← zpow_add, mul_comm p a, h, zpow_one]

section Trivialisation

variable (p : ℤ) (q : ℕ) (b : ℂ)

abbrev Over : Set (ℂ × Circle) := SeifertFibration.localModel p q ⁻¹' Metric.ball b ‖b‖

variable {p q b}

theorem norm_div_rootBranch (hq : q ≠ 0) (hb : b ≠ 0) (x : Over p q b) :
    ‖(x : ℂ × Circle).1 / rootBranch q b (SeifertFibration.localModel p q x)‖ = 1 := by
  have h1 := rootBranch_pow q hq hb (ne_zero_of_mem_ball x.2)
  have h2 : ‖(x : ℂ × Circle).1‖ = ‖rootBranch q b (SeifertFibration.localModel p q x)‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hq).1 ?_
    rw [← norm_localModel p q (x : ℂ × Circle)]
    conv_rhs => rw [← norm_pow, h1]
  rw [norm_div, h2, div_self (norm_ne_zero_iff.2 (rootBranch_ne_zero q b _))]

noncomputable def ratio (hq : q ≠ 0) (hb : b ≠ 0) (x : Over p q b) : Circle :=
  ⟨(x : ℂ × Circle).1 / rootBranch q b (SeifertFibration.localModel p q x),
    mem_sphere_zero_iff_norm.2 (norm_div_rootBranch hq hb x)⟩

theorem coe_ratio (hq : q ≠ 0) (hb : b ≠ 0) (x : Over p q b) :
    (ratio hq hb x : ℂ) = (x : ℂ × Circle).1 / rootBranch q b (SeifertFibration.localModel p q x) :=
  rfl

theorem ratio_zpow (hq : q ≠ 0) (hb : b ≠ 0) (x : Over p q b) :
    ratio hq hb x ^ (q : ℤ) = (x : ℂ × Circle).2 ^ p := by
  have hw := ne_zero_of_mem_ball x.2
  have hz : (x : ℂ × Circle).1 ≠ 0 := by
    intro h0
    apply hw
    show SeifertFibration.localModel p q x = 0
    rw [localModel_apply', h0, zero_pow hq, zero_mul]
  apply Circle.coe_injective
  rw [Circle.coe_zpow, Circle.coe_zpow, coe_ratio, zpow_natCast, div_pow,
    rootBranch_pow q hq hb hw, localModel_apply', zpow_neg, ← div_eq_mul_inv,
    div_div_cancel₀ (pow_ne_zero _ hz)]

theorem localModel_section (hq : q ≠ 0) (hb : b ≠ 0) {w : ℂ} (hw : w ≠ 0) (t : Circle) :
    SeifertFibration.localModel p q (rootBranch q b w * ((t ^ p : Circle) : ℂ), t ^ q) = w := by
  have h : ((t ^ p) ^ q * (t ^ q) ^ (-p) : Circle) = 1 := by group
  have h' := congrArg ((↑) : Circle → ℂ) h
  push_cast at h'
  rw [localModel_apply]
  push_cast
  rw [mul_pow, rootBranch_pow q hq hb hw, mul_assoc, h', mul_one]

theorem ratio_section (hq : q ≠ 0) (hb : b ≠ 0) {w : ℂ} (hw : w ∈ Metric.ball b ‖b‖) (t : Circle)
    (hx : ((rootBranch q b w * ((t ^ p : Circle) : ℂ), t ^ q) : ℂ × Circle) ∈ Over p q b) :
    ratio hq hb ⟨_, hx⟩ = t ^ p := by
  apply Circle.coe_injective
  rw [coe_ratio]
  show (rootBranch q b w * ((t ^ p : Circle) : ℂ)) / rootBranch q b
    (SeifertFibration.localModel p q (rootBranch q b w * ((t ^ p : Circle) : ℂ), t ^ q)) = _
  rw [localModel_section hq hb (ne_zero_of_mem_ball hw) t,
    mul_div_cancel_left₀ _ (rootBranch_ne_zero q b w)]

noncomputable def trivialisation (hq : q ≠ 0) (hb : b ≠ 0) {a c : ℤ} (h : a * p + c * q = 1) :
    Over p q b ≃ₜ Metric.ball b ‖b‖ × Circle where
  toFun x := (⟨SeifertFibration.localModel p q x, x.2⟩,
    ratio hq hb x ^ a * (x : ℂ × Circle).2 ^ c)
  invFun y := ⟨(rootBranch q b y.1 * ((y.2 ^ p : Circle) : ℂ), y.2 ^ q), by
    show SeifertFibration.localModel p q _ ∈ Metric.ball b ‖b‖
    rw [localModel_section hq hb (ne_zero_of_mem_ball y.1.2)]
    exact y.1.2⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := bezout_zpow h (ratio_zpow hq hb x)
    rw [zpow_natCast] at h2
    apply Subtype.ext
    refine Prod.ext ?_ h2
    show rootBranch q b _ * ((_ ^ p : Circle) : ℂ) = _
    rw [h1, coe_ratio, mul_div_cancel₀ _ (rootBranch_ne_zero q b _)]
  right_inv y := by
    obtain ⟨⟨w, hw⟩, t⟩ := y
    refine Prod.ext (Subtype.ext (localModel_section hq hb (ne_zero_of_mem_ball hw) t)) ?_
    show ratio hq hb ⟨_, _⟩ ^ a * (t ^ q) ^ c = t
    rw [ratio_section hq hb hw t, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
      mul_comm p a, mul_comm (q : ℤ) c, h, zpow_one]
  continuous_toFun := by
    have hw : Continuous fun x : Over p q b => SeifertFibration.localModel p q x :=
      (continuous_localModel p q).comp continuous_subtype_val
    have hz0 : Continuous fun x : Over p q b =>
        rootBranch q b (SeifertFibration.localModel p q x) :=
      (continuousOn_rootBranch q hb).comp_continuous hw fun x => x.2
    have hr : Continuous (ratio hq hb) :=
      Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).div hz0
        fun x => rootBranch_ne_zero q b _) _
    have hu : Continuous fun x : Over p q b => (x : ℂ × Circle).2 :=
      continuous_snd.comp continuous_subtype_val
    exact (hw.subtype_mk _).prodMk ((hr.zpow a).mul (hu.zpow c))
  continuous_invFun := by
    have hz0 : Continuous fun y : Metric.ball b ‖b‖ × Circle => rootBranch q b y.1 :=
      (continuousOn_rootBranch q hb).comp_continuous (continuous_subtype_val.comp continuous_fst)
        fun y => y.1.2
    have ht : Continuous fun y : Metric.ball b ‖b‖ × Circle => y.2 := continuous_snd
    exact Continuous.subtype_mk ((hz0.mul (continuous_circle_coe.comp (ht.zpow p))).prodMk
      (ht.pow q)) _

end Trivialisation

noncomputable def ballHomeomorph (c : ℂ) {r : ℝ} (hr : 0 < r) : Metric.ball c r ≃ₜ ℂ :=
  ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (E := ℂ) c hr).symm).trans
    (OpenPartialHomeomorph.univBall (E := ℂ) c r).toHomeomorphSourceTarget.symm).trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (E := ℂ) c r)).trans
      (Homeomorph.Set.univ ℂ))

theorem ballHomeomorph_center (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ballHomeomorph c hr ⟨c, Metric.mem_ball_self hr⟩ = 0 :=
  OpenPartialHomeomorph.univBall_symm_apply_center c r

noncomputable def localModelFibration (p : ℤ) (q : ℕ) (hq : q ≠ 0) (hpq : IsCoprime p (q : ℤ)) :
    SeifertFibration (ℂ × Circle) ℂ where
  proj := ⟨SeifertFibration.localModel p q, continuous_localModel p q⟩
  surjective w := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (Nat.pos_of_ne_zero hq)
    exact ⟨(z, 1), by simp [SeifertFibration.localModel, hz]⟩
  multiplicity w := if w = 0 then q else 1
  finite_singular := (Set.finite_singleton (0 : ℂ)).subset fun w hw => by
    by_contra h
    exact hw (if_neg h)
  exists_localModel w := by
    by_cases hw : w = 0
    · subst hw
      refine ⟨univ, isOpen_univ, mem_univ 0, p, by rw [if_pos rfl]; exact hpq,
        (Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ _),
        Homeomorph.Set.univ ℂ, rfl, fun x => ?_⟩
      rw [if_pos rfl]
      rfl
    · obtain ⟨a, c, h⟩ := hpq
      have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
      refine ⟨Metric.ball w ‖w‖, Metric.isOpen_ball, Metric.mem_ball_self hr, 0,
        by rw [if_neg hw, Nat.cast_one]; exact isCoprime_one_right,
        (trivialisation hq hw h).trans ((ballHomeomorph w hr).prodCongr (Homeomorph.refl _)),
        ballHomeomorph w hr, ballHomeomorph_center w hr, fun x => ?_⟩
      rw [if_neg hw, SeifertFibration.localModel]
      simp only [pow_one, neg_zero, zpow_zero, Circle.coe_one, mul_one]
      rfl

noncomputable def exceptionalFibration : SeifertFibration (ℂ × Circle) ℂ :=
  localModelFibration 1 2 two_ne_zero isCoprime_one_left

theorem exceptionalFibration_multiplicity (w : ℂ) :
    exceptionalFibration.multiplicity w = if w = 0 then 2 else 1 := rfl

end QT.Witnesses.Topology.ThreeManifold.SeifertFibered
