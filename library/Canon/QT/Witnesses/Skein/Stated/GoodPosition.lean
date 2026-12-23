import Canon.Skein.Stated.GoodPosition
import Canon.Skein.Stated.GoodPosition.Sanity
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere


noncomputable section
open Set unitInterval Topology
open scoped Manifold

namespace QT.Witnesses.Skein.Stated.GoodPosition

namespace UnknotCover

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

def vec (z w : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[z.re, z.im, w.re, w.im]

def zc (v : EuclideanSpace ℝ (Fin 4)) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

def wc (v : EuclideanSpace ℝ (Fin 4)) : ℂ := (v 2 : ℂ) + (v 3 : ℂ) * Complex.I

@[simp] lemma zc_vec (z w : ℂ) : zc (vec z w) = z := by
  apply Complex.ext <;> simp [zc, vec]

@[simp] lemma wc_vec (z w : ℂ) : wc (vec z w) = w := by
  apply Complex.ext <;> simp [wc, vec]

lemma vec_zc_wc (v : EuclideanSpace ℝ (Fin 4)) : vec (zc v) (wc v) = v := by
  ext i; fin_cases i <;> simp [vec, zc, wc]

lemma continuous_zc : Continuous zc := by unfold zc; fun_prop
lemma continuous_wc : Continuous wc := by unfold wc; fun_prop
lemma continuous_vec : Continuous fun x : ℂ × ℂ => vec x.1 x.2 := by unfold vec; fun_prop

lemma norm_vec_sq (z w : ℂ) : ‖vec z w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [vec]; ring

lemma vec_sub (z w a b : ℂ) : vec z w - vec a b = vec (z - a) (w - b) := by
  ext i; fin_cases i <;> simp [vec]

lemma norm_sq_add (y : 𝕊³) : ‖zc y‖ ^ 2 + ‖wc y‖ ^ 2 = 1 := by
  rw [← norm_vec_sq, vec_zc_wc, mem_sphere_zero_iff_norm.1 y.2, one_pow]

def mkS (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) : 𝕊³ :=
  ⟨vec z w, by
    rw [mem_sphere_zero_iff_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [norm_vec_sq, h])⟩

@[simp] lemma zc_mkS (z w : ℂ) (h) : zc (mkS z w h) = z := zc_vec z w
@[simp] lemma wc_mkS (z w : ℂ) (h) : wc (mkS z w h) = w := wc_vec z w

lemma S3_ext {x y : 𝕊³} (h1 : zc x = zc y) (h2 : wc x = wc y) : x = y := by
  apply Subtype.ext
  rw [← vec_zc_wc (x : EuclideanSpace ℝ (Fin 4)), ← vec_zc_wc (y : EuclideanSpace ℝ (Fin 4)),
    h1, h2]


variable (n : ℕ)

def wpow (w : ℂ) : ℂ := w ^ n / ((‖w‖ ^ (n - 1) : ℝ) : ℂ)

variable {n}

lemma norm_wpow [NeZero n] (w : ℂ) : ‖wpow n w‖ = ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [wpow, NeZero.ne n]
  · have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    rw [wpow, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero (NeZero.ne n))
    rw [Nat.add_sub_cancel, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ hw')]

lemma wpow_eq_zero_iff [NeZero n] {w : ℂ} : wpow n w = 0 ↔ w = 0 := by
  rw [← norm_eq_zero, norm_wpow, norm_eq_zero]

lemma continuous_wpow [NeZero n] : Continuous (wpow n) := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · rw [ContinuousAt, show wpow n 0 = 0 from wpow_eq_zero_iff.2 rfl,
      tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_wpow]
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · have hw' : ((‖w‖ ^ (n - 1) : ℝ) : ℂ) ≠ 0 := by
      have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      exact_mod_cast pow_ne_zero _ this
    unfold wpow
    exact ((continuous_pow n).continuousAt).div (by fun_prop) hw'



variable (n) in
def pmap [NeZero n] (y : 𝕊³) : 𝕊³ :=
  mkS (zc y) (wpow n (wc y)) (by rw [norm_wpow]; exact norm_sq_add y)

lemma continuous_pmap [NeZero n] : Continuous (pmap n) :=
  (continuous_vec.comp (continuous_zc.comp continuous_subtype_val |>.prodMk
    (continuous_wpow.comp (continuous_wc.comp continuous_subtype_val)))).subtype_mk _

def circ (z : Circle) : 𝕊³ := mkS z 0 (by rw [Circle.norm_coe]; simp)

def unknot : Set 𝕊³ := range circ

lemma mem_unknot_iff {y : 𝕊³} : y ∈ unknot ↔ wc y = 0 := by
  constructor
  · rintro ⟨z, rfl⟩; simp [circ]
  · intro h
    have h1 : ‖zc y‖ = 1 := by
      have := norm_sq_add y
      rw [h, norm_zero] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using this)
    refine ⟨⟨zc y, by simpa [Submonoid.unitSphere] using h1⟩, S3_ext ?_ ?_⟩
    · simp [circ]
    · simp [circ, h]

lemma preimage_unknot [NeZero n] : pmap n ⁻¹' unknot = unknot := by
  ext y; simp [mem_unknot_iff, pmap, wpow_eq_zero_iff]

lemma preimage_unknot_compl [NeZero n] : pmap n ⁻¹' unknotᶜ = unknotᶜ := by
  rw [preimage_compl, preimage_unknot]

lemma isClassicalKnot_unknot : IsClassicalKnot unknot := by
  refine ⟨circ, ?_, rfl⟩
  have hc : Continuous circ := (continuous_vec.comp
    ((continuous_subtype_val (p := (· ∈ Submonoid.unitSphere ℂ))).prodMk
    continuous_const)).subtype_mk _
  refine (hc.isClosedEmbedding fun a b h => ?_).isEmbedding
  have := congrArg zc (congrArg Subtype.val h)
  exact Circle.ext (by simpa [circ] using this)


def rho (u : ℂ) : ℝ := √(1 - ‖u‖ ^ 2)

lemma rho_sq {u : ℂ} (hu : ‖u‖ ≤ 1) : rho u ^ 2 = 1 - ‖u‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg u])

lemma rho_pos {u : ℂ} (hu : ‖u‖ < 1) : 0 < rho u :=
  Real.sqrt_pos.2 (by nlinarith [norm_nonneg u])

def Gm (x : Metric.ball (0 : ℂ) 1 × Circle) : 𝕊³ :=
  mkS x.1 ((rho x.1 : ℂ) * x.2) (by
    have hu : ‖(x.1 : ℂ)‖ < 1 := mem_ball_zero_iff.1 x.1.2
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      rho_sq hu.le]
    ring)

lemma wc_Gm_ne (x : Metric.ball (0 : ℂ) 1 × Circle) : wc (Gm x) ≠ 0 := by
  simp only [Gm, wc_mkS, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, Circle.coe_ne_zero, or_false]
  exact (rho_pos (mem_ball_zero_iff.1 x.1.2)).ne'

lemma continuous_Gm : Continuous Gm := by
  refine continuous_induced_rng.2 ?_
  show Continuous fun x : Metric.ball (0 : ℂ) 1 × Circle =>
    vec (x.1 : ℂ) ((rho x.1 : ℂ) * x.2)
  refine continuous_vec.comp ((continuous_subtype_val.comp continuous_fst).prodMk ?_)
  unfold rho
  fun_prop

def unit (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / ‖w‖, by
    simp [Submonoid.unitSphere, norm_ne_zero_iff.2 hw]⟩

def Gh : Metric.ball (0 : ℂ) 1 × Circle ≃ₜ (unknotᶜ : Set 𝕊³) where
  toFun x := ⟨Gm x, fun h => wc_Gm_ne x (mem_unknot_iff.1 h)⟩
  invFun y := (⟨zc y, by
      have h := norm_sq_add y.1
      have hw : wc y.1 ≠ 0 := fun h' => y.2 (mem_unknot_iff.2 h')
      have : 0 < ‖wc y.1‖ := norm_pos_iff.2 hw
      rw [mem_ball_zero_iff]; nlinarith [norm_nonneg (zc y.1)]⟩,
    unit (wc y) fun h' => y.2 (mem_unknot_iff.2 h'))
  left_inv x := by
    have hu : ‖(x.1 : ℂ)‖ < 1 := mem_ball_zero_iff.1 x.1.2
    ext
    · simp [Gm]
    · simp only [Gm, wc_mkS, unit]
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (rho_pos hu)]
      field_simp [(rho_pos hu).ne']
  right_inv y := by
    have hw : wc y.1 ≠ 0 := fun h' => y.2 (mem_unknot_iff.2 h')
    apply Subtype.ext
    apply S3_ext
    · simp [Gm]
    · simp only [Gm, wc_mkS, unit]
      have h := norm_sq_add y.1
      have hr : rho (zc y.1) = ‖wc y.1‖ := by
        rw [rho, show 1 - ‖zc y.1‖ ^ 2 = ‖wc y.1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
      rw [hr]
      field_simp [norm_ne_zero_iff.2 hw]
  continuous_toFun := continuous_Gm.subtype_mk _
  continuous_invFun := by
    refine Continuous.prodMk
      ((continuous_zc.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _) ?_
    have hw : ∀ y : (unknotᶜ : Set 𝕊³), wc y.1 ≠ 0 := fun y h' => y.2 (mem_unknot_iff.2 h')
    refine continuous_induced_rng.2 ?_
    show Continuous fun y : (unknotᶜ : Set 𝕊³) => wc y.1 / ((‖wc y.1‖ : ℝ) : ℂ)
    have hc : Continuous fun y : (unknotᶜ : Set 𝕊³) => wc y.1 :=
      continuous_wc.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact hc.div (Complex.continuous_ofReal.comp hc.norm) fun y => by
      simpa using hw y



def q0 : ℂ × ℝ →+ ℂ × AddCircle (2 * Real.pi) :=
  (AddMonoidHom.id ℂ).prodMap (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)))

lemma q0_ker : (q0.ker : Set (ℂ × ℝ)) = AddSubgroup.zmultiples ((0 : ℂ), 2 * Real.pi) := by
  ext ⟨v, t⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  change ((v, (QuotientAddGroup.mk t : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))) = 0) ↔ _
  rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨rfl, k, hk⟩; exact ⟨k, by simp [hk]⟩
  · rintro ⟨k, hk⟩
    simp only [Prod.smul_mk, smul_zero, Prod.mk.injEq] at hk
    exact ⟨hk.1.symm, k, hk.2⟩

lemma isQuotientMap_q0 : IsQuotientMap q0 := by
  refine IsOpenMap.isQuotientMap (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe)
    (continuous_id.prodMap continuous_quot_mk) ?_
  rintro ⟨v, t⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact ⟨(v, s), rfl⟩

lemma isAddQuotientCoveringMap_q0 : IsAddQuotientCoveringMap q0 q0.ker :=
  isQuotientMap_q0.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom (by
    rw [q0_ker]; exact ⟨NormedSpace.discreteTopology_zmultiples _⟩)

def Hh : ℂ × AddCircle (2 * Real.pi) ≃ₜ (unknotᶜ : Set 𝕊³) :=
  (Homeomorph.unitBall.prodCongr AddCircle.homeomorphCircle').trans Gh

def qmap (x : ℂ × ℝ) : (unknotᶜ : Set 𝕊³) := Hh (q0 x)

lemma qmap_apply (x : ℂ × ℝ) : (qmap x : 𝕊³) = Gm (Homeomorph.unitBall x.1, Circle.exp x.2) :=
  rfl

lemma isAddQuotientCoveringMap_qmap : IsAddQuotientCoveringMap qmap q0.ker :=
  isAddQuotientCoveringMap_q0.homeomorph_comp Hh

lemma Circle.exp_natCast_mul' (m : ℕ) (t : ℝ) : Circle.exp (m * t) = Circle.exp t ^ m := by
  apply Circle.ext
  simp [Circle.coe_exp, ← Complex.exp_nat_mul]

lemma pmap_Gm [NeZero n] (u : Metric.ball (0 : ℂ) 1) (ζ : Circle) :
    pmap n (Gm (u, ζ)) = Gm (u, ζ ^ n) := by
  have hu : ‖(u : ℂ)‖ < 1 := mem_ball_zero_iff.1 u.2
  have hr := (rho_pos hu).ne'
  apply S3_ext
  · simp [pmap, Gm]
  · simp only [pmap, Gm, wc_mkS, wpow]
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (rho_pos hu)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero (NeZero.ne n))
    simp only [Nat.add_sub_cancel, Circle.coe_pow]
    have : (rho u : ℂ) ≠ 0 := by exact_mod_cast hr
    field_simp
    push_cast
    ring

variable (n) in
def rmap (x : ℂ × ℝ) : ℂ × ℝ := (x.1, n * x.2)

lemma pmap_qmap [NeZero n] (x : ℂ × ℝ) : pmap n (qmap x) = qmap (rmap n x) := by
  rw [qmap_apply, qmap_apply, pmap_Gm, rmap, Circle.exp_natCast_mul']



lemma continuous_circ : Continuous circ := (continuous_vec.comp
    ((continuous_subtype_val (p := (· ∈ Submonoid.unitSphere ℂ))).prodMk
    continuous_const)).subtype_mk _

lemma isOpen_unknot_compl : IsOpen (unknotᶜ : Set 𝕊³) :=
  (isCompact_range continuous_circ).isClosed.isOpen_compl

lemma surjective_qmap : Function.Surjective qmap :=
  isAddQuotientCoveringMap_qmap.toIsQuotientMap.surjective

lemma range_qmap : range (fun x => (qmap x : 𝕊³)) = unknotᶜ := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩; exact (qmap x).2
  · obtain ⟨x, hx⟩ := surjective_qmap ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

lemma isLocalHomeomorph_Q : IsLocalHomeomorph (fun x => (qmap x : 𝕊³)) :=
  isOpen_unknot_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    isAddQuotientCoveringMap_qmap.isCoveringMap.isLocalHomeomorph

variable (n) in
def rmapH [NeZero n] : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  (Homeomorph.refl ℂ).prodCongr (Homeomorph.mulLeft₀ (n : ℝ) (by exact_mod_cast NeZero.ne n))

lemma isLocalHomeomorphOn_pmap [NeZero n] :
    IsLocalHomeomorphOn (pmap n) (pmap n ⁻¹' unknotᶜ) := by
  have h1 : IsLocalHomeomorphOn (pmap n ∘ fun x => (qmap x : 𝕊³)) univ := by
    have : (pmap n ∘ fun x => (qmap x : 𝕊³)) = (fun x => (qmap x : 𝕊³)) ∘ rmapH n :=
      funext fun x => pmap_qmap x
    rw [this]
    exact (isLocalHomeomorph_Q.comp (rmapH n).isLocalHomeomorph).isLocalHomeomorphOn
  have h2 := h1.of_comp_right isLocalHomeomorph_Q.isLocalHomeomorphOn
  rwa [image_univ, range_qmap, ← preimage_unknot_compl (n := n)] at h2

lemma pow_eq_wpow_mul [NeZero n] (u : ℂ) : u ^ n = wpow n u * ((‖u‖ ^ (n - 1) : ℝ) : ℂ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [wpow, NeZero.ne n]
  · rw [wpow, div_mul_cancel₀]
    exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.2 hu)

lemma finite_fibre [NeZero n] (y : 𝕊³) : (pmap n ⁻¹' {y}).Finite := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set c : ℂ := wc y * ((‖wc y‖ ^ (n - 1) : ℝ) : ℂ)
  have hfin : ((fun x : 𝕊³ => wc x) '' (pmap n ⁻¹' {y})).Finite := by
    refine (Polynomial.nthRoots n c).toFinset.finite_toSet.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, mem_singleton_iff] at hx
    have hw : wpow n (wc x) = wc y := by rw [← hx]; simp [pmap]
    have hnorm : ‖wc x‖ = ‖wc y‖ := by rw [← hw, norm_wpow]
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    rw [pow_eq_wpow_mul, hw, hnorm]
  refine hfin.of_finite_image fun x hx x' hx' h => S3_ext ?_ h
  rw [mem_preimage, mem_singleton_iff] at hx hx'
  have h1 := congrArg zc (congrArg Subtype.val hx)
  have h2 := congrArg zc (congrArg Subtype.val hx')
  simp only [pmap, zc_mkS] at h1 h2
  rw [h1, h2]

lemma isCoveringMapOn_pmap [NeZero n] : IsCoveringMapOn (pmap n) unknotᶜ :=
  continuous_pmap.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => finite_fibre y) isLocalHomeomorphOn_pmap


instance instLocallyConnectedSpaceS3 : LocallyConnectedSpace 𝕊³ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) 𝕊³

lemma range_Gm : range Gm = unknotᶜ := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩; exact fun h => wc_Gm_ne x (mem_unknot_iff.1 h)
  · exact ⟨Gh.symm ⟨y, hy⟩, congrArg Subtype.val (Gh.apply_symm_apply ⟨y, hy⟩)⟩

lemma dist_Gm_sq (u : Metric.ball (0 : ℂ) 1) (ζ : Circle) {y : 𝕊³} (hy : wc y = 0) :
    dist (Gm (u, ζ)) y ^ 2 = 2 - 2 * ((u : ℂ) * (starRingEnd ℂ) (zc y)).re := by
  have hu : ‖(u : ℂ)‖ < 1 := mem_ball_zero_iff.1 u.2
  have h1 := norm_sq_add y
  rw [hy, norm_zero] at h1
  rw [Subtype.dist_eq, dist_eq_norm, ← vec_zc_wc (y : EuclideanSpace ℝ (Fin 4))]
  simp only [Gm, mkS]
  rw [vec_sub, norm_vec_sq, hy, sub_zero, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, rho_sq hu.le, Complex.sq_norm, Complex.normSq_sub,
    ← Complex.sq_norm, ← Complex.sq_norm, zc_vec]
  nlinarith

lemma hasBasis_nhds_unknot [NeZero n] (y : 𝕊³) (hy : y ∈ pmap n ⁻¹' unknot) :
    (𝓝 y).HasBasis
      (fun V : Set 𝕊³ => IsOpen V ∧ y ∈ V ∧ IsConnected (V ∩ pmap n ⁻¹' unknotᶜ)) id := by
  rw [preimage_unknot, mem_unknot_iff] at hy
  set a := zc y
  have ha : ‖a‖ = 1 := by
    have h1 := norm_sq_add y
    rw [hy, norm_zero] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h1)
  have hconn : ∀ ε > 0, IsConnected (Metric.ball y ε ∩ pmap n ⁻¹' unknotᶜ) := by
    intro ε hε
    set c := 1 - ε ^ 2 / 2
    rw [preimage_unknot_compl, ← range_Gm, ← image_preimage_eq_inter_range]
    refine IsConnected.image ?_ _ continuous_Gm.continuousOn
    set S : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {u | c < (u * (starRingEnd ℂ) a).re}
    have hpre : Gm ⁻¹' Metric.ball y ε = (Subtype.val ⁻¹' S) ×ˢ univ := by
      ext ⟨u, ζ⟩
      simp only [mem_preimage, Metric.mem_ball, mem_prod, mem_univ, and_true, S, mem_inter_iff,
        mem_ofPred_eq]
      rw [← sq_lt_sq₀ dist_nonneg hε.le, dist_Gm_sq u ζ hy]
      have hu : ‖(u : ℂ)‖ < 1 := mem_ball_zero_iff.1 u.2
      constructor
      · intro h; exact ⟨u.2, by simp only [c]; linarith⟩
      · rintro ⟨-, h⟩; simp only [c] at h; linarith
    rw [hpre]
    refine IsConnected.prod ?_ isConnected_univ
    have hS : IsConnected S := by
      refine Convex.isConnected ((convex_ball (0 : ℂ) 1).inter ?_) ?_
      · exact convex_halfSpace_gt ⟨fun u v => by simp [add_mul], fun r u => by simp; ring⟩ c
      · set t : ℝ := (max c 0 + 1) / 2
        have hc1 : c < 1 := by simp only [c]; nlinarith
        refine ⟨(t : ℂ) * a, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_lt]
          constructor <;> simp only [t] <;> cases max_cases c 0 <;> linarith
        · show c < ((t : ℂ) * a * (starRingEnd ℂ) a).re
          rw [mul_assoc, Complex.mul_conj, ← Complex.sq_norm, ha]
          simp only [one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_re, t]
          cases max_cases c 0 <;> linarith
    obtain ⟨u, hu⟩ := hS.nonempty
    refine ⟨⟨⟨u, hu.1⟩, hu⟩, ?_⟩
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (fun u hu => hu.1)]
    exact hS.isPreconnected
  refine Metric.nhds_basis_ball.to_hasBasis
    (fun ε hε => ⟨Metric.ball y ε, ⟨Metric.isOpen_ball, Metric.mem_ball_self hε, hconn ε hε⟩,
      subset_rfl⟩) ?_
  rintro V ⟨hV, hyV, -⟩
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hV y hyV
  exact ⟨ε, hε, h⟩


lemma pmap_two_of_wc_eq_zero {y : 𝕊³} (hy : wc y = 0) : pmap 2 y = y :=
  S3_ext (by simp [pmap]) (by simp [pmap, hy, wpow])

lemma pmap_two_eq_iff (y x : 𝕊³) : pmap 2 y = x ↔ zc y = zc x ∧ wpow 2 (wc y) = wc x := by
  constructor
  · rintro rfl; simp [pmap]
  · rintro ⟨h1, h2⟩; exact S3_ext (by simp [pmap, h1]) (by simp [pmap, h2])

theorem existsUnique_pmap_two (x : 𝕊³) (hx : x ∈ unknot) : ∃! y, pmap 2 y = x := by
  have hw := mem_unknot_iff.1 hx
  refine ⟨x, pmap_two_of_wc_eq_zero hw, fun y hy => ?_⟩
  have h0 : wc y = 0 := wpow_eq_zero_iff.1 (((pmap_two_eq_iff y x).1 hy).2.trans hw)
  rw [← hy, pmap_two_of_wc_eq_zero h0]

theorem wpow_two_eq_iff {v : ℂ} (hv : v ≠ 0) :
    ∃ w₀ : ℂ, w₀ ≠ 0 ∧ ‖w₀‖ = ‖v‖ ∧ ∀ w, wpow 2 w = v ↔ w = w₀ ∨ w = -w₀ := by
  set w₀ : ℂ := (v * (‖v‖ : ℂ)) ^ (((2 : ℕ) : ℂ)⁻¹)
  have hw₀ : w₀ ^ 2 = v * (‖v‖ : ℂ) := Complex.cpow_nat_inv_pow _ two_ne_zero
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hn : ‖w₀‖ = ‖v‖ := by
    have h := congrArg norm hw₀
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h]; ring)
  have hne : w₀ ≠ 0 := fun h => hv' (by rw [← hn, h, norm_zero])
  refine ⟨w₀, hne, hn, fun w => ?_⟩
  have hw2 : ∀ w : ℂ, wpow 2 w = w ^ 2 / (‖w‖ : ℂ) := fun w => by simp [wpow]
  have hc : ((‖v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv'
  constructor
  · intro h
    have hnw : ‖w‖ = ‖v‖ := by rw [← h, norm_wpow]
    rw [hw2, hnw, div_eq_iff hc] at h
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans hw₀.symm)
  · rintro (rfl | rfl)
    · rw [hw2, hn, hw₀, mul_div_cancel_right₀ _ hc]
    · rw [hw2, norm_neg, neg_sq, hn, hw₀, mul_div_cancel_right₀ _ hc]

theorem ncard_fibre_pmap_two (x : 𝕊³) (hx : x ∉ unknot) : (pmap 2 ⁻¹' {x}).ncard = 2 := by
  have hv : wc x ≠ 0 := fun h => hx (mem_unknot_iff.2 h)
  obtain ⟨w₀, hne, hn, hiff⟩ := wpow_two_eq_iff hv
  have hs : ‖zc x‖ ^ 2 + ‖w₀‖ ^ 2 = 1 := by rw [hn]; exact norm_sq_add x
  have hs' : ‖zc x‖ ^ 2 + ‖-w₀‖ ^ 2 = 1 := by rw [norm_neg]; exact hs
  refine Set.ncard_eq_two.2 ⟨mkS (zc x) w₀ hs, mkS (zc x) (-w₀) hs', fun h => ?_, ?_⟩
  · have := congrArg (fun y : 𝕊³ => wc y) h
    simp only [wc_mkS] at this
    exact hne (by linear_combination this / 2)
  · ext y
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, pmap_two_eq_iff, hiff]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl (S3_ext (by simp [h1]) (by simp [h2]))
      · exact Or.inr (S3_ext (by simp [h1]) (by simp [h2]))
    · rintro (rfl | rfl) <;> simp

lemma surjective_pmap_two : Function.Surjective (pmap 2) := fun x => by
  by_cases hx : x ∈ unknot
  · exact (existsUnique_pmap_two x hx).exists
  · exact Set.nonempty_of_ncard_ne_zero (s := pmap 2 ⁻¹' {x})
      (by rw [ncard_fibre_pmap_two x hx]; norm_num)

theorem isClassicalLink_unknot : IsClassicalLink unknot := by
  have h : unknot = Sphere3.greatCircle := by
    ext y
    simp [mem_unknot_iff, wc, Complex.ext_iff, Sphere3.greatCircle]
  exact h ▸ Sphere3.isTame_greatCircle.isClassicalLink

def unknotDoubleCover : DoubleBranchedCover unknot where
  carrier := 𝕊³
  proj := pmap 2
  isBranchedCoveringOverLink :=
    BranchedCover.isBranchedCoveringOverLink_of_finite isClassicalLink_unknot continuous_pmap
      surjective_pmap_two finite_fibre isCoveringMapOn_pmap hasBasis_nhds_unknot
  ncard_fiber := ncard_fibre_pmap_two
  existsUnique := existsUnique_pmap_two


end UnknotCover


namespace SwapMove

open GoodPositionSanity CombinatorialTriangulation

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

abbrev M : Type := Quot oneTriangleGlue × Icc (-1 : ℝ) 1

def lvl (a : Fin 2) (u : I) : ℝ := (1 + 4 * ((a : ℕ) : ℝ) + u) / 8

lemma lvl_bounds (a : Fin 2) (u : I) : 1 / 8 ≤ lvl a u ∧ lvl a u ≤ 3 / 4 := by
  have := u.2
  fin_cases a <;> simp [lvl] <;> constructor <;> linarith [this.1, this.2]

def arcPoint (a : Fin 2) (t u : I) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨⟨![(1 - t) * (1 - lvl a u), lvl a u, t * (1 - lvl a u)], by
    have := lvl_bounds a u
    intro j; fin_cases j <;> simp <;> nlinarith [t.2.1, t.2.2], by
    simp [Fin.sum_univ_three]; ring⟩, by
    have := lvl_bounds a u
    intro j h; fin_cases j <;> simp at h <;> nlinarith [t.2.1, t.2.2]⟩

lemma arcPoint_val (a : Fin 2) (t u : I) :
    (arcPoint a t u).1.1 = ![(1 - t) * (1 - lvl a u), lvl a u, t * (1 - lvl a u)] := rfl

theorem continuous_arcPoint (a : Fin 2) : Continuous fun p : I × I => arcPoint a p.1 p.2 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
  fin_cases j <;> simp [lvl] <;> fun_prop

theorem arcPoint_injective {a a' : Fin 2} {t u t' u' : I} (h : arcPoint a t u = arcPoint a' t' u') :
    a = a' ∧ t = t' ∧ u = u' := by
  have h1 : lvl a u = lvl a' u' := congrFun (congrArg (fun x => x.1.1) h) 1
  have h2 : (t : ℝ) * (1 - lvl a u) = t' * (1 - lvl a' u') :=
    congrFun (congrArg (fun x => x.1.1) h) 2
  have hu := u.2; have hu' := u'.2
  obtain rfl : a = a' := by
    fin_cases a <;> fin_cases a' <;> simp [lvl] at h1 ⊢ <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
  have hu : (u : ℝ) = u' := by simp only [lvl] at h1; linarith
  have hl : lvl a u = lvl a u' := by simp only [lvl, hu]
  rw [hl] at h2
  refine ⟨rfl, Subtype.ext ?_, Subtype.ext hu⟩
  have : (0 : ℝ) < 1 - lvl a u' := by linarith [(lvl_bounds a u').2]
  exact mul_right_cancel₀ this.ne' h2

def lvlArc (a : Fin 2) : C(I, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) :=
  ⟨fun t => arcPoint a t ½,
    (continuous_arcPoint a).comp (continuous_id.prodMk (continuous_const (y := ½)))⟩

def P (a : Fin 2) (t : I) : Quot oneTriangleGlue := oneTriangleSplit.toFun (.inl ⟨(), lvlArc a t⟩)

def baseH (a : Fin 2) : ℝ := (((a : ℕ) : ℝ) - 1 / 2) / 2

def hgt (a : Fin 2) : Icc (-1 : ℝ) 1 :=
  ⟨baseH a, by fin_cases a <;> norm_num [baseH], by fin_cases a <;> norm_num [baseH]⟩

theorem hgt_injective : Function.Injective hgt := by
  intro a b h
  have := congrArg Subtype.val h
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [hgt, baseH] at this


def shift (q h : ℝ) : ℝ := q + (1 - q) * max h 0 + (1 + q) * min h 0

def unshift (q h : ℝ) : ℝ := max (h - q) 0 / (1 - q) + min (h - q) 0 / (1 + q)

lemma shift_of_nonneg {q h : ℝ} (hh : 0 ≤ h) : shift q h = q + (1 - q) * h := by
  simp [shift, max_eq_left hh, min_eq_right hh]

lemma shift_of_nonpos {q h : ℝ} (hh : h ≤ 0) : shift q h = q + (1 + q) * h := by
  simp [shift, max_eq_right hh, min_eq_left hh]

lemma unshift_of_le {q h : ℝ} (hh : q ≤ h) : unshift q h = (h - q) / (1 - q) := by
  simp [unshift, max_eq_left (sub_nonneg.2 hh), min_eq_right (sub_nonneg.2 hh)]

lemma unshift_of_ge {q h : ℝ} (hh : h ≤ q) : unshift q h = (h - q) / (1 + q) := by
  simp [unshift, max_eq_right (sub_nonpos.2 hh), min_eq_left (sub_nonpos.2 hh)]

lemma shift_zero (h : ℝ) : shift 0 h = h := by
  have := min_add_max h 0
  simp only [shift]; linarith

lemma unshift_shift {q : ℝ} (hq : |q| < 1) (h : ℝ) : unshift q (shift q h) = h := by
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  rcases le_total 0 h with hh | hh
  · rw [shift_of_nonneg hh, unshift_of_le (by nlinarith), add_sub_cancel_left,
      mul_div_cancel_left₀ _ (by linarith : (0 : ℝ) < 1 - q).ne']
  · rw [shift_of_nonpos hh, unshift_of_ge (by nlinarith), add_sub_cancel_left,
      mul_div_cancel_left₀ _ (by linarith : (0 : ℝ) < 1 + q).ne']

lemma shift_unshift {q : ℝ} (hq : |q| < 1) (h : ℝ) : shift q (unshift q h) = h := by
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  have h1 : (0 : ℝ) < 1 - q := by linarith
  have h2 : (0 : ℝ) < 1 + q := by linarith
  rcases le_total q h with hh | hh
  · rw [unshift_of_le hh, shift_of_nonneg (div_nonneg (by linarith) h1.le),
      mul_div_cancel₀ _ h1.ne']
    ring
  · rw [unshift_of_ge hh, shift_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le),
      mul_div_cancel₀ _ h2.ne']
    ring

lemma shift_mem {q h : ℝ} (hq : |q| < 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    shift q h ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  obtain ⟨hh1, hh2⟩ := hh
  rcases le_total 0 h with h0 | h0
  · rw [shift_of_nonneg h0]; constructor <;> nlinarith
  · rw [shift_of_nonpos h0]; constructor <;> nlinarith

lemma unshift_mem {q h : ℝ} (hq : |q| < 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    unshift q h ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  obtain ⟨hh1, hh2⟩ := hh
  have h1 : (0 : ℝ) < 1 - q := by linarith
  have h2 : (0 : ℝ) < 1 + q := by linarith
  rcases le_total q h with h0 | h0
  · rw [unshift_of_le h0]
    exact ⟨by linarith [div_nonneg (by linarith : (0 : ℝ) ≤ h - q) h1.le],
      (div_le_one h1).2 (by linarith)⟩
  · rw [unshift_of_ge h0]
    exact ⟨(le_div_iff₀ h2).2 (by linarith),
      by linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : h - q ≤ 0) h2.le]⟩

lemma shift_strictMono {q : ℝ} (hq : |q| < 1) : StrictMono (shift q) := by
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  intro a b hab
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [shift_of_nonneg ha, shift_of_nonneg hb]; nlinarith
  · linarith
  · rw [shift_of_nonpos ha, shift_of_nonneg hb]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · nlinarith
    · nlinarith
  · rw [shift_of_nonpos ha, shift_of_nonpos hb]; nlinarith

theorem continuous_trianglePoint : Continuous trianglePoint := by
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨?_, ?_⟩)
  · exact continuous_sigma fun _ => continuous_subtype_val.comp continuous_subtype_val
  · refine continuous_sigma fun i => ?_
    have hb : Continuous fun q : Surface.idealBigon 1 (-1) => bigonParam q :=
      Continuous.subtype_mk ((Real.continuous_arccos.comp
        (Complex.continuous_re.comp continuous_subtype_val).neg).div_const _) _
    exact continuous_subtype_val.comp ((triangleEdge i).continuous.comp hb)

def qfun (x : Quot oneTriangleGlue) : ℝ :=
  max (-(2 / 3)) (min (2 / 3) (7 / 6 - 8 / 3 * trianglePoint x 1))

theorem continuous_qfun : Continuous qfun :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_const.mul
    ((continuous_apply 1).comp continuous_trianglePoint))))

lemma abs_mul_qfun_lt (τ : I) (x : Quot oneTriangleGlue) : |(τ : ℝ) * qfun x| < 1 := by
  have hq : |qfun x| ≤ 2 / 3 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [abs_mul, abs_of_nonneg τ.2.1]
  calc (τ : ℝ) * |qfun x| ≤ 1 * (2 / 3) := mul_le_mul τ.2.2 hq (abs_nonneg _) zero_le_one
    _ < 1 := by norm_num

lemma qfun_P (a : Fin 2) (t : I) : qfun (P a t) = 2 / 3 - 4 / 3 * ((a : ℕ) : ℝ) := by
  have : trianglePoint (P a t) 1 = lvl a ½ := rfl
  rw [qfun, this]
  fin_cases a <;> norm_num [lvl]

def vshiftFun (p : I × M) : M :=
  (p.2.1, ⟨shift (p.1 * qfun p.2.1) p.2.2, shift_mem (abs_mul_qfun_lt p.1 p.2.1) p.2.2.2⟩)

theorem continuous_vshiftFun : Continuous vshiftFun := by
  refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
  simp only [shift]
  have hq : Continuous fun p : I × M => (p.1 : ℝ) * qfun p.2.1 :=
    (continuous_subtype_val.comp continuous_fst).mul
      (continuous_qfun.comp (continuous_fst.comp continuous_snd))
  have hh : Continuous fun p : I × M => (p.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (hq.add ((continuous_const.sub hq).mul (hh.max continuous_const))).add
    ((continuous_const.add hq).mul (hh.min continuous_const))

lemma vshiftFun_zero (x : M) : vshiftFun (0, x) = x :=
  Prod.ext rfl (Subtype.ext (by simp [vshiftFun, shift_zero]))

def vshift (τ : I) : M ≃ₜ M where
  toFun x := vshiftFun (τ, x)
  invFun x := (x.1, ⟨unshift (τ * qfun x.1) x.2, unshift_mem (abs_mul_qfun_lt τ x.1) x.2.2⟩)
  left_inv x := Prod.ext rfl (Subtype.ext (unshift_shift (abs_mul_qfun_lt τ x.1) _))
  right_inv x := Prod.ext rfl (Subtype.ext (shift_unshift (abs_mul_qfun_lt τ x.1) _))
  continuous_toFun := continuous_vshiftFun.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    simp only [unshift]
    have hq : Continuous fun x : M => (τ : ℝ) * qfun x.1 :=
      continuous_const.mul (continuous_qfun.comp continuous_fst)
    have hh : Continuous fun x : M => (x.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    refine (((hh.sub hq).max continuous_const).div (continuous_const.sub hq) fun x => ?_).add
      (((hh.sub hq).min continuous_const).div (continuous_const.add hq) fun x => ?_)
    · change (1 : ℝ) - τ * qfun x.1 ≠ 0
      exact ne_of_gt (by linarith [(abs_lt.1 (abs_mul_qfun_lt τ x.1)).2])
    · change (1 : ℝ) + τ * qfun x.1 ≠ 0
      exact ne_of_gt (by linarith [(abs_lt.1 (abs_mul_qfun_lt τ x.1)).1])

lemma vshift_P (a : Fin 2) (t : I) : vshift 1 (P a t, hgt a) = (P a t, hgt (Equiv.swap 0 1 a)) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change shift ((1 : ℝ) * qfun (P a t)) (baseH a) = baseH (Equiv.swap 0 1 a)
  rw [qfun_P]
  fin_cases a <;> norm_num [shift, baseH]



theorem mem_moveNbhd (z : M) : z.1 ∈ oneTriangleSplit.faceImage () univ ∪
    ⋃ i, range fun q => oneTriangleSplit.toFun (.inr ⟨oneTriangleΔ.side () i, q⟩) := by
  obtain ⟨x, -⟩ := z
  induction x using Quot.ind with
  | mk a =>
    rcases a with ⟨⟨⟩, p⟩ | ⟨i, q⟩
    · exact .inl ⟨p, trivial, rfl⟩
    · exact .inr (mem_iUnion.2 ⟨i, q, rfl⟩)


end SwapMove

end QT.Witnesses.Skein.Stated.GoodPosition
