import Canon.Topology.Plane.JordanSchoenflies.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
open Set Topology Metric

namespace Schoenflies

namespace Forms

/-- the sup norm of a complex number -/
def N (z : ℂ) : ℝ := max |z.re| |z.im|

/-- radial rescaling of `z` by the ratio `A z / B z` -/
def rad (A B : ℂ → ℝ) (z : ℂ) : ℂ := (A z / B z) • z

lemma N_smul (c : ℝ) (hc : 0 ≤ c) (z : ℂ) : N (c • z) = c * N z := by
  simp only [N, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  exact (mul_max_of_nonneg _ _ hc).symm

lemma norm_hom (c : ℝ) (hc : 0 ≤ c) (z : ℂ) : ‖c • z‖ = c * ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg hc]

lemma N_pos {z : ℂ} (hz : z ≠ 0) : 0 < N z := by
  by_contra h
  push Not at h
  have h1 : |z.re| ≤ 0 := (le_max_left _ _).trans h
  have h2 : |z.im| ≤ 0 := (le_max_right _ _).trans h
  exact hz (Complex.ext (by simpa using h1) (by simpa using h2))

lemma N_le (z : ℂ) : N z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

lemma N_cont : Continuous N :=
  (Complex.continuous_re.abs).max (Complex.continuous_im.abs)

lemma rad_rad (A B : ℂ → ℝ) (hA : ∀ c : ℝ, 0 ≤ c → ∀ z, A (c • z) = c * A z)
    (hB : ∀ c : ℝ, 0 ≤ c → ∀ z, B (c • z) = c * B z) (hA0 : ∀ z, z ≠ 0 → 0 < A z)
    (hB0 : ∀ z, z ≠ 0 → 0 < B z) (z : ℂ) : rad B A (rad A B z) = z := by
  by_cases hz : z = 0
  · simp [rad, hz]
  have ha := hA0 z hz
  have hb := hB0 z hz
  have hq : 0 < A z / B z := div_pos ha hb
  simp only [rad]
  rw [hA _ hq.le, hB _ hq.le, smul_smul]
  have : (A z / B z) * B z / (A z / B z * A z) * (A z / B z) = 1 := by
    field_simp
  rw [this, one_smul]

lemma norm_pos' : ∀ z : ℂ, z ≠ 0 → 0 < ‖z‖ := fun _ h => norm_pos_iff.2 h

/-- square to disc -/
def t : ℂ → ℂ := rad N (‖·‖)
/-- disc to square -/
def s : ℂ → ℂ := rad (‖·‖) N

lemma t_s (z : ℂ) : t (s z) = z :=
  rad_rad _ _ norm_hom N_smul norm_pos' (fun _ h => N_pos h) z
lemma s_t (z : ℂ) : s (t z) = z :=
  rad_rad _ _ N_smul norm_hom (fun _ h => N_pos h) norm_pos' z

lemma N_s (z : ℂ) : N (s z) = ‖z‖ := by
  by_cases hz : z = 0
  · simp [s, rad, hz, N]
  simp only [s, rad]
  rw [N_smul _ (div_nonneg (norm_nonneg _) (N_pos hz).le)]
  field_simp [(N_pos hz).ne']

lemma norm_t (z : ℂ) : ‖t z‖ = N z := by
  by_cases hz : z = 0
  · simp [t, rad, hz, N]
  simp only [t, rad]
  rw [norm_hom _ (div_nonneg (N_pos hz).le (norm_nonneg _))]
  field_simp [(norm_pos' z hz).ne']

lemma t_cont : Continuous t := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    have h0 : t 0 = 0 := by simp [t, rad]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hn : Filter.Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm (E := ℂ)).tendsto 0
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) hn
    rw [norm_t]; exact N_le z
  · exact ((N_cont.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 hw)).smul continuousAt_id)

lemma s_contOn : ContinuousOn s {0}ᶜ := fun _ hz =>
  ((continuous_norm.continuousAt.div N_cont.continuousAt
      (N_pos hz).ne').smul continuousAt_id).continuousWithinAt

end Forms

open Forms in
theorem discTheorem (hJ : JCT) (hS : SqFacts) (hSc : Schoen) (γ : Circle → ℂ)
    (hc : Continuous γ) (hi : Function.Injective γ) :
    ∃ f : closedBall (0 : ℂ) 1 → ℂ, Topology.IsEmbedding f ∧
      range f = ins (range γ) ∪ range γ ∧
      ∀ z : Circle, f ⟨z, by simp [Circle.norm_coe]⟩ = γ z := by
  set C := range γ with hCdef
  have hCJ : IsJordan C := ⟨γ, hc, hi, rfl⟩
  obtain ⟨-, hconn, -, hfr, -⟩ := hJ C hCJ
  let g : Circle ≃ₜ C :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective γ hi) (hc.subtype_mk _)
  let h : ℂ → ℂ := fun w => s ((Function.invFun γ w : Circle) : ℂ)
  have hh : ∀ z, h (γ z) = s z := by
    intro z; simp [h, Function.leftInverse_invFun hi z]
  have hg : ∀ z, (g z : ℂ) = γ z := fun z => rfl
  have hcont : ContinuousOn h C := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : C.domRestrict h = fun x => s (g.symm x : ℂ) := by
      funext x
      have hx : (x : ℂ) = γ (g.symm x) := congrArg Subtype.val (g.apply_symm_apply x).symm
      show h (x : ℂ) = s (g.symm x : ℂ)
      rw [hx, hh]
    rw [this]
    exact s_contOn.comp_continuous (continuous_subtype_val.comp g.symm.continuous)
      (fun x => Circle.coe_ne_zero _)
  have hbij : BijOn h C Sq := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      rw [hh]; show N (s z) = 1
      rw [N_s, Circle.norm_coe]
    · rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ he
      rw [hh, hh] at he
      have := congrArg t he
      rw [t_s, t_s] at this
      rw [Circle.ext this]
    · intro w hw
      have hw' : N w = 1 := hw
      let z : Circle := ⟨t w, mem_sphere_zero_iff_norm.2 (by rw [norm_t, hw'])⟩
      exact ⟨γ z, ⟨z, rfl⟩, by rw [hh]; exact s_t w⟩
  obtain ⟨H, hHc, hHb, hHe⟩ := hSc C hCJ h hcont hbij
  set K := ins C ∪ C with hKdef
  have hK : IsCompact K := by
    obtain ⟨z₀, hz₀⟩ := hconn.nonempty
    have hsub : ins C ⊆ connectedComponentIn Cᶜ z₀ :=
      hconn.isPreconnected.subset_connectedComponentIn hz₀ (fun z hz => hz.1)
    have hb : Bornology.IsBounded (ins C) := hz₀.2.subset hsub
    have hcl : closure (ins C) = K := by
      rw [closure_eq_self_union_frontier, hfr]
    rw [← hcl]
    exact Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hKsq : ins Sq ∪ Sq = {w | N w ≤ 1} := by
    rw [hS.2.2]; ext w
    simp only [mem_union, mem_setOf_eq, Sq, N]
    exact (le_iff_lt_or_eq).symm
  have hmem : ∀ x : K, ‖t (H x)‖ ≤ 1 := by
    intro x
    have := hHb.mapsTo x.2
    rw [hKsq] at this
    rw [norm_t]; exact this
  let F : K → closedBall (0 : ℂ) 1 := fun x =>
    ⟨t (H x), mem_closedBall_zero_iff.2 (hmem x)⟩
  have hFc : Continuous F :=
    (t_cont.comp (hHc.restrict)).subtype_mk _
  have hFb : Function.Bijective F := by
    constructor
    · intro x y hxy
      have h1 : t (H x) = t (H y) := congrArg Subtype.val hxy
      have h2 := congrArg s h1
      rw [s_t, s_t] at h2
      exact Subtype.ext (hHb.injOn x.2 y.2 h2)
    · rintro ⟨z, hz⟩
      have hz' : s z ∈ ins Sq ∪ Sq := by
        rw [hKsq]; show N (s z) ≤ 1
        rw [N_s]; exact mem_closedBall_zero_iff.1 hz
      obtain ⟨x, hx, hHx⟩ := hHb.surjOn hz'
      exact ⟨⟨x, hx⟩, Subtype.ext (by simp [F, hHx, t_s])⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Φ : K ≃ₜ closedBall (0 : ℂ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb) hFc
  refine ⟨fun z => (Φ.symm z : ℂ), ?_, ?_, ?_⟩
  · exact Topology.IsEmbedding.subtypeVal.comp Φ.symm.isEmbedding
  · show range (Subtype.val ∘ Φ.symm) = K
    rw [Set.range_comp, Φ.symm.range_coe, image_univ, Subtype.range_coe]
  · intro z
    have hz : γ z ∈ K := Or.inr ⟨z, rfl⟩
    have : Φ.symm ⟨z, by simp [Circle.norm_coe]⟩ = ⟨γ z, hz⟩ := by
      rw [Φ.symm_apply_eq]
      apply Subtype.ext
      show (z : ℂ) = t (H (γ z))
      rw [hHe ⟨z, rfl⟩, hh, t_s]
    simp only [this]

namespace Forms

lemma ins_upper (J : Set ℂ) (hJ : J ⊆ {z | 0 ≤ z.im}) : ins J ⊆ {z | 0 < z.im} := by
  intro z hz
  by_contra hlt
  simp only [mem_setOf_eq, not_lt] at hlt
  set L : Set ℂ := {w | w.im < 0}
  have hLc : Convex ℝ L := convex_halfSpace_lt
    (f := Complex.imLm) Complex.imLm.isLinear 0
  have hzcl : z ∈ closure L := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨z - (ε / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · show (z - (ε / 2 : ℝ) * Complex.I).im < 0
      simp <;> linarith
    · rw [dist_eq_norm]; simp [abs_of_pos hε] <;> linarith
  have hpre : IsPreconnected (insert z L) :=
    hLc.isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset hzcl subset_closure)
  have hsub : insert z L ⊆ Jᶜ := by
    refine insert_subset hz.1 ?_
    intro w hw hwJ
    have := hJ hwJ
    simp only [mem_setOf_eq] at this
    exact absurd hw (not_lt.2 this)
  have hcomp := hpre.subset_connectedComponentIn (mem_insert _ _) hsub
  have hb : Bornology.IsBounded L := hz.2.subset ((subset_insert _ _).trans hcomp)
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  set w : ℂ := ((-(|R| + 1) : ℝ) : ℂ) * Complex.I with hwdef
  have him : w.im = -(|R| + 1) := by simp [w]
  have hw : w ∈ L := by
    show w.im < 0
    rw [him]; linarith [abs_nonneg R]
  have h1 := Complex.abs_im_le_norm w
  rw [him, abs_neg, abs_of_pos (by positivity)] at h1
  have h2 := mem_closedBall_zero_iff.1 (hR hw)
  linarith [le_abs_self R]

lemma circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  nlinarith [this]

lemma circle_mk (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
  have h2 : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

lemma circle_eq (z w : Circle) (hre : (z : ℂ).re = (w : ℂ).re)
    (him : (0 ≤ (z : ℂ).im ↔ 0 ≤ (w : ℂ).im)) : z = w := by
  apply Circle.ext
  apply Complex.ext hre
  have h1 := circle_sq z
  have h2 := circle_sq w
  rw [hre] at h1
  have hsq : (z : ℂ).im ^ 2 = (w : ℂ).im ^ 2 := by linarith
  by_cases hz : 0 ≤ (z : ℂ).im
  · exact (pow_left_inj₀ hz (him.1 hz) two_ne_zero).1 hsq
  · have hw : ¬ 0 ≤ (w : ℂ).im := fun h => hz (him.2 h)
    push Not at hz hw
    have := (pow_left_inj₀ (neg_nonneg.2 hz.le) (neg_nonneg.2 hw.le) two_ne_zero).1
      (by rw [neg_sq, neg_sq]; exact hsq)
    linarith

/-- parameter along either half of the circle -/
def par (z : ℂ) : ℝ := (1 - z.re) / 2

lemma par_mem (z : Circle) : par z ∈ Icc (0 : ℝ) 1 := by
  have h := circle_sq z
  have h1 : (z : ℂ).re ≤ 1 := by
    nlinarith [sq_nonneg ((z : ℂ).im), sq_nonneg ((z : ℂ).re - 1)]
  have h2 : -1 ≤ (z : ℂ).re := by
    nlinarith [sq_nonneg ((z : ℂ).im), sq_nonneg ((z : ℂ).re + 1)]
  unfold par; constructor <;> linarith

lemma par_01 (z : Circle) (h : par z = 0 ∨ par z = 1) : (z : ℂ).im = 0 := by
  have h2 := circle_sq z
  unfold par at h
  rcases h with h | h
  · have : (z : ℂ).re = 1 := by linarith
    rw [this] at h2; nlinarith
  · have : (z : ℂ).re = -1 := by linarith
    rw [this] at h2; nlinarith

lemma im0 (z : Circle) (h : (z : ℂ).im = 0) : par z = 0 ∨ par z = 1 := by
  have h2 := circle_sq z
  rw [h] at h2
  have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by nlinarith
  unfold par
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · right; linarith

/-- the point of the circle with parameter v on the half selected by the sign σ -/
def pt (v σ : ℝ) : ℂ := ⟨1 - 2 * v, σ * Real.sqrt (1 - (1 - 2 * v) ^ 2)⟩

lemma pt_norm (v σ : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (hσ : σ ^ 2 = 1) : ‖pt v σ‖ = 1 := by
  apply circle_mk
  have h0 : 0 ≤ 1 - (1 - 2 * v) ^ 2 := by nlinarith [hv.1, hv.2]
  rw [mul_pow, Real.sq_sqrt h0, hσ]; ring

lemma par_pt (v σ : ℝ) : par (pt v σ) = v := by simp [par, pt]

lemma par_cont : Continuous par := by unfold par; fun_prop

end Forms

open Forms in
theorem arcTheorem (hJ : JCT) (hS : SqFacts) (hSc : Schoen) (P : Set ℂ) (a b : ℂ)
    (hP : IsArc P a b) (ha : a.im = 0) (hb : b.im = 0) (hup : P \ {a, b} ⊆ {z | 0 < z.im}) :
    IsJordan (P ∪ segment ℝ a b) ∧ ins (P ∪ segment ℝ a b) ⊆ {w | 0 < w.im} ∧
    ∃ f : closedBall (0 : ℂ) 1 → ℂ, Topology.IsEmbedding f ∧
      range f = ins (P ∪ segment ℝ a b) ∪ (P ∪ segment ℝ a b) ∧
      range (fun z : Circle => f ⟨z, by simp [Circle.norm_coe]⟩) = P ∪ segment ℝ a b := by
  obtain ⟨γ, hγc, hγi, rfl, h0, h1⟩ := hP
  have hab : a ≠ b := fun h => by
    have := hγi (h0.trans (h.trans h1.symm))
    exact absurd (congrArg Subtype.val this) (by norm_num)
  let ge : ℝ → ℂ := IccExtend zero_le_one γ
  have hge : Continuous ge := hγc.Icc_extend'
  have hgev : ∀ v (hv : v ∈ Icc (0 : ℝ) 1), ge v = γ ⟨v, hv⟩ := fun v hv =>
    IccExtend_of_mem _ γ hv
  have hge0 : ge 0 = a := (hgev 0 ⟨le_rfl, zero_le_one⟩).trans h0
  have hge1 : ge 1 = b := (hgev 1 ⟨zero_le_one, le_rfl⟩).trans h1
  let σ : ℝ → ℂ := fun v => a + (v : ℂ) * (b - a)
  have hσc : Continuous σ := by fun_prop
  have hσi : Function.Injective σ := by
    intro v w h
    have := mul_right_cancel₀ (sub_ne_zero.2 hab.symm) (add_left_cancel h)
    exact_mod_cast this
  have hσ0 : σ 0 = a := by simp [σ]
  have hσ1 : σ 1 = b := by simp [σ]
  have hgei : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, ge v = ge w → v = w := by
    intro v hv w hw h
    rw [hgev v hv, hgev w hw] at h
    exact congrArg Subtype.val (hγi h)
  have hagree : ∀ z : Circle, (z : ℂ).im = 0 → ge (par z) = σ (par z) := by
    intro z hz
    rcases im0 z hz with h | h <;> rw [h]
    · rw [hge0, hσ0]
    · rw [hge1, hσ1]
  let Γ : Circle → ℂ := fun z =>
    if (fun _ => (0 : ℝ)) z ≤ (fun z : Circle => (z : ℂ).im) z then ge (par z) else σ (par z)
  have hpc : Continuous fun z : Circle => par z := par_cont.comp continuous_subtype_val
  have hΓc : Continuous Γ :=
    Continuous.if_le (hge.comp hpc) (hσc.comp hpc) continuous_const
      (Complex.continuous_im.comp continuous_subtype_val) (fun z hz => hagree z hz.symm)
  have hre : ∀ z w : Circle, par z = par w → (z : ℂ).re = (w : ℂ).re := by
    intro z w h; unfold par at h; linarith
  have hgeim : ∀ v ∈ Icc (0 : ℝ) 1, (ge v).im = 0 → v = 0 ∨ v = 1 := by
    intro v hv him
    by_contra hne
    push Not at hne
    have hmem : γ ⟨v, hv⟩ ∈ range γ \ {a, b} := by
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro (h | h)
      · exact hne.1 (congrArg Subtype.val (hγi (h.trans h0.symm)))
      · exact hne.2 (congrArg Subtype.val (hγi ((h : γ _ = b).trans h1.symm)))
    have := hup hmem
    simp only [mem_setOf_eq] at this
    rw [hgev v hv] at him
    linarith
  have hσim : ∀ v, (σ v).im = 0 := by intro v; simp [σ, ha, hb]
  have hmix : ∀ z w : Circle, 0 ≤ (z : ℂ).im → ¬ 0 ≤ (w : ℂ).im →
      ge (par z) ≠ σ (par w) := by
    intro z w hz hw h
    have h1 : (ge (par z)).im = 0 := by rw [h, hσim]
    have hz01 := hgeim _ (par_mem z) h1
    rw [hagree z (par_01 z hz01)] at h
    exact hw (le_of_eq (par_01 w (by rw [← hσi h]; exact hz01)).symm)
  have hΓi : Function.Injective Γ := by
    intro z w h
    simp only [Γ] at h
    split_ifs at h with hz hw hw
    · exact circle_eq z w (hre z w (hgei _ (par_mem z) _ (par_mem w) h)) (iff_of_true hz hw)
    · exact absurd h (hmix z w hz hw)
    · exact absurd h.symm (hmix w z hw hz)
    · exact circle_eq z w (hre z w (hσi h)) (iff_of_false hz hw)
  have hseg : segment ℝ a b = σ '' Icc 0 1 := by
    rw [segment_eq_image']
    refine image_congr fun v _ => ?_
    simp [σ, Complex.real_smul]
  have hΓr : range Γ = range γ ∪ segment ℝ a b := by
    rw [hseg]
    apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      simp only [Γ]
      split_ifs
      · exact Or.inl ⟨⟨par z, par_mem z⟩, (hgev _ (par_mem z)).symm⟩
      · exact Or.inr ⟨par z, par_mem z, rfl⟩
    · rintro w (⟨⟨v, hv⟩, rfl⟩ | ⟨v, hv, rfl⟩)
      · let z : Circle := ⟨pt v 1, mem_sphere_zero_iff_norm.2 (pt_norm v 1 hv (by norm_num))⟩
        have hz : (0 : ℝ) ≤ (z : ℂ).im := by
          show 0 ≤ (pt v 1).im
          simp only [pt, one_mul]; exact Real.sqrt_nonneg _
        refine ⟨z, ?_⟩
        simp only [Γ, if_pos hz]
        show ge (par (pt v 1)) = _
        rw [par_pt, hgev v hv]
      · let z : Circle := ⟨pt v (-1),
          mem_sphere_zero_iff_norm.2 (pt_norm v (-1) hv (by norm_num))⟩
        have hz : (z : ℂ).im ≤ 0 := by
          show (pt v (-1)).im ≤ 0
          simp only [pt, neg_one_mul, neg_nonpos]; exact Real.sqrt_nonneg _
        refine ⟨z, ?_⟩
        have hp : par z = v := par_pt v (-1)
        simp only [Γ]
        split_ifs with h
        · rw [hagree z (le_antisymm hz h), hp]
        · rw [hp]
  have hJup : range γ ∪ segment ℝ a b ⊆ {z | 0 ≤ z.im} := by
    rw [hseg]
    rintro w (⟨v, rfl⟩ | ⟨v, -, rfl⟩)
    · by_cases h : γ v ∈ ({a, b} : Set ℂ)
      · rcases h with h | h
        · show 0 ≤ (γ v).im; rw [h, ha]
        · show 0 ≤ (γ v).im; rw [(h : γ v = b), hb]
      · have h' : 0 < (γ v).im := hup ⟨⟨v, rfl⟩, h⟩
        exact h'.le
    · show 0 ≤ (σ v).im; rw [hσim]
  refine ⟨⟨Γ, hΓc, hΓi, hΓr⟩, ins_upper _ hJup, ?_⟩
  obtain ⟨e, he, hre, hbd⟩ := discTheorem hJ hS hSc Γ hΓc hΓi
  rw [hΓr] at hre
  refine ⟨e, he, hre, ?_⟩
  rw [← hΓr]
  exact congrArg range (funext hbd)

namespace Forms

/-- the cone map of the disc moving 0 to p and fixing the unit circle -/
def cone (p z : ℂ) : ℂ := z + (1 - ‖z‖) • p

lemma cone_dist (p z w : ℂ) : ‖z - w‖ * (1 - ‖p‖) ≤ ‖cone p z - cone p w‖ := by
  have e : z - w = (cone p z - cone p w) - (‖w‖ - ‖z‖) • p := by
    simp only [cone]; module
  have h1 : ‖(‖w‖ - ‖z‖) • p‖ ≤ ‖z - w‖ * ‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le z w
  have h2 := norm_sub_le (cone p z - cone p w) ((‖w‖ - ‖z‖) • p)
  rw [← e] at h2
  nlinarith

lemma cone_bij (p : ℂ) (hp : ‖p‖ < 1) : Function.Bijective (cone p) := by
  constructor
  · intro z w h
    have := cone_dist p z w
    rw [h, sub_self, norm_zero] at this
    have h3 : ‖z - w‖ ≤ 0 := by nlinarith [norm_nonneg (z - w)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  · intro y
    let T : ℂ → ℂ := fun z => y - (1 - ‖z‖) • p
    have hK : ‖p‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]; exact hp
    have hL : LipschitzWith ‖p‖₊ T := by
      refine LipschitzWith.of_dist_le_mul fun z w => ?_
      rw [dist_eq_norm, dist_eq_norm, coe_nnnorm]
      have : T z - T w = (‖z‖ - ‖w‖) • p := by simp only [T]; module
      rw [this, norm_smul, Real.norm_eq_abs, mul_comm]
      gcongr
      exact abs_norm_sub_norm_le z w
    have hc : ContractingWith ‖p‖₊ T := ⟨hK, hL⟩
    refine ⟨ContractingWith.fixedPoint T hc, ?_⟩
    have hfx := ContractingWith.fixedPoint_isFixedPt (f := T) hc
    set z := ContractingWith.fixedPoint T hc
    have : T z = z := hfx
    have h' : y - (1 - ‖z‖) • p = z := this
    show z + (1 - ‖z‖) • p = y
    calc z + (1 - ‖z‖) • p = (y - (1 - ‖z‖) • p) + (1 - ‖z‖) • p := by rw [h']
      _ = y := sub_add_cancel _ _

lemma cone_upper (p z : ℂ) : ‖cone p z‖ ≤ ‖z‖ + |1 - ‖z‖| * ‖p‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]

lemma cone_lower (p z : ℂ) : ‖z‖ - |1 - ‖z‖| * ‖p‖ ≤ ‖cone p z‖ := by
  have := norm_sub_le (cone p z) ((1 - ‖z‖) • p)
  have e : cone p z - (1 - ‖z‖) • p = z := by simp [cone]
  rw [norm_smul, Real.norm_eq_abs, e] at this; linarith

lemma cone_lt (p z : ℂ) (hp : ‖p‖ < 1) : ‖cone p z‖ < 1 ↔ ‖z‖ < 1 := by
  constructor
  · intro h; by_contra h'; push Not at h'
    have := cone_lower p z
    rw [abs_of_nonpos (by linarith)] at this
    nlinarith [norm_nonneg p]
  · intro h
    have := cone_upper p z
    rw [abs_of_pos (by linarith)] at this
    nlinarith [norm_nonneg p]

lemma cone_le (p z : ℂ) (hp : ‖p‖ < 1) : ‖cone p z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  constructor
  · intro h; by_contra h'; push Not at h'
    have := cone_lower p z
    rw [abs_of_neg (by linarith)] at this
    nlinarith [norm_nonneg p]
  · intro h
    have := cone_upper p z
    rw [abs_of_nonneg (by linarith)] at this
    nlinarith [norm_nonneg p]

/-- a homeomorphism of the plane fixing the unit circle, preserving the open and closed
unit discs and moving 0 to a given point of the open disc -/
theorem coneHomeo (p : ℂ) (hp : ‖p‖ < 1) : ∃ φ : ℂ ≃ₜ ℂ, φ 0 = p ∧
    (∀ z, ‖z‖ = 1 → φ z = z) ∧ φ '' ball 0 1 = ball 0 1 ∧
    φ '' closedBall 0 1 = closedBall 0 1 := by
  let e := Equiv.ofBijective (cone p) (cone_bij p hp)
  have hpos : 0 < 1 - ‖p‖ := by linarith
  have hc : Continuous (cone p) := by unfold cone; fun_prop
  have hci : Continuous e.symm := by
    refine Metric.continuous_iff.2 fun b ε hε => ⟨ε * (1 - ‖p‖), by positivity, fun a ha => ?_⟩
    have h := cone_dist p (e.symm a) (e.symm b)
    have ha' : cone p (e.symm a) = a := e.apply_symm_apply a
    have hb' : cone p (e.symm b) = b := e.apply_symm_apply b
    rw [ha', hb', ← dist_eq_norm, ← dist_eq_norm] at h
    exact lt_of_mul_lt_mul_right (h.trans_lt ha) hpos.le
  let φ : ℂ ≃ₜ ℂ := ⟨e, hc, hci⟩
  have hφ : ∀ z, φ z = cone p z := fun z => rfl
  refine ⟨φ, by simp [hφ, cone], fun z hz => by simp [hφ, cone, hz], ?_, ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [φ.injective.mem_set_image, mem_ball_zero_iff, mem_ball_zero_iff, hφ, cone_lt p x hp]
  · ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    rw [φ.injective.mem_set_image, mem_closedBall_zero_iff, mem_closedBall_zero_iff, hφ,
      cone_le p x hp]

end Forms

namespace Forms

lemma ball_ins (J : Set ℂ) (z₀ : ℂ) (hz₀ : z₀ ∈ ins J) : ball z₀ (infDist z₀ J) ⊆ ins J := by
  intro w hw
  have hpos : 0 < infDist z₀ J := lt_of_le_of_lt dist_nonneg (mem_ball'.1 hw)
  have hsub : ball z₀ (infDist z₀ J) ⊆ Jᶜ := fun v hv =>
    notMem_of_dist_lt_infDist (by rw [dist_comm]; exact mem_ball.1 hv)
  have hcomp := (isPreconnected_ball (x := z₀) (r := infDist z₀ J)).subset_connectedComponentIn
    (mem_ball_self hpos) hsub
  refine ⟨hsub hw, ?_⟩
  rw [← connectedComponentIn_eq (hcomp hw)]
  exact hz₀.2

lemma out_far (J : Set ℂ) (z₀ w : ℂ) (hz₀ : z₀ ∈ ins J) (hw : w ∉ ins J) :
    infDist z₀ J ≤ dist w z₀ := by
  by_contra h
  push Not at h
  exact hw (ball_ins J z₀ hz₀ (mem_ball.2 h))

lemma inv_jordan (γ : Circle → ℂ) (hc : Continuous γ) (hi : Function.Injective γ) (z₀ : ℂ)
    (hz₀ : z₀ ∉ range γ) : IsJordan ((fun w => (w - z₀)⁻¹) '' range γ) := by
  have hne : ∀ z, γ z - z₀ ≠ 0 := fun z h => hz₀ ⟨z, sub_eq_zero.1 h⟩
  refine ⟨fun z => (γ z - z₀)⁻¹, (hc.sub continuous_const).inv₀ hne, ?_, ?_⟩
  · intro z w h
    exact hi (sub_left_inj.1 (inv_inj.1 h))
  · rw [← range_comp]; rfl

end Forms

namespace Forms

/-- inversion about z₀ -/
def inv (z₀ w : ℂ) : ℂ := (w - z₀)⁻¹

lemma inv_image (z₀ : ℂ) (S : Set ℂ) (hS : z₀ ∉ S) :
    inv z₀ '' S = {0}ᶜ ∩ (fun y => z₀ + y⁻¹) ⁻¹' S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : x - z₀ ≠ 0 := sub_ne_zero.2 (fun h => hS (h ▸ hx))
    refine ⟨by simp [inv, hx0], ?_⟩
    show z₀ + ((x - z₀)⁻¹)⁻¹ ∈ S
    rw [inv_inv, add_sub_cancel]; exact hx
  · rintro ⟨hy, hyS⟩
    refine ⟨z₀ + y⁻¹, hyS, ?_⟩
    simp [inv]

lemma inv_open (z₀ : ℂ) (S : Set ℂ) (hS : z₀ ∉ S) (hO : IsOpen S) : IsOpen (inv z₀ '' S) := by
  rw [inv_image z₀ S hS]
  refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_compl_singleton hO
  exact continuousOn_const.add (continuousOn_inv₀.mono fun y hy => hy)

lemma norm_inv' (z₀ x : ℂ) : ‖inv z₀ x‖ = ‖x - z₀‖⁻¹ := by simp [inv]

lemma insInv_sup (hJ : JCT) (C : Set ℂ) (hC : IsJordan C) (z₀ : ℂ) (hz₀ : z₀ ∈ ins C) :
    inv z₀ '' (Cᶜ \ ins C) ∪ {0} ⊆ ins (inv z₀ '' C) := by
  obtain ⟨-, hconn, -, hfr, -⟩ := hJ C hC
  have hCc : IsCompact C := by obtain ⟨γ, hc, -, rfl⟩ := hC; exact isCompact_range hc
  have hCne : C.Nonempty := by obtain ⟨γ, -, -, rfl⟩ := hC; exact ⟨γ 1, 1, rfl⟩
  set I := ins C
  set O := Cᶜ \ ins C
  have hr : 0 < infDist z₀ C := (hCc.isClosed.notMem_iff_infDist_pos hCne).1 hz₀.1
  have hIb : Bornology.IsBounded I :=
    hz₀.2.subset (hconn.isPreconnected.subset_connectedComponentIn hz₀ (fun z hz => hz.1))
  obtain ⟨R, hR⟩ := hIb.subset_closedBall z₀
  set R' := |R| + 1
  have hR' : 0 < R' := by positivity
  have hcl : closure I = I ∪ C := by rw [closure_eq_self_union_frontier, hfr]
  have hOo : IsOpen O := by
    have : O = Cᶜ ∩ (closure I)ᶜ := by
      ext x; simp only [O, mem_diff, mem_inter_iff, mem_compl_iff, hcl, mem_union]; tauto
    rw [this]; exact hCc.isClosed.isOpen_compl.inter isClosed_closure.isOpen_compl
  have hz₀O : z₀ ∉ O := fun h => h.2 hz₀
  set u := inv z₀ '' O ∪ ball 0 R'⁻¹
  set v := inv z₀ '' (I \ {z₀})
  have hu : IsOpen u := (inv_open z₀ O hz₀O hOo).union isOpen_ball
  have hIo : IsOpen I := (hJ C hC).1
  have hv : IsOpen v := inv_open z₀ _ (fun h => h.2 rfl) (hIo.sdiff isClosed_singleton)
  have hfar : ∀ x ∈ I \ {z₀}, R'⁻¹ ≤ ‖inv z₀ x‖ := by
    intro x hx
    rw [norm_inv']
    have h1 : ‖x - z₀‖ ≤ R := by
      have := hR hx.1; rwa [mem_closedBall, dist_eq_norm] at this
    have h2 : 0 < ‖x - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx.2)
    apply inv_anti₀ h2
    linarith [le_abs_self R]
  have huv : Disjoint u v := by
    rw [Set.disjoint_left]
    rintro y (⟨x, hx, rfl⟩ | hy) ⟨x', hx', hxx⟩
    · have hx'O : x' - z₀ ≠ 0 := sub_ne_zero.2 hx'.2
      have : x' = x := by
        have h := congrArg (fun y => y⁻¹) hxx
        simp only [inv, inv_inv] at h
        exact sub_left_inj.1 h
      exact hx.2 (this ▸ hx'.1)
    · have := hfar x' hx'
      rw [hxx] at this
      rw [mem_ball_zero_iff] at hy
      linarith
  have hinj : Function.Injective (inv z₀) := fun a b h => sub_left_inj.1 (inv_inj.1 h)
  have hcov : (inv z₀ '' C)ᶜ ⊆ u ∪ v := by
    intro y hy
    by_cases hy0 : y = 0
    · exact Or.inl (Or.inr (by rw [hy0]; exact mem_ball_self (by positivity)))
    have hxy : inv z₀ (z₀ + y⁻¹) = y := by simp [inv]
    have hxC : z₀ + y⁻¹ ∉ C := fun h => hy ⟨_, h, hxy⟩
    have hxz : z₀ + y⁻¹ ≠ z₀ := by simpa using hy0
    by_cases hxI : z₀ + y⁻¹ ∈ I
    · exact Or.inr ⟨_, ⟨hxI, hxz⟩, hxy⟩
    · exact Or.inl (Or.inl ⟨_, ⟨hxC, hxI⟩, hxy⟩)
  intro w hw
  have hwC' : w ∉ inv z₀ '' C := by
    rintro ⟨x, hx, rfl⟩
    rcases hw with ⟨x', hx', he⟩ | h0
    · exact hx'.1 (hinj he ▸ hx)
    · have h0' : (x - z₀)⁻¹ = 0 := h0
      rw [inv_eq_zero, sub_eq_zero] at h0'
      exact hz₀.1 (h0' ▸ hx)
  have hwu : w ∈ u := by
    rcases hw with h | h
    · exact Or.inl h
    · rw [mem_singleton_iff.1 h]; exact Or.inr (mem_ball_self (by positivity))
  refine ⟨hwC', ?_⟩
  have hsub : connectedComponentIn (inv z₀ '' C)ᶜ w ⊆ u :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv huv
      ((connectedComponentIn_subset _ _).trans hcov) ⟨w, mem_connectedComponentIn hwC', hwu⟩
  have hOb : inv z₀ '' O ⊆ closedBall 0 (infDist z₀ C)⁻¹ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_inv']
    have := out_far C z₀ x hz₀ hx.2
    rw [dist_eq_norm] at this
    exact inv_anti₀ hr this
  exact (isBounded_closedBall.subset hOb |>.union isBounded_ball).subset hsub

end Forms

namespace Forms

lemma insInv_sub (hJ : JCT) (C : Set ℂ) (hC : IsJordan C) (z₀ : ℂ) (hz₀ : z₀ ∈ ins C) :
    ins (inv z₀ '' C) ⊆ inv z₀ '' (Cᶜ \ ins C) ∪ {0} := by
  obtain ⟨-, hconn, -, -, -⟩ := hJ C hC
  have hCc : IsCompact C := by obtain ⟨γ, hc, -, rfl⟩ := hC; exact isCompact_range hc
  have hinvc : ContinuousOn (inv z₀) {z₀}ᶜ :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun x hx => sub_ne_zero.2 hx)
  have hinj : Function.Injective (inv z₀) := fun a b h => sub_left_inj.1 (inv_inj.1 h)
  set C' := inv z₀ '' C
  have hC'c : IsClosed C' :=
    (hCc.image_of_continuousOn (hinvc.mono fun x hx h => hz₀.1 (h ▸ hx))).isClosed
  intro y hy
  by_contra hno
  simp only [mem_union, mem_singleton_iff, not_or] at hno
  obtain ⟨hyO, hy0⟩ := hno
  set x₁ := z₀ + y⁻¹
  have hxy : inv z₀ x₁ = y := by simp [inv, x₁]
  have hx₁C : x₁ ∉ C := fun h => hy.1 ⟨_, h, hxy⟩
  have hx₁I : x₁ ∈ ins C := by
    by_contra h; exact hyO ⟨x₁, ⟨hx₁C, h⟩, hxy⟩
  have hx₁z : x₁ ≠ z₀ := by simpa [x₁] using hy0
  set D := connectedComponentIn C'ᶜ y
  have hDo : IsOpen D := hC'c.isOpen_compl.connectedComponentIn
  obtain ⟨M, hM⟩ := hy.2.subset_closedBall 0
  set M' := |M| + 1
  have hM' : 0 < M' := by positivity
  have hcl' : C'ᶜ ∩ closure D ⊆ D := by
    have hT : IsPreconnected (D ∪ (C'ᶜ ∩ closure D)) :=
      isPreconnected_connectedComponentIn.subset_closure subset_union_left
        (union_subset subset_closure inter_subset_right)
    have := hT.subset_connectedComponentIn (x := y) (Or.inl (mem_connectedComponentIn hy.1))
      (union_subset (connectedComponentIn_subset _ _) inter_subset_left)
    exact subset_union_right.trans this
  set E := C'ᶜ ∩ (closure D)ᶜ
  have hEo : IsOpen E := hC'c.isOpen_compl.inter isClosed_closure.isOpen_compl
  set u1 := {z₀}ᶜ ∩ inv z₀ ⁻¹' D
  set v1 := ball z₀ M'⁻¹ ∪ ({z₀}ᶜ ∩ inv z₀ ⁻¹' E)
  have hu1 : IsOpen u1 := hinvc.isOpen_inter_preimage isOpen_compl_singleton hDo
  have hv1 : IsOpen v1 :=
    isOpen_ball.union (hinvc.isOpen_inter_preimage isOpen_compl_singleton hEo)
  have hdisj : Disjoint u1 v1 := by
    rw [Set.disjoint_left]
    rintro x ⟨hxz, hxD⟩ (hxb | ⟨-, hxE⟩)
    · have h1 := hM hxD
      rw [mem_closedBall_zero_iff, norm_inv'] at h1
      rw [mem_ball, dist_eq_norm] at hxb
      have h2 : 0 < ‖x - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
      have h3 : M' < ‖x - z₀‖⁻¹ := by rw [lt_inv_comm₀ hM' h2]; exact hxb
      linarith [le_abs_self M]
    · exact hxE.2 (subset_closure hxD)
  have hcov : ins C ⊆ u1 ∪ v1 := by
    intro x hx
    by_cases hxz : x = z₀
    · exact Or.inr (Or.inl (by rw [hxz]; exact mem_ball_self (by positivity)))
    have hxC' : inv z₀ x ∈ C'ᶜ := by
      rintro ⟨x', hx', he⟩
      exact hx.1 ((hinj he) ▸ hx')
    by_cases hxD : inv z₀ x ∈ closure D
    · exact Or.inl ⟨hxz, hcl' ⟨hxC', hxD⟩⟩
    · exact Or.inr (Or.inr ⟨hxz, hxC', hxD⟩)
  have hx₁u : x₁ ∈ u1 := by
    refine ⟨hx₁z, ?_⟩
    show inv z₀ x₁ ∈ D
    rw [hxy]; exact mem_connectedComponentIn hy.1
  have := hconn.isPreconnected.subset_left_of_subset_union hu1 hv1 hdisj hcov
    ⟨x₁, hx₁I, hx₁u⟩
  exact (this hz₀).1 rfl

end Forms

namespace Forms

/-- a continuous bijection of the plane which tends to infinity at infinity is a
homeomorphism -/
lemma homeo_of_proper (f : ℂ → ℂ) (hc : Continuous f) (hb : Function.Bijective f)
    (ht : Filter.Tendsto f (Filter.cocompact ℂ) (Filter.cocompact ℂ)) :
    ∃ Φ : ℂ ≃ₜ ℂ, ⇑Φ = f := by
  have hp : IsProperMap f := isProperMap_iff_tendsto_cocompact.2 ⟨hc, ht⟩
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hc hp.isClosedMap, rfl⟩

end Forms

namespace Forms

/-- reflection in the unit circle -/
def refl (z : ℂ) : ℂ := (starRingEnd ℂ z)⁻¹

lemma refl_refl (z : ℂ) : refl (refl z) = z := by simp [refl]

lemma norm_refl (z : ℂ) : ‖refl z‖ = ‖z‖⁻¹ := by simp [refl]

lemma refl_circle (z : ℂ) (h : ‖z‖ = 1) : refl z = z := by
  have h1 : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num
  unfold refl
  rw [eq_inv_of_mul_eq_one_right h1, inv_inv]

lemma refl_contOn : ContinuousOn refl {0}ᶜ :=
  (Complex.continuous_conj.continuousOn).inv₀ fun z hz => by simpa using hz

end Forms

namespace Forms

lemma outer_contOn (E : ℂ → ℂ) (hE : ContinuousOn E (closedBall 0 1))
    (hEi : InjOn E (closedBall 0 1)) (φ : ℂ ≃ₜ ℂ) (hφ : φ '' closedBall 0 1 = closedBall 0 1)
    (hp : φ 0 ∈ closedBall (0 : ℂ) 1) (hE0 : E (φ 0) = 0) (z₀ : ℂ) :
    ContinuousOn (fun z => z₀ + (E (φ (refl z)))⁻¹) {z | 1 ≤ ‖z‖} := by
  have hr : ∀ z ∈ {z : ℂ | 1 ≤ ‖z‖}, refl z ∈ closedBall 0 1 ∧ refl z ≠ 0 := by
    intro z hz
    have hz' : (1 : ℝ) ≤ ‖z‖ := hz
    have hpos : 0 < ‖z‖ := by linarith
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_refl]; exact inv_le_one_of_one_le₀ hz'
    · intro h
      have := norm_refl z
      rw [h, norm_zero] at this
      exact (inv_pos.2 hpos).ne' this.symm
  have hmaps : ∀ z ∈ {z : ℂ | 1 ≤ ‖z‖}, φ (refl z) ∈ closedBall 0 1 := fun z hz =>
    hφ ▸ mem_image_of_mem φ (hr z hz).1
  have hne : ∀ z ∈ {z : ℂ | 1 ≤ ‖z‖}, E (φ (refl z)) ≠ 0 := fun z hz h =>
    (hr z hz).2 (φ.injective (hEi (hmaps z hz) hp (h.trans hE0.symm)))
  have hsub : {z : ℂ | 1 ≤ ‖z‖} ⊆ {0}ᶜ := by
    intro z hz h0
    have hz' : (1 : ℝ) ≤ ‖z‖ := hz
    rw [mem_singleton_iff.1 h0, norm_zero] at hz'
    linarith
  refine continuousOn_const.add (ContinuousOn.inv₀ ?_ hne)
  exact hE.comp (φ.continuous.comp_continuousOn (refl_contOn.mono hsub)) hmaps

end Forms

namespace Forms

lemma discE (hJ : JCT) (hS : SqFacts) (hSc : Schoen) (γ : Circle → ℂ)
    (hc : Continuous γ) (hi : Function.Injective γ) :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      (∀ z, ‖z‖ ≤ 1 → (E z ∈ ins (range γ) ↔ ‖z‖ < 1)) ∧
      (∀ y ∈ ins (range γ) ∪ range γ, ∃ z, ‖z‖ ≤ 1 ∧ E z = y) ∧
      ∀ z : Circle, E z = γ z := by
  obtain ⟨e, he, hr, hbd⟩ := discTheorem hJ hS hSc γ hc hi
  let E : ℂ → ℂ := fun z => if h : ‖z‖ ≤ 1 then e ⟨z, mem_closedBall_zero_iff.2 h⟩ else 0
  have hE : ∀ x : closedBall (0 : ℂ) 1, E x = e x := fun x => by
    simp only [E, dif_pos (mem_closedBall_zero_iff.1 x.2)]
  have hEc : ∀ z : Circle, E z = γ z := fun z => by
    rw [← hbd z]; exact hE ⟨z, _⟩
  have hEi : InjOn E (closedBall 0 1) := by
    intro z hz w hw h
    have := he.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) (by rw [← hE, ← hE]; exact h)
    exact congrArg Subtype.val this
  refine ⟨E, ?_, hEi, ?_, ?_, hEc⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (closedBall (0 : ℂ) 1).domRestrict E = e := funext hE
    rw [this]; exact he.continuous
  · intro z hz
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz
    have hm : E z ∈ ins (range γ) ∪ range γ := by
      rw [← hr]; exact ⟨⟨z, hz'⟩, (hE ⟨z, hz'⟩).symm⟩
    constructor
    · intro h
      refine lt_of_le_of_ne hz fun h1 => h.1 ?_
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, (hEc ⟨z, mem_sphere_zero_iff_norm.2 h1⟩).symm⟩
    · intro h
      refine hm.resolve_right ?_
      rintro ⟨u, hu⟩
      have h2 : E z = E u := by rw [hEc u, hu]
      have hu' : (u : ℂ) ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, Circle.norm_coe]
      have := hEi hz' hu' h2
      rw [this, Circle.norm_coe] at h
      exact lt_irrefl _ h
  · intro y hy
    rw [← hr] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, mem_closedBall_zero_iff.1 x.2, hE x⟩

end Forms

open Forms in
theorem planeTheorem (hJ : JCT) (hS : SqFacts) (hSc : Schoen) (γ : Circle → ℂ)
    (hc : Continuous γ) (hi : Function.Injective γ) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z : Circle, Φ z = γ z) ∧ Φ '' ball 0 1 = ins (range γ) := by
  set C := range γ with hCdef
  have hCJ : IsJordan C := ⟨γ, hc, hi, rfl⟩
  obtain ⟨-, hconn, -, -, -⟩ := hJ C hCJ
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  obtain ⟨E, hEc, hEi, hEins, hEs, hEb⟩ := discE hJ hS hSc γ hc hi
  have hz₀C : z₀ ∉ C := hz₀.1
  have hne : ∀ z, γ z - z₀ ≠ 0 := fun z h => hz₀C ⟨z, sub_eq_zero.1 h⟩
  have hinj : Function.Injective (inv z₀) := fun a b h => sub_left_inj.1 (inv_inj.1 h)
  have hγ'c : Continuous (fun z => inv z₀ (γ z)) := (hc.sub continuous_const).inv₀ hne
  have hγ'i : Function.Injective (fun z => inv z₀ (γ z)) := hinj.comp hi
  have hC' : range (fun z => inv z₀ (γ z)) = inv z₀ '' C := by
    rw [hCdef, ← range_comp]; rfl
  obtain ⟨E', hE'c, hE'i, hE'ins, hE's, hE'b⟩ := discE hJ hS hSc _ hγ'c hγ'i
  rw [hC'] at hE'ins hE's
  have h0 : (0 : ℂ) ∈ ins (inv z₀ '' C) := insInv_sup hJ C hCJ z₀ hz₀ (Or.inr rfl)
  obtain ⟨p, hp1, hp⟩ := hE's 0 (Or.inl h0)
  have hp' : ‖p‖ < 1 := (hE'ins p hp1).1 (hp ▸ h0)
  obtain ⟨φ, hφ0, hφc, hφb, hφcb⟩ := coneHomeo p hp'
  have hpm : φ 0 ∈ closedBall (0 : ℂ) 1 := by rw [hφ0]; exact mem_closedBall_zero_iff.2 hp1
  have hE0 : E' (φ 0) = 0 := by rw [hφ0, hp]
  have hout := outer_contOn E' hE'c hE'i φ hφcb hpm hE0 z₀
  have hq : ∀ w : ℂ, 1 < ‖w‖ → ‖φ (refl w)‖ < 1 ∧ φ (refl w) ≠ p := by
    intro w hw
    have hr : ‖refl w‖ < 1 := by rw [norm_refl]; exact inv_lt_one_of_one_lt₀ hw
    refine ⟨?_, fun h => ?_⟩
    · have : φ (refl w) ∈ φ '' ball 0 1 := mem_image_of_mem φ (mem_ball_zero_iff.2 hr)
      rw [hφb] at this; exact mem_ball_zero_iff.1 this
    · rw [← hφ0] at h
      have h2 := norm_refl w
      rw [φ.injective h, norm_zero] at h2
      have : 0 < ‖w‖ := by linarith
      exact (inv_pos.2 this).ne' h2.symm
  have hEq : ∀ w : ℂ, 1 < ‖w‖ → z₀ + (E' (φ (refl w)))⁻¹ ∈ Cᶜ \ ins C := by
    intro w hw
    obtain ⟨h1, h2⟩ := hq w hw
    have hin : E' (φ (refl w)) ∈ ins (inv z₀ '' C) := (hE'ins _ h1.le).2 h1
    have hne0 : E' (φ (refl w)) ≠ 0 := by
      rw [← hp]; intro h
      exact h2 (hE'i (mem_closedBall_zero_iff.2 h1.le) (mem_closedBall_zero_iff.2 hp1) h)
    rcases insInv_sub hJ C hCJ z₀ hz₀ hin with ⟨x, hx, hxe⟩ | h
    · rw [← hxe]; simpa [inv] using hx
    · exact absurd h hne0
  let f : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then E z else z₀ + (E' (φ (refl z)))⁻¹
  have hfc : Continuous f := by
    refine continuous_if_le continuous_norm continuous_const
      (hEc.mono fun z hz => mem_closedBall_zero_iff.2 hz) hout ?_
    intro z hz
    have hu := hEb ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    have hu' := hE'b ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    simp only [] at hu hu'
    rw [refl_circle z hz, hφc z hz, hu', hu]
    simp [inv]
  have hfin : ∀ z, ‖z‖ ≤ 1 → f z = E z := fun z hz => if_pos hz
  have hfout : ∀ z, 1 < ‖z‖ → f z = z₀ + (E' (φ (refl z)))⁻¹ := fun z hz =>
    if_neg (not_le.2 hz)
  have hfi : Function.Injective f := by
    intro z w h
    rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
    · rw [hfin z hz, hfin w hw] at h
      exact hEi (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hw) h
    · have h1 := hEq w hw
      rw [← hfout w hw, ← h, hfin z hz] at h1
      rcases lt_or_eq_of_le hz with hz' | hz'
      · exact absurd ((hEins z hz).2 hz') h1.2
      · exact absurd ⟨⟨z, mem_sphere_zero_iff_norm.2 hz'⟩, (hEb _).symm⟩ h1.1
    · have h1 := hEq z hz
      rw [← hfout z hz, h, hfin w hw] at h1
      rcases lt_or_eq_of_le hw with hw' | hw'
      · exact absurd ((hEins w hw).2 hw') h1.2
      · exact absurd ⟨⟨w, mem_sphere_zero_iff_norm.2 hw'⟩, (hEb _).symm⟩ h1.1
    · rw [hfout z hz, hfout w hw] at h
      have h2 := inv_inj.1 (add_left_cancel h)
      have := hE'i (mem_closedBall_zero_iff.2 (hq z hz).1.le)
        (mem_closedBall_zero_iff.2 (hq w hw).1.le) h2
      have := φ.injective this
      rw [← refl_refl z, this, refl_refl]
  have hfs : Function.Surjective f := by
    intro y
    by_cases hy : y ∈ ins C ∪ C
    · obtain ⟨z, hz, rfl⟩ := hEs y hy
      exact ⟨z, hfin z hz⟩
    have hyO : y ∈ Cᶜ \ ins C := ⟨fun h => hy (Or.inr h), fun h => hy (Or.inl h)⟩
    have hiy := insInv_sup hJ C hCJ z₀ hz₀ (Or.inl ⟨y, hyO, rfl⟩)
    obtain ⟨q, hq1, hqe⟩ := hE's _ (Or.inl hiy)
    have hq' : ‖q‖ < 1 := (hE'ins q hq1).1 (hqe ▸ hiy)
    have hyz : y ≠ z₀ := fun h => hyO.2 (h ▸ hz₀)
    have hqp : q ≠ p := by
      rintro rfl
      rw [hp] at hqe
      exact inv_ne_zero (sub_ne_zero.2 hyz) hqe.symm
    set r := φ.symm q
    have hr : ‖r‖ < 1 := by
      have : q ∈ φ '' ball 0 1 := by rw [hφb]; exact mem_ball_zero_iff.2 hq'
      obtain ⟨x, hx, hxq⟩ := this
      rw [show r = x by show φ.symm q = x; rw [← hxq]; exact φ.symm_apply_apply x]
      exact mem_ball_zero_iff.1 hx
    have hr0 : r ≠ 0 := by
      intro h
      apply hqp
      rw [← hφ0, ← h]; exact (φ.apply_symm_apply q).symm
    have hn : 1 < ‖refl r‖ := by
      rw [norm_refl]; exact (one_lt_inv₀ (norm_pos_iff.2 hr0)).2 hr
    refine ⟨refl r, ?_⟩
    rw [hfout _ hn, refl_refl, φ.apply_symm_apply, hqe]
    simp [inv]
  have hft : Filter.Tendsto f (Filter.cocompact ℂ) (Filter.cocompact ℂ) := by
    have hr0 : Filter.Tendsto refl (Filter.cocompact ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_refl]
      exact tendsto_norm_cocompact_atTop.inv_tendsto_atTop
    have hev1 : ∀ᶠ z in Filter.cocompact ℂ, 1 < ‖z‖ :=
      tendsto_norm_cocompact_atTop.eventually_gt_atTop 1
    have hφr : Filter.Tendsto (fun z => φ (refl z)) (Filter.cocompact ℂ)
        (𝓝[closedBall 0 1] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← hφ0]; exact (φ.continuous.tendsto 0).comp hr0
      · filter_upwards [hev1] with z hz
        exact mem_closedBall_zero_iff.2 (hq z hz).1.le
    have hE'r : Filter.Tendsto (fun z => E' (φ (refl z))) (Filter.cocompact ℂ) (𝓝 0) := by
      rw [← hp]; exact (hE'c p (mem_closedBall_zero_iff.2 hp1)).tendsto.comp hφr
    have hnr : Filter.Tendsto (fun z => ‖E' (φ (refl z))‖) (Filter.cocompact ℂ)
        (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hE'r.norm, ?_⟩
      filter_upwards [hev1] with z hz
      refine norm_pos_iff.2 fun h => (hq z hz).2 ?_
      rw [← hp] at h
      exact hE'i (mem_closedBall_zero_iff.2 (hq z hz).1.le) (mem_closedBall_zero_iff.2 hp1) h
    have hinf := Filter.tendsto_atTop_add_const_right _ (-‖z₀‖) hnr.inv_tendsto_nhdsGT_zero
    suffices h : Filter.Tendsto f (Filter.cocompact ℂ) (Bornology.cobounded ℂ) by
      rwa [Metric.cobounded_eq_cocompact] at h
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine Filter.tendsto_atTop_mono' _ ?_ hinf
    filter_upwards [hev1] with z hz
    rw [hfout z hz]
    have h1 := norm_add_le (z₀ + (E' (φ (refl z)))⁻¹) (-z₀)
    rw [show z₀ + (E' (φ (refl z)))⁻¹ + -z₀ = (E' (φ (refl z)))⁻¹ by ring, norm_neg,
      norm_inv] at h1
    simp only [Pi.inv_apply]
    linarith
  obtain ⟨Φ, hΦ⟩ := homeo_of_proper f hfc ⟨hfi, hfs⟩ hft
  refine ⟨Φ, fun z => ?_, ?_⟩
  · rw [hΦ, hfin _ (by rw [Circle.norm_coe]), hEb]
  · ext y
    rw [hΦ]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := mem_ball_zero_iff.1 hz
      rw [hfin z hz'.le]; exact (hEins z hz'.le).2 hz'
    · intro hy
      obtain ⟨z, hz, rfl⟩ := hEs y (Or.inl hy)
      exact ⟨z, mem_ball_zero_iff.2 ((hEins z hz).1 hy), hfin z hz⟩

namespace Forms

lemma disc_log (e : closedBall (0 : ℂ) 1 → ℂ) (hc : Continuous e) (z : ℂ)
    (hz : ∀ x, e x ≠ z) :
    ∃ L : closedBall (0 : ℂ) 1 → ℂ, Continuous L ∧ ∀ x, Complex.exp (L x) = e x - z := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).locallyPathConnectedSpace
  let f : C(closedBall (0 : ℂ) 1, {w : ℂ // w ≠ 0}) :=
    ⟨fun x => ⟨e x - z, sub_ne_zero.2 (hz x)⟩, (hc.sub continuous_const).subtype_mk _⟩
  let a₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have he : (⟨_, (Complex.log (e a₀ - z)).exp_ne_zero⟩ : {w : ℂ // w ≠ 0}) = f a₀ :=
    Subtype.ext (Complex.exp_log (sub_ne_zero.2 (hz a₀)))
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f a₀ _ he
  exact ⟨F, F.continuous, fun x => congrArg Subtype.val (congrFun hF x)⟩

end Forms

open Forms in
/-- invariance of domain for a disc in the plane -/
theorem planeDomain (hJ : JCT) (hL : LogCrit) (e : closedBall (0 : ℂ) 1 → ℂ)
    (hc : Continuous e) (hi : Function.Injective e) :
    IsOpen (e '' (Subtype.val ⁻¹' ball 0 1)) ∧
      e '' (Subtype.val ⁻¹' ball 0 1) = ins (e '' (Subtype.val ⁻¹' sphere 0 1)) := by
  classical
  set U := e '' (Subtype.val ⁻¹' ball (0 : ℂ) 1) with hUdef
  set J := e '' (Subtype.val ⁻¹' sphere (0 : ℂ) 1) with hJdef
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hJJ : IsJordan J := by
    refine ⟨fun z : Circle => e ⟨z, by simp [Circle.norm_coe]⟩,
      hc.comp (continuous_subtype_val.subtype_mk fun z : Circle => by simp [Circle.norm_coe]),
      fun z w h => ?_, ?_⟩
    · exact Circle.ext (congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) (hi h))
    · ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨_, by simp [Circle.norm_coe], rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨hJo, hJc, -, -, -⟩ := hJ J hJJ
  have hJD : J ⊆ range e := image_subset_range _ _
  have hDc : ∀ z, z ∉ range e → z ∉ ins J := by
    intro z hz hzJ
    have hk : IsCompact (range e) := isCompact_range hc
    obtain ⟨L, hLc, hLe⟩ := disc_log e hc z (fun x h => hz ⟨x, h⟩)
    let Ψ : closedBall (0 : ℂ) 1 ≃ₜ range e :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective e hi) (hc.subtype_mk _)
    have hΨ : ∀ w (hw : w ∈ range e), e (Ψ.symm ⟨w, hw⟩) = w := fun w hw =>
      congrArg Subtype.val (Ψ.apply_symm_apply ⟨w, hw⟩)
    let g : ℂ → ℂ := fun w => if h : w ∈ range e then L (Ψ.symm ⟨w, h⟩) else 0
    have hg : ContinuousOn g (range e) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (range e).domRestrict g = L ∘ Ψ.symm := by
        funext w; simp only [Set.domRestrict, Function.comp, g, dif_pos w.2]
      rw [this]; exact hLc.comp Ψ.symm.continuous
    have hnot := (hL (range e) z hk hz).2 ⟨g, hg, fun w hw => by
      simp only [g, dif_pos hw]; rw [hLe, hΨ]⟩
    apply hnot
    refine ⟨hz, hzJ.2.subset ?_⟩
    exact connectedComponentIn_mono _ (compl_subset_compl.2 hJD)
  obtain ⟨x₀, hx₀⟩ := hJc.nonempty
  have hUJ : U ⊆ Jᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have := hi he
    rw [this] at hy
    rw [mem_preimage, mem_ball_zero_iff] at hx
    rw [mem_preimage, mem_sphere_zero_iff_norm] at hy
    linarith
  have hinsU : ins J ⊆ U := by
    intro x hx
    by_contra hxU
    have hxD : x ∈ range e := by
      by_contra h; exact hDc x h hx
    obtain ⟨y, rfl⟩ := hxD
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 y.2) with h | h
    · exact hxU ⟨y, mem_ball_zero_iff.2 h, rfl⟩
    · exact hx.1 ⟨y, mem_sphere_zero_iff_norm.2 h, rfl⟩
  have hUp : IsPreconnected U := by
    have hS : IsPreconnected (Subtype.val ⁻¹' ball (0 : ℂ) 1 : Set (closedBall (0 : ℂ) 1)) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 ball_subset_closedBall]
      exact isPreconnected_ball
    exact hS.image e hc.continuousOn
  have hx₀U := hinsU hx₀
  have hUins : U ⊆ ins J := by
    intro u hu
    have hsub := hUp.subset_connectedComponentIn hx₀U hUJ
    refine ⟨hUJ hu, ?_⟩
    rw [← connectedComponentIn_eq (hsub hu)]
    exact hx₀.2
  have heq : U = ins J := Subset.antisymm hUins hinsU
  exact ⟨heq ▸ hJo, heq⟩

namespace Forms

lemma ins_right (J : Set ℂ) (hJ : J ⊆ {z | 0 ≤ z.re}) : ins J ⊆ {z | 0 < z.re} := by
  intro z hz
  by_contra hlt
  simp only [mem_setOf_eq, not_lt] at hlt
  set L : Set ℂ := {w | w.re < 0}
  have hLc : Convex ℝ L := convex_halfSpace_lt
    (f := Complex.reLm) Complex.reLm.isLinear 0
  have hzcl : z ∈ closure L := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨z - ((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
    · show (z - ((ε / 2 : ℝ) : ℂ)).re < 0
      simp <;> linarith
    · rw [dist_eq_norm]; simp [abs_of_pos hε] <;> linarith
  have hpre : IsPreconnected (insert z L) :=
    hLc.isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset hzcl subset_closure)
  have hsub : insert z L ⊆ Jᶜ := by
    refine insert_subset hz.1 ?_
    intro w hw hwJ
    have := hJ hwJ
    simp only [mem_setOf_eq] at this
    exact absurd hw (not_lt.2 this)
  have hcomp := hpre.subset_connectedComponentIn (mem_insert _ _) hsub
  have hb : Bornology.IsBounded L := hz.2.subset ((subset_insert _ _).trans hcomp)
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  set w : ℂ := ((-(|R| + 1) : ℝ) : ℂ) with hwdef
  have hre : w.re = -(|R| + 1) := by simp [w]
  have hw : w ∈ L := by
    show w.re < 0
    rw [hre]; linarith [abs_nonneg R]
  have h1 := Complex.abs_re_le_norm w
  rw [hre, abs_neg, abs_of_pos (by positivity)] at h1
  have h2 := mem_closedBall_zero_iff.1 (hR hw)
  linarith [le_abs_self R]

end Forms

open Forms in
/-- an embedded circle in the closed half-plane bounds an embedded disc in the half-plane -/
theorem halfPlane (hJ : JCT) (hS : SqFacts) (hSc : Schoen)
    (c : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanHalfSpace 2)
    (hc : Topology.IsEmbedding c) :
    ∃ F : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanHalfSpace 2,
      Topology.IsEmbedding F ∧
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        F ⟨u, sphere_subset_closedBall u.2⟩ = c u := by
  let R := Complex.orthonormalBasisOneI.repr
  have hR0 : ∀ z, R z 0 = z.re := fun z => by simp [R]
  have hn : ∀ z, ‖R z‖ = ‖z‖ := R.norm_map
  have hn' : ∀ x, ‖R.symm x‖ = ‖x‖ := R.symm.norm_map
  have hcm : ∀ z : Circle, R z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, hn, Circle.norm_coe]
  let γ : Circle → ℂ := fun z => R.symm (c ⟨R z, hcm z⟩).1
  have hγc : Continuous γ :=
    R.symm.continuous.comp (continuous_subtype_val.comp (hc.continuous.comp
      ((R.continuous.comp continuous_subtype_val).subtype_mk hcm)))
  have hγi : Function.Injective γ := by
    intro z w h
    have h1 := Subtype.ext (R.symm.injective h)
    have h2 := congrArg Subtype.val (hc.injective h1)
    exact Circle.ext (R.injective h2)
  have hup : range γ ⊆ {z | 0 ≤ z.re} := by
    rintro _ ⟨z, rfl⟩
    show 0 ≤ (R.symm (c ⟨R z, hcm z⟩).1).re
    rw [← hR0, R.apply_symm_apply]
    exact (c ⟨R z, hcm z⟩).2
  obtain ⟨e, he, hr, hbd⟩ := discTheorem hJ hS hSc γ hγc hγi
  have hue : ∀ x, 0 ≤ (e x).re := by
    intro x
    have : e x ∈ range e := ⟨x, rfl⟩
    rw [hr] at this
    rcases this with h | h
    · exact (ins_right _ hup h).le
    · exact hup h
  have hmm : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      R.symm x ∈ closedBall (0 : ℂ) 1 := fun x => by
    rw [mem_closedBall_zero_iff, hn']; exact mem_closedBall_zero_iff.1 x.2
  let m : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → closedBall (0 : ℂ) 1 :=
    fun x => ⟨R.symm x, hmm x⟩
  have hm : Topology.IsEmbedding m := by
    refine Topology.IsEmbedding.subtypeVal.of_comp_iff.1 ?_
    exact R.symm.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  let E : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanHalfSpace 2 :=
    fun x => ⟨R (e (m x)), by rw [hR0]; exact hue _⟩
  refine ⟨E, ?_, fun x => ?_⟩
  · refine (Topology.IsEmbedding.subtypeVal (p := fun y : EuclideanSpace ℝ (Fin 2) =>
      0 ≤ y 0)).of_comp_iff.1 ?_
    exact R.toHomeomorph.isEmbedding.comp (he.comp hm)
  · have hx : R.symm x ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, hn']; exact mem_sphere_zero_iff_norm.1 x.2
    have h1 : e (m ⟨x, sphere_subset_closedBall x.2⟩) = γ ⟨R.symm x, hx⟩ :=
      hbd ⟨R.symm x, hx⟩
    apply Subtype.ext
    show R (e (m ⟨x, sphere_subset_closedBall x.2⟩)) = (c x).1
    rw [h1]
    show R (R.symm (c ⟨R (R.symm x), _⟩).1) = (c x).1
    rw [R.apply_symm_apply]
    congr 2
    exact Subtype.ext (R.apply_symm_apply x)

end Schoenflies
