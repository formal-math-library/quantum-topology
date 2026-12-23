import Canon.TangleGeneral.Generation.Proofs.Arc.Member
import Canon.TangleGeneral.Generation.Proofs.Pair.FormCentre

/-!
# Members which are pair curves

A pair curve in a cell between given intervals is parametrised by horizontal length from its least
slope, on a bounded interval of times inside the outer levels, moves forward along a covector,
stays over the cell in the first directions and has a pair profile as its height.  A set of
points with marks is a pair member when it is such a curve and the marks are positive on the
velocity.  This speaks of one member only.  The members of a family with the form of a pair are
pair members.

## Main definitions

* `TangleGeneral.Generation.IsPairCurveIn a b c D γ`: the curves.
* `TangleGeneral.Generation.IsPairMember a b S w`: the members.
* `TangleGeneral.Generation.memberMark σ s`: the marks of one member.

## Main results

* `TangleGeneral.IsPairProfile.comp_mul`, `restrict_levels`: changes of the interval of a profile.
* `TangleGeneral.Generation.PairArc.IsFormOf.isPairMember`: members of forms are pair members.
-/

open Set HigherBord HigherTangle
open scoped ContDiff Matrix

noncomputable section

namespace TangleGeneral

namespace IsPairProfile

variable {D : Set ℝ} {bot lo hi top : ℝ} {h : ℝ → ℝ}

/-- A pair profile in a positive scale of time. -/
theorem comp_mul (hh : IsPairProfile D bot lo hi top h) {r : ℝ} (hr : 0 < r) :
    IsPairProfile ((r * ·) ⁻¹' D) bot lo hi top fun v ↦ h (r * v) := by
  have h₁ : deriv (fun v ↦ h (r * v)) = fun v ↦ r * deriv h (r * v) :=
    funext fun v ↦ deriv_comp_mul_left r h v
  have h₂ : deriv (deriv fun v ↦ h (r * v)) = fun v ↦ r * (r * deriv (deriv h) (r * v)) := by
    rw [h₁]
    funext v
    rw [deriv_const_mul_field, deriv_comp_mul_left r (deriv h) v, smul_eq_mul]
  have h₃ : deriv (deriv (deriv fun v ↦ h (r * v))) 0 =
      r * (r * (r * deriv (deriv (deriv h)) 0)) := by
    rw [h₂, deriv_const_mul_field, deriv_const_mul_field,
      deriv_comp_mul_left r (deriv (deriv h)) 0, smul_eq_mul, mul_zero]
  have hpull : ∀ u ∈ D, r⁻¹ * u ∈ (r * ·) ⁻¹' D := fun u hu ↦
    show r * (r⁻¹ * u) ∈ D by rwa [mul_inv_cancel_left₀ hr.ne']
  refine
    { smooth := hh.smooth.comp (contDiffOn_const.mul contDiffOn_id) fun _ hv ↦ hv
      second_neg := fun v hv hv0 ↦ ?_
      second_pos := fun v hv hv0 ↦ ?_
      third_pos := h₃ ▸ by have := hh.third_pos; positivity
      rise_left := ?_
      rise_right := ?_
      below := fun v hv hv0 ↦ hh.below _ hv (mul_nonpos_of_nonneg_of_nonpos hr.le hv0)
      above := fun v hv hv0 ↦ hh.above _ hv (mul_nonneg hr.le hv0)
      exit_bot := fun y hy ↦ ?_
      exit_top := fun y hy ↦ ?_ }
  · simp only [h₂]
    exact mul_neg_of_pos_of_neg hr
      (mul_neg_of_pos_of_neg hr (hh.second_neg _ hv (mul_neg_of_pos_of_neg hr hv0)))
  · simp only [h₂]
    exact mul_pos hr (mul_pos hr (hh.second_pos _ hv (mul_pos hr hv0)))
  · obtain ⟨a, ha, ha0, had⟩ := hh.rise_left
    refine ⟨r⁻¹ * a, hpull a ha, mul_neg_of_pos_of_neg (inv_pos.2 hr) ha0, ?_⟩
    simp only [h₁, mul_inv_cancel_left₀ hr.ne']
    exact mul_pos hr had
  · obtain ⟨a, ha, ha0, had⟩ := hh.rise_right
    refine ⟨r⁻¹ * a, hpull a ha, mul_pos (inv_pos.2 hr) ha0, ?_⟩
    simp only [h₁, mul_inv_cancel_left₀ hr.ne']
    exact mul_pos hr had
  · obtain ⟨a, ha, hab⟩ := hh.exit_bot y hy
    exact ⟨r⁻¹ * a, hpull a ha, fun v hv hva ↦ hab _ hv ((le_inv_mul_iff₀ hr).1 hva)⟩
  · obtain ⟨a, ha, hab⟩ := hh.exit_top y hy
    exact ⟨r⁻¹ * a, hpull a ha, fun v hv hva ↦ hab _ hv ((inv_mul_le_iff₀ hr).1 hva)⟩

/-- A pair profile on the times at which it is strictly between its outer levels. -/
theorem restrict_levels (hh : IsPairProfile D bot lo hi top h) (hD : IsOpen D)
    (hc : D.OrdConnected) (h0 : (0 : ℝ) ∈ D) (hbot : bot < lo) (htop : hi < top) :
    IsPairProfile (D ∩ h ⁻¹' Ioo bot top) bot lo hi top h := by
  have hlo := hh.above 0 h0 le_rfl
  have hhi := hh.below 0 h0 le_rfl
  have hleft : ∀ y, bot < y →
      ∃ w ∈ D ∩ h ⁻¹' Ioo bot top, w < 0 ∧ h w < y ∧ h w ≤ lo := fun y hy ↦ by
    obtain ⟨z, hz, hz'⟩ := exists_between (lt_min hy hbot)
    obtain ⟨a, ha, hab⟩ := hh.exit_bot z hz
    have hz0 : z < h 0 := (hz'.trans_le (min_le_right _ _)).trans hlo
    have ha0 : a < 0 := not_le.1 fun h' ↦ (hab 0 h0 h').not_gt hz0
    obtain ⟨w, hw, hwz⟩ := intermediate_value_Ioo ha0.le
      (hh.smooth.continuousOn.mono (hc.out ha h0))
      ⟨hab a ha le_rfl, hz0⟩
    exact ⟨w, ⟨hc.out ha h0 (Ioo_subset_Icc_self hw), hwz.symm ▸ hz,
      hwz.symm ▸ (hz0.trans hhi).trans htop⟩, hw.2, hwz.symm ▸ hz'.trans_le (min_le_left _ _),
      hwz.symm ▸ (hz'.trans_le (min_le_right _ _)).le⟩
  have hright : ∀ y, y < top →
      ∃ w ∈ D ∩ h ⁻¹' Ioo bot top, 0 < w ∧ y < h w ∧ hi ≤ h w := fun y hy ↦ by
    obtain ⟨z, hz', hz⟩ := exists_between (max_lt hy htop)
    obtain ⟨b, hb, hbb⟩ := hh.exit_top z hz
    have hz0 : h 0 < z := hhi.trans ((le_max_right _ _).trans_lt hz')
    have hb0 : 0 < b := not_le.1 fun h' ↦ (hbb 0 h0 h').not_gt hz0
    obtain ⟨w, hw, hwz⟩ := intermediate_value_Ioo hb0.le
      (hh.smooth.continuousOn.mono (hc.out h0 hb))
      ⟨hz0, hbb b hb le_rfl⟩
    exact ⟨w, ⟨hc.out h0 hb (Ioo_subset_Icc_self hw), hwz.symm ▸ hbot.trans (hlo.trans hz0),
      hwz.symm ▸ hz⟩, hw.1, hwz.symm ▸ (le_max_left _ _).trans_lt hz',
      hwz.symm ▸ ((le_max_right _ _).trans_lt hz').le⟩
  refine
    { hh with
      smooth := hh.smooth.mono inter_subset_left
      second_neg := fun v hv ↦ hh.second_neg v hv.1
      second_pos := fun v hv ↦ hh.second_pos v hv.1
      rise_left := ?_
      rise_right := ?_
      below := fun v hv ↦ hh.below v hv.1
      above := fun v hv ↦ hh.above v hv.1
      exit_bot := fun y hy ↦ ?_
      exit_top := fun y hy ↦ ?_ }
  · obtain ⟨w, hw, hw0, -, hwl⟩ := hleft lo hbot
    exact ⟨w, hw, hw0, hh.deriv_pos_of_le hD hc h0 hw.1 hwl⟩
  · obtain ⟨w, hw, hw0, -, hwl⟩ := hright hi htop
    exact ⟨w, hw, hw0, hh.deriv_pos_of_ge hD hc h0 hw.1 hwl⟩
  · obtain ⟨w, hw, -, hwy, hwl⟩ := hleft y hy
    refine ⟨w, hw, fun v hv hvw ↦ ?_⟩
    rcases hvw.eq_or_lt with rfl | hlt
    exacts [hwy, ((hh.lt_iff_lt_of_le hD hc h0 hw.1 hwl hv.1).2 hlt).trans hwy]
  · obtain ⟨w, hw, -, hwy, hwl⟩ := hright y hy
    refine ⟨w, hw, fun v hv hwv ↦ ?_⟩
    rcases hwv.eq_or_lt with rfl | hlt
    exacts [hwy, hwy.trans ((hh.lt_iff_lt_of_ge hD hc h0 hw.1 hwl hv.1).2 hlt)]

end IsPairProfile

namespace Generation

variable {k : ℕ} {K : Fin (k + 1) → ℕ}

/-- A pair curve in the cell `c` between the intervals from `a` to `b`, by horizontal length from
its least slope. -/
structure IsPairCurveIn (a b : ∀ i, Fin (K i + 1) → ℝ) (c : ∀ i, Fin (K i)) (D : Set ℝ)
    (γ : ℝ → Fin (k + 1) → ℝ) : Prop where
  /-- The times form an open set. -/
  isOpen : IsOpen D
  /-- The times form an interval. -/
  ordConnected : D.OrdConnected
  /-- Time `0` is one of them. -/
  zero_mem : (0 : ℝ) ∈ D
  /-- The times are bounded. -/
  bounded : ∃ R, ∀ v ∈ D, |v| ≤ R
  /-- The curve is smooth. -/
  smooth : ContDiffOn ℝ ∞ γ D
  /-- The horizontal speed is one. -/
  speed : ∀ v ∈ D, ∑ i : Fin k, deriv (fun u ↦ γ u i.castSucc) v ^ 2 = 1
  /-- One covector is positive on all horizontal velocities. -/
  forward : ∃ ξ : Fin k → ℝ, ∀ v ∈ D, 0 < ξ ⬝ᵥ fun i ↦ deriv (fun u ↦ γ u i.castSucc) v
  /-- The curve stays over the cell in the first directions. -/
  cell : ∀ v ∈ D, ∀ i : Fin k,
    γ v i.castSucc ∈ Ioo (b i.castSucc (c i.castSucc).castSucc) (a i.castSucc (c i.castSucc).succ)
  /-- The height stays inside the outer levels. -/
  inside : ∀ v ∈ D, γ v (Fin.last k) ∈ Ioo (a (Fin.last k) 0) (b (Fin.last k) (Fin.last _))
  /-- The height is a pair profile in the gap. -/
  profile : IsPairProfile D (a (Fin.last k) 0) (b (Fin.last k) (c (Fin.last k)).castSucc)
    (a (Fin.last k) (c (Fin.last k)).succ) (b (Fin.last k) (Fin.last _))
    fun v ↦ γ v (Fin.last k)

/-- **A member is a pair curve** with marks positive on its velocity. -/
def IsPairMember (a b : ∀ i, Fin (K i + 1) → ℝ) (S : Set (Fin (k + 1) → ℝ))
    (w : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ) : Prop :=
  ∃ c D γ, IsPairCurveIn a b c D γ ∧ γ '' D = S ∧ ∀ v ∈ D, 0 < w (γ v) ⬝ᵥ deriv γ v

/-- Only the marks at the points of the member matter. -/
theorem IsPairMember.congr {a b : ∀ i, Fin (K i + 1) → ℝ} {S : Set (Fin (k + 1) → ℝ)}
    {w w' : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ} (h : IsPairMember a b S w) (he : EqOn w w' S) :
    IsPairMember a b S w' := by
  obtain ⟨c, D, γ, hγ, hS, hw⟩ := h
  exact ⟨c, D, γ, hγ, hS, fun v hv ↦ he (hS ▸ mem_image_of_mem γ hv) ▸ hw v hv⟩

variable {l : ℕ} {kk : Fin (k + 1) → ℕ}

open Classical in
/-- The marks of one member of a marked family, `0` off the member. -/
def memberMark (σ : MarkedSimplex kk l) (s : ExtSimplex l) (y : Fin (k + 1) → ℝ) :
    Fin (k + 1) → ℝ :=
  if h : ((0 : Fin 0 → ℝ), y, s) ∈ σ.M then σ.markAt h else 0

/-- On the member these are its marks. -/
theorem memberMark_of_mem {σ : MarkedSimplex kk l} {s : ExtSimplex l} {y : Fin (k + 1) → ℝ}
    (h : ((0 : Fin 0 → ℝ), y, s) ∈ σ.M) : memberMark σ s y = σ.markAt h :=
  dif_pos h

/-- **The members of a form of a pair are pair members.** -/
theorem PairArc.IsFormOf.isPairMember {A : PairArc k l} {σ : MarkedSimplex kk l}
    {c : ∀ i, Fin (kk i)} (hA : A.IsFormOf σ c) (s : ExtSimplex l) :
    IsPairMember (fun i j ↦ (σ.I i).a j s) (fun i j ↦ (σ.I i).b j s) (memberSet σ s)
      (memberMark σ s) := by
  set S := ∑ i : Fin k, deriv (fun u ↦ A.path (u, s.1) i.castSucc) 0 ^ 2 with hS
  obtain ⟨ξ, hξ⟩ := A.forward s
  have hS0 : 0 < S := by
    refine (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).lt_of_ne fun h ↦
      (hξ 0 (A.zero_mem s)).ne' (Finset.sum_eq_zero fun i hi ↦ ?_)
    exact mul_eq_zero_of_right _ (pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h.symm i hi))
  set r := (√S)⁻¹ with hr'
  have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hS0)
  set γ : ℝ → Fin (k + 1) → ℝ := fun v ↦ A.path (r * v, s.1)
  set D : Set ℝ := (r * ·) ⁻¹' A.boxTimes σ s
  have hv₁ : ∀ v i, deriv (fun u ↦ γ u i) v = r * deriv (fun u ↦ A.path (u, s.1) i) (r * v) :=
    fun v i ↦ deriv_comp_mul_left r (fun u ↦ A.path (u, s.1) i) v
  have hI : (σ.I (Fin.last k)).a 0 s < (σ.I (Fin.last k)).b (c (Fin.last k)).castSucc s :=
    ((σ.I (Fin.last k)).lt 0 s).trans_le ((σ.I (Fin.last k)).b_mono _ _ (Fin.zero_le _) s)
  have hI' : (σ.I (Fin.last k)).a (c (Fin.last k)).succ s <
      (σ.I (Fin.last k)).b (Fin.last _) s :=
    ((σ.I (Fin.last k)).lt _ s).trans_le ((σ.I (Fin.last k)).b_mono _ _ (Fin.le_last _) s)
  have hbox : A.boxTimes σ s = A.times s ∩ A.height s ⁻¹'
      Ioo ((σ.I (Fin.last k)).a 0 s) ((σ.I (Fin.last k)).b (Fin.last _) s) :=
    Set.ext fun v ↦ hA.mem_boxTimes_iff s
  refine ⟨c, D, γ, ?_, ?_, fun v hv ↦ ?_⟩
  · exact
      { isOpen := (hA.isOpen_boxTimes s).preimage (continuous_const.mul continuous_id)
        ordConnected := (hA.ordConnected_boxTimes s).preimage_mono
          (monotone_mul_left_of_nonneg hr.le)
        zero_mem := show r * 0 ∈ A.boxTimes σ s from (mul_zero r).symm ▸ hA.zero_mem_boxTimes s
        bounded := by
          obtain ⟨R, hR⟩ := A.bounded s
          refine ⟨R / r, fun v hv ↦ ?_⟩
          have h := hR.self_of_nhds (r * v) hv.1
          rw [abs_mul, abs_of_pos hr] at h
          rwa [le_div_iff₀ hr, mul_comm]
        smooth := (A.contDiffOn_slice s).comp (contDiffOn_const.mul contDiffOn_id) fun _ hv ↦ hv.1
        speed := fun v hv ↦ by
          simp only [hv₁, mul_pow, ← Finset.mul_sum, A.speed s (r * v) hv.1]
          rw [← hS, hr', inv_pow, Real.sq_sqrt hS0.le, inv_mul_cancel₀ hS0.ne']
        forward := ⟨ξ, fun v hv ↦ by
          simp only [hv₁]
          rw [show (fun i : Fin k ↦ r * deriv (fun u ↦ A.path (u, s.1) i.castSucc) (r * v)) =
            r • fun i : Fin k ↦ deriv (fun u ↦ A.path (u, s.1) i.castSucc) (r * v) from rfl,
            dotProduct_smul, smul_eq_mul]
          exact mul_pos hr (hξ _ hv.1)⟩
        cell := fun v hv ↦ hA.cell s _ hv.1
        inside := fun v hv ↦ hv.2 (Fin.last k)
        profile := by
          simp only [D, hbox]
          exact ((hA.profile s).restrict_levels (A.isOpen_times s) (A.ordConnected s)
            (A.zero_mem s) hI hI').comp_mul hr }
  · refine Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact hA.mem_of_mem_boxTimes s hv
    · obtain ⟨hb, u, hu, e⟩ := (hA.carrier _).1 hy
      have hu' : r * (r⁻¹ * u) = u := mul_inv_cancel_left₀ hr.ne' u
      refine ⟨r⁻¹ * u, show r * (r⁻¹ * u) ∈ A.boxTimes σ s from ?_, ?_⟩
      · rw [hu']
        exact ⟨hu, e.symm ▸ hb⟩
      · simpa only [γ, hu'] using e
  · have hm := hA.mem_of_mem_boxTimes s hv
    rw [memberMark_of_mem hm, show deriv γ v = r • A.velocity s (r * v) from
      deriv_comp_mul_left r (fun u ↦ A.path (u, s.1)) v, dotProduct_smul, smul_eq_mul]
    exact mul_pos hr (hA.mark s _ hv.1 hm)

end Generation

end TangleGeneral
