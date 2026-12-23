import Canon.Topology.Plane.JordanSchoenflies.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
open Set Topology Metric

namespace Schoenflies

namespace Jordan

theorem ext_conn (R : ℝ) : IsConnected {w : ℂ | R < ‖w‖} := by
  wlog hR : 0 ≤ R generalizing R
  · have h0 := this 0 le_rfl
    have : {w : ℂ | R < ‖w‖} = univ := by
      ext w; simp only [mem_setOf_eq, mem_univ, iff_true]; linarith [norm_nonneg w]
    rw [this]; exact isConnected_univ
  have h : {w : ℂ | R < ‖w‖} = (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) '' (sphere 0 1 ×ˢ Ioi R) := by
    ext w
    simp only [mem_setOf_eq, mem_image, mem_prod, mem_sphere_iff_norm, sub_zero, mem_Ioi,
      Prod.exists]
    constructor
    · intro hw
      have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
      refine ⟨w / ‖w‖, ‖w‖, ⟨?_, hw⟩, ?_⟩
      · simp [hw0]
      · have : (‖w‖ : ℂ) ≠ 0 := by simpa using hw0
        field_simp
    · rintro ⟨u, t, ⟨hu, ht⟩, rfl⟩
      simp [hu, Complex.norm_real]
      rw [abs_of_pos (by linarith)]; exact ht
  rw [h]
  apply IsConnected.image
  · exact (isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_one).prod
      isConnected_Ioi
  · fun_prop

theorem arc_log {P : Set ℂ} {a b z : ℂ} (hP : IsArc P a b) (hz : z ∉ P) :
    ∃ g : ℂ → ℂ, ContinuousOn g P ∧ ∀ w ∈ P, Complex.exp (g w) = w - z := by
  obtain ⟨γ, hc, hi, rfl, -, -⟩ := hP
  have hne : ∀ t, γ t - z ≠ 0 := fun t h => hz ⟨t, (sub_eq_zero.mp h)⟩
  let δ : C(unitInterval, {w : ℂ // w ≠ 0}) := ⟨fun t => ⟨γ t - z, hne t⟩, by fun_prop⟩
  obtain ⟨Γ, hΓ, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts δ (Complex.log (δ 0))
    (Subtype.ext (Complex.exp_log (δ 0).2).symm)
  have hemb : IsEmbedding γ := (hc.isClosedEmbedding hi).isEmbedding
  let e := hemb.toHomeomorph
  classical
  refine ⟨fun w => if h : w ∈ range γ then Γ (e.symm ⟨w, h⟩) else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    convert Γ.continuous.comp e.symm.continuous using 1
    ext ⟨w, h⟩; exact dif_pos h
  · intro w hw
    simp only [hw, dite_true]
    have h1 := congrArg Subtype.val (congrFun hΓ (e.symm ⟨w, hw⟩))
    have h2 : γ (e.symm ⟨w, hw⟩) = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
    simp only [Function.comp_apply, δ, ContinuousMap.coe_mk] at h1
    rw [h1, h2]

theorem ins_empty_of_log (hL : LogCrit) {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ z ∉ K, ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ w ∈ K, Complex.exp (g w) = w - z) :
    ins K = ∅ := by
  ext z
  simp only [mem_empty_iff_false, iff_false]
  intro hz
  exact ((hL K z hK hz.1).2 (h z hz.1)) hz

theorem arc_ins (hL : LogCrit) {P : Set ℂ} {a b : ℂ} (hP : IsArc P a b) : ins P = ∅ := by
  have hK : IsCompact P := by
    obtain ⟨γ, hc, -, rfl, -, -⟩ := hP; exact isCompact_range hc
  exact ins_empty_of_log hL hK fun z hz => arc_log hP hz

/-- Outside a bounded set, all points with unbounded component lie in one component. -/
theorem outer_comp {K : Set ℂ} {R : ℝ} (hKR : K ⊆ closedBall 0 R) {x : ℂ} (hx : x ∈ Kᶜ \ ins K) :
    connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ ((|R| + 1 : ℝ) : ℂ) := by
  have hS : {w : ℂ | R < ‖w‖} ⊆ Kᶜ := fun w hw hwK => by
    have := hKR hwK; simp only [mem_closedBall, dist_zero_right] at this
    exact absurd hw (not_lt.mpr this)
  have hxK : x ∉ K := hx.1
  have hub : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x) := fun h => hx.2 ⟨hxK, h⟩
  obtain ⟨y, hy, hyR⟩ : ∃ y ∈ connectedComponentIn Kᶜ x, R < ‖y‖ := by
    by_contra hc; simp only [not_exists, not_and, not_lt] at hc
    exact hub ((isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun y hy => by
      simpa using hc y hy)
  have h1 := (ext_conn R).isPreconnected.subset_connectedComponentIn (x := y) hyR hS
  have h0 : ((|R| + 1 : ℝ) : ℂ) ∈ {w : ℂ | R < ‖w‖} := by
    simp only [mem_setOf_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]; linarith [le_abs_self R]
  rw [connectedComponentIn_eq hy, connectedComponentIn_eq (h1 h0)]

theorem compl_conn_of_ins_empty {K : Set ℂ} (hK : Bornology.IsBounded K) (h : ins K = ∅) :
    IsConnected Kᶜ := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  set w0 : ℂ := ((|R| + 1 : ℝ) : ℂ)
  have hw0 : w0 ∈ Kᶜ := fun hw => by
    have := hR hw; simp only [mem_closedBall, dist_zero_right, w0, Complex.norm_real,
      Real.norm_eq_abs] at this
    rw [abs_of_pos (by positivity)] at this; linarith [le_abs_self R]
  have : Kᶜ = connectedComponentIn Kᶜ w0 := by
    refine Subset.antisymm (fun x hx => ?_) (connectedComponentIn_subset _ _)
    have := outer_comp hR (x := x) ⟨hx, by simp [h]⟩
    rw [← this]; exact mem_connectedComponentIn hx
  rw [this]; exact isConnected_connectedComponentIn_iff.mpr hw0

theorem arc_compl_conn (hL : LogCrit) {P : Set ℂ} {a b : ℂ} (hP : IsArc P a b) :
    IsConnected Pᶜ := by
  have hK : IsCompact P := by
    obtain ⟨γ, hc, -, rfl, -, -⟩ := hP; exact isCompact_range hc
  exact compl_conn_of_ins_empty hK.isBounded (arc_ins hL hP)

theorem ins_open {K : Set ℂ} (hK : IsClosed K) : IsOpen (ins K) := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  refine ⟨connectedComponentIn Kᶜ z, fun y hy => ⟨connectedComponentIn_subset _ _ hy, ?_⟩,
    hK.isOpen_compl.connectedComponentIn, mem_connectedComponentIn hz.1⟩
  rw [← connectedComponentIn_eq hy]; exact hz.2

theorem big_mem {R M : ℝ} : ((max M |R| + 1 : ℝ) : ℂ) ∈ {w : ℂ | R < ‖w‖} ∧
    ((max M |R| + 1 : ℝ) : ℂ) ∉ closedBall 0 M := by
  have hp : 0 < max M |R| + 1 := by positivity
  simp only [mem_setOf_eq, Complex.norm_real, Real.norm_eq_abs, mem_closedBall,
    dist_zero_right, abs_of_pos hp, not_le]
  constructor <;> linarith [le_abs_self R, le_max_left M |R|, le_max_right M |R|]

theorem outside_eq {K : Set ℂ} {R : ℝ} (hKR : K ⊆ closedBall 0 R) :
    Kᶜ \ ins K = connectedComponentIn Kᶜ ((|R| + 1 : ℝ) : ℂ) := by
  have hS : {w : ℂ | R < ‖w‖} ⊆ Kᶜ := fun w hw hwK => by
    have := hKR hwK; simp only [mem_closedBall, dist_zero_right] at this
    exact absurd hw (not_lt.mpr this)
  have h0 : ((|R| + 1 : ℝ) : ℂ) ∈ {w : ℂ | R < ‖w‖} := by
    simp only [mem_setOf_eq, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]; linarith [le_abs_self R]
  have hsub := (ext_conn R).isPreconnected.subset_connectedComponentIn h0 hS
  refine Subset.antisymm (fun x hx => ?_) (fun y hy => ⟨connectedComponentIn_subset _ _ hy, ?_⟩)
  · rw [← outer_comp hKR hx]; exact mem_connectedComponentIn hx.1
  · rintro ⟨-, hb⟩
    rw [← connectedComponentIn_eq hy] at hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    exact (big_mem (R := R) (M := M)).2 (hM (hsub (big_mem (R := R) (M := M)).1))

theorem outside_conn {K : Set ℂ} (hK : Bornology.IsBounded K) : IsConnected (Kᶜ \ ins K) := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall 0
  rw [outside_eq hR]
  refine isConnected_connectedComponentIn_iff.mpr fun hw => ?_
  have := hR hw; simp only [mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs] at this
  rw [abs_of_pos (by positivity)] at this; linarith [le_abs_self R]

theorem outside_open {K : Set ℂ} (hK : IsCompact K) : IsOpen (Kᶜ \ ins K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  rw [outside_eq hR]; exact hK.isClosed.isOpen_compl.connectedComponentIn

theorem subarc {J : Set ℂ} (hJ : IsJordan J) {z : ℂ} (hz : z ∈ J) {r : ℝ} (hr : 0 < r) :
    ∃ P a b, IsArc P a b ∧ P ⊆ J ∧ J \ ball z r ⊆ P := by
  obtain ⟨γ, hc, hi, rfl⟩ := hJ
  obtain ⟨c, rfl⟩ := hz
  set f : ℝ → ℂ := fun θ => γ (c * Circle.exp θ) with hf
  have fc : Continuous f := by fun_prop
  have f0 : f 0 = γ c := by simp [hf]
  obtain ⟨ε, hε, hεf⟩ := Metric.continuousAt_iff.mp fc.continuousAt (ε := r) hr
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  have hpi := Real.pi_gt_three
  set L := 2 * Real.pi - 2 * e with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  let p : unitInterval → ℂ := fun t => f (e + t * L)
  refine ⟨range p, p 0, p 1, ⟨p, by fun_prop, ?_, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro s t hst
    simp only [p, hf] at hst
    have h1 := mul_left_cancel (hi hst)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
    have hm0 : m = 0 := by
      by_contra hm0
      rcases lt_or_gt_of_ne hm0 with h | h
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        nlinarith
    subst hm0
    simp only [Int.cast_zero, zero_mul, add_zero, add_right_inj] at hm
    exact Subtype.ext (mul_right_cancel₀ hL0.ne' hm)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · rintro _ ⟨⟨u, rfl⟩, hu⟩
    simp only [mem_ball, not_lt] at hu
    set θ := Complex.arg ((c⁻¹ * u : Circle) : ℂ) with hθ
    have hθe : Circle.exp θ = c⁻¹ * u := Circle.exp_arg _
    have hfθ : ∀ θ', Circle.exp θ' = Circle.exp θ → f θ' = γ u := by
      intro θ' h'; simp only [hf, h', hθe, mul_inv_cancel_left]
    have hθ1 : -Real.pi < θ := Complex.neg_pi_lt_arg _
    have hθ2 : θ ≤ Real.pi := Complex.arg_le_pi _
    have hθs : ¬ |θ| < e := fun h => by
      have := hεf (x := θ) (by rw [Real.dist_eq, sub_zero]; exact h.trans_le heε)
      rw [f0, hfθ θ rfl] at this; linarith
    rw [not_lt, le_abs] at hθs
    rcases hθs with h | h
    · refine ⟨⟨(θ - e) / L, ?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) hL0.le
      · rw [div_le_one hL0]; linarith
      · simp only [p]; rw [← hfθ θ rfl]; congr 1; field_simp; ring
    · refine ⟨⟨(θ + 2 * Real.pi - e) / L, ?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) hL0.le
      · rw [div_le_one hL0]; linarith
      · simp only [p]; rw [← hfθ (θ + 2 * Real.pi) (Circle.exp_add_two_pi θ)]
        congr 1; field_simp; ring

theorem frontier_comp_sub {O : Set ℂ} (hO : IsOpen O) (x : ℂ) :
    frontier (connectedComponentIn O x) ⊆ Oᶜ := by
  intro w hw hwO
  have hU := hO.connectedComponentIn (x := x)
  have hV := hO.connectedComponentIn (x := w)
  obtain ⟨v, hvV, hvU⟩ := mem_closure_iff.mp (frontier_subset_closure hw) _ hV
    (mem_connectedComponentIn hwO)
  have h1 := connectedComponentIn_eq hvV
  have h2 := connectedComponentIn_eq hvU
  rw [hU.frontier_eq] at hw
  exact hw.2 (by rw [h2, ← h1]; exact mem_connectedComponentIn hwO)

/-- If the complement of J has two components, the component of x has frontier J. -/
theorem frontier_comp (hL : LogCrit) {J : Set ℂ} (hJ : IsJordan J) {x y : ℂ} (hx : x ∉ J)
    (hy : y ∉ J) (hxy : y ∉ connectedComponentIn Jᶜ x) :
    frontier (connectedComponentIn Jᶜ x) = J := by
  have hJc : IsClosed J := by
    obtain ⟨γ, hc, -, rfl⟩ := hJ; exact (isCompact_range hc).isClosed
  set U := connectedComponentIn Jᶜ x
  have hUo : IsOpen U := hJc.isOpen_compl.connectedComponentIn
  refine Subset.antisymm (by simpa using frontier_comp_sub hJc.isOpen_compl x) fun z hz => ?_
  by_contra hzf
  obtain ⟨r, hr, hrf⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl z hzf
  obtain ⟨P, a, b, hP, hPJ, hJP⟩ := subarc hJ hz hr
  have hfP : frontier U ⊆ P := fun w hw => by
    have h1 : w ∈ J := by simpa using frontier_comp_sub hJc.isOpen_compl x hw
    exact hJP ⟨h1, fun hwb => hrf hwb hw⟩
  have key := (arc_compl_conn hL hP).isPreconnected.subset_of_closure_inter_subset hUo
    ⟨x, fun hxP => hx (hPJ hxP), mem_connectedComponentIn hx⟩ (by
      rintro w ⟨hw, hwP⟩
      rw [closure_eq_self_union_frontier] at hw
      rcases hw with hw | hw
      · exact hw
      · exact absurd (hfP hw) hwP)
  exact hxy (key fun hyP => hy (hPJ hyP))

theorem jordan_compact {J : Set ℂ} (hJ : IsJordan J) : IsCompact J := by
  obtain ⟨γ, hc, -, rfl⟩ := hJ; exact isCompact_range hc

/-- JCT follows once the inside is known to be a single component. -/
theorem jct_of_ins (hL : LogCrit)
    (H : ∀ J, IsJordan J → ∃ z ∉ J, ins J = connectedComponentIn Jᶜ z) : JCT := by
  intro J hJ
  obtain ⟨z, hzJ, hz⟩ := H J hJ
  have hK := jordan_compact hJ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set w0 : ℂ := ((|R| + 1 : ℝ) : ℂ)
  have hw0 : w0 ∉ J := fun hw => by
    have := hR hw; simp only [mem_closedBall, dist_zero_right, w0, Complex.norm_real,
      Real.norm_eq_abs] at this
    rw [abs_of_pos (by positivity)] at this; linarith [le_abs_self R]
  have hout := outside_eq hR
  have hzi : z ∈ ins J := by rw [hz]; exact mem_connectedComponentIn hzJ
  have hw0i : w0 ∈ Jᶜ \ ins J := by rw [hout]; exact mem_connectedComponentIn hw0
  refine ⟨ins_open hK.isClosed, ?_, outside_conn hK.isBounded, ?_, ?_⟩
  · rw [hz]; exact isConnected_connectedComponentIn_iff.mpr hzJ
  · rw [hz]; exact frontier_comp hL hJ hzJ hw0 (by rw [← hz]; exact hw0i.2)
  · rw [hout]; exact frontier_comp hL hJ hw0 hzJ (by rw [← hout]; exact fun h => h.2 hzi)

/-- A point of the inside whose component contains the whole inside. -/
theorem ins_eq_comp {J : Set ℂ} {z : ℂ} (hz : z ∈ ins J)
    (hu : ∀ z' ∈ ins J, z' ∈ connectedComponentIn Jᶜ z) :
    ins J = connectedComponentIn Jᶜ z := by
  refine Subset.antisymm hu fun y hy => ⟨connectedComponentIn_subset _ _ hy, ?_⟩
  rw [← connectedComponentIn_eq hy]; exact hz.2

theorem jct_of_ex_uniq (hL : LogCrit)
    (H : ∀ J, IsJordan J → ∃ z ∈ ins J, ∀ z' ∈ ins J, z' ∈ connectedComponentIn Jᶜ z) :
    JCT := by
  refine jct_of_ins hL fun J hJ => ?_
  obtain ⟨z, hz, hu⟩ := H J hJ
  exact ⟨z, hz.1, ins_eq_comp hz hu⟩

theorem far_pair {J : Set ℂ} (hJ : IsJordan J) :
    ∃ a ∈ J, ∃ b ∈ J, ∀ x ∈ J, ∀ y ∈ J, dist x y ≤ dist a b := by
  have hK := jordan_compact hJ
  have hne : J.Nonempty := by
    obtain ⟨γ, -, -, rfl⟩ := hJ; exact range_nonempty _
  obtain ⟨p, hp, hmax⟩ := (hK.prod hK).exists_isMaxOn (hne.prod hne)
    (continuous_dist.continuousOn)
  exact ⟨p.1, hp.1, p.2, hp.2, fun x hx y hy => hmax (show (x, y) ∈ J ×ˢ J from ⟨hx, hy⟩)⟩

theorem bdd_image (e : ℂ ≃ₜ ℂ) {S : Set ℂ} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (e '' S) :=
  (hS.isCompact_closure.image e.continuous).isBounded.subset (image_mono subset_closure)

theorem bdd_image_iff (e : ℂ ≃ₜ ℂ) {S : Set ℂ} :
    Bornology.IsBounded (e '' S) ↔ Bornology.IsBounded S := by
  refine ⟨fun h => ?_, bdd_image e⟩
  have := bdd_image e.symm h
  simpa only [image_image, e.symm_apply_apply, image_id'] using this

/-- The inside is invariant under homeomorphisms of the plane. -/
theorem ins_image (e : ℂ ≃ₜ ℂ) (J : Set ℂ) : ins (e '' J) = e '' ins J := by
  ext w
  obtain ⟨z, rfl⟩ := e.surjective w
  rw [e.injective.mem_set_image]
  simp only [ins, mem_setOf_eq, e.injective.mem_set_image]
  refine and_congr_right fun hz => ?_
  rw [← e.image_compl, ← e.image_connectedComponentIn (s := Jᶜ) hz, bdd_image_iff]

theorem jordan_image (e : ℂ ≃ₜ ℂ) {J : Set ℂ} (hJ : IsJordan J) : IsJordan (e '' J) := by
  obtain ⟨γ, hc, hi, rfl⟩ := hJ
  exact ⟨e ∘ γ, e.continuous.comp hc, e.injective.comp hi, range_comp _ _⟩

/-- Existence and uniqueness of the bounded component transfer along homeomorphisms. -/
theorem exu_image (e : ℂ ≃ₜ ℂ) {J : Set ℂ}
    (H : ∃ z ∈ ins (e '' J), ∀ z' ∈ ins (e '' J), z' ∈ connectedComponentIn (e '' J)ᶜ z) :
    ∃ z ∈ ins J, ∀ z' ∈ ins J, z' ∈ connectedComponentIn Jᶜ z := by
  obtain ⟨w, hw, hu⟩ := H
  rw [ins_image] at hw hu
  obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨z, hz, fun z' hz' => ?_⟩
  have := hu (e z') ⟨z', hz', rfl⟩
  rwa [← e.image_compl, ← e.image_connectedComponentIn (s := Jᶜ) hz.1,
    e.injective.mem_set_image] at this

theorem jordan_two {J : Set ℂ} (hJ : IsJordan J) : ∃ x ∈ J, ∃ y ∈ J, x ≠ y := by
  obtain ⟨γ, -, hi, rfl⟩ := hJ
  refine ⟨γ 1, ⟨1, rfl⟩, γ (-1), ⟨-1, rfl⟩, fun h => ?_⟩
  have h1 := congrArg (fun u : Circle => (u : ℂ)) (hi h)
  norm_num at h1

/-- The similarity sending a to -1 and b to 1. -/
def simil (a b : ℂ) (hab : a ≠ b) : ℂ ≃ₜ ℂ :=
  (Homeomorph.addRight (-((a + b) / 2))).trans
    (Homeomorph.mulLeft₀ (2 / (b - a)) (div_ne_zero two_ne_zero (sub_ne_zero.mpr hab.symm)))

theorem simil_apply (a b : ℂ) (hab : a ≠ b) (x : ℂ) :
    simil a b hab x = 2 / (b - a) * (x + -((a + b) / 2)) := rfl

/-- JCT from the normalized case: -1 and 1 are a farthest pair of J. -/
theorem jct_of_core (hL : LogCrit)
    (core : ∀ J, IsJordan J → (-1 : ℂ) ∈ J → (1 : ℂ) ∈ J →
      (∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2) →
      ∃ z ∈ ins J, ∀ z' ∈ ins J, z' ∈ connectedComponentIn Jᶜ z) : JCT := by
  refine jct_of_ex_uniq hL fun J hJ => ?_
  obtain ⟨a, ha, b, hb, hmax⟩ := far_pair hJ
  have hab : a ≠ b := by
    obtain ⟨x, hx, y, hy, hxy⟩ := jordan_two hJ
    intro h; subst h
    have := hmax x hx y hy; rw [dist_self] at this
    exact hxy (dist_le_zero.mp this)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hn : 0 < ‖b - a‖ := norm_pos_iff.mpr hba
  refine exu_image (simil a b hab) (core _ (jordan_image _ hJ) ⟨a, ha, ?_⟩ ⟨b, hb, ?_⟩ ?_)
  · rw [simil_apply, div_mul_eq_mul_div, div_eq_iff hba]; ring
  · rw [simil_apply, div_mul_eq_mul_div, div_eq_iff hba]; ring
  · rintro _ ⟨x, hx, rfl⟩
    rw [simil_apply]
    have e1 : 2 / (b - a) * (x + -((a + b) / 2)) + 1 = 2 * (x - a) / (b - a) := by
      rw [div_mul_eq_mul_div, div_add_one hba]; ring_nf
    have e2 : 2 / (b - a) * (x + -((a + b) / 2)) - 1 = 2 * (x - b) / (b - a) := by
      rw [div_mul_eq_mul_div, div_sub_one hba]; ring_nf
    have d1 := hmax x hx a ha
    have d2 := hmax x hx b hb
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev a b] at d1 d2
    rw [e1, e2, norm_div, norm_div, norm_mul, norm_mul, div_le_iff₀ hn, div_le_iff₀ hn]
    norm_num
    exact ⟨d1, d2⟩

theorem angle_inj {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2 * Real.pi) (hy : 0 ≤ y)
    (hy' : y ≤ 2 * Real.pi) (hxy : |x - y| < 2 * Real.pi) (h : Circle.exp x = Circle.exp y) :
    x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hpi := Real.pi_gt_three
  rw [abs_lt] at hxy
  have hm0 : m = 0 := by
    by_contra hm0
    rcases lt_or_gt_of_ne hm0 with h | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  subst hm0; simpa using hm

/-- A Jordan curve is the union of two arcs between any two of its distinct points. -/
theorem two_arcs {J : Set ℂ} (hJ : IsJordan J) {a b : ℂ} (ha : a ∈ J) (hb : b ∈ J)
    (hab : a ≠ b) : ∃ A B, IsArc A a b ∧ IsArc B a b ∧ A ∪ B = J ∧ A ∩ B ⊆ {a, b} := by
  obtain ⟨γ, hc, hi, rfl⟩ := hJ
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨u, rfl⟩ := hb
  have hpi := Real.pi_gt_three
  set f : ℝ → ℂ := fun θ => γ (c * Circle.exp θ) with hf
  have fc : Continuous f := by fun_prop
  have hang : ∀ v : Circle, ∃ φ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧ c * Circle.exp φ = v := by
    intro v
    set θ := Complex.arg ((c⁻¹ * v : Circle) : ℂ)
    have hθe : Circle.exp θ = c⁻¹ * v := Circle.exp_arg _
    have hθ1 : -Real.pi < θ := Complex.neg_pi_lt_arg _
    have hθ2 : θ ≤ Real.pi := Complex.arg_le_pi _
    rcases le_or_gt 0 θ with h | h
    · exact ⟨θ, h, by linarith, by rw [hθe, mul_inv_cancel_left]⟩
    · exact ⟨θ + 2 * Real.pi, by linarith, by linarith, by
        rw [Circle.exp_add_two_pi, hθe, mul_inv_cancel_left]⟩
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := hang u
  have hφpos : 0 < φ := by
    rcases hφ0.lt_or_eq with h | h
    · exact h
    · subst h; simp at hφ; exact absurd (by rw [hφ]) hab
  have hinj : ∀ x y, 0 ≤ x → x ≤ 2 * Real.pi → 0 ≤ y → y ≤ 2 * Real.pi →
      |x - y| < 2 * Real.pi → f x = f y → x = y := fun x y h1 h2 h3 h4 h5 h =>
    angle_inj h1 h2 h3 h4 h5 (mul_left_cancel (hi h))
  let pA : unitInterval → ℂ := fun t => f (t * φ)
  let pB : unitInterval → ℂ := fun t => f (2 * Real.pi - t * (2 * Real.pi - φ))
  refine ⟨range pA, range pB, ⟨pA, by fun_prop, ?_, rfl, ?_, ?_⟩,
    ⟨pB, by fun_prop, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro s t hst
    have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
    have := hinj _ _ (by positivity) (by nlinarith) (by positivity) (by nlinarith)
      (by rw [abs_lt]; constructor <;> nlinarith) hst
    exact Subtype.ext (mul_right_cancel₀ hφpos.ne' this)
  · simp [pA, hf]
  · simp [pA, hf, hφ]
  · intro s t hst
    have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
    have := hinj _ _ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      (by rw [abs_lt]; constructor <;> nlinarith) hst
    have h2 : (s : ℝ) * (2 * Real.pi - φ) = t * (2 * Real.pi - φ) := by linarith
    exact Subtype.ext (mul_right_cancel₀ (by linarith) h2)
  · simp [pB, hf]
  · simp [pB, hf, hφ]
  · apply Subset.antisymm
    · rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact ⟨_, rfl⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨ψ, hψ0, hψ1, rfl⟩ := hang v
      rcases le_or_gt ψ φ with h | h
      · left
        refine ⟨⟨ψ / φ, div_nonneg hψ0 hφpos.le, (div_le_one hφpos).mpr h⟩, ?_⟩
        simp only [pA, hf]; congr 3; field_simp
      · right
        have hL : 0 < 2 * Real.pi - φ := by linarith
        refine ⟨⟨(2 * Real.pi - ψ) / (2 * Real.pi - φ), div_nonneg (by linarith) hL.le,
          (div_le_one hL).mpr (by linarith)⟩, ?_⟩
        simp only [pB, hf]; congr 3; field_simp; ring
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
    have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (mul_left_cancel (hi hst))
    have hx : (t : ℝ) * (2 * Real.pi - φ) ≤ 2 * Real.pi - φ := by nlinarith
    have hy : (s : ℝ) * φ ≤ φ := by nlinarith
    have hm1 : m ≤ 1 := by
      by_contra h
      have : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      nlinarith
    have hm2 : 0 ≤ m := by
      by_contra h
      have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · right
      simp only [Int.cast_zero, zero_mul, add_zero] at hm
      have hs : (s : ℝ) = 1 := by
        by_contra hne
        have : (s : ℝ) < 1 := lt_of_le_of_ne hs1 hne
        nlinarith
      simp only [mem_singleton_iff, ← hφ]
      simp only [pA, hf, hs, one_mul]
    · left
      have hs : (s : ℝ) = 0 := by
        simp only [Int.cast_one, one_mul] at hm
        by_contra hne
        have : (0 : ℝ) < s := lt_of_le_of_ne hs0 (Ne.symm hne)
        nlinarith
      show pA s = γ c
      simp only [pA, hf, hs, zero_mul, Circle.exp_zero, mul_one]

theorem lens_rect {x : ℂ} (h : ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2) :
    x.re ∈ Icc (-1) 1 ∧ x.im ∈ Icc (-2) 2 := by
  have h1 := Complex.abs_re_le_norm (x + 1)
  have h2 := Complex.abs_re_le_norm (x - 1)
  have h3 := Complex.abs_im_le_norm (x + 1)
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im,
    Complex.one_im, add_zero] at h1 h2 h3
  rw [abs_le] at h1 h2 h3
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- In the normalized position, every arc of J from -1 to 1 meets every
vertical crossing of the rectangle [-1, 1] × [-2, 2]. -/
theorem arc_meets (hC : Crossing) {J A : Set ℂ} (hJ : ∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2)
    (hA : IsArc A (-1) 1) (hAJ : A ⊆ J) (v : unitInterval → ℂ) (hv : Continuous v)
    (hvr : ∀ t, (v t).re ∈ Icc (-1) 1 ∧ (v t).im ∈ Icc (-2) 2) (hv0 : (v 0).im = -2)
    (hv1 : (v 1).im = 2) : ∃ t, v t ∈ A := by
  obtain ⟨h, hc, -, rfl, h0, h1⟩ := hA
  obtain ⟨s, t, hst⟩ := hC (-1) 1 (-2) 2 h v hc hv (fun t => by
    have := lens_rect (hJ _ (hAJ ⟨t, rfl⟩))
    exact ⟨this.1, this.2, hvr t⟩) (by rw [h0]; simp) (by rw [h1]; simp) hv0 hv1
  exact ⟨t, s, hst⟩

/-- The portion of a parametrized arc between two parameters, as a path. -/
theorem arc_piece {h : unitInterval → ℂ} (hc : Continuous h) (s t : unitInterval) :
    ∃ p : unitInterval → ℂ, Continuous p ∧ p 0 = h s ∧ p 1 = h t ∧
      ∀ u, ∃ r : unitInterval, p u = h r ∧ min (s : ℝ) t ≤ r ∧ (r : ℝ) ≤ max (s : ℝ) t := by
  have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
  let r : unitInterval → unitInterval := fun u => ⟨s + u * (t - s), by
    have hu0 := u.2.1; have hu1 := u.2.2
    constructor <;> nlinarith⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk ?_ _; fun_prop
  refine ⟨h ∘ r, hc.comp hr, ?_, ?_, fun u => ⟨r u, rfl, ?_, ?_⟩⟩
  · simp only [Function.comp_apply, r]; congr 1; ext; simp
  · simp only [Function.comp_apply, r]; congr 1; ext; simp
  · have hu0 := u.2.1; have hu1 := u.2.2
    simp only [r]
    rcases le_total (s : ℝ) t with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · have hu0 := u.2.1; have hu1 := u.2.2
    simp only [r]
    rcases le_total (s : ℝ) t with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

/-- The top point of a compact set on a set. -/
theorem top_point {K S : Set ℂ} (hK : IsCompact K) (hS : IsClosed S) (hne : (K ∩ S).Nonempty) :
    ∃ l ∈ K ∩ S, ∀ x ∈ K ∩ S, x.im ≤ l.im := by
  obtain ⟨l, hl, hmax⟩ := (hK.inter_right hS).exists_isMaxOn hne
    Complex.continuous_im.continuousOn
  exact ⟨l, hl, fun x hx => hmax hx⟩

/-- Path form of arc_meets: a path from the bottom to the top edge inside the
rectangle meets every arc of J from -1 to 1. -/
theorem path_meets (hC : Crossing) {J A : Set ℂ} (hJ : ∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2)
    (hA : IsArc A (-1) 1) (hAJ : A ⊆ J) {x y : ℂ} (γ : Path x y) (hx : x.im = -2)
    (hy : y.im = 2) (hγ : ∀ w ∈ range γ, w.re ∈ Icc (-1) 1 ∧ w.im ∈ Icc (-2) 2) :
    (range γ ∩ A).Nonempty := by
  obtain ⟨t, ht⟩ := arc_meets hC hJ hA hAJ γ γ.continuous (fun t => hγ _ ⟨t, rfl⟩)
    (by rw [γ.source]; exact hx) (by rw [γ.target]; exact hy)
  exact ⟨γ t, ⟨t, rfl⟩, ht⟩

/-- The straight path between two points. -/
def segPath (x y : ℂ) : Path x y where
  toFun t := x + (t : ℝ) * (y - x)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem segPath_range (x y : ℂ) : range (segPath x y) ⊆ segment ℝ x y := by
  rintro _ ⟨t, rfl⟩
  refine ⟨1 - t, t, by linarith [t.2.2], t.2.1, by ring, ?_⟩
  simp only [segPath, Path.coe_mk_mk, Complex.real_smul, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

theorem rect_convex : Convex ℝ {w : ℂ | w.re ∈ Icc (-1) 1 ∧ w.im ∈ Icc (-2) 2} :=
  ((convex_Icc (-1) 1).linear_preimage Complex.reLm).inter
    ((convex_Icc (-2) 2).linear_preimage Complex.imLm)

theorem seg_re {x y w : ℂ} (hx : x.re = 0) (hy : y.re = 0) (hw : w ∈ segment ℝ x y) :
    w.re = 0 := by
  obtain ⟨a, b, -, -, -, rfl⟩ := hw
  simp [hx, hy]

/-- Maehara's first step: the lower part of the vertical segment meets the other arc. -/
theorem seg_meets (hC : Crossing) {J A B : Set ℂ} (hJ : ∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2)
    (hA : IsArc A (-1) 1) (hB : IsArc B (-1) 1) (hAJ : A ⊆ J) (hBJ : B ⊆ J)
    (hAB : A ∩ B ⊆ {-1, 1}) {l m : ℂ} (hl : l ∈ A) (hm : m ∈ A) (hlr : l.re = 0)
    (hmr : m.re = 0) (htop : ∀ x ∈ J, x.re = 0 → x.im ≤ l.im) :
    (segment ℝ m (-2 * Complex.I) ∩ B).Nonempty := by
  by_contra hne
  have hA' := hA
  obtain ⟨h, hc, hi, rfl, h0, h1⟩ := hA'
  obtain ⟨s0, rfl⟩ : ∃ s0, h s0 = l := hl
  obtain ⟨t0, rfl⟩ : ∃ t0, h t0 = m := hm
  obtain ⟨p, hp, hp0, hp1, hpr⟩ := arc_piece hc t0 s0
  let P2 : Path (h t0) (h s0) := ⟨⟨p, hp⟩, hp0, hp1⟩
  let γ := ((segPath (-2 * Complex.I) (h t0)).trans P2).trans (segPath (h s0) (2 * Complex.I))
  have hR := lens_rect (hJ _ (hAJ ⟨s0, rfl⟩))
  have hM := lens_rect (hJ _ (hAJ ⟨t0, rfl⟩))
  have hrect : ∀ w ∈ range γ, w.re ∈ Icc (-1) 1 ∧ w.im ∈ Icc (-2) 2 := by
    intro w hw
    simp only [γ, Path.trans_range] at hw
    rcases hw with (hw | hw) | hw
    · refine rect_convex.segment_subset ?_ ?_ (segPath_range _ _ hw)
      · simp
      · exact hM
    · obtain ⟨u, rfl⟩ := hw
      obtain ⟨r, hr, -⟩ := hpr u
      change (p u).re ∈ Icc (-1) 1 ∧ (p u).im ∈ Icc (-2) 2
      rw [hr]; exact lens_rect (hJ _ (hAJ ⟨r, rfl⟩))
    · refine rect_convex.segment_subset ?_ ?_ (segPath_range _ _ hw)
      · exact hR
      · simp
  obtain ⟨w, hw, hwB⟩ := path_meets hC hJ hB hBJ γ (by simp) (by simp) hrect
  have hpm : ∀ r : unitInterval, h r ∈ B → (r : ℝ) = 0 ∨ (r : ℝ) = 1 := by
    intro r hr
    rcases hAB ⟨⟨r, rfl⟩, hr⟩ with h' | h'
    · left; rw [← h0] at h'; rw [hi h']; rfl
    · right; rw [← h1] at h'; rw [hi h']; rfl
  have hnot : ∀ r : unitInterval, (h r).re = 0 → (r : ℝ) ≠ 0 ∧ (r : ℝ) ≠ 1 := by
    intro r hr
    constructor
    · intro h'; have : r = 0 := Subtype.ext h'; rw [this, h0] at hr; norm_num at hr
    · intro h'; have : r = 1 := Subtype.ext h'; rw [this, h1] at hr; norm_num at hr
  simp only [γ, Path.trans_range] at hw
  rcases hw with (hw | hw) | hw
  · have hws := segPath_range _ _ hw
    rw [segment_symm] at hws
    exact hne ⟨w, hws, hwB⟩
  · obtain ⟨u, rfl⟩ := hw
    obtain ⟨r, hr, hr1, hr2⟩ := hpr u
    change p u ∈ B at hwB
    rw [hr] at hwB
    have a1 := hnot s0 hlr; have a2 := hnot t0 hmr
    have b1 := s0.2.1; have b2 := s0.2.2; have b3 := t0.2.1; have b4 := t0.2.2
    rcases hpm r hwB with h' | h'
    · rw [h'] at hr1
      rcases min_choice (t0 : ℝ) s0 with e | e <;> rw [e] at hr1
      · exact a2.1 (le_antisymm hr1 b3)
      · exact a1.1 (le_antisymm hr1 b1)
    · rw [h'] at hr2
      rcases max_choice (t0 : ℝ) s0 with e | e <;> rw [e] at hr2
      · exact a2.2 (le_antisymm b4 hr2)
      · exact a1.2 (le_antisymm b2 hr2)
  · have hwseg := segPath_range _ _ hw
    have hwr : w.re = 0 := seg_re hlr (by simp) hwseg
    have hle := htop w (hBJ hwB) hwr
    have hge : (h s0).im ≤ w.im := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hwseg
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      norm_num
      nlinarith [hR.2.2]
    have hweq : w = h s0 := Complex.ext (by rw [hwr, hlr]) (le_antisymm hle hge)
    rw [hweq] at hwB
    have := hpm s0 hwB
    rcases this with e | e
    · exact (hnot s0 hlr).1 e
    · exact (hnot s0 hlr).2 e

/-- The top point l of J on the vertical axis. -/
theorem exists_top (hC : Crossing) {J A : Set ℂ} (hJc : IsCompact J)
    (hJ : ∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2) (hA : IsArc A (-1) 1) (hAJ : A ⊆ J) :
    ∃ l ∈ J, l.re = 0 ∧ ∀ x ∈ J, x.re = 0 → x.im ≤ l.im := by
  have hS : IsClosed {w : ℂ | w.re = 0} := isClosed_eq Complex.continuous_re continuous_const
  obtain ⟨w, hw, hwA⟩ := path_meets hC hJ hA hAJ (segPath (-2 * Complex.I) (2 * Complex.I))
    (by simp) (by simp) (fun w hw => rect_convex.segment_subset (by simp) (by simp)
      (segPath_range _ _ hw))
  have hw0 : w.re = 0 := seg_re (by simp) (by simp) (segPath_range _ _ hw)
  obtain ⟨l, hl, hmax⟩ := top_point hJc hS ⟨w, hAJ hwA, hw0⟩
  exact ⟨l, hl.1, hl.2, fun x hx hx0 => hmax x ⟨hx, hx0⟩⟩

/-- The lowest point of a compact set on a closed set. -/
theorem bot_point {K S : Set ℂ} (hK : IsCompact K) (hS : IsClosed S) (hne : (K ∩ S).Nonempty) :
    ∃ l ∈ K ∩ S, ∀ x ∈ K ∩ S, l.im ≤ x.im := by
  obtain ⟨l, hl, hmin⟩ := (hK.inter_right hS).exists_isMinOn hne
    Complex.continuous_im.continuousOn
  exact ⟨l, hl, fun x hx => hmin hx⟩

/-- Maehara's configuration: arcs A (through the top point l) and B, the lowest
point m of A on the axis, and the top and bottom points p, q of B on [m, -2i]. -/
theorem setup (hC : Crossing) {J : Set ℂ} (hJ : IsJordan J) (ha : (-1 : ℂ) ∈ J)
    (hb : (1 : ℂ) ∈ J) (hJl : ∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2) :
    ∃ A B, IsArc A (-1) 1 ∧ IsArc B (-1) 1 ∧ A ∪ B = J ∧ A ∩ B ⊆ {-1, 1} ∧
      ∃ l m p q : ℂ, l ∈ A ∧ l.re = 0 ∧ (∀ x ∈ J, x.re = 0 → x.im ≤ l.im) ∧
        m ∈ A ∧ m.re = 0 ∧ (∀ x ∈ A, x.re = 0 → m.im ≤ x.im) ∧
        p ∈ B ∩ segment ℝ m (-2 * Complex.I) ∧
        (∀ x ∈ B ∩ segment ℝ m (-2 * Complex.I), x.im ≤ p.im) ∧
        q ∈ B ∩ segment ℝ m (-2 * Complex.I) ∧
        (∀ x ∈ B ∩ segment ℝ m (-2 * Complex.I), q.im ≤ x.im) := by
  have hJc := jordan_compact hJ
  have hS : IsClosed {w : ℂ | w.re = 0} := isClosed_eq Complex.continuous_re continuous_const
  obtain ⟨A0, B0, hA0, hB0, hU, hI⟩ := two_arcs hJ ha hb (by norm_num)
  obtain ⟨l, hlJ, hlr, htop⟩ := exists_top hC hJc hJl hA0 (hU ▸ subset_union_left)
  obtain ⟨A, B, hA, hB, hU', hI', hlA⟩ : ∃ A B, IsArc A (-1) 1 ∧ IsArc B (-1) 1 ∧
      A ∪ B = J ∧ A ∩ B ⊆ {-1, 1} ∧ l ∈ A := by
    rw [← hU] at hlJ
    rcases hlJ with h | h
    · exact ⟨A0, B0, hA0, hB0, hU, hI, h⟩
    · exact ⟨B0, A0, hB0, hA0, by rw [union_comm, hU], by rw [inter_comm]; exact hI, h⟩
  have hAJ : A ⊆ J := hU' ▸ subset_union_left
  have hBJ : B ⊆ J := hU' ▸ subset_union_right
  have hAc : IsCompact A := by
    obtain ⟨γ, hc, -, rfl, -, -⟩ := hA; exact isCompact_range hc
  have hBc : IsCompact B := by
    obtain ⟨γ, hc, -, rfl, -, -⟩ := hB; exact isCompact_range hc
  obtain ⟨m, ⟨hmA, hmr⟩, hmin⟩ := bot_point hAc hS ⟨l, hlA, hlr⟩
  have hseg := seg_meets hC hJl hA hB hAJ hBJ hI' hlA hmA hlr hmr htop
  have hsc : IsClosed (segment ℝ m (-2 * Complex.I)) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  rw [inter_comm] at hseg
  obtain ⟨p, hp, hpmax⟩ := top_point hBc hsc hseg
  obtain ⟨q, hq, hqmin⟩ := bot_point hBc hsc hseg
  exact ⟨A, B, hA, hB, hU', hI', l, m, p, q, hlA, hlr, htop, hmA, hmr,
    fun x hx hx0 => hmin x ⟨hx, hx0⟩, hp, hpmax, hq, hqmin⟩

theorem axis_im_gt {x : ℂ} (hx : ‖x + 1‖ ≤ 2) (hr : x.re = 0) : -2 < x.im := by
  have h := Complex.sq_norm (x + 1)
  rw [Complex.normSq_apply] at h
  simp only [Complex.add_re, hr, Complex.one_re, Complex.add_im, Complex.one_im] at h
  nlinarith [norm_nonneg (x + 1)]

/-- The midpoint z of m and p lies off J. -/
theorem mid_off {J A B : Set ℂ} (hJl : ∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2)
    (hU : A ∪ B = J) (hI : A ∩ B ⊆ {-1, 1}) {m p : ℂ} (hmA : m ∈ A) (hmr : m.re = 0)
    (hmin : ∀ x ∈ A, x.re = 0 → m.im ≤ x.im) (hp : p ∈ B ∩ segment ℝ m (-2 * Complex.I))
    (hpmax : ∀ x ∈ B ∩ segment ℝ m (-2 * Complex.I), x.im ≤ p.im) :
    (m + p) / 2 ∉ J := by
  obtain ⟨hpB, a, b, ha, hb, hab, hpe⟩ := hp
  have hmJ : m ∈ J := hU ▸ Or.inl hmA
  have hm2 := axis_im_gt (hJl m hmJ).1 hmr
  have hpre : p.re = 0 := by rw [← hpe]; simp [hmr]
  have hpim : p.im = a * m.im - 2 * b := by rw [← hpe]; simp; ring
  have hb0 : 0 < b := by
    rcases hb.lt_or_eq with h | h
    · exact h
    · exfalso
      have : p = m := by rw [← hpe, ← h]; simp [show a = 1 by linarith]
      rw [this] at hpB
      rcases hI ⟨hmA, hpB⟩ with h' | h' <;> rw [h'] at hmr <;> norm_num at hmr
  have hlt : p.im < m.im := by rw [hpim]; nlinarith
  intro hz
  rw [← hU] at hz
  rcases hz with hz | hz
  · have := hmin _ hz (by simp [hmr, hpre])
    simp only [Complex.div_ofNat_im, Complex.add_im] at this
    linarith
  · have hzs : (m + p) / 2 ∈ segment ℝ m (-2 * Complex.I) := by
      refine ⟨(1 + a) / 2, b / 2, by linarith, by linarith, by linarith, ?_⟩
      rw [← hpe]
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      ring
    have := hpmax _ ⟨hz, hzs⟩
    simp only [Complex.div_ofNat_im, Complex.add_im] at this
    linarith

/-- Components of open subsets of the plane are path connected. -/
theorem comp_path {O : Set ℂ} (hO : IsOpen O) {x y : ℂ} (hx : x ∈ O)
    (hy : y ∈ connectedComponentIn O x) :
    ∃ γ : Path x y, range γ ⊆ connectedComponentIn O x := by
  have hc : IsPathConnected (connectedComponentIn O x) :=
    hO.connectedComponentIn.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hx)
  obtain ⟨γ, hγ⟩ := (hc.joinedIn x (mem_connectedComponentIn hx) y hy)
  exact ⟨γ, by rintro _ ⟨t, rfl⟩; exact hγ t⟩

/-- Points to the right of the rectangle lie in the outside of J. -/
theorem right_out {J : Set ℂ} (hJl : ∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2) {w : ℂ}
    (hw : 1 < w.re) : w ∈ Jᶜ \ ins J := by
  have hS : {v : ℂ | 1 < v.re} ⊆ Jᶜ := fun v hv hvJ => by
    have := (lens_rect (hJl v hvJ)).1.2; simp only [mem_setOf_eq] at hv; linarith
  have hconv : Convex ℝ {v : ℂ | 1 < v.re} := convex_halfSpace_re_gt 1
  have hsub := hconv.isPreconnected.subset_connectedComponentIn (x := w) hw hS
  refine ⟨hS hw, fun ⟨_, hb⟩ => ?_⟩
  obtain ⟨M, hM⟩ := hb.subset_closedBall 0
  have hv : ((max M 1 + 1 : ℝ) : ℂ) ∈ {v : ℂ | 1 < v.re} := by
    simp only [mem_setOf_eq, Complex.ofReal_re]; linarith [le_max_right M 1]
  have := hM (hsub hv)
  simp only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
  rw [abs_of_pos (by linarith [le_max_right M 1])] at this
  linarith [le_max_left M 1]

/-- The closed rectangle [-1, 1] × [-2, 2]. -/
def exists_R : Set ℂ := {w : ℂ | w.re ∈ Icc (-1) 1 ∧ w.im ∈ Icc (-2) 2}

/-- The open rectangle (-1, 1) × (-2, 2). -/
def exists_U : Set ℂ := {w : ℂ | |w.re| < 1 ∧ |w.im| < 2}

theorem exists_U_open : IsOpen exists_U :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem exists_R_closed : IsClosed exists_R :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

theorem exists_U_sub : exists_U ⊆ exists_R := fun w ⟨h1, h2⟩ => by
  rw [abs_lt] at h1 h2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem exists_cross (hC : Crossing) {J A : Set ℂ} (hJ : ∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2)
    (hA : IsArc A (-1) 1) (hAJ : A ⊆ J) :
    ¬ JoinedIn (exists_R \ A) (-2 * Complex.I) (2 * Complex.I) := by
  rintro ⟨γ, hγ⟩
  obtain ⟨w, ⟨t, rfl⟩, hwA⟩ := path_meets hC hJ hA hAJ γ (by simp) (by simp)
    (by rintro _ ⟨t, rfl⟩; exact (hγ t).1)
  exact (hγ t).2 hwA

theorem exists_lens {x : ℂ} (h : ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2) :
    (x.re + 1) ^ 2 + x.im ^ 2 ≤ 4 ∧ (x.re - 1) ^ 2 + x.im ^ 2 ≤ 4 := by
  have h1 := Complex.sq_norm (x + 1)
  have h2 := Complex.sq_norm (x - 1)
  rw [Complex.normSq_apply] at h1 h2
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero,
    Complex.sub_re, Complex.sub_im, sub_zero] at h1 h2
  constructor
  · nlinarith [norm_nonneg (x + 1), h.1]
  · nlinarith [norm_nonneg (x - 1), h.2]

/-- J meets the boundary of the rectangle only on the real axis. -/
theorem exists_bdry_off {x : ℂ} (h : ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2) (hx : x ∉ exists_U)
    (him : x.im ≠ 0) : False := by
  obtain ⟨h1, h2⟩ := exists_lens h
  have h3 : 0 < x.im ^ 2 := by positivity
  simp only [exists_U, mem_ofPred_eq, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · rcases le_abs'.mp hx with hx | hx <;> nlinarith
  · rcases le_abs'.mp hx with hx | hx <;> nlinarith

theorem exists_seg {x y v : ℂ} (hv : v ∈ segment ℝ x y) : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
    v.re = a * x.re + b * y.re ∧ v.im = a * x.im + b * y.im := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  exact ⟨a, b, ha, hb, hab, by simp, by simp⟩

/-- The interior of an arc is path connected. -/
theorem exists_arc_join {A : Set ℂ} {a b x y : ℂ} (hA : IsArc A a b) (hx : x ∈ A) (hy : y ∈ A)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : JoinedIn (A \ {a, b}) x y := by
  obtain ⟨h, hc, hi, rfl, rfl, rfl⟩ := hA
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  obtain ⟨p, hp, hp0, hp1, hpr⟩ := arc_piece hc s t
  refine ⟨⟨⟨p, hp⟩, hp0, hp1⟩, fun u => ?_⟩
  obtain ⟨r, hr, hr1, hr2⟩ := hpr u
  have hs0 : (s : ℝ) ≠ 0 := fun e => hxa (by congr 1; exact Subtype.ext e)
  have hs1 : (s : ℝ) ≠ 1 := fun e => hxb (by congr 1; exact Subtype.ext e)
  have ht0 : (t : ℝ) ≠ 0 := fun e => hya (by congr 1; exact Subtype.ext e)
  have ht1 : (t : ℝ) ≠ 1 := fun e => hyb (by congr 1; exact Subtype.ext e)
  have b1 := s.2.1; have b2 := s.2.2; have b3 := t.2.1; have b4 := t.2.2
  have hr0 : (r : ℝ) ≠ 0 := by
    intro e; rw [e] at hr1
    rcases min_choice (s : ℝ) t with e' | e' <;> rw [e'] at hr1
    · exact hs0 (le_antisymm hr1 b1)
    · exact ht0 (le_antisymm hr1 b3)
  have hr1' : (r : ℝ) ≠ 1 := by
    intro e; rw [e] at hr2
    rcases max_choice (s : ℝ) t with e' | e' <;> rw [e'] at hr2
    · exact hs1 (le_antisymm b2 hr2)
    · exact ht1 (le_antisymm b4 hr2)
  change p u ∈ _
  rw [hr]
  refine ⟨⟨r, rfl⟩, ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨fun e => hr0 (by rw [hi e]; rfl), fun e => hr1' (by rw [hi e]; rfl)⟩

/-- The first exit point from the open rectangle of a path avoiding J. -/
theorem exists_exit {J : Set ℂ} {z q : ℂ} (γ : Path z q) (hγ : range γ ⊆ Jᶜ) (hz : z ∈ exists_U)
    (hq : q ∉ exists_U) : ∃ w ∈ exists_R, w ∉ exists_U ∧ JoinedIn (exists_R \ J) z w := by
  have hT : IsClosed {t | γ t ∉ exists_U} :=
    (exists_U_open.isClosed_compl).preimage γ.continuous
  obtain ⟨t0, ht0, hmin⟩ := hT.isCompact.exists_isMinOn ⟨1, by simpa using hq⟩
    continuous_subtype_val.continuousOn
  have hlt : ∀ r : unitInterval, (r : ℝ) < t0 → γ r ∈ exists_U := by
    intro r hr; by_contra hc
    have := hmin (show r ∈ {t | γ t ∉ exists_U} from hc)
    simp only [mem_ofPred_eq] at this; linarith
  have hpos : (0 : ℝ) < t0 := by
    rcases t0.2.1.lt_or_eq with h | h
    · exact h
    · exfalso; apply ht0
      have : t0 = 0 := Subtype.ext h.symm
      rw [this, γ.source]; exact hz
  have hwR : γ t0 ∈ exists_R := by
    have hcl : t0 ∈ closure (Iio t0) := by
      rw [closure_Iio' (a := t0) ⟨0, show (0 : unitInterval) < t0 from hpos⟩]
      exact mem_Iic.mpr le_rfl
    have := mem_closure_image γ.continuous.continuousAt hcl
    refine closure_minimal ?_ exists_R_closed this
    rintro _ ⟨r, hr, rfl⟩
    exact exists_U_sub (hlt r hr)
  refine ⟨γ t0, hwR, ht0, ?_⟩
  obtain ⟨p, hp, hp0, hp1, hpr⟩ := arc_piece γ.continuous 0 t0
  refine ⟨⟨⟨p, hp⟩, by show p 0 = z; rw [hp0, γ.source], hp1⟩, fun u => ?_⟩
  obtain ⟨r, hr, -, hr2⟩ := hpr u
  change p u ∈ _
  rw [hr]
  refine ⟨?_, hγ ⟨r, rfl⟩⟩
  have : (r : ℝ) ≤ t0 := hr2.trans (max_le (by exact t0.2.1) le_rfl)
  rcases this.lt_or_eq with h | h
  · exact exists_U_sub (hlt r h)
  · rw [show r = t0 from Subtype.ext h]; exact hwR

/-- From a boundary point off the real axis, walk along the boundary to ci. -/
theorem exists_edge {J : Set ℂ} (hJl : ∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2) {w : ℂ}
    (hwR : w ∈ exists_R) (hwU : w ∉ exists_U) {c : ℝ} (hc : |c| = 2) (hwc : 0 < w.im * c) :
    JoinedIn (exists_R \ J) w (c * Complex.I) := by
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := hwR
  have hc2 : c * c = 4 := by
    have := sq_abs c; rw [hc] at this; nlinarith
  have hv : ∀ v : ℂ, v.re ∈ Icc (-1) 1 → v.im ∈ Icc (-2) 2 → v ∉ exists_U → v.im ≠ 0 →
      v ∈ exists_R \ J := fun v h1 h2 h3 h4 =>
    ⟨⟨h1, h2⟩, fun hvJ => exists_bdry_off (hJl v hvJ) h3 h4⟩
  have hcc : -2 ≤ c ∧ c ≤ 2 := by
    rcases abs_cases c with h | h <;> constructor <;> linarith
  set v0 : ℂ := (w.re : ℂ) + c * Complex.I
  have hv0r : v0.re = w.re := by simp [v0]
  have hv0i : v0.im = c := by simp [v0]
  refine JoinedIn.trans (y := v0) (JoinedIn.of_segment_subset fun v hv' => ?_)
    (JoinedIn.of_segment_subset fun v hv' => ?_)
  · obtain ⟨a, b, ha, hb, hab, hre, him⟩ := exists_seg hv'
    rw [hv0r] at hre; rw [hv0i] at him
    have hre' : v.re = w.re := by rw [hre, ← add_mul, hab, one_mul]
    refine hv v ⟨by rw [hre']; exact r1, by rw [hre']; exact r2⟩
      ⟨by rw [him]; nlinarith, by rw [him]; nlinarith⟩ ?_ ?_
    · simp only [exists_U, mem_ofPred_eq, not_and_or, not_lt] at hwU ⊢
      rcases hwU with h | h
      · left; rw [hre']; exact h
      · right
        have hwi : w.im = c := by
          rcases abs_cases w.im with h' | h' <;> rcases abs_cases c with h'' | h'' <;>
            nlinarith
        rw [him, hwi, ← add_mul, hab, one_mul, hc]
    · intro h0; rw [him] at h0
      have : 0 < (a * w.im + b * c) * c := by
        rcases ha.lt_or_eq with ha' | ha'
        · nlinarith
        · subst ha'; nlinarith
      rw [h0] at this; simp at this
  · obtain ⟨a, b, ha, hb, hab, hre, him⟩ := exists_seg hv'
    rw [hv0r] at hre; rw [hv0i] at him
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, Complex.mul_im, mul_zero] at hre him
    have him' : v.im = c := by rw [him]; linear_combination c * hab
    refine hv v ⟨by rw [hre]; nlinarith, by rw [hre]; nlinarith⟩
      ⟨by rw [him']; exact hcc.1, by rw [him']; exact hcc.2⟩ ?_ ?_
    · simp only [exists_U, mem_ofPred_eq, not_and_or, not_lt]
      right; rw [him', hc]
    · rw [him']; intro h0; rw [h0] at hc; simp at hc

set_option maxHeartbeats 1000000 in
/-- In the normalized position, the inside of J is nonempty. -/
theorem exists_exists (_hL : LogCrit) (hC : Crossing) {J : Set ℂ} (hJ : IsJordan J)
    (ha : (-1 : ℂ) ∈ J) (hb : (1 : ℂ) ∈ J) (hJl : ∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2) :
    (ins J).Nonempty := by
  obtain ⟨A, B, hA, hB, hU, hI, l, m, p, -, hlA, hlr, htop, hmA, hmr, hmin, hp, hpmax,
    -, -⟩ := setup hC hJ ha hb hJl
  have hAJ : A ⊆ J := hU ▸ subset_union_left
  have hBJ : B ⊆ J := hU ▸ subset_union_right
  have hzJ := mid_off hJl hU hI hmA hmr hmin hp hpmax
  set z := (m + p) / 2 with hzdef
  by_contra hne
  have hzo : z ∈ Jᶜ \ ins J := ⟨hzJ, fun h => hne ⟨z, h⟩⟩
  have hKR : J ⊆ closedBall 0 3 := fun x hx => by
    have h := lens_rect (hJl x hx)
    simp only [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im x).trans ?_
    have e1 : |x.re| ≤ 1 := abs_le.mpr ⟨h.1.1, h.1.2⟩
    have e2 : |x.im| ≤ 2 := abs_le.mpr ⟨h.2.1, h.2.2⟩
    linarith
  set q : ℂ := ((|(3 : ℝ)| + 1 : ℝ) : ℂ)
  have hqre : q.re = 4 := by simp [q]; norm_num
  have hqJ : q ∉ J := (right_out hJl (by rw [hqre]; norm_num)).1
  have hq : q ∈ connectedComponentIn Jᶜ z := by
    rw [outer_comp hKR hzo]; exact mem_connectedComponentIn hqJ
  have hJc := jordan_compact hJ
  obtain ⟨γ, hγ⟩ := comp_path hJc.isClosed.isOpen_compl hzJ hq
  have hmJ : m ∈ J := hAJ hmA
  have hm2 := axis_im_gt (hJl m hmJ).1 hmr
  have hmR := lens_rect (hJl m hmJ)
  have hmsq := exists_lens (hJl m hmJ)
  rw [hmr] at hmsq
  have hmB : m ∉ B := fun h => by
    rcases hI ⟨hmA, h⟩ with h' | h' <;> rw [h'] at hmr <;> norm_num at hmr
  obtain ⟨hpB, hps⟩ := hp
  have hpm : p ≠ m := fun h => hmB (h ▸ hpB)
  obtain ⟨a, b, ha0, hb0, hab, hpre, hpim⟩ := exists_seg hps
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hpre hpim
  norm_num at hpre hpim
  rw [hmr] at hpre
  have hpre0 : p.re = 0 := by linarith
  have hplt : p.im < m.im := by
    have hle : p.im ≤ m.im := by rw [hpim]; nlinarith
    refine hle.lt_of_ne fun h => hpm (Complex.ext (by rw [hpre0, hmr]) h)
  have hpge : -2 ≤ p.im := by rw [hpim]; nlinarith
  have hzre : z.re = 0 := by simp [hzdef, hmr, hpre0]
  have hzim : z.im = (m.im + p.im) / 2 := by simp [hzdef]
  have hzs : z ∈ segment ℝ m (-2 * Complex.I) := by
    have h1 : z ∈ segment ℝ m p := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      simp only [hzdef, Complex.real_smul]; push_cast; ring⟩
    exact (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hps h1
  have hsegR : segment ℝ m (-2 * Complex.I) ⊆ exists_R :=
    rect_convex.segment_subset hmR (by simp)
  have hzU : z ∈ exists_U := by
    refine ⟨by rw [hzre]; norm_num, abs_lt.mpr ⟨by rw [hzim]; linarith, ?_⟩⟩
    rw [hzim]; nlinarith
  have hqU : q ∉ exists_U := fun h => by
    have := (abs_lt.mp h.1).2; rw [hqre] at this; norm_num at this
  obtain ⟨w, hwR, hwU, hzw⟩ := exists_exit γ (hγ.trans (connectedComponentIn_subset _ _)) hzU hqU
  have hwJ : w ∉ J := hzw.target_mem.2
  have hwi : w.im ≠ 0 := by
    intro h0
    simp only [exists_U, mem_ofPred_eq, not_and_or, not_lt, h0, abs_zero] at hwU
    rcases hwU with h | h
    · obtain ⟨⟨r1, r2⟩, -⟩ := hwR
      rcases abs_cases w.re with h' | h'
      · exact hwJ (by rw [show w = 1 from Complex.ext (by simp; linarith) (by simp [h0])]; exact hb)
      · exact hwJ (by
          rw [show w = -1 from Complex.ext (by simp; linarith) (by simp [h0])]; exact ha)
    · norm_num at h
  rcases hwi.lt_or_gt with hw | hw
  ·
    apply exists_cross hC hJl hB hBJ
    have hlJ : l ∈ J := hAJ hlA
    have hlR := lens_rect (hJl l hlJ)
    have hl1 : l ≠ -1 := fun h => by rw [h] at hlr; norm_num at hlr
    have hl2 : l ≠ 1 := fun h => by rw [h] at hlr; norm_num at hlr
    have hm1 : m ≠ -1 := fun h => by rw [h] at hmr; norm_num at hmr
    have hm1' : m ≠ 1 := fun h => by rw [h] at hmr; norm_num at hmr
    have h1 : JoinedIn (exists_R \ B) (2 * Complex.I) l := by
      refine JoinedIn.of_segment_subset fun v hv => ⟨rect_convex.segment_subset (by simp)
        hlR hv, fun hvB => ?_⟩
      have hvr : v.re = 0 := seg_re (by simp) hlr hv
      obtain ⟨a', b', ha', hb', hab', -, hvi⟩ := exists_seg hv
      simp at hvi
      have hle := htop v (hBJ hvB) hvr
      obtain rfl : b' = 1 - a' := by linarith
      have hveq : v = l := Complex.ext (by rw [hvr, hlr]) (le_antisymm hle (by
        rw [hvi]; nlinarith [mul_nonneg ha' (sub_nonneg.mpr hlR.2.2)]))
      rw [hveq] at hvB
      rcases hI ⟨hlA, hvB⟩ with h' | h' <;> rw [h'] at hlr <;> norm_num at hlr
    have h2 : JoinedIn (exists_R \ B) l m := by
      refine (exists_arc_join hA hlA hmA hl1 hl2 hm1 hm1').mono fun v ⟨hvA, hv⟩ =>
        ⟨lens_rect (hJl v (hAJ hvA)), fun hvB => hv (hI ⟨hvA, hvB⟩)⟩
    have h3 : JoinedIn (exists_R \ B) m z := by
      refine JoinedIn.of_segment_subset fun v hv => ?_
      have hv' : v ∈ segment ℝ m (-2 * Complex.I) :=
        (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hzs hv
      refine ⟨hsegR hv', fun hvB => ?_⟩
      have := hpmax v ⟨hvB, hv'⟩
      obtain ⟨a', b', ha', hb', hab', -, hvi⟩ := exists_seg hv
      rw [hzim] at hvi
      obtain rfl : b' = 1 - a' := by linarith
      nlinarith [mul_nonneg ha' (sub_nonneg.mpr hplt.le)]
    have h4 : JoinedIn (exists_R \ B) z w := hzw.mono (sdiff_subset_sdiff_right hBJ)
    have h5 : JoinedIn (exists_R \ B) w (-2 * Complex.I) := by
      have := (exists_edge hJl hwR hwU (c := -2) (by norm_num) (by linarith)).mono
        (sdiff_subset_sdiff_right hBJ)
      simpa using this
    exact ((((h1.trans h2).trans h3).trans h4).trans h5).symm
  ·
    apply exists_cross hC hJl hA hAJ
    have h1 : JoinedIn (exists_R \ A) (-2 * Complex.I) z := by
      refine JoinedIn.of_segment_subset fun v hv => ?_
      have hv' : v ∈ segment ℝ m (-2 * Complex.I) :=
        (convex_segment _ _).segment_subset (right_mem_segment _ _ _) hzs hv
      refine ⟨hsegR hv', fun hvA => ?_⟩
      have := hmin v hvA (seg_re hmr (by simp) hv')
      obtain ⟨a', b', ha', hb', hab', -, hvi⟩ := exists_seg hv
      rw [hzim] at hvi
      simp at hvi
      obtain rfl : b' = 1 - a' := by linarith
      nlinarith [mul_nonneg ha' (show 0 ≤ (m.im + p.im) / 2 + 2 by linarith)]
    have h2 : JoinedIn (exists_R \ A) z w := hzw.mono (sdiff_subset_sdiff_right hAJ)
    have h3 : JoinedIn (exists_R \ A) w (2 * Complex.I) := by
      have := (exists_edge hJl hwR hwU (c := 2) (by norm_num) (by linarith)).mono
        (sdiff_subset_sdiff_right hAJ)
      simpa using this
    exact (h1.trans h2).trans h3

end Jordan

section Unique
open Complex
open scoped Real

/-- A continuous nowhere-zero map on a real normed space has a continuous logarithm. -/
theorem unique_exists_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℂ)
    (hF : Continuous F) (h0 : ∀ w, F w ≠ 0) :
    ∃ G : E → ℂ, Continuous G ∧ ∀ w, exp (G w) = F w := by
  let H : C(unitInterval × E, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨F ((p.1 : ℝ) • p.2), h0 _⟩, (hF.comp (by fun_prop)).subtype_mk _⟩
  let f : C(E, ℂ) := ContinuousMap.const E (log (F 0))
  have H_0 : ∀ a, H (0, a) = (⟨exp (f a), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    intro a; apply Subtype.ext; simp [H, f, exp_log (h0 0)]
  let L := isCoveringMap_exp.liftHomotopy H f H_0
  refine ⟨fun w => L (1, w), by fun_prop, fun w => ?_⟩
  have := congrFun (isCoveringMap_exp.liftHomotopy_lifts H f H_0) (1, w)
  simpa [H, L] using congrArg Subtype.val this

/-- A continuous map `ℝ → ℂ` with values in `2πiℤ` is constant. -/
theorem unique_const_of_exp_eq_one (φ : ℝ → ℂ) (hφ : Continuous φ) (h1 : ∀ x, exp (φ x) = 1)
    (a b : ℝ) : φ a = φ b := by
  have key : ∀ x, ∃ n : ℤ, φ x = n * (2 * π * I) := fun x => exp_eq_one_iff.1 (h1 x)
  obtain ⟨m, hm⟩ := key a
  obtain ⟨n, hn⟩ := key b
  have him : ∀ x, ∃ k : ℤ, (φ x).im = 2 * π * k := fun x => by
    obtain ⟨k, hk⟩ := key x; exact ⟨k, by rw [hk]; (simp; ring)⟩
  have hc : ContinuousOn (fun x => (φ x).im) (uIcc a b) := by fun_prop
  have ivt := intermediate_value_uIcc hc
  rcases lt_trichotomy m n with h | h | h
  · have : 2 * π * m + π ∈ uIcc (φ a).im (φ b).im := by
      obtain ⟨ma, ha⟩ := him a
      obtain ⟨nb, hb⟩ := him b
      have hma : ma = m := by
        have : (φ a).im = 2 * π * m := by rw [hm]; simp; ring
        have h2 : (2 * π) * (ma : ℝ) = (2 * π) * m := by linarith
        exact_mod_cast mul_left_cancel₀ (by positivity) h2
      have hnb : nb = n := by
        have : (φ b).im = 2 * π * n := by rw [hn]; simp; ring
        have h2 : (2 * π) * (nb : ℝ) = (2 * π) * n := by linarith
        exact_mod_cast mul_left_cancel₀ (by positivity) h2
      rw [ha, hb, hma, hnb]
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      apply Set.mem_uIcc_of_le <;> nlinarith [Real.pi_pos]
    obtain ⟨x, -, hx⟩ := ivt this
    obtain ⟨k, hk⟩ := him x
    have : (2 * k - 2 * m - 1 : ℝ) * π = 0 := by simp at hx; linarith
    have : (2 * k - 2 * m - 1 : ℝ) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h Real.pi_ne_zero
    have : (2 * k - 2 * m - 1 : ℤ) = 0 := by exact_mod_cast this
    omega
  · rw [hm, hn, h]
  · have : 2 * π * m - π ∈ uIcc (φ a).im (φ b).im := by
      obtain ⟨ma, ha⟩ := him a
      obtain ⟨nb, hb⟩ := him b
      have hma : ma = m := by
        have : (φ a).im = 2 * π * m := by rw [hm]; simp; ring
        have h2 : (2 * π) * (ma : ℝ) = (2 * π) * m := by linarith
        exact_mod_cast mul_left_cancel₀ (by positivity) h2
      have hnb : nb = n := by
        have : (φ b).im = 2 * π * n := by rw [hn]; simp; ring
        have h2 : (2 * π) * (nb : ℝ) = (2 * π) * n := by linarith
        exact_mod_cast mul_left_cancel₀ (by positivity) h2
      rw [ha, hb, hma, hnb]
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      apply Set.mem_uIcc_of_ge <;> nlinarith [Real.pi_pos]
    obtain ⟨x, -, hx⟩ := ivt this
    obtain ⟨k, hk⟩ := him x
    have : (2 * k - 2 * m + 1 : ℝ) * π = 0 := by simp at hx; linarith
    have : (2 * k - 2 * m + 1 : ℝ) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h Real.pi_ne_zero
    have : (2 * k - 2 * m + 1 : ℤ) = 0 := by exact_mod_cast this
    omega

/-- A periodic continuous logarithm of `c e^{inθ}` forces `n = 0`. -/
theorem unique_circle (ψ : ℝ → ℂ) (hψ : Continuous ψ) (c : ℂ) (hc : c ≠ 0) (n : ℤ)
    (h : ∀ θ : ℝ, exp (ψ θ) = c * exp (n * (θ * I))) (hper : ψ 0 = ψ (2 * π)) : n = 0 := by
  have := unique_const_of_exp_eq_one (fun θ : ℝ => ψ θ - n * (θ * I) - log c) (by fun_prop)
    (fun θ => by
      rw [exp_sub, exp_sub, h, exp_log hc]
      field_simp [exp_ne_zero _]) 0 (2 * π)
  simp only [ofReal_zero, zero_mul, mul_zero, sub_zero, hper] at this
  have h2 : (n : ℂ) * (2 * π * I) = 0 := by push_cast at this; linear_combination this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact_mod_cast h3
  · exact absurd h3 two_pi_I_ne_zero

/-- Angle lift of `γ - z` and its winding number. -/
theorem unique_wind {γ : Circle → ℂ} (hc : Continuous γ) {z : ℂ} (hz : z ∉ range γ) :
    ∃ g : ℝ → ℂ, Continuous g ∧ (∀ θ, exp (g θ) = γ (Circle.exp θ) - z) ∧
      ∃ n : ℤ, ∀ θ, g (θ + 2 * π) = g θ + n * (2 * π * I) := by
  have hne : ∀ θ : ℝ, γ (Circle.exp θ) - z ≠ 0 := fun θ h => hz ⟨_, sub_eq_zero.1 h⟩
  obtain ⟨g, hg, hge⟩ := unique_exists_log (fun θ : ℝ => γ (Circle.exp θ) - z)
    ((hc.comp Circle.exp.continuous).sub continuous_const) hne
  refine ⟨g, hg, hge, ?_⟩
  have h1 : ∀ θ, exp (g (θ + 2 * π) - g θ) = 1 := fun θ => by
    rw [exp_sub, hge, hge, Circle.exp_add_two_pi, div_self (hne θ)]
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 0)
  refine ⟨n, fun θ => ?_⟩
  have := unique_const_of_exp_eq_one (fun θ => g (θ + 2 * π) - g θ) (by fun_prop) h1 θ 0
  rw [hn] at this
  linear_combination this

/-- A `2π`-periodic function of the angle descends to a continuous function on the curve. -/
theorem unique_descend {γ : Circle → ℂ} (hc : Continuous γ) (hi : Function.Injective γ)
    {h : ℝ → ℂ} (hh : Continuous h) (hp : ∀ θ, h (θ + 2 * π) = h θ) :
    ∃ G : ℂ → ℂ, ContinuousOn G (range γ) ∧ ∀ θ, G (γ (Circle.exp θ)) = h θ := by
  have hq := Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  have hper : Function.Periodic h (2 * π) := hp
  let Gc : Circle → ℂ := fun u => h (Classical.choose (Circle.exp_surjective u))
  have hGc : ∀ θ, Gc (Circle.exp θ) = h θ := by
    intro θ
    obtain ⟨m, hm⟩ :=
      Circle.exp_eq_exp.1 (Classical.choose_spec (Circle.exp_surjective (Circle.exp θ)))
    simp only [Gc]
    rw [hm, hper.int_mul m θ]
  have hGcc : Continuous Gc := by
    rw [hq.continuous_iff]
    convert hh using 1
    ext θ; exact hGc θ
  have hemb : IsEmbedding γ := (hc.isClosedEmbedding hi).isEmbedding
  let e := hemb.toHomeomorph
  classical
  refine ⟨fun w => if hw : w ∈ range γ then Gc (e.symm ⟨w, hw⟩) else 0, ?_, fun θ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hGcc.comp e.symm.continuous using 1
    ext ⟨w, hw⟩; exact dif_pos hw
  · have hw : γ (Circle.exp θ) ∈ range γ := ⟨_, rfl⟩
    simp only [hw, dite_true]
    have : e.symm ⟨_, hw⟩ = Circle.exp θ := e.symm_apply_eq.2 rfl
    rw [this, hGc]

/-- Points of the inside have nonzero winding number. -/
theorem unique_wind_ne (hL : LogCrit) {γ : Circle → ℂ} (hc : Continuous γ)
    (hi : Function.Injective γ) {z : ℂ} (hz : z ∈ ins (range γ)) {g : ℝ → ℂ}
    (hg : Continuous g) (hge : ∀ θ, exp (g θ) = γ (Circle.exp θ) - z) {n : ℤ}
    (hn : ∀ θ, g (θ + 2 * π) = g θ + n * (2 * π * I)) : n ≠ 0 := by
  rintro rfl
  obtain ⟨G, hG, hGe⟩ := unique_descend hc hi hg (fun θ => by rw [hn]; simp)
  refine ((hL _ z (isCompact_range hc) hz.1).2 ⟨G, hG, ?_⟩) hz
  rintro _ ⟨u, rfl⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  rw [hGe, hge]

/-- Two points of the inside of a Jordan curve lie in the same complementary component. -/
theorem unique_unique (hL : LogCrit) {J : Set ℂ} (hJ : IsJordan J) {z₁ z₂ : ℂ} (h₁ : z₁ ∈ ins J)
    (h₂ : z₂ ∈ ins J) : z₂ ∈ connectedComponentIn Jᶜ z₁ := by
  obtain ⟨γ, hc, hi, rfl⟩ := hJ
  obtain ⟨g₁, hg₁, hge₁, n₁, hn₁⟩ := unique_wind hc h₁.1
  obtain ⟨g₂, hg₂, hge₂, n₂, hn₂⟩ := unique_wind hc h₂.1
  have hn₂0 := unique_wind_ne hL hc hi h₂ hg₂ hge₂ hn₂
  by_contra hU
  set U := connectedComponentIn (range γ)ᶜ z₁ with hUdef
  obtain ⟨G, hG, hGe⟩ := unique_descend hc hi (h := fun θ => n₂ * g₁ θ - n₁ * g₂ θ)
    (by fun_prop) (fun θ => by simp only [hn₁, hn₂]; ring)
  have hGJ : ∀ w ∈ range γ, exp (G w) * (w - z₂) ^ n₁ = (w - z₁) ^ n₂ := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    rw [hGe, ← hge₁, ← hge₂, exp_sub, ← exp_int_mul, ← exp_int_mul,
      div_mul_cancel₀ _ (exp_ne_zero _)]
  have hK := isCompact_range hc
  have hUo : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
  have hz₁U : z₁ ∈ U := mem_connectedComponentIn h₁.1
  have hfr : frontier U ⊆ range γ := by
    intro x hx
    by_contra hxK
    have hxU : x ∈ U := by
      have hV : IsOpen (connectedComponentIn (range γ)ᶜ x) :=
        hK.isClosed.isOpen_compl.connectedComponentIn
      have hxV : x ∈ connectedComponentIn (range γ)ᶜ x := mem_connectedComponentIn hxK
      obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 (frontier_subset_closure hx) _ hV hxV
      rw [connectedComponentIn_eq hyV, ← connectedComponentIn_eq hyU] at hxV
      exact hxV
    exact hx.2 (by rw [hUo.interior_eq]; exact hxU)
  obtain ⟨G', hG'⟩ : ∃ G' : C(ℂ, ℂ), ∀ w ∈ range γ, G' w = G w := by
    obtain ⟨G', hG'⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
      ⟨(range γ).domRestrict G, hG.domRestrict⟩
    refine ⟨G', fun w hw => ?_⟩
    have := congrArg (fun f : C(range γ, ℂ) => f ⟨w, hw⟩) hG'
    exact this
  have hz₂c : z₂ ∉ closure U := by
    rw [closure_eq_self_union_frontier]
    rintro (h | h)
    · exact hU h
    · exact h₂.1 (hfr h)
  have hz₁c : z₁ ∉ closure {w | w ∉ U} := by
    rw [show {w | w ∉ U} = Uᶜ from rfl, closure_compl, hUo.interior_eq]
    exact fun h => h hz₁U
  classical
  let F : ℂ → ℂ := fun w => if w ∈ U then exp (G' w) * (w - z₂) ^ n₁ else (w - z₁) ^ n₂
  have hFc : Continuous F := by
    rw [← continuousOn_univ]
    apply ContinuousOn.if
    · rintro a ⟨-, ha⟩
      have haK : a ∈ range γ := hfr ha
      rw [hG' a haK, hGJ a haK]
    · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.zpow₀ (by fun_prop) _ ?_)
      rintro w ⟨-, hw⟩
      exact Or.inl (sub_ne_zero.2 fun h => hz₂c (h ▸ hw))
    · refine ContinuousOn.zpow₀ (by fun_prop) _ ?_
      rintro w ⟨-, hw⟩
      exact Or.inl (sub_ne_zero.2 fun h => hz₁c (h ▸ hw))
  have hF0 : ∀ w, F w ≠ 0 := by
    intro w; simp only [F]; split_ifs with hw
    · refine mul_ne_zero (exp_ne_zero _) (zpow_ne_zero _ (sub_ne_zero.2 fun h => hU ?_))
      rw [← h]; exact hw
    · exact zpow_ne_zero _ (sub_ne_zero.2 fun h => hw (by rw [h]; exact hz₁U))
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h₁.2
  set r : ℝ := max C 0 + ‖z₁‖ + 1 with hr
  have hr0 : 0 < r := by positivity
  have hout : ∀ θ : ℝ, F (z₁ + r * exp (θ * I)) = (r * exp (θ * I)) ^ n₂ := by
    intro θ
    have hn : ‖(r : ℂ) * exp (θ * I)‖ = r := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
    have hnot : z₁ + r * exp (θ * I) ∉ U := by
      intro hin
      have h1 := hC _ hin
      have h2 := norm_sub_norm_le ((r : ℂ) * exp (θ * I)) (-z₁)
      rw [sub_neg_eq_add, norm_neg, hn, add_comm] at h2
      linarith [le_max_left C 0]
    simp only [F, if_neg hnot, add_sub_cancel_left]
  obtain ⟨L, hLc, hLe⟩ := unique_exists_log F hFc hF0
  refine hn₂0 (unique_circle (fun θ : ℝ => L (z₁ + r * exp (θ * I))) (by fun_prop) ((r : ℂ) ^ n₂)
    (zpow_ne_zero _ (by exact_mod_cast hr0.ne')) n₂ (fun θ => ?_) ?_)
  · rw [hLe, hout, mul_zpow, ← exp_int_mul]
  · rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I,
      ofReal_zero, zero_mul, exp_zero]

/-- JCT from LogCrit and nonemptiness of the inside in the normalized case. -/
theorem unique_jct (hL : LogCrit)
    (hne : ∀ J, IsJordan J → (-1 : ℂ) ∈ J → (1 : ℂ) ∈ J →
      (∀ x ∈ J, ‖x + 1‖ ≤ 2 ∧ ‖x - 1‖ ≤ 2) → (ins J).Nonempty) : JCT :=
  Jordan.jct_of_core hL fun J hJ ha hb hx => by
    obtain ⟨z, hz⟩ := hne J hJ ha hb hx
    exact ⟨z, hz, fun z' hz' => unique_unique hL hJ hz hz'⟩

end Unique

end Schoenflies
