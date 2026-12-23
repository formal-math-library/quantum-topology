import Canon.Lemmas.Manifold3.GenusBound.SurfaceBicollar
import Canon.Lemmas.Surface.StandardSurface
import Canon.Surface.ChiMinus.Sanity
import Canon.Sutured.Models.BallExample

/-!
# A surface of complexity four in the class of the two caps

The map `Sutured.Test.turnMap` of the ball to the circle is constant near the north pole, where a
collared surface of genus two fits.  Adding a turn to and fro across that collar gives a map with
the same lifts at the boundary whose fibre is two discs and two surfaces of genus two.
-/

namespace Sutured.Test

open scoped Manifold ContDiff
open Module Set Manifold Topology

noncomputable section

/-- A product over `U` with any fibre is a product with the fibre over one of its points. -/
theorem nonempty_homeomorph_prod_fibre {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {f : X → Circle} {U : Set Circle} (e : ↥(f ⁻¹' U) ≃ₜ ↥U × A)
    (he : ∀ x, ((e x).1 : Circle) = f x) {p : Circle} (hp : p ∈ U) :
    ∃ k : A ≃ₜ ↥(f ⁻¹' {p}), ∀ x, ((e.trans ((Homeomorph.refl ↥U).prodCongr k) x).1 : Circle) =
      f x := by
  have hsub : f ⁻¹' {p} ⊆ f ⁻¹' U := fun x (hx : f x = p) => show f x ∈ U from hx.symm ▸ hp
  refine ⟨{
    toFun := fun a => ⟨(e.symm (⟨p, hp⟩, a) : X), by
      show f _ = p
      rw [← he, e.apply_symm_apply]⟩
    invFun := fun x => (e ⟨x, hsub x.2⟩).2
    left_inv := fun a => by
      show (e ⟨(e.symm (⟨p, hp⟩, a) : X), _⟩).2 = a
      simp
    right_inv := fun x => by
      have h1 : (e ⟨x, hsub x.2⟩).1 = ⟨p, hp⟩ := Subtype.ext ((he _).trans x.2)
      refine Subtype.ext ?_
      show ((e.symm (⟨p, hp⟩, (e ⟨x, hsub x.2⟩).2)) : X) = x
      rw [← h1, Prod.mk.eta, e.symm_apply_apply]
    continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_const.prodMk continuous_id))) fun a => by
        show f ((e.symm (⟨p, hp⟩, a)) : X) = p
        rw [← he, e.apply_symm_apply]
    continuous_invFun := continuous_snd.comp
      (e.continuous.comp (continuous_subtype_val.subtype_mk _)) }, fun x => he x⟩

/-- The disjoint union of two open products over the same base. -/
theorem exists_homeomorph_prod_union {X A A' : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace A'] {f : X → Circle} {U : Set Circle} {O O' T : Set X} (hO : IsOpen O)
    (hO' : IsOpen O') (hd : Disjoint O O') (hT : O ∪ O' = T)
    (e : ↥O ≃ₜ ↥U × A) (he : ∀ x, ((e x).1 : Circle) = f x)
    (e' : ↥O' ≃ₜ ↥U × A') (he' : ∀ x, ((e' x).1 : Circle) = f x) :
    ∃ k : ↥T ≃ₜ ↥U × (A ⊕ A'), ∀ x, ((k x).1 : Circle) = f x := by
  let j : ↥O ⊕ ↥O' → ↥T :=
    Sum.elim (inclusion (hT ▸ subset_union_left)) (inclusion (hT ▸ subset_union_right))
  have hj : IsOpenEmbedding j := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact (continuous_inclusion _).sumElim (continuous_inclusion _)
    · rintro (a | a) (b | b) h <;> replace h : (a : X) = b := congrArg (fun x : ↥T => (x : X)) h
      · rw [Subtype.ext h]
      · exact (disjoint_left.1 hd a.2 (h ▸ b.2)).elim
      · exact (disjoint_left.1 hd (h ▸ b.2) a.2).elim
      · rw [Subtype.ext h]
    · exact (IsOpen.isOpenMap_inclusion hO _).sumElim (IsOpen.isOpenMap_inclusion hO' _)
  have hsurj : Function.Surjective j := fun x => by
    rcases hT.ge x.2 with h | h
    exacts [⟨Sum.inl ⟨x, h⟩, rfl⟩, ⟨Sum.inr ⟨x, h⟩, rfl⟩]
  let J : ↥O ⊕ ↥O' ≃ₜ ↥T := (Equiv.ofBijective j ⟨hj.injective, hsurj⟩).toHomeomorphOfContinuousOpen
    hj.continuous hj.isOpenMap
  refine ⟨J.symm.trans ((e.sumCongr e').trans Homeomorph.prodSumDistrib.symm), fun x => ?_⟩
  obtain ⟨y, rfl⟩ := J.surjective x
  rw [Homeomorph.trans_apply, J.symm_apply_apply]
  rcases y with a | a
  · show ((e a).1 : Circle) = f a
    exact he a
  · show ((e' a).1 : Circle) = f a
    exact he' a

/-- The tent of height one on `[-1/2, 1/2]`. -/
def tent (t : ℝ) : ℝ := max 0 (1 - 2 * |t|)

/-- The double collar that the tent turns over. -/
def tentSupport : Set ℝ := {t | t ≠ 0 ∧ |t| < 1 / 2}

theorem exp_tent_ne_one_iff (t : ℝ) :
    Circle.exp (2 * Real.pi * tent t) ≠ 1 ↔ t ∈ tentSupport := by
  constructor
  · intro h
    refine ⟨fun e => h (by simp [e, tent]), ?_⟩
    by_contra hle
    exact h (by rw [tent, max_eq_left (by linarith [not_lt.1 hle])]; simp)
  · rintro ⟨h0, h1⟩ h
    have ht : tent t = 1 - 2 * |t| := max_eq_right (by linarith)
    have h2 := fraction_exp (s := 1 - 2 * |t|) (by linarith) (by linarith [abs_pos.2 h0])
    rw [← ht, h, fraction, one_mul,
      Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at h2
    rw [show (Real.pi + Real.pi) / (2 * Real.pi) = 1 by field_simp; ring] at h2
    linarith [abs_pos.2 h0, ht ▸ h2]

/-- The double collar is the product of the circle minus a point with two copies of the core. -/
def tentHomeomorph (Y : Type*) [TopologicalSpace Y] :
    ↥{q : ℝ × Y | q.1 ∈ tentSupport} ≃ₜ ↥{w : Circle | w ≠ 1} × (Bool × Y) where
  toFun q := (⟨Circle.exp (2 * Real.pi * tent q.1.1), (exp_tent_ne_one_iff _).2 q.2⟩,
    decide (0 < q.1.1), q.1.2)
  invFun r := ⟨((if r.2.1 then (1 : ℝ) else -1) * ((1 - fraction r.1.1) / 2), r.2.2), by
    obtain ⟨h0, h1⟩ := fraction_mem r.1.2
    refine ⟨mul_ne_zero (by split <;> norm_num) (by linarith), ?_⟩
    rw [abs_mul, show |(if r.2.1 then (1 : ℝ) else -1)| = 1 by split <;> simp, one_mul,
      abs_of_nonneg (by linarith)]
    linarith⟩
  left_inv q := by
    obtain ⟨h0, h1⟩ : q.1.1 ∈ tentSupport := q.2
    refine Subtype.ext (Prod.ext ?_ rfl)
    show (if decide (0 < q.1.1) then (1 : ℝ) else -1) *
      ((1 - fraction (Circle.exp (2 * Real.pi * tent q.1.1))) / 2) = q.1.1
    rw [tent, max_eq_right (by linarith), fraction_exp (by linarith) (by linarith [abs_pos.2 h0])]
    rcases h0.lt_or_gt with h | h
    · rw [abs_of_neg h]; simp [h.not_gt]; ring
    · rw [abs_of_pos h]; simp [h]
  right_inv r := by
    obtain ⟨⟨w, hw⟩, b, y⟩ := r
    obtain ⟨h0, h1⟩ := fraction_mem hw
    have hpos : 0 < (1 - fraction w) / 2 := by linarith
    have ht : tent ((if b then (1 : ℝ) else -1) * ((1 - fraction w) / 2)) = fraction w := by
      rw [tent, abs_mul, show |(if b then (1 : ℝ) else -1)| = 1 by split <;> simp, one_mul,
        abs_of_pos hpos, max_eq_right (by linarith)]
      ring
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ rfl)
    · show Circle.exp _ = w
      rw [ht, exp_fraction]
    · cases b
      · simpa using hpos.le
      · simpa using hpos
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (Circle.exp.continuous.comp ?_) _)
      (Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val))
    · exact continuous_const.mul (continuous_const.max (continuous_const.sub
        (continuous_const.mul (continuous_fst.comp continuous_subtype_val).abs)))
    · refine continuous_discrete_rng.2 fun b => ?_
      have hc : Continuous fun q : ↥{q : ℝ × Y | q.1 ∈ tentSupport} => q.1.1 :=
        continuous_fst.comp continuous_subtype_val
      cases b
      · convert isOpen_lt hc (continuous_const (y := (0 : ℝ))) using 1
        ext q
        simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, mem_ofPred_eq]
        exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h) q.2.1, fun h => h.not_gt⟩
      · convert isOpen_lt (continuous_const (y := (0 : ℝ))) hc using 1
        ext q
        simp [mem_ofPred_eq]
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)) _
    refine Continuous.mul ((continuous_of_discreteTopology
      (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp (continuous_fst.comp continuous_snd)) ?_
    exact (continuous_const.sub
      ((continuousOn_fraction.domRestrict).comp continuous_fst)).div_const _

theorem abs_sqrt_two_mul_lt_of_mem {x : ClosedBall 3} (hx : x ∈ turnMap ⁻¹' {w | w ≠ 1}) :
    |Real.sqrt 2 * x.val 2| < 1 := (abs_lt_one_of_exp_turn_ne hx).1

/-- Two discs of the two fibres form a surface of complexity zero. -/
theorem hasChiMinus_twoDiscs : Surface.HasChiMinus twoDiscs 0 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  let hgt : Bool → ℝ := fun b => (if b then 1 else -1) / (2 * Real.sqrt 2)
  have hhgt : ∀ b, Real.sqrt 2 * hgt b = if b then 1 / 2 else -(1 / 2) := fun b => by
    cases b <;> simp [hgt, neg_div]
  have hle : ∀ b, |Real.sqrt 2 * hgt b| ≤ 1 := fun b => by
    rw [hhgt]; cases b <;> norm_num
  have key : ∀ b, 0 ≤ 1 - hgt b ^ 2 := fun b =>
    (Real.sqrt_pos.1 (sliceRadius_pos (hle b))).le
  let e : Bool × Metric.closedBall (0 : ℂ) 1 → ↥twoDiscs := fun q =>
    ⟨ClosedBall.mk !₂[sliceRadius (hgt q.1) * (q.2 : ℂ).re, sliceRadius (hgt q.1) * (q.2 : ℂ).im,
      hgt q.1] (by
        have hw : (q.2 : ℂ).re ^ 2 + (q.2 : ℂ).im ^ 2 ≤ 1 := by
          rw [← Real.sqrt_le_one, ← Complex.norm_eq_sqrt_sq_add_sq]
          exact mem_closedBall_zero_iff.1 q.2.2
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_one]
        simp [sq_abs, mul_pow, sliceRadius, Real.sq_sqrt (key q.1)]
        nlinarith [key q.1]),
      by
        rcases q with ⟨b, w⟩
        cases b
        · exact Or.inr (by simpa using hhgt false)
        · exact Or.inl (by simpa using hhgt true)⟩
  have hec : Continuous e := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hb : Continuous fun q : Bool × Metric.closedBall (0 : ℂ) 1 => hgt q.1 :=
      (continuous_of_discreteTopology (f := hgt)).comp continuous_fst
    have hr : Continuous fun q : Bool × Metric.closedBall (0 : ℂ) 1 => sliceRadius (hgt q.1) :=
      (continuous_of_discreteTopology (f := fun b => sliceRadius (hgt b))).comp continuous_fst
    fun_prop
  have heb : Function.Bijective e := by
    constructor
    · rintro ⟨b, w⟩ ⟨b', w'⟩ h
      have hv := congrArg (fun y : ↥twoDiscs => y.1.val) h
      have h2 : hgt b = hgt b' := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hv
        simpa [e] using this
      have hbb : b = b' := by
        have := congrArg (Real.sqrt 2 * ·) h2
        simp only [hhgt] at this
        cases b <;> cases b' <;> first | rfl | (norm_num at this)
      subst hbb
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hv
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hv
      have hp := (sliceRadius_pos (hle b)).ne'
      simp [e, hp] at h0 h1
      exact Prod.ext rfl (Subtype.ext (Complex.ext h0 h1))
    · rintro ⟨y, hy⟩
      obtain ⟨b, hb⟩ : ∃ b, y.val 2 = hgt b := by
        rcases hy with h | h
        · exact ⟨true, mul_left_cancel₀ hs.ne' (by simpa [hhgt] using h)⟩
        · exact ⟨false, mul_left_cancel₀ hs.ne' (by simpa [hhgt] using h)⟩
      have hr := sliceRadius_pos (hle b)
      refine ⟨(b, ⟨⟨y.val 0 / sliceRadius (hgt b), y.val 1 / sliceRadius (hgt b)⟩, ?_⟩), ?_⟩
      · rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_one,
          div_pow, div_pow, ← add_div, div_le_one (by positivity), sliceRadius,
          Real.sq_sqrt (key b)]
        have := y.norm_val_le
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_one] at this
        simp [sq_abs, hb] at this
        linarith
      · refine Subtype.ext (ClosedBall.ext ?_)
        ext i
        fin_cases i <;> simp [e, hb] <;> field_simp
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have h := Surface.ChiMinusSanity.hasChiMinus_prod_of_finite (D := Bool)
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType Surface.BasicSanity.isOfType_closedDisc_complex)
  simpa [Surface.chiMinusOfType] using
    Surface.ChiMinusSanity.hasChiMinus_of_homeomorph (e := hec.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e heb)) h

/-- There is a map to the circle, with a lift equal to `4π` on the upper and `0` on the lower cap,
with a fibre of complexity four near which it is a product. -/
theorem exists_turn_genusTwo :
    ∃ (Φ : C(ClosedBall 3, ℝ)) (h : ↥((fun x => Circle.exp (Φ x)) ⁻¹' {w | w ≠ 1}) ≃ₜ
        ↥{w : Circle | w ≠ 1} × ↥((fun x => Circle.exp (Φ x)) ⁻¹' {Circle.exp Real.pi})),
      (∀ x, ((h x).1 : Circle) = Circle.exp (Φ x)) ∧
      (∀ x ∈ cap 1, Φ x = 2 * Real.pi * 2) ∧ (∀ x ∈ cap (-1), Φ x = 0) ∧
      Surface.HasChiMinus ↥((fun x => Circle.exp (Φ x)) ⁻¹' {Circle.exp Real.pi}) 4 := by
  classical
  have : CompactSpace (Surface.standard 2) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard 2)
  obtain ⟨R, hR⟩ := (Surface.isCompact_standard 2).isBounded.subset_ball 0
  obtain ⟨R', hR', hR'sub⟩ : ∃ R', 0 < R' ∧ Surface.standard 2 ⊆ Metric.ball 0 R' :=
    ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨b, hdiff, hinj, hrange, -, -⟩ :=
    Manifold3.GenusBound.exists_standardCollar 2 Metric.isOpen_ball hR'sub
  set c₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (17 / 20 : ℝ) with hc₀
  set ε : ℝ := 1 / (20 * R') with hε
  have hεpos : 0 < ε := by positivity
  let A : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (Homeomorph.smulOfNeZero ε hεpos.ne').trans (Homeomorph.addLeft c₀)
  have hbo : IsOpenEmbedding b :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.2 fun p => (hdiff p).contMDiffAt.continuousAt) hinj
      (IsLocalDiffeomorph.isLocalHomeomorph hdiff).isOpenMap
  have hnear : ∀ p, ‖A (b p) - c₀‖ < 1 / 20 := fun p => by
    have h1 : A (b p) - c₀ = ε • b p := by simp [A]
    have h2 : ‖b p‖ < R' := mem_ball_zero_iff.1 (hrange (mem_range_self p))
    rw [h1, norm_smul, Real.norm_of_nonneg hεpos.le]
    calc ε * ‖b p‖ < ε * R' := mul_lt_mul_of_pos_left h2 hεpos
      _ = 1 / 20 := by rw [hε]; field_simp
  have hnorm : ∀ p, ‖A (b p)‖ < 1 := fun p => by
    have h1 : ‖c₀‖ = 17 / 20 := by simp [hc₀]
    linarith [norm_le_norm_add_norm_sub c₀ (A (b p)), norm_sub_rev c₀ (A (b p)), hnear p]
  let B : ℝ × Surface.standard 2 → ClosedBall 3 := fun p => ClosedBall.mk (A (b p)) (hnorm p).le
  have hBval : ∀ p, (B p).val = A (b p) := fun _ => rfl
  have hB : IsOpenEmbedding B := by
    have hcomp : IsOpenEmbedding (ClosedBall.val ∘ B) := A.isOpenEmbedding.comp hbo
    refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk hcomp.continuous _)
      ClosedBall.continuous_val hcomp.isEmbedding, ?_⟩
    have : range B = ClosedBall.val ⁻¹' range (ClosedBall.val ∘ B) := by
      rw [range_comp, preimage_image_eq _ ClosedBall.isEmbedding_val.injective]
    rw [this]
    exact hcomp.isOpen_range.preimage ClosedBall.continuous_val
  -- the height of the collar
  have hhigh : ∀ p, 1 < Real.sqrt 2 * (B p).val 2 := fun p => by
    have h1 : |(A (b p) - c₀) 2| ≤ ‖A (b p) - c₀‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (A (b p) - c₀) 2
    have h2 : c₀ 2 = 17 / 20 := by simp [hc₀]
    have h3 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h4 : (4 / 5 : ℝ) < (B p).val 2 := by
      rw [hBval]
      have h5 : (A (b p) - c₀) 2 = A (b p) 2 - c₀ 2 := rfl
      linarith [(abs_le.1 h1).1, hnear p]
    calc (1 : ℝ) < 7 / 5 * (4 / 5) := by norm_num
      _ ≤ Real.sqrt 2 * (B p).val 2 := mul_le_mul h3 h4.le (by norm_num) (Real.sqrt_nonneg 2)
  -- the extra turn
  let ψ : ClosedBall 3 → ℝ := fun x =>
    if h : x ∈ range B then 2 * Real.pi * tent h.choose.1 else 0
  have hψB : ∀ p, ψ (B p) = 2 * Real.pi * tent p.1 := fun p => by
    have hm : B p ∈ range B := mem_range_self p
    simp only [ψ, dif_pos hm]
    rw [hB.injective hm.choose_spec]
  have hψ0 : ∀ x, x ∉ range B → ψ x = 0 := fun x hx => by simp only [ψ, dif_neg hx]
  have hψc : Continuous ψ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range B
    · obtain ⟨p, rfl⟩ := hx
      refine (hB.continuousAt_iff).1 ?_
      simp only [Function.comp_def, hψB]
      exact (continuous_const.mul (continuous_const.max (continuous_const.sub
        (continuous_const.mul continuous_fst.abs)))).continuousAt
    · have hK : IsClosed (B '' {p | p.1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}) := by
        refine ((IsCompact.image ?_ hB.continuous)).isClosed
        have : {p : ℝ × Surface.standard 2 | p.1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} =
            Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ univ := by ext p; simp
        rw [this]
        exact isCompact_Icc.prod isCompact_univ
      refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)] with y hy
      by_cases hyB : y ∈ range B
      · obtain ⟨q, rfl⟩ := hyB
        rw [hψB, tent, max_eq_left, mul_zero]
        by_contra hlt
        exact hy ⟨q, abs_le.1 (by linarith), rfl⟩
      · rw [hψ0 y hyB]
  let Φ : C(ClosedBall 3, ℝ) := ⟨fun x => turn x + ψ x, continuous_turn.add hψc⟩
  have hΦB : ∀ p, Circle.exp (Φ (B p)) = Circle.exp (2 * Real.pi * tent p.1) := fun p => by
    show Circle.exp (turn (B p) + ψ (B p)) = _
    rw [hψB, turn, min_eq_left (hhigh p).le, max_eq_right (by norm_num),
      show 2 * Real.pi * (1 + 1) = 2 * Real.pi + 2 * Real.pi by ring, Circle.exp_add,
      Circle.exp_add, Circle.exp_two_pi, one_mul, one_mul]
  have hΦ0 : ∀ x, x ∉ range B → Circle.exp (Φ x) = turnMap x := fun x hx => by
    show Circle.exp (turn x + ψ x) = Circle.exp (turn x)
    rw [hψ0 x hx, add_zero]
  have hnot : ∀ x ∈ turnMap ⁻¹' {w : Circle | w ≠ 1}, x ∉ range B := by
    rintro _ hx ⟨p, rfl⟩
    linarith [(abs_lt.1 (abs_sqrt_two_mul_lt_of_mem hx)).2, hhigh p]
  set O' : Set (ClosedBall 3) := B '' {p | p.1 ∈ tentSupport} with hO'
  have hts : IsOpen tentSupport :=
    isOpen_ne.inter (isOpen_lt continuous_abs continuous_const)
  obtain ⟨k, hk⟩ := exists_homeomorph_prod_union (f := fun x => Circle.exp (Φ x))
    (T := (fun x => Circle.exp (Φ x)) ⁻¹' {w | w ≠ 1})
    (isOpen_ne.preimage turnMap.continuous)
    (hB.isOpenMap _ (hts.preimage continuous_fst) : IsOpen O')
    (disjoint_left.2 fun x hx ⟨p, _, hp⟩ => hnot x hx ⟨p, hp⟩)
    (by
      ext x
      by_cases hx : x ∈ range B
      · obtain ⟨p, rfl⟩ := hx
        refine ⟨fun h => ?_, fun h => Or.inr ⟨p, (exp_tent_ne_one_iff _).1 (hΦB p ▸ h), rfl⟩⟩
        rcases h with h | ⟨q, hq, he⟩
        · exact absurd (mem_range_self p) (hnot _ h)
        · show Circle.exp (Φ (B p)) ≠ 1
          rw [hΦB, ← hB.injective he]
          exact (exp_tent_ne_one_iff _).2 hq
      · refine ⟨fun h => ?_, fun h => Or.inl ?_⟩
        · rcases h with h | ⟨q, _, he⟩
          · show Circle.exp (Φ x) ≠ 1
            rw [hΦ0 x hx]; exact h
          · exact absurd ⟨q, he⟩ hx
        · show turnMap x ≠ 1
          rw [← hΦ0 x hx]; exact h)
    slabHomeomorph (fun x => (hΦ0 x.1 (hnot x.1 x.2)).symm)
    ((hB.isEmbedding.homeomorphImage _).symm.trans (tentHomeomorph (Surface.standard 2)))
    (fun x => by
      obtain ⟨y, rfl⟩ := (hB.isEmbedding.homeomorphImage {p | p.1 ∈ tentSupport}).surjective x
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
      exact (hΦB y.1).symm)
  have hp : Circle.exp Real.pi ∈ {w : Circle | w ≠ 1} := by
    intro h
    rw [← Circle.exp_zero, Circle.exp_eq_exp] at h
    obtain ⟨m, hm⟩ := h
    have h2 : (1 : ℝ) = m * 2 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have h3 : (1 : ℤ) = m * 2 := by exact_mod_cast h2
    omega
  obtain ⟨l, hl⟩ := nonempty_homeomorph_prod_fibre k hk hp
  have hcap : ∀ σ, ∀ x ∈ cap σ, x ∉ range B := by
    rintro σ _ hx ⟨p, rfl⟩
    exact (hnorm p).ne hx.1
  refine ⟨Φ, _, hl, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · show turn x + ψ x = _
    rw [hψ0 x (hcap 1 x hx), turn_of_mem_cap_one hx, add_zero]
  · show turn x + ψ x = _
    rw [hψ0 x (hcap (-1) x hx), turn_of_mem_cap_neg hx, add_zero]
  · have h2 := Surface.ChiMinusSanity.hasChiMinus_prod_of_finite (D := Bool)
      (Surface.ChiMinusSanity.hasChiMinus_standard 2)
    have h3 := Surface.ChiMinusSanity.hasChiMinus_sum hasChiMinus_twoDiscs h2
    simpa using Surface.ChiMinusSanity.hasChiMinus_of_homeomorph l h3

end

end Sutured.Test
