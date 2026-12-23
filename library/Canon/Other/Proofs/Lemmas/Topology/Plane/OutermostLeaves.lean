import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Plane.OutermostArc

/-!
# The outermost leaves of a disc cut by disjoint arcs

Finitely many disjoint arcs across the closed disc cut it into leaves. An outermost leaf is bounded
by one of the arcs and a piece of the circle without ends of arcs, and its inside meets none of the
arcs. If there is an arc, there are two outermost leaves with disjoint insides.

## Main definitions

* `Canon.IsOutermostLeaf`: an outermost leaf, as an embedded disc.

## Main results

* `Canon.exists_isOutermostLeaf`
* `Canon.exists_two_isOutermostLeaf`
-/

noncomputable section

open Complex Set Metric Function
open scoped Real

namespace Canon

/-- Reading an arc backwards does not change its image. -/
theorem image_reverse_Icc (u : ℝ → ℂ) : (fun s => u (1 - s)) '' Icc 0 1 = u '' Icc 0 1 := by
  rw [show (fun s => u (1 - s)) = u ∘ fun s => 1 - s from rfl, image_comp,
    Set.image_const_sub_Icc]
  norm_num

/-- `P` is an outermost leaf of the arcs `u`: a disc bounded by the arc `i` and the piece of the
circle over the angles `[x, y]`, which holds no end of an arc inside; its inside meets no arc. -/
structure IsOutermostLeaf {ι : Type*} (u : ι → ℝ → ℂ) (i : ι) (x y : ℝ) (P : ℂ → ℂ) : Prop where
  lt : x < y
  lt_add : y < x + 2 * π
  ends : ((Circle.exp x : ℂ) = u i 0 ∧ (Circle.exp y : ℂ) = u i 1) ∨
    ((Circle.exp x : ℂ) = u i 1 ∧ (Circle.exp y : ℂ) = u i 0)
  free : ∀ r ∈ Ioo x y, ∀ j, (Circle.exp r : ℂ) ∉ u j '' Icc 0 1
  continuousOn : ContinuousOn P (closedBall 0 1)
  injOn : InjOn P (closedBall 0 1)
  mapsTo : MapsTo P (ball 0 1) (ball 0 1)
  image_sphere : P '' sphere 0 1 = u i '' Icc 0 1 ∪ (fun r => (Circle.exp r : ℂ)) '' Icc x y
  upper : MapsTo P {z | ‖z‖ = 1 ∧ 0 ≤ z.im} (u i '' Icc 0 1)
  lower : MapsTo P {z | ‖z‖ = 1 ∧ z.im ≤ 0} (sphere 0 1)
  disjoint_arc : ∀ j, Disjoint (P '' ball 0 1) (u j '' Icc 0 1)

variable {ι : Type*} {u : ι → ℝ → ℂ}

/-- An outermost leaf lies in the closed disc. -/
theorem IsOutermostLeaf.image_subset {i : ι} {x y : ℝ} {P : ℂ → ℂ}
    (hu : IsDiscArc (u i)) (hP : IsOutermostLeaf u i x y P) :
    P '' closedBall 0 1 ⊆ closedBall 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with hz1 | hz1
  · rcases hP.image_sphere.subset (mem_image_of_mem P (mem_sphere_zero_iff_norm.2 hz1)) with
      ⟨s, hs, e⟩ | ⟨r, -, e⟩
    · rw [← e]
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
      exacts [mem_closedBall_zero_iff.2 hu.norm_zero.le, mem_closedBall_zero_iff.2 hu.norm_one.le,
        ball_subset_closedBall (hu.mapsTo hs)]
    · rw [← e]
      exact mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  · exact ball_subset_closedBall (hP.mapsTo (mem_ball_zero_iff.2 hz1))

/-- An outermost leaf meets the circle only over its own angles. -/
theorem IsOutermostLeaf.exists_angle {i : ι} {x y : ℝ} {P : ℂ → ℂ}
    (hu : IsDiscArc (u i)) (hP : IsOutermostLeaf u i x y P) {θ : ℝ}
    (hθ : (Circle.exp θ : ℂ) ∈ P '' closedBall 0 1) :
    ∃ r ∈ Icc x y, Circle.exp r = Circle.exp θ := by
  obtain ⟨z, hz, hzθ⟩ := hθ
  have hz1 : ‖z‖ = 1 := (mem_closedBall_zero_iff.1 hz).eq_or_lt.resolve_right fun h => by
    have := hP.mapsTo (mem_ball_zero_iff.2 h)
    rw [hzθ, mem_ball_zero_iff, Circle.norm_coe] at this
    exact lt_irrefl _ this
  rcases hP.image_sphere.subset (mem_image_of_mem P (mem_sphere_zero_iff_norm.2 hz1)) with
    ⟨s, hs, e⟩ | ⟨r, hr, e⟩
  · rw [hzθ] at e
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
    · rcases hP.ends with ⟨hx, -⟩ | ⟨-, hy⟩
      exacts [⟨x, left_mem_Icc.2 hP.lt.le, Subtype.ext (hx.trans e)⟩,
        ⟨y, right_mem_Icc.2 hP.lt.le, Subtype.ext (hy.trans e)⟩]
    · rcases hP.ends with ⟨-, hy⟩ | ⟨hx, -⟩
      exacts [⟨y, right_mem_Icc.2 hP.lt.le, Subtype.ext (hy.trans e)⟩,
        ⟨x, left_mem_Icc.2 hP.lt.le, Subtype.ext (hx.trans e)⟩]
    · have := hu.mapsTo hs
      rw [e, mem_ball_zero_iff, Circle.norm_coe] at this
      exact absurd this (lt_irrefl _)
  · exact ⟨r, hr, Subtype.ext (e.trans hzθ)⟩

/-- The arc which has no end of another between its ends cuts off an outermost leaf. -/
theorem exists_isOutermostLeaf_of_free (hu : ∀ i, IsDiscArc (u i))
    (hd : Pairwise (Disjoint on fun i => u i '' Icc 0 1)) {i : ι} {x y : ℝ} (hxy : x < y)
    (hyx : y < x + 2 * π)
    (hends : ((Circle.exp x : ℂ) = u i 0 ∧ (Circle.exp y : ℂ) = u i 1) ∨
      ((Circle.exp x : ℂ) = u i 1 ∧ (Circle.exp y : ℂ) = u i 0))
    (hfree : ∀ r ∈ Ioo x y, ∀ j, (Circle.exp r : ℂ) ∉ u j '' Icc 0 1) :
    ∃ P, IsOutermostLeaf u i x y P := by
  obtain ⟨v, hv, hv₀, hv₁, hvu⟩ : ∃ v, IsDiscArc v ∧ (Circle.exp x : ℂ) = v 0 ∧
      (Circle.exp y : ℂ) = v 1 ∧ v '' Icc 0 1 = u i '' Icc 0 1 := by
    rcases hends with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨u i, hu i, hx, hy, rfl⟩
    · exact ⟨_, (hu i).reverse, by simp [hx], by simp [hy], image_reverse_Icc _⟩
  obtain ⟨P, Q, ⟨hc, hi, hP⟩, ⟨hcQ, -, hQ⟩, hcov, hinter, hm, -⟩ := exists_sides hv hxy hyx hv₀ hv₁
  have h₁ : v 1 = circularArc y x 0 := by simp [circularArc, hv₁]
  have h₂ : circularArc y x 1 = v 0 := by simp [circularArc, hv₀]
  have harc : circularArc y x '' Icc 0 1 = (fun r => (Circle.exp r : ℂ)) '' Icc x y := by
    ext z
    simp only [circularArc, mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨(y - r) / (y - x), ⟨div_nonneg (by linarith [hr.2]) (by linarith), ?_⟩, ?_⟩
      · rw [div_le_one (by linarith)]
        linarith [hr.1]
      · congr 2
        field_simp [show y - x ≠ 0 by linarith]
        ring
  have hsphere : P '' sphere 0 1 = u i '' Icc 0 1 ∪ (fun r => (Circle.exp r : ℂ)) '' Icc x y := by
    rw [← hvu, ← harc, ← range_joinCurve h₁ h₂]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, (hP ⟨w, hw⟩).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, mem_sphere_zero_iff_norm.2 (Circle.norm_coe w), hP w⟩
  have hval : ∀ z : ℂ, ‖z‖ = 1 → ∃ s ∈ Ico (0 : ℝ) 2, z.im = Real.sin (π * s) ∧
      P z = joinArcs v (circularArc y x) s := fun z hz => by
    obtain ⟨s, hs, he⟩ := exists_exp_pi_mul_eq ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    obtain rfl : (Circle.exp (π * s) : ℂ) = z := congrArg Subtype.val he
    exact ⟨s, hs, by rw [Circle.coe_exp, exp_ofReal_mul_I_im],
      (hP _).trans (joinCurve_exp h₁ h₂ (Ico_subset_Icc_self hs))⟩
  have hupper : MapsTo P {z | ‖z‖ = 1 ∧ 0 ≤ z.im} (u i '' Icc 0 1) := fun z ⟨hz, him⟩ => by
    obtain ⟨s, hs, hse, hPz⟩ := hval z hz
    have hs1 : s ≤ 1 := not_lt.1 fun h => by
      have := Real.sin_neg_of_neg_of_neg_pi_lt (x := π * s - 2 * π)
        (by nlinarith [hs.2, Real.pi_pos]) (by nlinarith [Real.pi_pos])
      rw [Real.sin_sub_two_pi] at this
      linarith
    rw [hPz, joinArcs, if_pos hs1, ← hvu]
    exact mem_image_of_mem _ ⟨hs.1, hs1⟩
  have hlower : MapsTo P {z | ‖z‖ = 1 ∧ z.im ≤ 0} (sphere 0 1) := fun z ⟨hz, him⟩ => by
    obtain ⟨s, hs, hse, hPz⟩ := hval z hz
    rw [hPz, mem_sphere_zero_iff_norm]
    rcases le_or_gt s 1 with hs1 | hs1
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (⟨hs.1, hs1⟩ : s ∈ Icc (0 : ℝ) 1) with
        rfl | rfl | h
      · simp [joinArcs, hv.norm_zero]
      · simp [joinArcs, hv.norm_one]
      · have := Real.sin_pos_of_pos_of_lt_pi (x := π * s) (by nlinarith [h.1, Real.pi_pos])
          (by nlinarith [h.2, Real.pi_pos])
        linarith
    · rw [joinArcs, if_neg (not_le.2 hs1)]
      exact Circle.norm_coe _
  have hnotMem : ∀ z ∈ P '' ball 0 1, z ∉ v '' Icc 0 1 :=
    notMem_arc_of_mem_image_ball hi fun s hs => by
      rw [hP, joinCurve_exp h₁ h₂ ⟨hs.1, by linarith [hs.2]⟩]
      simp [joinArcs, hs.2]
  refine ⟨P, hxy, hyx, hends, hfree, hc, hi, hm, hsphere, hupper, hlower,
    fun j => disjoint_left.2 fun z hz hzj => ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · exact hnotMem z hz (hvu ▸ hzj)
  -- the other arc runs in the closed set beyond the arc, as its first end does
  have hjd : Disjoint (u j '' Icc 0 1) (v '' Icc 0 1) := hvu ▸ hd hji
  have hjD : u j '' Icc 0 1 ⊆ P '' closedBall 0 1 ∪ Q '' closedBall 0 1 := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hcov]
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
    exacts [mem_closedBall_zero_iff.2 (hu j).norm_zero.le,
      mem_closedBall_zero_iff.2 (hu j).norm_one.le, ball_subset_closedBall ((hu j).mapsTo hs)]
  have h0 : u j 0 ∈ u j '' Icc 0 1 := mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)
  have h0Q : u j 0 ∈ Q '' closedBall 0 1 := by
    refine (hjD h0).resolve_left ?_
    rintro ⟨w, hw, hwe⟩
    have hw1 : ‖w‖ = 1 := (mem_closedBall_zero_iff.1 hw).eq_or_lt.resolve_right fun h => by
      have := hm (mem_ball_zero_iff.2 h)
      rw [hwe, mem_ball_zero_iff, (hu j).norm_zero] at this
      exact lt_irrefl _ this
    rcases hsphere.subset (mem_image_of_mem P (mem_sphere_zero_iff_norm.2 hw1)) with h | ⟨r, hr, e⟩
    on_goal 2 => simp only at e
    · exact hjd.notMem_of_mem_left h0 (hvu ▸ hwe ▸ h)
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr
      · exact hjd.notMem_of_mem_left h0 ⟨0, left_mem_Icc.2 zero_le_one, by rw [← hv₀, e, hwe]⟩
      · exact hjd.notMem_of_mem_left h0 ⟨1, right_mem_Icc.2 zero_le_one, by rw [← hv₁, e, hwe]⟩
      · exact hfree r hr j (by rw [e, hwe]; exact h0)
  have hcl : ∀ R : ℂ → ℂ, ContinuousOn R (closedBall 0 1) → IsClosed (R '' closedBall 0 1) :=
    fun R hR => ((isCompact_closedBall _ _).image_of_continuousOn hR).isClosed
  obtain ⟨w, hw, hwP, hwQ⟩ := isPreconnected_closed_iff.1
    (isPreconnected_Icc.image (u j) (hu j).continuousOn) _ _ (hcl P hc) (hcl Q hcQ) hjD
    ⟨z, hzj, image_mono ball_subset_closedBall hz⟩ ⟨u j 0, h0, h0Q⟩
  exact hjd.notMem_of_mem_left hw (hinter ⟨hwP, hwQ⟩)

/-- Among finitely many disjoint arcs across the disc with all ends over an interval of angles of
at most one turn, one cuts off an outermost leaf over angles in that interval. -/
theorem exists_isOutermostLeaf [Finite ι] [Nonempty ι] (hu : ∀ i, IsDiscArc (u i))
    (hd : Pairwise (Disjoint on fun i => u i '' Icc 0 1)) {a b : ℝ} (hba : b ≤ a + 2 * π)
    (h0 : ∀ i, ∃ t ∈ Ioo a b, (Circle.exp t : ℂ) = u i 0)
    (h1 : ∀ i, ∃ t ∈ Ioo a b, (Circle.exp t : ℂ) = u i 1) :
    ∃ i x y P, IsOutermostLeaf u i x y P ∧ a < x ∧ y < b := by
  classical
  cases nonempty_fintype ι
  have key : ∀ p ∈ Ioo a b, ∀ q ∈ Ioo a b, (Circle.exp p : ℂ) = Circle.exp q → p = q :=
    fun p hp q hq h => eq_of_exp_eq_exp (abs_lt.2
      ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩) (Subtype.ext h)
  choose θ₀ hθ₀ hθ₀' using h0
  choose θ₁ hθ₁ hθ₁' using h1
  let θ : ι × Bool → ℝ := fun p => if p.2 then θ₁ p.1 else θ₀ p.1
  have hθI : ∀ p, θ p ∈ Ioo a b := by rintro ⟨i, _ | _⟩ <;> simp [θ, hθ₀, hθ₁]
  let arc : ι × Bool → ℝ → ℂ := fun p => if p.2 then fun s => u p.1 (1 - s) else u p.1
  have harc : ∀ p, IsDiscArc (arc p) := by rintro ⟨i, _ | _⟩ <;> simp [arc, hu, (hu _).reverse]
  have harcI : ∀ p, arc p '' Icc 0 1 = u p.1 '' Icc 0 1 := by
    rintro ⟨i, _ | _⟩ <;> simp [arc, image_reverse_Icc]
  have hθe : ∀ p, (Circle.exp (θ p) : ℂ) = arc p 0 := by
    rintro ⟨i, _ | _⟩ <;> simp [θ, arc, hθ₀', hθ₁']
  have hθe' : ∀ p : ι × Bool, (Circle.exp (θ (p.1, !p.2)) : ℂ) = arc p 1 := by
    rintro ⟨i, _ | _⟩ <;> simp [θ, arc, hθ₀', hθ₁']
  have hθi : Injective θ := fun p q h => by
    have hmem : ∀ p, (Circle.exp (θ p) : ℂ) ∈ u p.1 '' Icc 0 1 := fun p =>
      harcI p ▸ ⟨0, left_mem_Icc.2 zero_le_one, (hθe p).symm⟩
    have hpq : p.1 = q.1 := by
      by_contra hne
      exact (hd hne).notMem_of_mem_left (hmem p) (h ▸ hmem q)
    obtain ⟨i, b₁⟩ := p
    obtain ⟨j, b₂⟩ := q
    obtain rfl : i = j := hpq
    have h01 : ∀ b, arc (i, b) 0 = arc (i, !b) 0 → False := fun b e => by
      refine zero_ne_one ((harc (i, b)).injOn (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) ?_)
      rw [e, ← hθe (i, !b), hθe' (i, b)]
    by_contra hne
    obtain rfl : b₂ = !b₁ := Bool.eq_not_of_ne fun e => hne (by rw [e])
    exact h01 b₁ (by rw [← hθe, ← hθe, h])
  let p : ℝ → ι × Bool := invFun θ
  have hp : ∀ t ∈ Finset.univ.image θ, θ (p t) = t := fun t ht => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
    exact invFun_eq ⟨q, rfl⟩
  obtain ⟨t, ht, x, y, -, hxy, hlt, hfree, -⟩ :=
    exists_outermost_arc hba (F := Finset.univ.image θ)
      (fun t ht => by obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht; exact hθI q)
      ⟨θ (Classical.arbitrary ι, false), by simp⟩
      (σ := fun t => θ ((p t).1, !(p t).2)) (e := fun t => arc (p t))
      (fun t ht => ⟨Finset.mem_image_of_mem θ (Finset.mem_univ _), fun h => by
        have := hθi (h.trans (hp t ht).symm)
        simp [Prod.ext_iff] at this⟩)
      (fun t ht => harc _) (fun t ht => by rw [← hθe, hp t ht])
      (fun t ht => (hθe' _).symm)
      fun s hs t ht hne => by
        obtain ⟨z, ⟨r, hr, hrz⟩, ⟨r', hr', hrz'⟩⟩ := hne
        have hst : (p t).1 = (p s).1 := by
          by_contra h
          have hmem : ∀ q, ∀ w ∈ Ioo (0 : ℝ) 1, arc q w ∈ u q.1 '' Icc 0 1 := fun q w hw =>
            harcI q ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hw)
          exact (hd h).notMem_of_mem_left (hrz' ▸ hmem (p t) r' hr') (hrz ▸ hmem (p s) r hr)
        by_cases hb : (p t).2 = (p s).2
        · exact .inl (by rw [← hp t ht, ← hp s hs, Prod.ext hst hb])
        · right
          rw [← hp t ht]
          exact congrArg θ (Prod.ext hst (Bool.eq_not_of_ne hb))
  obtain ⟨hxI, hyI⟩ : x ∈ Ioo a b ∧ y ∈ Ioo a b := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hp x ht ▸ hθI _, hθI _⟩, ⟨hθI _, hp y ht ▸ hθI _⟩]
  have hends : ((Circle.exp x : ℂ) = u (p t).1 0 ∧ (Circle.exp y : ℂ) = u (p t).1 1) ∨
      ((Circle.exp x : ℂ) = u (p t).1 1 ∧ (Circle.exp y : ℂ) = u (p t).1 0) := by
    have e₀ : (Circle.exp t : ℂ) = arc (p t) 0 := by rw [← hθe, hp t ht]
    have e₁ : (Circle.exp (θ ((p t).1, !(p t).2)) : ℂ) = arc (p t) 1 := hθe' (p t)
    have hsides : ∀ q : ι × Bool, arc q 0 = u q.1 0 ∧ arc q 1 = u q.1 1 ∨
        arc q 0 = u q.1 1 ∧ arc q 1 = u q.1 0 := by
      rintro ⟨i, _ | _⟩ <;> simp [arc]
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hsides (p _) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at e₀ <;> rw [h'] at e₁
    exacts [.inl ⟨e₀, e₁⟩, .inr ⟨e₀, e₁⟩, .inr ⟨e₁, e₀⟩, .inl ⟨e₁, e₀⟩]
  obtain ⟨P, hP⟩ := exists_isOutermostLeaf_of_free hu hd hlt (by linarith [hxI.1, hyI.2]) hends
    fun r hr j hj => by
      obtain ⟨s, hs, e⟩ := hj
      have hrI : r ∈ Ioo a b := ⟨hxI.1.trans hr.1, hr.2.trans hyI.2⟩
      have hend : ∀ q : ι × Bool, (Circle.exp r : ℂ) = Circle.exp (θ q) → False := fun q h =>
        hfree (θ q) (by simp) (key _ hrI _ (hθI q) h ▸ hr)
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
      · exact hend (j, false) (e.symm.trans (hθ₀' j).symm)
      · exact hend (j, true) (e.symm.trans (hθ₁' j).symm)
      · have := (hu j).mapsTo hs
        rw [e, mem_ball_zero_iff, Circle.norm_coe] at this
        exact lt_irrefl _ this
  exact ⟨_, x, y, P, hP, hxI.1, hyI.2⟩

/-- If there is an arc, there are two outermost leaves, over angles in which the intervals meet at
most at their ends, with disjoint insides. -/
theorem exists_two_isOutermostLeaf [Finite ι] [Nonempty ι] (hu : ∀ i, IsDiscArc (u i))
    (hd : Pairwise (Disjoint on fun i => u i '' Icc 0 1)) :
    ∃ i x y P j x' y' Q, IsOutermostLeaf u i x y P ∧ IsOutermostLeaf u j x' y' Q ∧
      y ≤ x' ∧ y' ≤ x + 2 * π ∧ Disjoint (P '' ball 0 1) (Q '' ball 0 1) := by
  classical
  cases nonempty_fintype ι
  -- every end lies over an open turn that starts off all ends
  have hwin : ∀ c : ℝ, (∀ i, (Circle.exp c : ℂ) ≠ u i 0 ∧ (Circle.exp c : ℂ) ≠ u i 1) →
      ∀ i, (∃ t ∈ Ioo c (c + 2 * π), (Circle.exp t : ℂ) = u i 0) ∧
        ∃ t ∈ Ioo c (c + 2 * π), (Circle.exp t : ℂ) = u i 1 := by
    intro c hc i
    have h : ∀ z : ℂ, ‖z‖ = 1 → (Circle.exp c : ℂ) ≠ z →
        ∃ t ∈ Ioo c (c + 2 * π), (Circle.exp t : ℂ) = z := fun z hz hne => by
      let w : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
      obtain ⟨t, ht, hte⟩ := exists_exp_pi_mul_eq (w * (Circle.exp c)⁻¹)
      have he : (Circle.exp (c + π * t) : ℂ) = z := by
        rw [Circle.exp_add, hte, mul_comm (Circle.exp c), inv_mul_cancel_right]
      refine ⟨c + π * t, ⟨?_, by nlinarith [ht.2, Real.pi_pos]⟩, he⟩
      rcases ht.1.eq_or_lt with h0 | h0
      · exact absurd (by simpa [← h0] using he) hne
      · nlinarith [Real.pi_pos]
    exact ⟨h _ (hu i).norm_zero (hc i).1, h _ (hu i).norm_one (hc i).2⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, (Circle.exp c : ℂ) ≠ u i 0 ∧ (Circle.exp c : ℂ) ≠ u i 1 := by
    have hfin : {c : ℝ | c ∈ Ioo (-π) π ∧
        (Circle.exp c : ℂ) ∈ range (fun i => u i 0) ∪ range (fun i => u i 1)}.Finite := by
      refine Set.Finite.of_finite_image (f := fun c : ℝ => (Circle.exp c : ℂ))
        (((finite_range _).union (finite_range _)).subset (by rintro _ ⟨c, hc, rfl⟩; exact hc.2))
        fun p hp q hq h => eq_of_exp_eq_exp ?_ (Subtype.ext h)
      exact abs_lt.2 ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
    obtain ⟨c, hcI, hc⟩ := ((Ioo_infinite (by linarith [Real.pi_pos] : -π < π)).sdiff hfin).nonempty
    exact ⟨c, fun i => ⟨fun h => hc ⟨hcI, .inl ⟨i, h.symm⟩⟩, fun h => hc ⟨hcI, .inr ⟨i, h.symm⟩⟩⟩⟩
  obtain ⟨i, x, y, P, hP, -, -⟩ :=
    exists_isOutermostLeaf hu hd le_rfl (fun i => (hwin c hc i).1) fun i => (hwin c hc i).2
  set m := (x + y) / 2 with hmdef
  have hm : x < m ∧ m < y := ⟨by linarith [hP.lt], by linarith [hP.lt]⟩
  have hm' : ∀ k, (Circle.exp m : ℂ) ≠ u k 0 ∧ (Circle.exp m : ℂ) ≠ u k 1 := fun k =>
    ⟨fun h => hP.free m hm k ⟨0, left_mem_Icc.2 zero_le_one, h.symm⟩,
      fun h => hP.free m hm k ⟨1, right_mem_Icc.2 zero_le_one, h.symm⟩⟩
  obtain ⟨j, x', y', Q, hQ, hx', hy'⟩ :=
    exists_isOutermostLeaf hu hd le_rfl (fun i => (hwin m hm' i).1) fun i => (hwin m hm' i).2
  have hend : (Circle.exp x' : ℂ) ∈ u j '' Icc 0 1 ∧ (Circle.exp y' : ℂ) ∈ u j '' Icc 0 1 := by
    rcases hQ.ends with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;>
      exact ⟨mem_image_of_mem _ (by simp), mem_image_of_mem _ (by simp)⟩
  have h₁ : y ≤ x' := not_lt.1 fun h => hP.free x' ⟨hm.1.trans hx', h⟩ j hend.1
  have h₂ : y' ≤ x + 2 * π := not_lt.1 fun h =>
    hP.free (y' - 2 * π) ⟨by linarith, by linarith [hm.2]⟩ j (by
      rw [show Circle.exp (y' - 2 * π) = Circle.exp y' by simp [Circle.exp_sub]]
      exact hend.2)
  refine ⟨i, x, y, P, j, x', y', Q, hP, hQ, h₁, h₂, disjoint_left.2 fun z hzP hzQ => ?_⟩
  -- otherwise the inside of `Q` lies in `P`, and so does its middle point on the circle
  have hQP : Q '' ball 0 1 ⊆ P '' closedBall 0 1 := by
    intro w hw
    by_contra hwP
    have hcon : IsPreconnected (Q '' ball 0 1) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.image Q (hQ.continuousOn.mono ball_subset_closedBall)
    have hfr : (Q '' ball 0 1 ∩ P '' sphere 0 1).Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hno
      have hopen : IsOpen (P '' ball 0 1) := isOpen_image_of_continuousOn_injOn isOpen_ball
        (hP.continuousOn.mono ball_subset_closedBall) (hP.injOn.mono ball_subset_closedBall)
      obtain ⟨v, hvQ, hv, hv'⟩ := hcon _ _ hopen
        ((isCompact_closedBall _ _).image_of_continuousOn hP.continuousOn).isClosed.isOpen_compl
        (fun v hv => by
          by_cases h : v ∈ P '' closedBall 0 1
          · obtain ⟨q, hq, rfl⟩ := h
            refine .inl ⟨q, mem_ball_zero_iff.2 ?_, rfl⟩
            exact (mem_closedBall_zero_iff.1 hq).eq_or_lt.resolve_left fun h =>
              hno.notMem_of_mem_left hv ⟨q, mem_sphere_zero_iff_norm.2 h, rfl⟩
          · exact .inr h) ⟨z, hzQ, hzP⟩ ⟨w, hw, hwP⟩
      exact hv' (image_mono ball_subset_closedBall hv)
    obtain ⟨v, ⟨q, hq, rfl⟩, hvP⟩ := hfr
    rcases hP.image_sphere.subset hvP with h | ⟨r, -, e⟩
    · exact (hQ.disjoint_arc i).notMem_of_mem_left (mem_image_of_mem Q hq) h
    · have := hQ.mapsTo hq
      rw [← e, mem_ball_zero_iff, Circle.norm_coe] at this
      exact lt_irrefl _ this
  have hmid : (Circle.exp ((x' + y') / 2) : ℂ) ∈ P '' closedBall 0 1 := by
    have hcl := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hP.continuousOn).isClosed
    obtain ⟨q, hq, e⟩ : (Circle.exp ((x' + y') / 2) : ℂ) ∈ Q '' sphere 0 1 :=
      hQ.image_sphere.ge (.inr ⟨_, ⟨by linarith [hQ.lt], by linarith [hQ.lt]⟩, rfl⟩)
    refine hcl.closure_subset_iff.2 hQP (e ▸ ?_)
    refine (hQ.continuousOn q (sphere_subset_closedBall hq)).mono ball_subset_closedBall
      |>.mem_closure_image ?_
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hq
  obtain ⟨r, hr, e⟩ := hP.exists_angle (hu i) hmid
  rcases eq_or_ne r x with rfl | hrx
  · have := eq_of_exp_eq_exp (a := r + 2 * π) (b := (x' + y') / 2)
      (abs_lt.2 ⟨by linarith [hP.lt, hP.lt_add, hQ.lt], by linarith [hP.lt, hQ.lt]⟩)
      (by simpa [Circle.exp_add] using e)
    linarith [hQ.lt]
  · have := eq_of_exp_eq_exp (a := r) (b := (x' + y') / 2)
      (abs_lt.2 ⟨by linarith [lt_of_le_of_ne hr.1 hrx.symm, hQ.lt],
        by linarith [hr.2, hQ.lt]⟩) e
    linarith [hr.2, hQ.lt]

end Canon

end
