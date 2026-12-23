import Canon.Other.Proofs.Skein.RibbonDrawing
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity

/-!
# Ribbon graphs and pictures in space

A framed link with colours as a closed ribbon graph, and in space: a free coupon, a coupon whose
top side is joined to its bottom side by a loop, a round circle, and two straight strands that
cross.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A framed link with a colour on each component, as a closed ribbon graph without coupons. -/
def FramedLink.toRibbonGraph (L : FramedLink I M) (colour : Fin L.numComponents → κ) :
    ClosedEmbeddedRibbonGraph κ Coupon I M :=
  ⟨{  numLoops := L.numComponents
      numEdges := 0
      numCoupons := 0
      numEnds := 0
      loop := L.band
      edge := fun i => i.elim0
      coupon := fun c => c.elim0
      loopColour := colour
      edgeColour := fun i => i.elim0
      label := fun c => c.elim0
      endpoint := Equiv.equivOfIsEmpty _ _
      isFramedLinkBand := L.isFramedLinkBand
      smooth_edge := fun i => i.elim0
      independent_edge := fun i => i.elim0
      smooth_coupon := fun c => c.elim0
      immersed_coupon := fun c => c.elim0
      injOn_edge := fun p => p.1.elim0
      injOn_coupon := fun p => p.1.elim0
      loop_ne_edge := fun _ j => j.elim0
      loop_notMem_coupon := fun _ _ c => c.elim0
      edge_notMem_coupon := fun i => i.elim0
      end_notMem_coupon := fun i => i.elim0
      attached := fun i => i.elim0 }, rfl⟩

end General

namespace Skein.RibbonExamples

open Closure (sn cn)

/-- The space in which the examples lie. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- A point of space with a vector at it. -/
def framedPoint (p v : Space) : TangentBundle (𝓡 3) Space := ⟨p, v⟩

/-- The point of `framedPoint`. -/
@[simp] lemma framedPoint_proj (p v : Space) : (framedPoint p v).proj = p := rfl

/-- A coordinate of the vector of `framedPoint`. -/
@[simp] lemma coord_framedPoint (i : Fin 3) (p v : Space) : coord i (framedPoint p v) = v i := rfl

/-- Smooth data give a smooth map into the tangent bundle of space. -/
lemma contMDiff_framedPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p v : F → Space}
    (hp : ContDiff ℝ ∞ p) (hv : ContDiff ℝ ∞ v) :
    ContMDiff 𝓘(ℝ, F) (𝓡 3).tangent ∞ fun x => framedPoint (p x) (v x) :=
  (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
    (contMDiff_iff_contDiff.2 (hp.prodMk hv) :
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Space × Space) ∞ fun x => (p x, v x))

/-- In space the velocity within the unit interval of a differentiable curve is its derivative. -/
lemma velocityWithin_eq (c : ℝ → Space) {d : Space} {t : ℝ} (hd : HasDerivAt c d t)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) (𝓡 3) c (Icc 0 1) t (1 : ℝ) : Space) = d := by
  rw [mfderivWithin_eq_fderivWithin,
    hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  exact one_smul ℝ d

/-- The points of a flat coupon. -/
lemma flatCoupon_apply (c : Space) (r h : ℝ) (p : ℝ × ℝ) (i : Fin 3) :
    flatCoupon c r h p i = c i + ![r * p.1, h * p.2, 0] i := by
  fin_cases i <;> simp [flatCoupon]

/-- A flat coupon is smooth. -/
lemma contDiff_flatCoupon (c : Space) (r h : ℝ) : ContDiff ℝ ∞ (flatCoupon c r h) := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => c + (r * q.1) • (EuclideanSpace.single 0 1 : Space) +
      (h * q.2) • (EuclideanSpace.single 1 1 : Space) :=
    (contDiff_const.add ((contDiff_const.mul contDiff_fst).smul contDiff_const)).add
      ((contDiff_const.mul contDiff_snd).smul contDiff_const)
  exact h0

/-- The derivative of a flat coupon. -/
lemma differential_flatCoupon (c : Space) (r h : ℝ) (p w : ℝ × ℝ) :
    differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon c r h) p w =
      (r * w.1) • EuclideanSpace.single 0 1 + (h * w.2) • EuclideanSpace.single 1 1 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (r * q.1) • (EuclideanSpace.single 0 1 : Space))
      ((r • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1 : Space)) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul r).smul_const _
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (h * q.2) • (EuclideanSpace.single 1 1 : Space))
      ((h • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1 : Space)) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_smul h).smul_const _
  have h3 : HasFDerivAt (flatCoupon c r h) _ p := (h1.const_add c).fun_add h2
  rw [differential, mfderiv_eq_fderiv, h3.fderiv]
  simp

/-- A flat coupon is immersed. -/
lemma injective_differential_flatCoupon (c : Space) {r h : ℝ} (hr : r ≠ 0) (hh : h ≠ 0)
    (p : ℝ × ℝ) :
    Function.Injective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon c r h) p) := by
  intro v w e
  rw [differential_flatCoupon, differential_flatCoupon] at e
  have e0 := congrArg (· 0) e
  have e1 := congrArg (· 1) e
  simp at e0 e1
  exact Prod.ext (e0.resolve_right hr) (e1.resolve_right hh)

/-- A flat coupon is injective. -/
lemma flatCoupon_injective (c : Space) {r h : ℝ} (hr : r ≠ 0) (hh : h ≠ 0) :
    Function.Injective (flatCoupon c r h) := by
  intro p q e
  have e0 := congrArg (· 0) e
  have e1 := congrArg (· 1) e
  simp only [flatCoupon_apply] at e0 e1
  simp at e0 e1
  exact Prod.ext (e0.resolve_right hr) (e1.resolve_right hh)

/-- What a coupon without ends carries. -/
abbrev closedLabel (f : Coupon [] []) : CouponLabel κ Coupon := ⟨[], [], f⟩

/-- A coupon without ends, flat and parallel to the plane of the first two coordinates. -/
def freeCoupon (c : Space) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (f : Coupon [] []) :
    ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space :=
  ⟨{  numLoops := 0
      numEdges := 0
      numCoupons := 1
      numEnds := 0
      loop := fun i => i.elim0
      edge := fun i => i.elim0
      coupon := fun _ => flatCoupon c r h
      loopColour := fun i => i.elim0
      edgeColour := fun i => i.elim0
      label := fun _ => closedLabel f
      endpoint :=
        have : IsEmpty ((Σ _ : Fin 1, (closedLabel f).Port) ⊕ Fin 0) :=
          ⟨fun q => q.elim (fun x => x.2.elim Fin.elim0 Fin.elim0) Fin.elim0⟩
        Equiv.equivOfIsEmpty _ _
      isFramedLinkBand := FramedLink.isFramedLinkBand_elim0
      smooth_edge := fun i => i.elim0
      independent_edge := fun i => i.elim0
      smooth_coupon := fun _ => (contDiff_flatCoupon c r h).contMDiff
      immersed_coupon := fun _ p _ => injective_differential_flatCoupon c hr.ne' hh.ne' p
      injOn_edge := fun p => p.1.elim0
      injOn_coupon := fun _ _ _ _ e =>
        Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (flatCoupon_injective c hr.ne' hh.ne' e)
      loop_ne_edge := fun i => i.elim0
      loop_notMem_coupon := fun i => i.elim0
      edge_notMem_coupon := fun i => i.elim0
      end_notMem_coupon := fun i => i.elim0
      attached := fun i => i.elim0 }, rfl⟩

/-- The picture of a free coupon. -/
lemma freeCoupon_picture (c : Space) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (f : Coupon [] []) :
    RibbonPicture.ofGraph (freeCoupon c hr hh f).1 =
      (∅, {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p, closedLabel f)}) := by
  refine Prod.ext (Set.eq_empty_iff_forall_notMem.2 ?_) ?_
  · rintro d ⟨i | i, -⟩ <;> exact i.elim0
  · show Set.range _ = _
    exact Set.ext fun x => ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(0 : Fin 1), h.symm⟩⟩

/-- The curve of the loop from the middle of the top base of the unit coupon round to the middle of
its bottom base, passing above it. -/
def loopPoint (t : ℝ) : Space := !₂[1 / 2, 1 - t + sn t / 2, (1 - cn t) / 2]

/-- The loop is smooth. -/
lemma contDiff_loopPoint : ContDiff ℝ ∞ loopPoint := contDiff_euclidean.2 fun j => by
  have := Closure.contDiff_sn
  have := Closure.contDiff_cn
  fin_cases j <;> simp [loopPoint] <;> fun_prop

/-- The velocity of the loop. -/
lemma hasDerivAt_loopPoint (t : ℝ) :
    HasDerivAt loopPoint !₂[0, Real.pi * cn t - 1, Real.pi * sn t] t := by
  have key : HasDerivAt
      (fun s => (1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : Space) +
        ((1 - s + sn s / 2) • (EuclideanSpace.single 1 1 : Space) +
          ((1 - cn s) / 2) • EuclideanSpace.single 2 1))
      ((Real.pi * cn t - 1) • (EuclideanSpace.single 1 1 : Space) +
        (Real.pi * sn t) • EuclideanSpace.single 2 1) t := by
    refine ((HasDerivAt.smul_const ?_ _).fun_add (HasDerivAt.smul_const ?_ _)).const_add _
    · refine (((hasDerivAt_id t).const_sub 1).fun_add
        ((Closure.hasDerivAt_sn t).div_const 2)).congr_deriv ?_
      ring
    · refine (((Closure.hasDerivAt_cn t).const_sub 1).div_const 2).congr_deriv ?_
      ring
  refine (key.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · ext i; fin_cases i <;> simp [loopPoint]
  · ext i; fin_cases i <;> simp

/-- The loop is injective on the open interval and lies strictly above the coupon there. -/
lemma loopPoint_injOn {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (e : loopPoint s = loopPoint t) : s = t := by
  have e1 : 1 - s + sn s / 2 = 1 - t + sn t / 2 := by simpa [loopPoint] using congrArg (· 1) e
  have e2 : cn s = cn t := by simpa [loopPoint] using congrArg (· 2) e
  have mirror : ∀ x : ℝ, cn (1 - x) = cn x ∧ sn (1 - x) = -sn x := fun x => by
    simp [cn, sn, mul_sub, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  have low : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) (1 / 2) → y ∈ Set.Icc (0 : ℝ) (1 / 2) → cn x = cn y →
      x = y := fun x y hx hy h => by
    have := Real.injOn_cos ⟨by have := hx.1; positivity, by nlinarith [Real.pi_pos, hx.2]⟩
      ⟨by have := hy.1; positivity, by nlinarith [Real.pi_pos, hy.2]⟩ h
    exact mul_left_cancel₀ (by positivity) this
  have pos : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) (1 / 2) → 0 ≤ sn x := fun x hx =>
    Real.sin_nonneg_of_nonneg_of_le_pi (by have := hx.1; positivity)
      (by nlinarith [Real.pi_pos, hx.2])
  rcases le_total s (1 / 2) with hs2 | hs2 <;> rcases le_total t (1 / 2) with ht2 | ht2
  · exact low s t ⟨hs.1.le, hs2⟩ ⟨ht.1.le, ht2⟩ e2
  · have hst := low s (1 - t) ⟨hs.1.le, hs2⟩ ⟨by linarith [ht.2], by linarith⟩
      (by rw [(mirror t).1, e2])
    have := pos s ⟨hs.1.le, hs2⟩
    have hsn : sn t = -sn s := by rw [hst, (mirror t).2, neg_neg]
    linarith
  · have hst := low (1 - s) t ⟨by linarith [hs.2], by linarith⟩ ⟨ht.1.le, ht2⟩
      (by rw [(mirror s).1, e2])
    have := pos t ⟨ht.1.le, ht2⟩
    have hsn : sn s = -sn t := by rw [← hst, (mirror s).2, neg_neg]
    linarith
  · have := low (1 - s) (1 - t) ⟨by linarith [hs.2], by linarith⟩ ⟨by linarith [ht.2], by linarith⟩
      (by rw [(mirror s).1, (mirror t).1, e2])
    linarith

/-- Inside the interval the loop is strictly above the plane of the coupon. -/
lemma loopPoint_two_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < loopPoint t 2 := by
  have h : cn t < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h
    have hk' : (k : ℝ) = t := mul_right_cancel₀ (b := 2 * Real.pi) (by positivity) (by linarith)
    have h1 : 0 < k := by exact_mod_cast hk' ▸ ht.1
    have h2 : k < 1 := by exact_mod_cast hk' ▸ ht.2
    omega
  simp [loopPoint]
  linarith

/-- The loop is injective on the closed interval. -/
lemma loopPoint_injOn_Icc {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (e : loopPoint s = loopPoint t) : s = t := by
  have inside : ∀ x ∈ Icc (0 : ℝ) 1, x ∈ Ioo (0 : ℝ) 1 ∨ x = 0 ∨ x = 1 := fun x hx => by
    rcases hx.1.eq_or_lt with h | h
    · exact .inr (.inl h.symm)
    rcases hx.2.eq_or_lt with h' | h'
    exacts [.inr (.inr h'), .inl ⟨h, h'⟩]
  have ends : ∀ x, x = 0 ∨ x = 1 → loopPoint x 2 = 0 ∧ loopPoint x 1 = 1 - x := by
    rintro x (rfl | rfl) <;> simp [loopPoint, sn, cn]
  rcases inside s hs with hs' | hs' <;> rcases inside t ht with ht' | ht'
  · exact loopPoint_injOn hs' ht' e
  · have := loopPoint_two_pos hs'
    rw [e, (ends t ht').1] at this
    exact absurd this (lt_irrefl _)
  · have := loopPoint_two_pos ht'
    rw [← e, (ends s hs').1] at this
    exact absurd this (lt_irrefl _)
  · linarith [(ends s hs').2, (ends t ht').2, congrArg (· 1) e]

/-- What a coupon with one upward end on each side carries. -/
abbrev loopLabel {x : κ} (f : Coupon [(x, true)] [(x, true)]) : CouponLabel κ Coupon :=
  ⟨[(x, true)], [(x, true)], f⟩

/-- A coupon with one upward end on each side, closed up by a loop: the arc leaves at the top side
and comes back to the bottom side. -/
def loopGraph {x : κ} (f : Coupon [(x, true)] [(x, true)]) :
    ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space :=
  ⟨{  numLoops := 0
      numEdges := 1
      numCoupons := 1
      numEnds := 0
      loop := fun i => i.elim0
      edge := fun _ t => framedPoint (loopPoint t) (-EuclideanSpace.single 0 1)
      coupon := fun _ => flatCoupon 0 1 1
      loopColour := fun i => i.elim0
      edgeColour := fun _ => x
      label := fun _ => loopLabel f
      endpoint :=
        { toFun := fun q =>
            .inl ⟨0, if q.2 = 1 then .inl ⟨0, Nat.one_pos⟩ else .inr ⟨0, Nat.one_pos⟩⟩
          invFun := fun q => (0, q.elim (fun z => z.2.elim (fun _ => 1) fun _ => 0) Fin.elim0)
          left_inv := by rintro ⟨i, b⟩; fin_cases b <;> simp [Subsingleton.elim i 0]
          right_inv := by
            rintro (⟨c, i | i⟩ | e)
            · obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
              obtain rfl := Subsingleton.elim c 0
              rfl
            · obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
              obtain rfl := Subsingleton.elim c 0
              rfl
            · exact e.elim0 }
      isFramedLinkBand := FramedLink.isFramedLinkBand_elim0
      smooth_edge := fun _ =>
        (contMDiff_framedPoint contDiff_loopPoint contDiff_const).contMDiffOn
      independent_edge := fun _ t ht => by
        show LinearIndependent ℝ (M := Space)
          ![(mfderivWithin 𝓘(ℝ) (𝓡 3) loopPoint (Icc 0 1) t (1 : ℝ) : Space),
            -EuclideanSpace.single 0 1]
        rw [velocityWithin_eq _ (hasDerivAt_loopPoint t) ht, LinearIndependent.pair_iff]
        intro a b hab
        have e0 := congrArg (fun p : Space => p 0) hab
        have e1 := congrArg (fun p : Space => p 1) hab
        have e2 := congrArg (fun p : Space => p 2) hab
        simp at e0 e1 e2
        refine ⟨?_, by simpa using e0⟩
        by_contra ha
        have h1 : Real.pi * cn t = 1 := by linarith [e1.resolve_left ha]
        have h2 := Closure.sn_sq_add_cn_sq t
        rw [(e2.resolve_left ha)] at h2
        have : Real.pi ^ 2 = 1 := by
          linear_combination (Real.pi * cn t + 1) * h1 - Real.pi ^ 2 * h2
        nlinarith [Real.two_le_pi]
      smooth_coupon := fun _ => (contDiff_flatCoupon 0 1 1).contMDiff
      immersed_coupon := fun _ p _ =>
        injective_differential_flatCoupon 0 one_ne_zero one_ne_zero p
      injOn_edge := fun p hp q hq e => by
        refine Prod.ext (Subsingleton.elim (α := Fin 1) _ _) ?_
        exact loopPoint_injOn_Icc hp hq e
      injOn_coupon := fun _ _ _ _ e =>
        Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
          (flatCoupon_injective 0 one_ne_zero one_ne_zero e)
      loop_ne_edge := fun i => i.elim0
      loop_notMem_coupon := fun i => i.elim0
      edge_notMem_coupon := fun _ t ht _ => by
        rintro ⟨p, -, e⟩
        have := congrArg (· 2) e
        simp [flatCoupon] at this
        linarith [loopPoint_two_pos ht]
      end_notMem_coupon := fun _ _ e => e.elim0
      attached := fun i b c p he => by
        have ht : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
        refine ⟨?_, ?_, ?_, (Real.pi - 1), -1, ?_, by nlinarith [Real.two_le_pi], ?_, ?_⟩ <;>
          fin_cases b <;> obtain rfl := congrArg (fun q => Sigma.snd q) (Sum.inl_injective he)
        all_goals simp [CouponLabel.portEnd, CouponLabel.arrives, CouponLabel.portPoint]
        all_goals
          first
            | linarith [Real.two_le_pi]
            | (ext j; fin_cases j <;> norm_num [loopPoint, flatCoupon, sn, cn])
            | (rw [differential_flatCoupon]
               show (-EuclideanSpace.single 0 1 : Space) = _
               simp)
            | (rw [(hasDerivAt_loopPoint _).hasFDerivAt.hasFDerivWithinAt.fderivWithin
                (uniqueDiffOn_Icc zero_lt_one _ (by simp)), differential_flatCoupon]
               refine (one_smul ℝ _).trans ?_
               refine PiLp.ext (p := 2) fun j => ?_
               fin_cases j <;> simp [sn, cn]) }, rfl⟩

/-- The round circle of radius one half in the plane, run anticlockwise,
framed towards its centre. -/
def circleBand (t : ℝ) : TangentBundle (𝓡 3) Space :=
  framedPoint !₂[cn t / 2, sn t / 2, 0] !₂[-cn t, -sn t, 0]

/-- The velocity of the round circle. -/
lemma hasDerivAt_circleBand (t : ℝ) :
    HasDerivAt (fun u => (circleBand u).proj) !₂[-Real.pi * sn t, Real.pi * cn t, 0] t := by
  have key : HasDerivAt
      (fun u => (cn u / 2) • (EuclideanSpace.single 0 1 : Space) +
        (sn u / 2) • EuclideanSpace.single 1 1)
      ((-Real.pi * sn t) • (EuclideanSpace.single 0 1 : Space) +
        (Real.pi * cn t) • EuclideanSpace.single 1 1) t := by
    refine (HasDerivAt.smul_const ?_ _).fun_add (HasDerivAt.smul_const ?_ _)
    · refine ((Closure.hasDerivAt_cn t).div_const 2).congr_deriv ?_
      ring
    · refine ((Closure.hasDerivAt_sn t).div_const 2).congr_deriv ?_
      ring
  have e : ∀ x y : ℝ, x • (EuclideanSpace.single 0 1 : Space) + y • EuclideanSpace.single 1 1 =
      !₂[x, y, 0] := fun x y => by ext i; fin_cases i <;> simp
  simp only [e] at key
  exact key

/-- The round circle is a framed link. -/
lemma isFramedLinkBand_circleBand : IsFramedLinkBand (n := 1) fun _ => circleBand := by
  refine ⟨fun _ => contMDiff_framedPoint ?_ ?_, fun _ t => ?_,
    fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · refine contDiff_euclidean.2 fun j => ?_
    have := Closure.contDiff_sn
    have := Closure.contDiff_cn
    fin_cases j <;> simp <;> fun_prop
  · refine contDiff_euclidean.2 fun j => ?_
    have := Closure.contDiff_sn
    have := Closure.contDiff_cn
    fin_cases j <;> simp <;> fun_prop
  · simp only [circleBand, Closure.sn_add_one, Closure.cn_add_one]
  · have e0 := congrArg (· 0) h
    have e1 := congrArg (· 1) h
    simp [circleBand, framedPoint] at e0 e1
    exact Closure.exists_eq_add_int e1 e0
  · show LinearIndependent ℝ (M := Space) ![(curveVelocity (𝓡 3) (fun u => (circleBand u).proj) t :
      Space), !₂[-cn t, -sn t, 0]]
    rw [curveVelocity_eq_deriv, (hasDerivAt_circleBand t).deriv, LinearIndependent.pair_iff]
    intro a b hab
    have e0 := congrArg (fun p : Space => p 0) hab
    have e1 := congrArg (fun p : Space => p 1) hab
    simp at e0 e1
    have h2 := Closure.sn_sq_add_cn_sq t
    have ha : a * Real.pi = 0 := by
      linear_combination (-sn t) * e0 + cn t * e1 - a * Real.pi * h2
    have hb : b = 0 := by linear_combination (-cn t) * e0 - sn t * e1 - b * h2
    exact ⟨(mul_eq_zero.1 ha).resolve_right Real.pi_ne_zero, hb⟩

/-- The round circle as a framed link. -/
def roundCircle : FramedLink (𝓡 3) Space := ⟨1, fun _ => circleBand, isFramedLinkBand_circleBand⟩

/-- The picture of two straight strands that cross over the origin, coloured and directed as `a`
and `b`, the first from the lower left at height `za`, the second from the lower right at height
`zb`, framed to the left in the plane. -/
def crossingPicture (a b : TangleEnd κ) (za zb : ℝ) : SpacePicture κ Coupon :=
  let dir : TangleEnd κ → ℝ := fun e => bif e.2 then 1 else -1
  ({d | ∃ y ∈ Icc (-1 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      d = (framedPoint !₂[y / 2, y, za] !₂[-dir a, 0, 0],
        framedPoint !₂[y / 2, y, za] !₂[r * dir a / 2, r * dir a, 0], a.1)} ∪
    {d | ∃ y ∈ Icc (-1 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      d = (framedPoint !₂[-y / 2, y, zb] !₂[-dir b, 0, 0],
        framedPoint !₂[-y / 2, y, zb] !₂[-(r * dir b / 2), r * dir b, 0], b.1)}, ∅)

/-- The ribbon of the straight strand with first coordinate `x` between the heights `lo` and `hi`,
coloured and directed as `a` and framed to the left. -/
def straightRibbon (x : ℝ) (a : TangleEnd κ) (lo hi : ℝ) :
    Set (RibbonPoint κ (𝓡 3) Space) :=
  let dir : ℝ := bif a.2 then 1 else -1
  {d | ∃ y ∈ Icc lo hi, ∃ r : ℝ, 0 < r ∧ d = (framedPoint !₂[x, y, 0] !₂[-dir, 0, 0],
    framedPoint !₂[x, y, 0] !₂[0, r * dir, 0], a.1)}

/-- The picture of one vertical strand through the middle of the cube, framed to the left. -/
def strandPicture (a : TangleEnd κ) : SpacePicture κ Coupon :=
  (straightRibbon 0 a (-1) 1, ∅)

end Skein.RibbonExamples

end Canon
