import Canon.TangleGeneral.Higher.Proofs.Birth.MoveOfCoordinates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Shifts along one coordinate

A shift of a family of intervals along an axis is a smooth function of position and parameter
which vanishes near the intervals and, locally in the parameter, far away, and whose slope along
the axis exceeds minus one.  Adding it to the coordinate of the axis is then a diffeomorphism of
the positions which moves no point near an interval and keeps the side of every end of an interval;
the inverse is again given by a shift.  These conditions are convex, pull back along maps of
vertices and are kept by selections of the intervals.

## Main definitions

* `TangleGeneral.Higher.IsShift I a W`: the shifts.
* `TangleGeneral.Higher.shiftPoint a W s`: the diffeomorphism at a parameter.
* `TangleGeneral.Higher.shiftBack hW`: the shift of the inverse.

## Main results

* `TangleGeneral.Higher.IsShift.convex`: convexity.
* `TangleGeneral.Higher.IsShift.exists_changes`: smooth changes of the positions, with inverse.
* `TangleGeneral.Higher.IsShift.mem_boxFamily_iff`: the boxes are kept.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {d l m : ℕ} {K : Fin d → ℕ}

/-- **A shift along an axis**: it vanishes near the intervals and far away, its slope along the
axis exceeds minus one. -/
structure IsShift (I : ∀ i, IntSimplex (K i) l) (a : Fin d)
    (W : (Fin d → ℝ) × ExtSimplex l → ℝ) : Prop where
  /-- It is smooth. -/
  smooth : ∃ G : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ,
    ContDiff ℝ ∞ G ∧ ∀ y (s : ExtSimplex l), G (y, s.1) = W (y, s)
  /-- Its slope along the axis exceeds minus one. -/
  slope : ∀ y s, -1 < fderiv ℝ (fun y ↦ W (y, s)) y (Pi.single a 1)
  /-- It vanishes near the intervals. -/
  near_wall : ∀ i j y s, (I i).a j s ≤ y i → y i ≤ (I i).b j s → W =ᶠ[𝓝 (y, s)] 0
  /-- Locally in the parameter it vanishes far away. -/
  bounded : ∀ s₀, ∃ R, ∀ᶠ s in 𝓝 s₀, ∀ y, R < ‖y‖ → W (y, s) = 0

/-- A position with the shift added to the coordinate of the axis. -/
def shiftPoint (a : Fin d) (W : (Fin d → ℝ) × ExtSimplex l → ℝ) (s : ExtSimplex l)
    (y : Fin d → ℝ) : Fin d → ℝ :=
  y + W (y, s) • Pi.single a 1

variable {I : ∀ i, IntSimplex (K i) l} {a : Fin d} {W W' : (Fin d → ℝ) × ExtSimplex l → ℝ}

/-- One plus a part of a number above minus one is positive. -/
private theorem one_add_mul_pos {c x : ℝ} (h₀ : 0 ≤ c) (h₁ : c ≤ 1) (hx : -1 < x) :
    0 < 1 + c * x := by
  rcases le_or_gt 0 x with h | h
  · nlinarith [mul_nonneg h₀ h]
  · nlinarith [mul_le_mul_of_nonpos_right h₁ h.le]

/-- A coordinate line has the axis as velocity. -/
private theorem hasDerivAt_line (a : Fin d) (y : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun t ↦ Function.update y a t) (Pi.single a 1) t := by
  refine hasDerivAt_pi.2 fun i ↦ ?_
  rcases eq_or_ne i a with rfl | hi
  · simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id t
  · simp only [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    exact hasDerivAt_const t (y i)

/-- Only the coordinate of the axis is shifted. -/
theorem shiftPoint_apply_of_ne {i : Fin d} (hi : i ≠ a) (s : ExtSimplex l) (y : Fin d → ℝ) :
    shiftPoint a W s y i = y i := by
  simp [shiftPoint, hi]

namespace IsShift

variable (hW : IsShift I a W)
include hW

/-- It is differentiable at each parameter. -/
theorem differentiableAt (y : Fin d → ℝ) (s : ExtSimplex l) :
    DifferentiableAt ℝ (fun y ↦ W (y, s)) y := by
  obtain ⟨G, hG, hGW⟩ := hW.smooth
  simp only [← hGW]
  exact ((hG.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) y

/-- Shifts restrict along maps of vertices. -/
theorem spatial (f : Fin (m + 1) → Fin (l + 1)) :
    IsShift (fun i ↦ (I i).spatial f) a fun p ↦ W (p.1, ExtSimplex.map f p.2) := by
  obtain ⟨G, hG, hGW⟩ := hW.smooth
  refine ⟨⟨fun p ↦ G (p.1, ExtSimplex.pushforward f p.2),
    hG.comp (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd)),
    fun y s ↦ hGW y (ExtSimplex.map f s)⟩, fun y s ↦ hW.slope y (ExtSimplex.map f s),
    fun i j y s h₁ h₂ ↦ ?_,
    fun s₀ ↦ ?_⟩
  · exact ((continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)).tendsto'
      (y, s) (y, ExtSimplex.map f s) rfl).eventually (hW.near_wall i j y _ h₁ h₂)
  · obtain ⟨R, hR⟩ := hW.bounded (ExtSimplex.map f s₀)
    exact ⟨R, (ExtSimplex.continuous_map f).continuousAt.eventually hR⟩

/-- Shifts restrict to selected intervals. -/
theorem select {K' : Fin d → ℕ} (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    {J : ∀ i, IntSimplex (K' i) l}
    (hJ : ∀ i j, (J i).a j = (I i).a (g i j) ∧ (J i).b j = (I i).b (g i j)) : IsShift J a W :=
  ⟨hW.smooth, hW.slope, fun i j y s h₁ h₂ ↦ hW.near_wall i (g i j) y s ((hJ i j).1 ▸ h₁)
    ((hJ i j).2 ▸ h₂), hW.bounded⟩

omit hW in
/-- No shift is one. -/
theorem zero : IsShift I a (0 : (Fin d → ℝ) × ExtSimplex l → ℝ) :=
  ⟨⟨0, contDiff_const, fun _ _ ↦ rfl⟩, fun y s ↦ by simp,
    fun _ _ _ _ _ _ ↦ EventuallyEq.rfl, fun _ ↦ ⟨0, Eventually.of_forall fun _ _ _ ↦ rfl⟩⟩

omit hW in
/-- **The shifts form a convex set.** -/
theorem convex : Convex ℝ {W : (Fin d → ℝ) × ExtSimplex l → ℝ | IsShift I a W} := by
  intro W hW W' hW' c c' hc hc' hcc
  obtain ⟨G, hG, hGW⟩ := hW.smooth
  obtain ⟨G', hG', hGW'⟩ := hW'.smooth
  refine ⟨⟨fun p ↦ c * G p + c' * G' p, (contDiff_const.mul hG).add (contDiff_const.mul hG'),
    fun y s ↦ by simp [hGW, hGW']⟩, fun y s ↦ ?_, fun i j y s h₁ h₂ ↦ ?_, fun s₀ ↦ ?_⟩
  · have hd := hW.differentiableAt y s
    have hd' := hW'.differentiableAt y s
    show -1 < fderiv ℝ (fun y ↦ c * W (y, s) + c' * W' (y, s)) y (Pi.single a 1)
    rw [fderiv_fun_add (hd.const_mul c) (hd'.const_mul c'), fderiv_const_mul hd,
      fderiv_const_mul hd', add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
    rcases hc.lt_or_eq with hc | rfl
    · nlinarith [mul_lt_mul_of_pos_left (hW.slope y s) hc,
        mul_le_mul_of_nonneg_left (hW'.slope y s).le hc']
    · obtain rfl : c' = 1 := by linarith
      linarith [hW'.slope y s]
  · filter_upwards [hW.near_wall i j y s h₁ h₂, hW'.near_wall i j y s h₁ h₂] with p hp hp'
    simp [hp, hp']
  · obtain ⟨R, hR⟩ := hW.bounded s₀
    obtain ⟨R', hR'⟩ := hW'.bounded s₀
    refine ⟨max R R', ?_⟩
    filter_upwards [hR, hR'] with s hs hs' y hy
    simp [hs y ((le_max_left _ _).trans_lt hy), hs' y ((le_max_right _ _).trans_lt hy)]

/-- On an interval nothing is shifted. -/
theorem eq_zero_of_mem_Icc {i : Fin d} {j : Fin (K i + 1)} {y : Fin d → ℝ} {s : ExtSimplex l}
    (h : y i ∈ Icc ((I i).a j s) ((I i).b j s)) : W (y, s) = 0 :=
  (hW.near_wall i j y s h.1 h.2).self_of_nhds

/-- **Smooth changes of the positions** at all parameters, stages and positions, mutually
inverse, the identity at the stage zero and at the stage one the shift. -/
theorem exists_changes : ∃ Θ U : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) → Fin d → ℝ,
    ContDiff ℝ ∞ Θ ∧ ContDiff ℝ ∞ U ∧ (∀ y w, U (Θ (y, w), w) = y) ∧
      (∀ y w, Θ (U (y, w), w) = y) ∧ (∀ y w, Θ (y, (w, 0)) = y) ∧
      (∀ y (s : ExtSimplex l) t, Θ (y, (s.1, t)) =
        y + Real.smoothTransition t • (W (y, s) • (Pi.single a 1 : Fin d → ℝ))) := by
  obtain ⟨G, hG, hGW⟩ := hW.smooth
  have hid : ExtSimplex.IsSmooth (fun s : ExtSimplex l => s.1) := ⟨id, contDiff_id, fun _ => rfl⟩
  obtain ⟨π, hπ, hπs, hπr⟩ := hid.exists_extension_mem_range
  let e : Fin d → ℝ := Pi.single a 1
  let Θ : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) → Fin d → ℝ :=
    fun q ↦ q.1 + Real.smoothTransition q.2.2 • (G (q.1, π q.2.1) • e)
  have hΘ : ContDiff ℝ ∞ Θ := contDiff_fst.add (((Real.smoothTransition.contDiff).comp
    (contDiff_snd.comp contDiff_snd)).smul ((hG.comp (contDiff_fst.prodMk (hπ.comp
      (contDiff_fst.comp contDiff_snd)))).smul contDiff_const))
  have hval : ∀ w : (Fin (l + 1) → ℝ) × ℝ, ∃ s : ExtSimplex l, ∀ y,
      Θ (y, w) = y + Real.smoothTransition w.2 • (W (y, s) • e) := fun w ↦ by
    obtain ⟨s, hs⟩ := hπr w.1
    exact ⟨s, fun y ↦ by simp only [Θ, hs, hGW]⟩
  -- along each line of the axis the change is an increasing bijection
  have hline : ∀ (y : Fin d → ℝ) w, Function.Bijective fun t : ℝ ↦
      Θ (Function.update y a t, w) a := fun y w ↦ by
    obtain ⟨s, hs⟩ := hval w
    have hu : ∀ t, HasDerivAt (fun t ↦ Function.update y a t) e t := hasDerivAt_line a y
    have hd : ∀ t, HasDerivAt (fun t ↦ Θ (Function.update y a t, w) a)
        (1 + Real.smoothTransition w.2 *
          fderiv ℝ (fun y ↦ W (y, s)) (Function.update y a t) e) t := fun t ↦ by
      simp only [hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, e,
        Pi.single_eq_same, mul_one]
      exact (hasDerivAt_id t).add
        (((hW.differentiableAt _ s).hasFDerivAt.comp_hasDerivAt t (hu t)).const_mul _)
    have hpos : ∀ t, 0 < 1 + Real.smoothTransition w.2 *
        fderiv ℝ (fun y ↦ W (y, s)) (Function.update y a t) e := fun t ↦ by
      exact one_add_mul_pos (Real.smoothTransition.nonneg w.2) (Real.smoothTransition.le_one w.2)
        (hW.slope (Function.update y a t) s)
    refine ⟨(strictMono_of_deriv_pos fun t ↦ (hd t).deriv ▸ hpos t).injective, fun u ↦ ?_⟩
    obtain ⟨R, hR⟩ := hW.bounded s
    have hfar : ∀ t, R < |t| → Θ (Function.update y a t, w) a = t := fun t ht ↦ by
      have h0 : W (Function.update y a t, s) = 0 := hR.self_of_nhds _ (ht.trans_le (by
        simpa using norm_le_pi_norm (Function.update y a t) a))
      simp [hs, h0]
    have hc : Continuous fun t ↦ Θ (Function.update y a t, w) a :=
      continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
    set T : ℝ := |u| + |R| + 1
    have hT : R < |T| ∧ R < |(-T)| := by
      rw [abs_neg, abs_of_pos (by positivity : 0 < T)]
      exact ⟨by have := le_abs_self R; have := abs_nonneg u; linarith,
        by have := le_abs_self R; have := abs_nonneg u; linarith⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := -T) (b := T) (neg_le_self (by positivity))
      hc.continuousOn (show u ∈ Icc _ _ by
        rw [hfar T hT.1, hfar (-T) hT.2]
        exact ⟨by have := neg_abs_le u; have := abs_nonneg R; linarith,
          by have := le_abs_self u; have := abs_nonneg R; linarith⟩)
    exact ⟨t, ht⟩
  have hfix : ∀ q i, i ≠ a → Θ q i = q.1 i := fun q i hi ↦ by simp [Θ, e, hi]
  let F : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) → (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) :=
    fun q ↦ (Θ q, q.2)
  have hF : ContDiff ℝ ∞ F := hΘ.prodMk contDiff_snd
  have hbij : Function.Bijective F := by
    refine ⟨fun q q' h ↦ ?_, fun p ↦ ?_⟩
    · obtain ⟨y, w⟩ := q
      obtain ⟨y', w'⟩ := q'
      obtain rfl : w = w' := congrArg Prod.snd h
      have h1 : Θ (y, w) = Θ (y', w) := congrArg Prod.fst h
      have hy : Function.update y a (y' a) = y' := funext fun i ↦ by
        rcases eq_or_ne i a with rfl | hi
        · simp
        · rw [Function.update_of_ne hi]
          have := congrFun h1 i
          rwa [hfix _ i hi, hfix _ i hi] at this
      have ha : y a = y' a := (hline y w).injective (by
        simp only [Function.update_eq_self, hy, h1])
      rw [← hy, ← ha, Function.update_eq_self]
    · obtain ⟨t, ht⟩ := (hline p.1 p.2).surjective (p.1 a)
      refine ⟨(Function.update p.1 a t, p.2), Prod.ext (funext fun i ↦ ?_) rfl⟩
      rcases eq_or_ne i a with rfl | hi
      · exact ht
      · exact (hfix _ i hi).trans (Function.update_of_ne hi _ _)
  have hder : ∀ q, HasFDerivAt F ((fderiv ℝ Θ q).prod
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) _)) q := fun q ↦
    (hΘ.differentiable (by simp) q).hasFDerivAt.prodMk hasFDerivAt_snd
  have hinj : ∀ q, Function.Injective
      ((fderiv ℝ Θ q).prod (ContinuousLinearMap.snd ℝ (Fin d → ℝ) _)) := fun q ↦ by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h2 : v.2 = 0 := congrArg Prod.snd hv
    have h1 : fderiv ℝ Θ q v = 0 := congrArg Prod.fst hv
    obtain ⟨s, hs⟩ := hval q.2
    have hd : HasFDerivAt (fun y ↦ Θ (y, q.2)) (ContinuousLinearMap.id ℝ (Fin d → ℝ) +
        Real.smoothTransition q.2.2 • (fderiv ℝ (fun y ↦ W (y, s)) q.1).smulRight e) q.1 := by
      simp only [hs]
      exact (hasFDerivAt_id _).add
        (((hW.differentiableAt q.1 s).hasFDerivAt.smul_const e).const_smul
          (Real.smoothTransition q.2.2))
    have hq : HasFDerivAt (fun y ↦ Θ (y, q.2))
        ((fderiv ℝ Θ q).comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) _)) q.1 :=
      HasFDerivAt.comp (g := Θ) q.1 (hΘ.differentiable (by simp) (q.1, q.2)).hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
    have hv1 : v = (v.1, 0) := Prod.ext rfl h2
    have he := DFunLike.congr_fun (hd.unique hq) v.1
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← hv1, h1] at he
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply] at he
    rw [smul_smul] at he
    set c := Real.smoothTransition q.2.2 * fderiv ℝ (fun y ↦ W (y, s)) q.1 v.1
    have hve : v.1 = (-c) • e := by rw [neg_smul, eq_neg_iff_add_eq_zero, he]
    have hc : c = 0 := by
      have hlin : fderiv ℝ (fun y ↦ W (y, s)) q.1 v.1 =
          -c * fderiv ℝ (fun y ↦ W (y, s)) q.1 e := by rw [hve, map_smul, smul_eq_mul]
      have hce : c * (1 + Real.smoothTransition q.2.2 *
          fderiv ℝ (fun y ↦ W (y, s)) q.1 e) = 0 := by
        have : c = Real.smoothTransition q.2.2 * fderiv ℝ (fun y ↦ W (y, s)) q.1 v.1 := rfl
        rw [hlin] at this
        linarith
      refine (mul_eq_zero.1 hce).resolve_right (ne_of_gt ?_)
      exact one_add_mul_pos (Real.smoothTransition.nonneg q.2.2)
        (Real.smoothTransition.le_one q.2.2) (hW.slope q.1 s)
    rw [hv1, hve, hc, neg_zero, zero_smul, Prod.mk_zero_zero]
  let L : ∀ q, _ ≃L[ℝ] _ := fun q ↦ (LinearEquiv.ofBijective
    ((fderiv ℝ Θ q).prod (ContinuousLinearMap.snd ℝ (Fin d → ℝ) _)).toLinearMap
    ⟨hinj q, LinearMap.injective_iff_surjective.1 (hinj q)⟩).toContinuousLinearEquiv
  have hL : ∀ q, HasFDerivAt F (L q : _ →L[ℝ] _) q := fun q ↦ hder q
  have hopen : IsOpenMap F := isOpenMap_iff_nhds_le.2 fun q ↦
    ((hF.contDiffAt.hasStrictFDerivAt' (hL q) (by simp)).map_nhds_eq_of_equiv).ge
  let Φ := (Equiv.ofBijective F hbij).toHomeomorphOfContinuousOpen hF.continuous hopen
  refine ⟨Θ, fun q ↦ (Φ.symm q).1, hΘ, contDiff_fst.comp (Φ.contDiff_symm (fun q ↦ hL q) hF),
    fun y w ↦ congrArg Prod.fst (Φ.symm_apply_apply (y, w)), fun y w ↦ ?_, fun y w ↦ ?_,
    fun y s t ↦ ?_⟩
  · have h := Φ.apply_symm_apply (y, w)
    have h2 : (Φ.symm (y, w)).2 = w := congrArg Prod.snd h
    show Θ ((Φ.symm (y, w)).1, w) = y
    conv_lhs => arg 1; arg 2; rw [← h2]
    exact congrArg Prod.fst h
  · simp [Θ, Real.smoothTransition.zero]
  · simp only [Θ, e, hπs, hGW]

/-- **The shift is a bijection of the positions.** -/
theorem bijective_shiftPoint (s : ExtSimplex l) : Function.Bijective (shiftPoint a W s) := by
  obtain ⟨Θ, U, -, -, hUΘ, hΘU, -, hΘ⟩ := hW.exists_changes
  have h : shiftPoint a W s = fun y ↦ Θ (y, (s.1, 1)) := funext fun y ↦ by
    simp [hΘ, shiftPoint, Real.smoothTransition.one]
  rw [h]
  exact ⟨Function.LeftInverse.injective (g := fun y ↦ U (y, (s.1, 1))) fun y ↦ hUΘ y _,
    fun y ↦ ⟨U (y, (s.1, 1)), hΘU y _⟩⟩

end IsShift

/-- The inverse of the shift, read as a function added to the coordinate of the axis. -/
def shiftBack (a : Fin d) (W : (Fin d → ℝ) × ExtSimplex l → ℝ)
    (p : (Fin d → ℝ) × ExtSimplex l) : ℝ :=
  Function.invFun (shiftPoint a W p.2) p.1 a - p.1 a

namespace IsShift

variable (hW : IsShift I a W)
include hW

/-- **Back and forth.** -/
theorem shiftPoint_shiftBack (s : ExtSimplex l) (y : Fin d → ℝ) :
    shiftPoint a (shiftBack a W) s (shiftPoint a W s y) = y := by
  have h := Function.leftInverse_invFun (hW.bijective_shiftPoint s).injective y
  refine funext fun i ↦ ?_
  rcases eq_or_ne i a with rfl | hi
  · simp only [shiftPoint, shiftBack, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one] at h ⊢
    rw [h]
    ring
  · rw [shiftPoint_apply_of_ne hi, shiftPoint_apply_of_ne hi]

/-- A shift moves no point on an interval. -/
theorem shiftPoint_of_mem_Icc {i : Fin d} {j : Fin (K i + 1)} {y : Fin d → ℝ} {s : ExtSimplex l}
    (h : y i ∈ Icc ((I i).a j s) ((I i).b j s)) : shiftPoint a W s y = y := by
  simp [shiftPoint, hW.eq_zero_of_mem_Icc h]

/-- **The ends of the intervals keep their sides.** -/
theorem lt_shiftPoint_iff {i : Fin d} {j : Fin (K i + 1)} {c : ℝ} {s : ExtSimplex l}
    (hc : c ∈ Icc ((I i).a j s) ((I i).b j s)) (y : Fin d → ℝ) :
    (shiftPoint a W s y i < c ↔ y i < c) ∧ (c < shiftPoint a W s y i ↔ c < y i) := by
  rcases eq_or_ne i a with rfl | hi
  swap
  · rw [shiftPoint_apply_of_ne hi]
    exact ⟨Iff.rfl, Iff.rfl⟩
  obtain ⟨Θ, U, -, -, hUΘ, -, -, hΘ⟩ := hW.exists_changes
  let g : ℝ → ℝ := fun t ↦ shiftPoint i W s (Function.update y i t) i
  have hu := hasDerivAt_line i y
  have hd : ∀ t, HasDerivAt g
      (1 + fderiv ℝ (fun y ↦ W (y, s)) (Function.update y i t) (Pi.single i 1)) t := fun t ↦ by
    simp only [g, shiftPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self,
      Pi.single_eq_same, mul_one]
    exact (hasDerivAt_id t).add
      ((hW.differentiableAt _ s).hasFDerivAt.comp_hasDerivAt t (hu t))
  have hmono : StrictMono g := strictMono_of_deriv_pos fun t ↦ by
    rw [(hd t).deriv]
    linarith [hW.slope (Function.update y i t) s]
  have hgc : g c = c := by
    have h := hW.shiftPoint_of_mem_Icc (y := Function.update y i c) (i := i) (j := j) (s := s)
      (by simpa using hc)
    simp [g, h]
  have hgy : g (y i) = shiftPoint i W s y i := by simp [g]
  refine ⟨?_, ?_⟩ <;>
  · conv_lhs => rw [← hgy, ← hgc]
    exact hmono.lt_iff_lt

/-- **The boxes are kept.** -/
theorem mem_boxFamily_iff (s : ExtSimplex l) (y : Fin d → ℝ) :
    (shiftPoint a W s y, s) ∈ boxFamily I ↔ (y, s) ∈ boxFamily I :=
  forall_congr' fun i ↦ and_congr
    (hW.lt_shiftPoint_iff (left_mem_Icc.2 ((I i).lt 0 s).le) y).2
    (hW.lt_shiftPoint_iff (right_mem_Icc.2 ((I i).lt _ s).le) y).1

end IsShift

end TangleGeneral.Higher
