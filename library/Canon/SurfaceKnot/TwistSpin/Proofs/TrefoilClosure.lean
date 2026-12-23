/-
The trefoil arcs tied into a plane unknot.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.Knot.LongKnot.FlatLoop
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Knot.TrefoilRecognition
import Canon.Lemmas.SurfaceKnot.TwistSpun.BallArc
import Canon.Lemmas.SurfaceKnot.TwistSpun.PlaneCrossings
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tie.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The trefoil arcs as knots

About the centre of the ball the two arcs `ballArc` are long knots. Tied into the straight window
of a plane unknot, seen from above, each has the three crossings of the trefoil: the sign `1` gives
the left trefoil and the sign `-1` its mirror image.

## Main results

* `SurfaceKnot.TwistSpun.exists_isTie_trefoils`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter
open Canon (AmbientIsotopy)
open Canon.Tie
open Diagram (vertProj planeDet)

namespace SurfaceKnot.TwistSpun

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The trefoil arc with the second coordinate times `σ`, read about the centre of the ball. -/
def signedArc (σ v : ℝ) : E := !₂[trefoilArc v 0, σ * trefoilArc v 1, trefoilArc v 2]

/-- The arc in the ball is the signed arc moved to the centre. -/
theorem ballArc_eq_add (σ v : ℝ) : ballArc σ v = twistCentre + signedArc σ v := rfl

/-- The change of sign keeps the norm. -/
theorem norm_signedArc {σ : ℝ} (hσ : σ ^ 2 = 1) (v : ℝ) : ‖signedArc σ v‖ = ‖trefoilArc v‖ := by
  simp [signedArc, EuclideanSpace.norm_eq, Fin.sum_univ_three, mul_pow, hσ]

/-- The two signed arcs are long knots of one radius below one. -/
theorem exists_isLongKnot_signedArc :
    ∃ R < 1, ∀ σ : ℝ, σ ^ 2 = 1 → IsLongKnot R (signedArc σ) := by
  obtain ⟨v₀, hv₀, hmax⟩ := (isCompact_Icc (a := -(27 / 64 : ℝ)) (b := 27 / 64)).exists_isMaxOn
    (nonempty_Icc.2 (by norm_num)) contDiff_trefoilArc.continuous.norm.continuousOn
  set C := max ‖trefoilArc v₀‖ (27 / 64)
  have hC : C < 1 :=
    max_lt (norm_trefoilArc_lt (by rw [abs_lt]; constructor <;> linarith [hv₀.1, hv₀.2]))
      (by norm_num)
  have hC0 : 27 / 64 ≤ C := le_max_right _ _
  refine ⟨(C + 1) / 2, by linarith, fun σ hσ => ?_⟩
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have hs : ContDiff ℝ ∞ (signedArc σ) := by
    have h := contDiff_euclidean.1 contDiff_trefoilArc
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact h 0
    · exact contDiff_const.mul (h 1)
    · exact h 2
  refine ⟨hs, fun v e => deriv_trefoilArc_ne_zero v ?_, fun a b e => injective_trefoilArc ?_,
    by linarith, fun v hv => ?_, fun v hv => ?_⟩
  · have hd : ∀ i, ∀ f : ℝ → E, ContDiff ℝ ∞ f → HasDerivAt (fun s => f s i) (deriv f v i) v :=
      fun i f hf => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt v
        (hf.differentiable (by simp) v).hasDerivAt
    have h := fun i => hd i _ contDiff_trefoilArc
    have h' := fun i => hd i _ hs
    ext i
    fin_cases i
    · simpa [e] using ((h 0).unique (h' 0 : HasDerivAt (fun s => trefoilArc s 0) _ v))
    · simpa [e, hσ0] using
        ((h 1).const_mul σ).unique (h' 1 : HasDerivAt (fun s => σ * trefoilArc s 1) _ v)
    · simpa [e] using ((h 2).unique (h' 2 : HasDerivAt (fun s => trefoilArc s 2) _ v))
  · ext i
    have := congrArg (fun p : E => p i) e
    fin_cases i <;> simpa [signedArc, hσ0] using this
  · ext i
    fin_cases i <;> simp [signedArc, axis, trefoilArc_eq_axis (v := v) (by linarith)]
  · rw [norm_signedArc hσ]
    rcases le_or_gt |v| (27 / 64) with h | h
    · have := hmax (abs_le.1 h : v ∈ Icc (-(27 / 64 : ℝ)) (27 / 64))
      exact (this.trans (le_max_left _ (27 / 64))).trans_lt (by linarith)
    · rw [trefoilArc_eq_axis h.le]
      simpa using hv

/-- A straight window in a plane unknot, with the chart that stands the first axis along it. -/
theorem exists_windowChart : ∃ (P : Canon.Knot) (χ : AmbientIsotopy) (W : ℝ),
    P.1.IsUnknot ∧ (∀ t, P.curve t 2 = 0) ∧ IsClear P χ 0 W ∧
      ∀ x : E, χ.toFun 1 x = !₂[1 - 2 * π * x 2, 2 * π * x 0, -(2 * π * x 1)] := by
  obtain ⟨P, hP, hz, hwin⟩ := Canon.Knot.exists_flatLoop
  obtain ⟨l, hl⟩ := (AmbientIsotopy.isLinearlyReached_of_det_pos
    (A := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
      !![0, 0, -(2 * π); 2 * π, 0, 0; 0, -(2 * π), 0])
    (by
      rw [ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_three]
      simp
      positivity)).exists_ambientIsotopy
  have hχ : ∀ x : E, (l.trans (.translation !₂[1, 0, 0])).toFun 1 x =
      !₂[1 - 2 * π * x 2, 2 * π * x 0, -(2 * π * x 1)] := fun x => by
    show (AmbientIsotopy.translation _).toFun 1 (l.toFun 1 x) = _
    rw [AmbientIsotopy.translation_toFun_one, hl]
    ext i
    fin_cases i <;>
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  obtain ⟨W, hW⟩ := exists_isClear (K := P) (χ := l.trans (.translation !₂[1, 0, 0]))
    (t₀ := 0) (δ := 1 / 8) (by norm_num) fun s hs => by
      rw [hχ, zero_add, hwin s hs]
      ext i
      fin_cases i <;> simp [axis]
  exact ⟨P, _, W, hP, hz, hW, hχ⟩

/-- A curve in the plane with two given coordinates. -/
theorem hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) !₂[f', g'] t :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i => by fin_cases i; exacts [hf, hg] :
      HasDerivAt (fun s => ![f s, g s]) ![f', g'] t)

variable {P M : Canon.Knot} {χ : AmbientIsotopy} {R W σ : ℝ}

/-- The tie in the window, in coordinates. -/
theorem window_apply (hχ : ∀ x : E, χ.toFun 1 x = !₂[1 - 2 * π * x 2, 2 * π * x 0, -(2 * π * x 1)])
    (r σ s : ℝ) : χ.toFun 1 (r • signedArc σ (s / r)) =
      !₂[1 - 2 * π * r / 1024 * trefoilY (64 / (9 * r) * s),
        2 * π * r / 64 * trefoilX (64 / (9 * r) * s),
        -(σ * (2 * π * r / 1024 * trefoilZ (64 / (9 * r) * s)))] := by
  have e : 64 * (s / r) / 9 = 64 / (9 * r) * s := by ring
  rw [hχ]
  ext i
  fin_cases i <;> simp [signedArc, trefoilArc, e] <;> ring

/-- The tie of the arc of sign `1` is a left trefoil. -/
theorem isotopicB_leftTrefoil_of_tie (hc : IsClear P χ 0 W) (hz : ∀ t, P.curve t 2 = 0)
    (hχ : ∀ x : E, χ.toFun 1 x = !₂[1 - 2 * π * x 2, 2 * π * x 0, -(2 * π * x 1)])
    (hℓ : IsLongKnot R (signedArc 1)) (hR : R < 1)
    (hM : M.curve = tieFun P χ 0 W (W / 2) (signedArc 1))
    (L : Knot.Link 𝓘(ℝ, E) E 1) (hL : ∀ θ, L 0 θ = M.curve ((2 * π)⁻¹ * θ)) :
    L.IsotopicB Knot.leftTrefoil := by
  have hWpos := hc.pos
  have hW2 := hc.le_half
  set r := W / 2 with hr
  set lam := 64 / (9 * r) with hlam
  set c₁ := 2 * π * r / 64
  set c₂ := 2 * π * r / 1024
  have hr0 : 0 < r := by positivity
  have hl0 : 0 < lam := by positivity
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hrR : r * R < W := by
    have := mul_lt_mul_of_pos_left hR hr0
    linarith
  have hin : ∀ t, |Canon.Knot.offset 0 t| < W → M.curve t =
      χ.toFun 1 (r • signedArc 1 (Canon.Knot.offset 0 t / r)) := fun t ht => by
    rw [hM, tieFun, Canon.Knot.replaceFun, if_pos ht]
  have hwin : ∀ t, |Canon.Knot.offset 0 t| < W → M.curve t =
      !₂[1 - c₂ * trefoilY (lam * Canon.Knot.offset 0 t),
        c₁ * trefoilX (lam * Canon.Knot.offset 0 t),
        -(c₂ * trefoilZ (lam * Canon.Knot.offset 0 t))] := fun t ht => by
    rw [hin t ht, window_apply hχ, one_mul]
  have hout : ∀ t, ¬ |Canon.Knot.offset 0 t| < W → M.curve t = P.curve t := fun t ht => by
    rw [hM, tieFun, Canon.Knot.replaceFun, if_neg ht]
  -- a point under the window is in the window
  have hmix : ∀ a b, |Canon.Knot.offset 0 a| < W →
      vertProj (M.curve a) = vertProj (P.curve b) → |Canon.Knot.offset 0 b| < W := by
    intro a b ha e
    set x := r • signedArc 1 (Canon.Knot.offset 0 a / r) with hx
    have hlt : ‖x‖ < W := hℓ.norm_smul_lt hr0 hrR ha
    set y : E := !₂[x 0, 0, x 2]
    have hyx : ‖y‖ ≤ ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine sqrt_le_sqrt ?_
      simpa [y, Fin.sum_univ_three] using sq_nonneg (x 1)
    have hPb : P.curve b = χ.toFun 1 y := by
      rw [hin a ha, ← hx, hχ] at e
      have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) e
      have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) e
      simp [vertProj] at e0 e1
      rw [hχ]
      ext i
      fin_cases i
      · simp [y]; linarith
      · simp [y]; linarith
      · simp [y, hz b]
    rw [hc.abs_offset (hyx.trans hlt.le) hPb]
    linarith
  have hd₁ : ∀ t, |Canon.Knot.offset 0 t| < W → HasDerivAt (fun s => vertProj (M.curve s))
      (!₂[-(c₂ * (deriv trefoilY (lam * Canon.Knot.offset 0 t) * lam)),
        c₁ * (deriv trefoilX (lam * Canon.Knot.offset 0 t) * lam)] :
          EuclideanSpace ℝ (Fin 2)) t := fun t ht => by
    set k := round (t - 0)
    set τ := lam * Canon.Knot.offset 0 t with hτ
    have hk : HasDerivAt (fun s : ℝ => lam * (s - 0 - k)) lam t := by
      simpa using (((hasDerivAt_id' t).sub_const 0).sub_const (k : ℝ)).const_mul lam
    have hτk : lam * (t - 0 - k) = τ := rfl
    have hX := ((contDiff_trefoilX.differentiable (by simp) τ).hasDerivAt).comp_of_eq t hk hτk
    have hY := ((contDiff_trefoilY.differentiable (by simp) τ).hasDerivAt).comp_of_eq t hk hτk
    refine (hasDerivAt_vec2 ((hY.const_mul c₂).const_sub 1)
      (hX.const_mul c₁)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (f := fun y : ℝ => |y - 0 - k|) (by fun_prop)
      continuous_const).mem_nhds (show |t - 0 - k| < W from ht)] with s hs
    have hso : Canon.Knot.offset 0 s = s - 0 - k :=
      Canon.Knot.offset_eq k (hs.trans_le hW2)
    rw [hwin s (hso ▸ hs), hso]
    ext i
    fin_cases i <;> simp [vertProj]
  have hreg : ∀ t, deriv (fun s => vertProj (M.curve s)) t ≠ 0 := fun t => by
    by_cases ht : |Canon.Knot.offset 0 t| < W
    · rw [(hd₁ t ht).deriv]
      intro h
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
      simp [hc₁.ne', hc₂.ne', hl0.ne'] at h0 h1
      exact (deriv_trefoil_ne_zero _).elim (· h1) (· h0)
    · have hopen : IsOpen {y : ℝ | r * R < |Canon.Knot.offset 0 y|} := by
        have : (fun y : ℝ => |Canon.Knot.offset 0 y|) = fun y : ℝ => ‖(y : UnitAddCircle)‖ := by
          funext y
          rw [UnitAddCircle.norm_eq, Canon.Knot.offset, sub_zero]
        exact isOpen_lt continuous_const (this ▸ continuous_norm.comp (AddCircle.continuous_mk' 1))
      have hev : (fun s => vertProj (M.curve s)) =ᶠ[𝓝 t] fun s => vertProj (P.curve s) := by
        filter_upwards [hopen.mem_nhds (show r * R < |Canon.Knot.offset 0 t| by
          linarith [not_lt.1 ht])] with s hs
        rw [hM, tieFun, Canon.Knot.replaceFun_of_notMem
          (fun u hu hu' => tie_eq_curve hc hℓ hr0 hu hu') hs.le]
      have hPd := P.contDiff_curve.differentiable (by simp) t
      rw [hev.deriv_eq, Diagram.deriv_vertProj_comp hPd]
      intro h
      refine P.deriv_curve_ne_zero t ?_
      ext i
      fin_cases i
      · simpa [vertProj] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
      · simpa [vertProj] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
      · simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          hPd.hasDerivAt).unique
            ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hz))
  have hcm : ∀ θ, HasDerivAt (fun y => (2 * π)⁻¹ * y) (2 * π)⁻¹ θ := fun θ => by
    simpa using (hasDerivAt_id' θ).const_mul (2 * π)⁻¹
  have hdd : Differentiable ℝ fun s => vertProj (M.curve s) :=
    (Diagram.vertProjL.contDiff.comp M.contDiff_curve).differentiable (by simp)
  have hLd : ∀ θ, deriv (fun s => vertProj (L 0 s)) θ =
      (2 * π)⁻¹ • deriv (fun s => vertProj (M.curve s)) ((2 * π)⁻¹ * θ) := fun θ => by
    simp only [hL]
    exact ((hdd _).hasDerivAt.scomp θ (hcm θ)).deriv
  have hlamW : 2 < lam * W := by
    rw [hlam, hr]; field_simp; norm_num
  have hpar : ∀ m < 6, |crossingParam m / lam| < W ∧
      Canon.Knot.offset 0 ((2 * π)⁻¹ * (2 * π * (crossingParam m / lam))) =
        crossingParam m / lam := fun m hm => by
    have h : |crossingParam m / lam| < W := by
      rw [abs_div, abs_of_pos hl0, div_lt_iff₀ hl0]
      linarith [abs_crossingParam_lt hm]
    refine ⟨h, ?_⟩
    rw [inv_mul_cancel_left₀ (by positivity)]
    simpa using Canon.Knot.offset_eq (t₀ := 0) (t := crossingParam m / lam) 0
      (by simpa using h.trans_le hW2)
  refine Knot.Link.isotopicB_leftTrefoil_of_projection L
    (fun m => 2 * π * (crossingParam m / lam)) (fun a b hab hb => ?_) ?_ (fun θ => ?_)
    (fun u v huv hne => ?_) (fun a ha b hb hab he => ?_)
  · exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (crossingParam_lt hab hb) hl0)
      (by positivity)
  · have h5 := (abs_lt.1 (hpar 5 (by norm_num)).1).2
    have h0 := (abs_lt.1 (hpar 0 (by norm_num)).1).1
    nlinarith [pi_pos]
  · rw [hLd]
    exact smul_ne_zero (by positivity) (hreg _)
  · simp only [hL] at huv
    set p := (2 * π)⁻¹ * u with hp
    set q := (2 * π)⁻¹ * v with hq
    have hmod : (p : UnitAddCircle) = q → False := fun e => by
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := p - q)).1
        (by rw [AddCircle.coe_sub, e, sub_self])
      simp only [zsmul_eq_mul, mul_one, hp, hq] at hn
      refine hne ⟨n, ?_⟩
      rw [hn]; field_simp
    have hboth : |Canon.Knot.offset 0 p| < W ∧ |Canon.Knot.offset 0 q| < W := by
      by_cases h1 : |Canon.Knot.offset 0 p| < W <;> by_cases h2 : |Canon.Knot.offset 0 q| < W
      · exact ⟨h1, h2⟩
      · exact ⟨h1, hmix p q h1 (by rw [huv, hout q h2])⟩
      · exact ⟨hmix q p h2 (by rw [← huv, hout p h1]), h2⟩
      · rw [hout p h1, hout q h2] at huv
        refine absurd (P.coe_eq_of_curve_eq ?_) fun e => hmod e
        ext i
        fin_cases i
        · simpa [vertProj] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) huv
        · simpa [vertProj] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) huv
        · simp [hz]
    obtain ⟨h1, h2⟩ := hboth
    rw [hwin p h1, hwin q h2] at huv
    have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) huv
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) huv
    simp [vertProj, hc₁.ne', hc₂.ne'] at e0 e1
    have hne' : lam * Canon.Knot.offset 0 p ≠ lam * Canon.Knot.offset 0 q := fun e => hmod <| by
      have e' := mul_left_cancel₀ hl0.ne' e
      simp only [Canon.Knot.offset, sub_zero] at e'
      rw [show p = q + ((round p - round q : ℤ) : ℝ) by push_cast; linarith, AddCircle.coe_add,
        add_eq_left]
      exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨round p - round q, by simp⟩
    obtain ⟨a, ha, b, hb, hab, hs, ht⟩ := exists_crossingParam hne' e1 e0
    refine ⟨a, ha, b, hb, hab, ⟨round p, ?_⟩, ⟨round q, ?_⟩⟩
    · rw [← hs, mul_div_cancel_left₀ _ hl0.ne']
      simp only [Canon.Knot.offset, sub_zero, hp]
      field_simp
      ring
    · rw [← ht, mul_div_cancel_left₀ _ hl0.ne']
      simp only [Canon.Knot.offset, sub_zero, hq]
      field_simp
      ring
  · obtain ⟨hX, hY, hZ, hdet⟩ := crossingParam_pair ha hb hab he
    obtain ⟨hwa, hoa⟩ := hpar a ha
    obtain ⟨hwb, hob⟩ := hpar b hb
    have hva := hwin _ (hoa.symm ▸ hwa)
    have hvb := hwin _ (hob.symm ▸ hwb)
    have hda := (hd₁ _ (hoa.symm ▸ hwa)).deriv
    have hdb := (hd₁ _ (hob.symm ▸ hwb)).deriv
    rw [hoa, mul_div_cancel₀ _ hl0.ne'] at hva hda
    rw [hob, mul_div_cancel₀ _ hl0.ne'] at hvb hdb
    refine ⟨?_, ?_, ?_⟩
    · rw [hL, hL, hva, hvb]
      simp [vertProj, hX, hY]
    · simp only [hL, hva, hvb]
      simpa using mul_lt_mul_of_pos_left hZ hc₂
    · rw [hLd, hLd, hda, hdb]
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : 0 < ((2 * π)⁻¹ * lam) ^ 2 * (c₁ * c₂) := by positivity
      nlinarith [mul_pos this hdet]

/-- **The trefoil arcs as knots.** The signed arcs are long knots of a radius below one that tie
into unknots as the left trefoil, for the sign `1`, and the right trefoil, for the sign `-1`. -/
theorem exists_isTie_trefoils : ∃ (R : ℝ) (U : Canon.Knot) (χ : AmbientIsotopy) (t : ℝ)
    (M M' : Canon.Knot), R < 1 ∧ U.1.IsUnknot ∧
      IsLongKnot R (signedArc 1) ∧ IsTie U χ t (signedArc 1) M ∧
        M.1.IsIsotopic Knot.leftTrefoil.toPeriodOne ∧
      IsLongKnot R (signedArc (-1)) ∧ IsTie U χ t (signedArc (-1)) M' ∧
        M'.1.IsIsotopic Knot.rightTrefoil.toPeriodOne := by
  obtain ⟨R, hR, hℓ⟩ := exists_isLongKnot_signedArc
  obtain ⟨P, χ, W, hP, hz, hc, hχ⟩ := exists_windowChart
  have h₁ := hℓ 1 (by norm_num)
  have h₂ := hℓ (-1) (by norm_num)
  have hr : 0 < W / 2 := half_pos hc.pos
  have hrR : W / 2 * R < W := by nlinarith [hc.pos]
  obtain ⟨M, hM⟩ := exists_tie hc h₁ hr hrR
  obtain ⟨M', hM'⟩ := exists_tie hc h₂ hr hrR
  set L := Knot.Link.ofPeriodOne M.1 (finCongr M.2.symm) with hLdef
  have hL : ∀ θ, L 0 θ = M.curve ((2 * π)⁻¹ * θ) := fun θ => by
    rw [hLdef, Knot.Link.ofPeriodOne_apply, M.curve_apply]
  have hleft := isotopicB_leftTrefoil_of_tie hc hz hχ h₁ hR hM L hL
  refine ⟨R, P, χ, 0, M, M', hR, hP, h₁, ⟨W, _, R, hc, h₁, hr, hrR, hM⟩, ?_, h₂,
    ⟨W, _, R, hc, h₂, hr, hrR, hM'⟩, ?_⟩
  · refine (Canon.Knot.type_eq_iff.1 (Canon.Knot.type_eq_of_curve_eq (K' := L.toPeriodOneKnot)
      (funext fun t => ?_))).trans (Knot.Link.isIsotopic_toPeriodOne hleft)
    rw [Knot.Link.toPeriodOneKnot_curve, hL, inv_mul_cancel_left₀ (by positivity)]
  · refine (Canon.Knot.type_eq_iff.1 (Canon.Knot.type_eq_of_curve_eq
      (K' := L.mirror.toPeriodOneKnot) (funext fun t => ?_))).trans
        (Knot.Link.isIsotopic_toPeriodOne hleft.mirror)
    rw [Knot.Link.toPeriodOneKnot_curve, show L.mirror 0 (2 * π * t) =
      Knot.mirrorMap (L 0 (2 * π * t)) from rfl, hL, inv_mul_cancel_left₀ (by positivity),
      Knot.mirrorMap_apply]
    rw [hM, hM', tieFun, tieFun, Canon.Knot.replaceFun, Canon.Knot.replaceFun]
    split_ifs with h
    · rw [window_apply hχ, window_apply hχ]
      ext i
      fin_cases i <;> simp
    · ext i
      fin_cases i <;> simp [hz]

end SurfaceKnot.TwistSpun
