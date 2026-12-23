/-
Tests for the isotopy of singular long knots.
-/
import Canon.GaussDiagram.Formula.LongKnot.Sanity
import Canon.GaussDiagram.Formula.Witnesses.TrefoilDouble
import Canon.Lemmas.GaussDiagram.Formula.SingularOrder
import Canon.Published.LongKnot.SingularIsotopy
import Canon.Published.LongKnot.SingularIsotopy.Witnesses.Branches
import Canon.Published.LongKnot.SingularIsotopy.Witnesses.NoDoublePoint
import Canon.Published.LongKnot.SingularIsotopy.Witnesses.TwoLoops
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the isotopy of singular long knots

* Isotopy is an equivalence relation. Without double points it is isotopy of long knots, so the
  trefoil is not isotopic to the straight line.
* An ambient isotopy which fixes the line far out, such as a turn about the fixed line, carries a
  singular long knot to isotopic ones.
* The order of the double points on the line is preserved. So the trefoil with two double points is
  not isotopic to the line with two loops one after the other.
-/

namespace Published.LongKnot

namespace SingularIsotopySanity

open Knot

open scoped ContDiff

variable {k : ℕ}

/-- Property. Every singular long knot is isotopic to itself. -/
theorem singularIsotopic_refl (K : SingularLongKnot k) : SingularIsotopic K K :=
  ⟨fun _ => K, K.contDiff'.comp contDiff_snd, K.eq_line'.imp fun _ h _ => h, rfl, rfl⟩

/-- Property. Isotopy of singular long knots is symmetric. -/
theorem singularIsotopic_symm {K K' : SingularLongKnot k} (h : SingularIsotopic K K') :
    SingularIsotopic K' K := by
  obtain ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩ := h
  exact ⟨fun u => F (1 - u), hF.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2))
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd), ⟨R, fun u => hR _⟩, by simp, by simp⟩

/-- Property. Isotopy of singular long knots is transitive. -/
theorem singularIsotopic_trans {K K' K'' : SingularLongKnot k} (h : SingularIsotopic K K')
    (h' : SingularIsotopic K' K'') : SingularIsotopic K K'' := by
  obtain ⟨F, hF, ⟨R, hR⟩, rfl, hF1⟩ := h
  obtain ⟨G, hG, ⟨S, hS⟩, hG0, rfl⟩ := h'
  let σ (u : ℝ) : ℝ := Real.smoothTransition (3 * u)
  let τ (u : ℝ) : ℝ := Real.smoothTransition (3 * u - 2)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hτ : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hl (u : ℝ) (hu : u ≤ 2 / 3) : τ u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hr (u : ℝ) (hu : 1 / 3 ≤ u) : σ u = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨fun u => if u ≤ 1 / 2 then F (σ u) else G (τ u), ?_, ⟨max R S, fun u t ht => ?_⟩, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨u, t⟩
    have hP := hF.comp ((hσ.comp contDiff_fst).prodMk (contDiff_snd (E := ℝ) (F := ℝ)))
    have hQ := hG.comp ((hτ.comp contDiff_fst).prodMk (contDiff_snd (E := ℝ) (F := ℝ)))
    rcases lt_or_ge u (2 / 3) with hu | hu
    · refine hP.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst (X := ℝ) (Y := ℝ)).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hu)] with p hp
      have hp' : p.1 < 2 / 3 := hp
      simp only [Function.comp]
      split_ifs with h
      · rfl
      · rw [hl p.1 hp'.le, hr p.1 (by linarith), hG0, hF1]
    · refine hQ.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst (X := ℝ) (Y := ℝ)).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (show 1 / 2 < u by linarith))] with p hp
      have hp' : 1 / 2 < p.1 := hp
      simp only [Function.comp, if_neg (not_le.2 hp')]
  · dsimp only
    split_ifs
    · exact hR _ t (le_of_max_le_left ht)
    · exact hS _ t (le_of_max_le_right ht)
  · simp [σ, Real.smoothTransition.zero_of_nonpos]
  · have : τ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    norm_num [this]

/-- Property. Without double points isotopy is isotopy of long knots. -/
theorem singularIsotopic_ofLongKnot_iff (L L' : LongKnot) :
    SingularIsotopic (ofLongKnot L) (ofLongKnot L') ↔ L.Isotopic L' := by
  constructor
  · rintro ⟨F, hF, hR, h, h'⟩
    exact ⟨fun u => ⟨(F u).toFun, (F u).contDiff', (F u).deriv_ne_zero',
      fun s t e => (((F u).eq_iff' s t).1 e).resolve_right fun ⟨j, _⟩ => j.elim0, (F u).eq_line'⟩,
      hF, hR, LongKnot.ext fun t => congrFun (congrArg SingularLongKnot.toFun h) t,
      LongKnot.ext fun t => congrFun (congrArg SingularLongKnot.toFun h') t⟩
  · rintro ⟨F, hF, hR, rfl, rfl⟩
    exact ⟨fun u => ofLongKnot (F u), hF, hR, rfl, rfl⟩

/-- Non-example. Some singular long knot without double points, the trefoil, is not isotopic to the
fixed line. -/
theorem exists_not_singularIsotopic_line : ∃ K : SingularLongKnot 0, ∀ L : SingularLongKnot 0,
    (∀ t, L.toFun t = LongKnot.line t) → ¬ SingularIsotopic K L := by
  refine ⟨ofLongKnot LongKnot.Trefoil.knot, fun L hL => ?_⟩
  rw [show L = ofLongKnot LongKnot.Sanity.straight from SingularLongKnot.ext_toFun
    (funext fun t => (hL t).trans (LongKnot.Sanity.straight_eq_line t).symm),
    singularIsotopic_ofLongKnot_iff]
  exact LongKnot.Sanity.not_isotopic_trefoil_straight

/-- An immersed injective map which fixes the line far out carries singular long knots to singular
long knots. -/
theorem exists_image (K : SingularLongKnot k)
    (H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hH : ContDiff ℝ ∞ H)
    (hinj : Function.Injective H) (himm : ∀ x, Function.Injective (fderiv ℝ H x))
    (hfix : ∃ r : ℝ, ∀ t, r ≤ |t| → H (LongKnot.line t) = LongKnot.line t) :
    ∃ K' : SingularLongKnot k, ∀ t, K'.toFun t = H (K.toFun t) := by
  have hd (t : ℝ) : deriv (fun t => H (K.toFun t)) t =
      fderiv ℝ H (K.toFun t) (deriv K.toFun t) :=
    fderiv_comp_deriv t (hH.differentiable (by simp) _) (K.contDiff'.differentiable (by simp) _)
  obtain ⟨r, hr⟩ := hfix
  obtain ⟨R, hR⟩ := K.eq_line'
  refine ⟨⟨fun t => H (K.toFun t), K.branch, hH.comp K.contDiff', fun t e => K.deriv_ne_zero' t ?_,
    fun s t => hinj.eq_iff.trans (K.eq_iff' s t), K.branch_injective', K.branch_lt',
    K.branch_strictMono', fun j => ?_, max R r, fun t ht => ?_⟩, fun _ => rfl⟩
  · apply himm (K.toFun t)
    rw [map_zero, ← hd, e]
  · rw [hd, hd, apply_branch K j]
    refine LinearIndependent.pair_iff.2 fun a b e =>
      LinearIndependent.pair_iff.1 (K.transversal' j) a b (himm (K.toFun (K.branch j false)) ?_)
    rw [map_zero, map_add, map_smul, map_smul, e]
  · rw [hR t (le_of_max_le_left ht), hr t (le_of_max_le_right ht)]

/-- Property. An ambient isotopy which fixes the line far out carries a singular long knot to an
isotopic one. -/
theorem singularIsotopic_of_ambient (K K' : SingularLongKnot k)
    (H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hH : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => H p.1 p.2)
    (hinj : ∀ u, Function.Injective (H u)) (himm : ∀ u x, Function.Injective (fderiv ℝ (H u) x))
    (hfix : ∃ r : ℝ, ∀ u t, r ≤ |t| → H u (LongKnot.line t) = LongKnot.line t)
    (h0 : ∀ x, H 0 x = x) (h1 : ∀ t, K'.toFun t = H 1 (K.toFun t)) : SingularIsotopic K K' := by
  obtain ⟨r, hr⟩ := hfix
  obtain ⟨R, hR⟩ := K.eq_line'
  choose F hF using fun u => exists_image K (H u)
    (hH.comp (contDiff_const.prodMk contDiff_id)) (hinj u) (himm u) ⟨r, hr u⟩
  refine ⟨F, ?_, ⟨max R r, fun u t ht => ?_⟩, SingularLongKnot.ext_toFun (funext fun t => ?_),
    SingularLongKnot.ext_toFun (funext fun t => ?_)⟩
  · simp only [hF]
    exact hH.comp (contDiff_fst.prodMk (K.contDiff'.comp contDiff_snd))
  · rw [hF, hR t (le_of_max_le_left ht), hr u t (le_of_max_le_right ht)]
  · rw [hF, h0]
  · rw [hF, h1]

/-- The turn of space by the angle `π u` about the fixed line. -/
noncomputable def turn (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, Real.cos (Real.pi * u) * x 1 - Real.sin (Real.pi * u) * x 2,
    Real.sin (Real.pi * u) * x 1 + Real.cos (Real.pi * u) * x 2]

/-- Example. A half turn about the fixed line carries a singular long knot to an isotopic one. -/
theorem singularIsotopic_halfTurn (K K' : SingularLongKnot k)
    (h : ∀ t, K'.toFun t = !₂[K.toFun t 0, -K.toFun t 1, -K.toFun t 2]) :
    SingularIsotopic K K' := by
  have hs (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : turn (-u) (turn u x) = x := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * u)
    ext i
    fin_cases i
    · simp [turn]
    · simp [turn]
      linear_combination x 1 * h1
    · simp [turn]
      linear_combination x 2 * h1
  have hc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => turn p.1 p.2 := by
    have hx (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
      (contDiff_euclidean (𝕜 := ℝ)).1 contDiff_snd i
    have hu : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.pi * p.1 :=
      contDiff_const.mul contDiff_fst
    refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
    fin_cases i
    · exact hx 0
    · exact (hu.cos.mul (hx 1)).sub (hu.sin.mul (hx 2))
    · exact (hu.sin.mul (hx 1)).add (hu.cos.mul (hx 2))
  have hd (u : ℝ) : Differentiable ℝ (turn u) :=
    (hc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  refine singularIsotopic_of_ambient K K' turn hc (fun u => Function.LeftInverse.injective (hs u)) (fun u x => ?_)
    ⟨0, fun u t _ => ?_⟩ (fun x => ?_) fun t => ?_
  · have h1 := fderiv_comp x (hd (-u) _) (hd u x)
    rw [show turn (-u) ∘ turn u = id from funext (hs u), fderiv_id] at h1
    exact Function.LeftInverse.injective fun y => (DFunLike.congr_fun h1 y).symm
  · simp [turn, LongKnot.line]
  · ext i
    fin_cases i <;> simp [turn]
  · simp [turn, h]

/-- Non-example. The trefoil with two double points is not isotopic to the line with two loops one
after the other. -/
theorem not_singularIsotopic_trefoil_twoLoops :
    ¬ SingularIsotopic LongKnot.Trefoil.doubleSingular twoLoops := fun h => by
  have h1 := (h.branch_lt_iff 0 1 false true).2 (by
    norm_num [twoLoops, loopCentre, loopEnd])
  have h2 : (-√2 + √6) / 2 < (√2 + -√6) / 2 := by
    simpa [LongKnot.Trefoil.doubleSingular, LongKnot.Trefoil.pairParam, LongKnot.Trefoil.pairSum]
      using h1
  have h3 : √2 < √6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end SingularIsotopySanity

end Published.LongKnot
