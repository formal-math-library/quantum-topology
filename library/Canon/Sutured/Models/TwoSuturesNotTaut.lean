/-
The ball with two sutures is irreducible and not taut.
-/
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Skein.TrivialCurve
import Canon.Lemmas.Manifold3.IrreducibleHandlebody
import Canon.Sutured.Models.BallTwoSutures

/-!
# The ball with two sutures is not taut

The flat disc through the equator meets `R(γ)` of the ball with two parallel sutures in its
boundary circle alone, and this circle is the core of the annulus `R₋`: the angle about the axis
is injective on it, so it bounds no disc in `R(γ)`.  So the ball, which is irreducible, has
compressible `R(γ)` and is not taut.

## Main results

* `Sutured.not_isLoopIncompressible_surfaceR_twoSutures`
* `Sutured.not_isTaut_twoSutures`
* `Sutured.isIrreducible_closedBall_and_not_isTaut_twoSutures`
-/

open scoped Manifold ContDiff
open Set Manifold Topology

noncomputable section

namespace Sutured

open Test

attribute [local instance] finrank_real_complex_fact'

/-- The point of the equatorial disc of the 3-ball over a point of the closed unit disc. -/
def equatorialPoint (z : Metric.closedBall (0 : ℂ) 1) : ClosedBall 3 :=
  ClosedBall.mk !₂[(z : ℂ).re, (z : ℂ).im, 0] (by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    have h := Complex.norm_eq_sqrt_sq_add_sq (z : ℂ)
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [h, Real.sqrt_le_one] at h1
    simpa [Fin.sum_univ_three] using h1)

theorem val_equatorialPoint (z : Metric.closedBall (0 : ℂ) 1) :
    (equatorialPoint z).val = !₂[(z : ℂ).re, (z : ℂ).im, 0] := rfl

theorem norm_val_equatorialPoint (z : Metric.closedBall (0 : ℂ) 1) :
    ‖(equatorialPoint z).val‖ = ‖(z : ℂ)‖ := by
  rw [val_equatorialPoint, EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
  simp [Fin.sum_univ_three]

/-- The equatorial disc is embedded. -/
theorem isEmbedding_equatorialPoint : IsEmbedding equatorialPoint := by
  have hc : Continuous equatorialPoint :=
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact Complex.continuous_re.comp continuous_subtype_val
      · exact Complex.continuous_im.comp continuous_subtype_val
      · exact continuous_const)) _
  refine (hc.isClosedEmbedding fun a b h => ?_).isEmbedding
  have h' := congrArg (fun x : ClosedBall 3 => x.val) h
  exact Subtype.ext (Complex.ext (by simpa [val_equatorialPoint] using congrArg (· 0) h')
    (by simpa [val_equatorialPoint] using congrArg (· 1) h'))

/-- The two horizontal coordinates of a point of the ball, as a complex number. -/
def horizontal (x : ClosedBall 3) : ℂ := ⟨x.val 0, x.val 1⟩

theorem continuous_horizontal : Continuous horizontal := by
  have h : ∀ i : Fin 3, Continuous fun x : ClosedBall 3 => x.val i := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val)
  exact Complex.equivRealProdCLM.symm.continuous.comp ((h 0).prodMk (h 1))

theorem horizontal_equatorialPoint (z : Metric.closedBall (0 : ℂ) 1) :
    horizontal (equatorialPoint z) = z :=
  Complex.ext (by simp [horizontal, val_equatorialPoint]) (by simp [horizontal, val_equatorialPoint])

/-- The axis does not meet `R₋` of the ball with two sutures. -/
theorem horizontal_ne_zero {x : ClosedBall 3} (hx : x ∈ twoSutures.rMinus) : horizontal x ≠ 0 := by
  intro h
  have h0 : x.val 0 = 0 := congrArg Complex.re h
  have h1 : x.val 1 = 0 := congrArg Complex.im h
  have hs := sum_sq_of_norm_eq_one hx.1
  rw [h0, h1] at hs
  have hb := abs_lt.1 (abs_bandHeight_lt_one (1 / 2))
  have := hx.2
  nlinarith [abs_nonneg (x.val 2), sq_abs (x.val 2)]

/-- The flat equatorial disc meets `R(γ)` of the ball with two sutures in its boundary circle. -/
theorem preimage_equatorialPoint_surfaceR :
    equatorialPoint ⁻¹' twoSutures.surfaceR =
      {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  ext z
  constructor
  · intro h
    rw [mem_ofPred_eq, ← norm_val_equatorialPoint]
    exact h.elim (fun h => h.1) fun h => h.1
  · intro h
    refine Or.inr ⟨(norm_val_equatorialPoint z).trans h, ?_⟩
    have : 0 ≤ bandHeight (1 / 2) := bandHeight_zero ▸ bandHeight_le_iff.2 (by norm_num)
    simpa [val_equatorialPoint] using this

/-- The equatorial disc compresses `R(γ)` of the ball with two sutures: its boundary circle
bounds no disc in `R(γ)`. -/
theorem not_isLoopIncompressible_surfaceR_twoSutures :
    ¬ Manifold3.IsLoopIncompressible twoSutures.surfaceR := by
  classical
  intro h
  have hd := h equatorialPoint isEmbedding_equatorialPoint preimage_equatorialPoint_surfaceR
  set A : Set ↥twoSutures.surfaceR := Subtype.val ⁻¹' twoSutures.rMinus
  have hA : IsClosed A := twoSutures.isClosed_rMinus.preimage continuous_subtype_val
  have hB : IsClosed (Subtype.val ⁻¹' twoSutures.rPlus : Set ↥twoSutures.surfaceR) :=
    twoSutures.isClosed_rPlus.preimage continuous_subtype_val
  have hAc : Aᶜ = Subtype.val ⁻¹' twoSutures.rPlus := by
    ext ⟨x, hx⟩
    exact ⟨fun hn => hx.resolve_right hn,
      fun hp hm => disjoint_left.1 twoSutures.disjoint_rPlus_rMinus hp hm⟩
  let w : ↥twoSutures.surfaceR → ℂ := A.piecewise (fun x => horizontal x.1) fun _ => 1
  have hw : Continuous w := by
    refine continuous_piecewise (fun x hx => ?_)
      (continuous_horizontal.comp continuous_subtype_val).continuousOn continuousOn_const
    have hclopen : IsClopen A := ⟨hA, isClosed_compl_iff.1 (hAc ▸ hB)⟩
    rw [hclopen.frontier_eq] at hx
    exact hx.elim
  have hne : ∀ x, w x ≠ 0 := fun x => by
    by_cases hx : x ∈ A
    · simp only [w, piecewise_eq_of_mem _ _ _ hx]
      exact horizontal_ne_zero hx
    · simp only [w, piecewise_eq_of_notMem _ _ _ hx]
      exact one_ne_zero
  have hn : ∀ x, w x / (‖w x‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hne x))]
  let p : C(↥twoSutures.surfaceR, Circle) :=
    ⟨fun x => ⟨w x / (‖w x‖ : ℂ), hn x⟩, Continuous.subtype_mk
      (hw.div₀ (Complex.continuous_ofReal.comp hw.norm) fun x =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne x))) hn⟩
  refine not_isTrivialCurve_of_injOn p ?_ hd
  have key : ∀ (x : ↥twoSutures.surfaceR) (z : Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      equatorialPoint z = x.1 → (p x : ℂ) = z := by
    rintro ⟨x, hx⟩ z hz rfl
    have hm : (⟨equatorialPoint z, hx⟩ : ↥twoSutures.surfaceR) ∈ A := by
      refine ⟨(norm_val_equatorialPoint z).trans hz, ?_⟩
      have : 0 ≤ bandHeight (1 / 2) := bandHeight_zero ▸ bandHeight_le_iff.2 (by norm_num)
      simpa [val_equatorialPoint] using this
    show w _ / (‖w _‖ : ℂ) = z
    simp only [w, piecewise_eq_of_mem _ _ _ hm, horizontal_equatorialPoint, hz,
      Complex.ofReal_one, div_one]
  rintro x ⟨z, hz, hzx⟩ y ⟨z', hz', hzy⟩ hxy
  have h1 : (p x : ℂ) = z := key x z hz hzx
  have h2 : (p y : ℂ) = z' := key y z' hz' hzy
  have : z = z' := Subtype.ext (by rw [← h1, ← h2, hxy])
  exact Subtype.ext (by rw [← hzx, ← hzy, this])

/-- The ball with two sutures is not taut. -/
theorem not_isTaut_twoSutures : ¬ twoSutures.IsTaut := fun h =>
  not_isLoopIncompressible_surfaceR_twoSutures h.2.2.1

/-- The ball with two sutures is an irreducible sutured manifold that is not taut. -/
theorem isIrreducible_closedBall_and_not_isTaut_twoSutures :
    Manifold3.IsIrreducible (ClosedBall 3) ∧ ¬ twoSutures.IsTaut := by
  have h : Manifold3.IsIrreducible (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun _ hc => Manifold3.exists_ball_of_bicollar_closedBall finrank_euclideanSpace_fin hc
  exact ⟨h, not_isTaut_twoSutures⟩

end Sutured
