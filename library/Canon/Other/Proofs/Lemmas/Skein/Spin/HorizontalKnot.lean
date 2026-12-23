import Canon.Other.Proofs.Skein.FramedLink
import Canon.Other.Proofs.TQFT.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Knots over a closed curve of vectors in the product with a circle

A closed curve of nonzero tangent vectors of `F` and a time function of integral shift give a
curve in `F × S¹` framed by the horizontal vectors. It is a framed knot when no point repeats
within a period and the velocity is independent of the framing; with the identity as time it
always is one, the graph knot of the loop.
-/

noncomputable section

open scoped Manifold ContDiff Real

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- The circle as `ℝ/ℤ`. -/
def turnExp (t : ℝ) : Circle := Circle.exp (2 * π * t)

lemma contMDiff_turnExp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ turnExp :=
  contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff

lemma turnExp_eq_turnExp {s t : ℝ} : turnExp s = turnExp t ↔ ∃ k : ℤ, s = t + k := by
  rw [turnExp, turnExp, Circle.exp_eq_exp]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  have : 2 * π * (s - (t + k)) = 0 := by linear_combination h
  linarith [(mul_eq_zero.1 this).resolve_left Real.two_pi_pos.ne']

lemma mfderiv_turnExp_injective (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ) (𝓡 1) turnExp t) := by
  have hd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => 2 * π * u) t :=
    (differentiableAt_id.const_mul (2 * π)).mdifferentiableAt
  rw [show turnExp = Circle.exp ∘ fun u : ℝ => 2 * π * u from rfl,
    mfderiv_comp t ((contMDiff_circleExp (m := 1)) _ |>.mdifferentiableAt one_ne_zero) hd,
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * π * t) = _ from TQFT.differential_circleExp _]
  refine (TQFT.circleVelocity_injective _).comp ?_
  have hf : HasFDerivAt (fun u : ℝ => 2 * π * u) ((2 * π) • ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).const_mul (2 * π)
  rw [mfderiv_eq_fderiv, hf.fderiv]
  exact (show Function.Injective fun a : ℝ => 2 * π * a from fun a b h =>
    mul_left_cancel₀ Real.two_pi_pos.ne' h)

/-- The horizontal vector `u t` at the time `β t` of the circle. -/
def horizontalBand (u : ℝ → TangentBundle I F) (β : ℝ → ℝ) (t : ℝ) :
    TangentBundle (I.prod (𝓡 1)) (F × Circle) :=
  (equivTangentBundleProd I F (𝓡 1) Circle).symm
    (u t, Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) (turnExp (β t)))

/-- A loop of nonzero vectors and a time function of integral shift that give a framed knot. -/
structure IsHorizontalKnot (u : ℝ → TangentBundle I F) (β : ℝ → ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ) I.tangent ∞ u
  periodic : Function.Periodic u 1
  smooth_time : ContDiff ℝ ∞ β
  shift : ∀ t, ∃ k : ℤ, β (t + 1) = β t + k
  injective : ∀ s t, (u s).proj = (u t).proj → (∃ k : ℤ, β t = β s + k) → ∃ k : ℤ, t = s + k
  ne_zero : ∀ t, (u t).2 ≠ 0
  independent : ∀ t, deriv β t = 0 →
    LinearIndependent ℝ ![curveVelocity I (fun v => (u v).proj) t, (u t).2]

lemma curveVelocity_horizontalBand {u : ℝ → TangentBundle I F} {β : ℝ → ℝ}
    (hu : ContMDiff 𝓘(ℝ) I.tangent ∞ u) (hβ : ContDiff ℝ ∞ β) (t : ℝ) :
    curveVelocity (I.prod (𝓡 1)) (fun v => (horizontalBand u β v).proj) t =
      (curveVelocity I (fun v => (u v).proj) t,
        deriv β t • mfderiv 𝓘(ℝ) (𝓡 1) turnExp (β t) (1 : ℝ)) := by
  have hp : MDifferentiableAt 𝓘(ℝ) I (fun v => (u v).proj) t :=
    ((Bundle.contMDiff_proj (IB := I) (TangentSpace I : F → Type _)).comp hu).mdifferentiableAt
      (by simp)
  have hb : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) β t := (hβ.differentiable (by simp) t).mdifferentiableAt
  have he : MDifferentiableAt 𝓘(ℝ) (𝓡 1) turnExp (β t) :=
    contMDiff_turnExp.mdifferentiableAt (by simp)
  show mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡 1)) (fun v => ((u v).proj, (turnExp ∘ β) v)) t (1 : ℝ) = _
  rw [mfderiv_prodMk hp (he.comp t hb)]
  refine Prod.ext rfl ?_
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (turnExp ∘ β) t (1 : ℝ) = _
  rw [mfderiv_comp t he hb]
  show mfderiv 𝓘(ℝ) (𝓡 1) turnExp (β t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) β t (1 : ℝ)) = _
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) β t (1 : ℝ) = deriv β t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := β) (x := t)
  exact ((congrArg _ hd).trans (congrArg _ (mul_one (deriv β t)).symm)).trans
    (map_smul (mfderiv 𝓘(ℝ) (𝓡 1) turnExp (β t)) (deriv β t) (1 : ℝ))

lemma linearIndependent_horizontal {V U : E} (hU : U ≠ 0) {W : EuclideanSpace ℝ (Fin 1)}
    (hW : W ≠ 0) {d : ℝ} (h : d = 0 → LinearIndependent ℝ ![V, U]) :
    LinearIndependent ℝ ![(V, d • W), (U, (0 : EuclideanSpace ℝ (Fin 1)))] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero,
    smul_smul] at h1 h2
  rcases eq_or_ne d 0 with hz | hz
  · exact LinearIndependent.pair_iff.1 (h hz) a b h1
  · obtain rfl : a = 0 := (mul_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hW)).resolve_right hz
    rw [zero_smul, zero_add] at h1
    exact ⟨rfl, (smul_eq_zero.1 h1).resolve_right hU⟩

/-- The framed points of a horizontal knot form a band. -/
theorem IsHorizontalKnot.isFramedLinkBand {u : ℝ → TangentBundle I F} {β : ℝ → ℝ}
    (h : IsHorizontalKnot u β) : IsFramedLinkBand fun _ : Fin 1 => horizontalBand u β := by
  refine ⟨fun _ => ?_, fun _ t => ?_, fun i j s t hst => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · exact contMDiff_equivTangentBundleProd_symm.comp (h.smooth.prodMk
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) : Circle → Type _)).comp
        (contMDiff_turnExp.comp h.smooth_time.contMDiff)))
  · have e : turnExp (β (t + 1)) = turnExp (β t) := turnExp_eq_turnExp.2 (h.shift t)
    simp only [horizontalBand, h.periodic t, e]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hst
    obtain ⟨k, hk⟩ := turnExp_eq_turnExp.1 h2
    exact h.injective s t h1 ⟨-k, by rw [hk]; push_cast; ring⟩
  · rw [curveVelocity_horizontalBand h.smooth h.smooth_time]
    exact linearIndependent_horizontal (E := E) (h.ne_zero t)
      (fun h0 => one_ne_zero (α := ℝ) (mfderiv_turnExp_injective (β t)
        (h0.trans (map_zero (mfderiv 𝓘(ℝ) (𝓡 1) turnExp (β t))).symm)))
      (h.independent t)

/-- The framed knot of a horizontal knot. -/
def IsHorizontalKnot.knot {u : ℝ → TangentBundle I F} {β : ℝ → ℝ} (h : IsHorizontalKnot u β) :
    FramedLink (I.prod (𝓡 1)) (F × Circle) :=
  ⟨1, fun _ => horizontalBand u β, h.isFramedLinkBand⟩

lemma IsHorizontalKnot.support_knot {u : ℝ → TangentBundle I F} {β : ℝ → ℝ}
    (h : IsHorizontalKnot u β) : h.knot.support = Set.range (horizontalBand u β) :=
  Set.iUnion_const (ι := Fin 1) (horizontalBand u β |> Set.range)

/-- A family of horizontal knots over the unit interval is an isotopy. -/
theorem isIsotopic_knot_of_family {U : ℝ × ℝ → TangentBundle I F} {B : ℝ × ℝ → ℝ}
    (hU : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ U) (hB : ContDiff ℝ ∞ B)
    (h : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsHorizontalKnot (fun t => U (r, t)) fun t => B (r, t))
    {u u' : ℝ → TangentBundle I F} {β β' : ℝ → ℝ} (h₀ : IsHorizontalKnot u β)
    (h₁ : IsHorizontalKnot u' β') (eu₀ : ∀ t, U (0, t) = u t) (eu₁ : ∀ t, U (1, t) = u' t)
    (eβ₀ : ∀ t, B (0, t) = β t) (eβ₁ : ∀ t, B (1, t) = β' t) :
    h₀.knot.IsIsotopic h₁.knot := by
  set a := Real.smoothTransition
  have ha : ∀ s, a s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hra : ContDiff ℝ ∞ fun p : ℝ × ℝ => (a p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false,
    fun _ p => horizontalBand (fun t => U (a p.1, t)) (fun t => B (a p.1, t)) p.2, fun _ => ?_,
    fun s => (h _ (ha s)).isFramedLinkBand, fun i t => ?_, fun i t => ?_⟩
  · exact contMDiff_equivTangentBundleProd_symm.comp ((hU.comp hra.contMDiff).prodMk
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) : Circle → Type _)).comp
        (contMDiff_turnExp.comp (hB.comp hra).contMDiff)))
  · simp only [a, Real.smoothTransition.zero, horizontalBand, eu₀, eβ₀]
    rfl
  · simp only [a, Real.smoothTransition.one, horizontalBand, eu₁, eβ₁]
    rfl

/-- A closed curve of nonzero vectors with the identity as time is a horizontal knot. -/
theorem isHorizontalKnot_graph {u : ℝ → TangentBundle I F}
    (hu : ContMDiff 𝓘(ℝ) I.tangent ∞ u) (hper : Function.Periodic u 1) (hne : ∀ t, (u t).2 ≠ 0) :
    IsHorizontalKnot u id :=
  ⟨hu, hper, contDiff_id, fun _ => ⟨1, by simp⟩, fun _ _ _ h => h, hne,
    fun t h => absurd h (by simp)⟩

end Canon.Skein

end
