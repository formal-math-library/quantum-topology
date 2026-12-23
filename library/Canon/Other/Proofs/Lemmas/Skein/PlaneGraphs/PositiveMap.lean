import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Rotation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maps of the plane with positive differential

A map of the plane whose differential is positive as a quadratic form is an injective immersion.
Such maps are closed under convex combinations, and so are pairs of them whose ranges a fixed
linear form separates. Products of increasing functions and the squeezes onto the halves are
examples, as are their conjugates by turns.

## Main definitions

* `Canon.Skein.PlaneGraphs.IsPositiveMap`: maps with positive differential.
* `Canon.Skein.PlaneGraphs.SeparatedBy`: a linear form separates the ranges of two maps.
* `Canon.Skein.PlaneGraphs.productMap`: two functions applied to the two coordinates.
* `Canon.Skein.PlaneGraphs.halfLine`: the squeeze of the line onto one of its halves.
-/

noncomputable section

open Set Function
open scoped RealInnerProductSpace

namespace Canon.Skein.PlaneGraphs

/-- The differential is everywhere positive as a quadratic form. -/
def IsPositiveMap (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Differentiable ℝ f ∧ ∀ x v, v ≠ 0 → 0 < ⟪fderiv ℝ f x v, v⟫

/-- The linear form `l` is below `c` on the range of `f` and above it on that of `g`. -/
def SeparatedBy (l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ c, ∀ x y, l (f x) < c ∧ c < l (g y)

variable {f g f' g' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

namespace IsPositiveMap

/-- A map with positive differential is an immersion. -/
lemma injective_fderiv (hf : IsPositiveMap f) (x : EuclideanSpace ℝ (Fin 2)) :
    Injective (fderiv ℝ f x) :=
  (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h
    simpa [hv] using hf.2 x v h

/-- A map with positive differential is injective: along every segment the component of the
image in the direction of the segment increases. -/
theorem injective (hf : IsPositiveMap f) : Injective f := by
  intro x y h
  by_contra hne
  have hv : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set k : ℝ → ℝ := fun t => ⟪f (x + t • (y - x)), y - x⟫ with hk
  have hd : ∀ t, HasDerivAt k ⟪fderiv ℝ f (x + t • (y - x)) (y - x), y - x⟫ t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have h2 := (hf.1 _).hasFDerivAt.comp_hasDerivAt t h1
    simpa using h2.inner ℝ (hasDerivAt_const t (y - x))
  have hlt := strictMono_of_deriv_pos (fun t => by rw [(hd t).deriv]; exact hf.2 _ _ hv)
    (zero_lt_one' ℝ)
  simp [hk, h] at hlt

/-- Convex combinations of maps with positive differential have positive differential. -/
lemma convexCombination (hf : IsPositiveMap f) (hg : IsPositiveMap g) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t = 1) : IsPositiveMap fun x => s • f x + t • g x := by
  refine ⟨(hf.1.const_smul s).add (hg.1.const_smul t), fun x v hv => ?_⟩
  have hd : fderiv ℝ (fun x => s • f x + t • g x) x = s • fderiv ℝ f x + t • fderiv ℝ g x :=
    (((hf.1 x).hasFDerivAt.const_smul s).add ((hg.1 x).hasFDerivAt.const_smul t)).fderiv
  rw [hd, add_apply, smul_apply, smul_apply, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  have h1 := hf.2 x v hv
  have h2 := hg.2 x v hv
  rcases hs.eq_or_lt with rfl | hs
  · rw [show t = 1 by linarith]; simpa using h2
  · nlinarith

/-- A conjugate by a turn of a map with positive differential has positive differential. -/
lemma conj_rotatePlane (hf : IsPositiveMap f) (θ : ℝ) :
    IsPositiveMap (rotatePlane θ ∘ f ∘ rotatePlane (-θ)) := by
  have hd : ∀ x, HasFDerivAt (rotatePlane θ ∘ f ∘ rotatePlane (-θ))
      ((rotatePlaneL θ).comp ((fderiv ℝ f (rotatePlane (-θ) x)).comp (rotatePlaneL (-θ)))) x :=
    fun x => (hasFDerivAt_rotatePlane θ _).comp x
      ((hf.1 _).hasFDerivAt.comp x (hasFDerivAt_rotatePlane (-θ) x))
  refine ⟨fun x => (hd x).differentiableAt, fun x v hv => ?_⟩
  rw [(hd x).fderiv]
  have hne : rotatePlane (-θ) v ≠ 0 := fun h => hv <| by
    have := congrArg (rotatePlane θ) h
    rwa [← rotatePlane_add, add_neg_cancel, rotatePlane_zero, id_eq,
      show rotatePlane θ 0 = 0 by ext i; fin_cases i <;> simp [rotatePlane]] at this
  refine lt_of_lt_of_eq (hf.2 (rotatePlane (-θ) x) _ hne) ?_
  show _ = ⟪rotatePlane θ (fderiv ℝ f (rotatePlane (-θ) x) (rotatePlane (-θ) v)), v⟫
  generalize fderiv ℝ f (rotatePlane (-θ) x) (rotatePlane (-θ) v) = w
  simp only [PiLp.inner_apply, Fin.sum_univ_two, rotatePlane]
  simp
  ring

/-- The differential of a map with positive differential has positive determinant. -/
theorem det_fderiv_pos (hf : IsPositiveMap f) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ f x).toLinearMap := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  set L := fderiv ℝ f x
  set e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  set a := L (e 0) 0
  set b := L (e 1) 0
  set c := L (e 0) 1
  set d := L (e 1) 1
  have hq : ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → 0 < a * u ^ 2 + (b + c) * u * v + d * v ^ 2 := by
    intro u v h
    have hne : u • e 0 + v • e 1 ≠ 0 := fun he => by
      have h₀ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) he
      have h₁ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) he
      simp [e] at h₀ h₁
      exact h.elim (· h₀) (· h₁)
    refine lt_of_lt_of_eq (hf.2 x _ hne) ?_
    rw [map_add, map_smul, map_smul, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e, a, b, c, d]
    ring
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  show 0 < a * d - b * c
  have ha := hq 1 0 (.inl one_ne_zero)
  have hd := hq (-(b + c)) (2 * a) (.inr (mul_ne_zero two_ne_zero (by nlinarith)))
  nlinarith [sq_nonneg (b - c)]

end IsPositiveMap

/-- Convex combinations of two separated pairs are separated. -/
lemma SeparatedBy.convexCombination {l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (h : SeparatedBy l f g)
    (h' : SeparatedBy l f' g') {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    SeparatedBy l (fun x => s • f x + t • f' x) fun x => s • g x + t • g' x := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨s * c + t * c', fun x y => ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  obtain ⟨h1, h2⟩ := hc x y
  obtain ⟨h3, h4⟩ := hc' x y
  rcases hs.eq_or_lt with rfl | hs
  · rw [show t = 1 by linarith]
    constructor <;> linarith
  · constructor <;> nlinarith

/-- Separated maps have disjoint ranges. -/
lemma SeparatedBy.disjoint_range {l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (h : SeparatedBy l f g) :
    Disjoint (range f) (range g) := by
  obtain ⟨c, hc⟩ := h
  refine disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  obtain ⟨h1, h2⟩ := hc x y
  rw [hy] at h2
  linarith

/-- Two functions applied to the two coordinates. -/
def productMap (u w : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[u (z 0), w (z 1)]

@[simp] lemma productMap_zero (u w : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    productMap u w z 0 = u (z 0) := rfl

@[simp] lemma productMap_one (u w : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    productMap u w z 1 = w (z 1) := rfl

/-- Products of increasing functions have positive differential. -/
lemma isPositiveMap_productMap {u w : ℝ → ℝ} (hu : Differentiable ℝ u) (hw : Differentiable ℝ w)
    (hu' : ∀ x, 0 < deriv u x) (hw' : ∀ x, 0 < deriv w x) :
    IsPositiveMap (productMap u w) := by
  have hd : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt (productMap u w)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![deriv u (z 0) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0),
          deriv w (z 1) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)])) z := fun z => by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp z (hasFDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact (hu _).hasDerivAt.comp_hasFDerivAt z
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    · exact (hw _).hasDerivAt.comp_hasFDerivAt z
        (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  refine ⟨fun z => (hd z).differentiableAt, fun z v hv => ?_⟩
  have e : ⟪fderiv ℝ (productMap u w) z v, v⟫ =
      deriv u (z 0) * v 0 ^ 2 + deriv w (z 1) * v 1 ^ 2 := by
    rw [(hd z).fderiv, PiLp.inner_apply, Fin.sum_univ_two]
    simp [ContinuousLinearMap.pi]
    ring
  rw [e]
  have h0 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (PiLp.ext fun i => by fin_cases i; exacts [h.1, h.2])
  have := hu' (z 0)
  have := hw' (z 1)
  rcases h0 with h0 | h0
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0)]

/-- The squeeze of the line onto its positive half for `true` and its negative one for `false`. -/
def halfLine (right : Bool) (x : ℝ) : ℝ := bif right then Real.exp x else -Real.exp (-x)

/-- The squeezes of the plane are those of its first coordinate. -/
lemma squeezePlane_eq_productMap (b : Bool) :
    squeezePlane b = productMap (halfLine b) id := rfl

/-- The squeezes are smooth. -/
lemma contDiff_halfLine (b : Bool) {n : WithTop ℕ∞} : ContDiff ℝ n (halfLine b) := by
  cases b
  exacts [(Real.contDiff_exp.comp contDiff_neg).neg, Real.contDiff_exp]

/-- The squeezes increase. -/
lemma deriv_halfLine_pos (b : Bool) (x : ℝ) : 0 < deriv (halfLine b) x := by
  cases b
  · rw [show halfLine false = fun x => -Real.exp (-x) from rfl,
      (((hasDerivAt_neg x).exp).fun_neg).deriv]
    simpa using Real.exp_pos _
  · rw [show halfLine true = Real.exp from rfl, Real.deriv_exp]
    exact Real.exp_pos x

/-- The squeezes increase strictly. -/
lemma strictMono_halfLine (b : Bool) : StrictMono (halfLine b) :=
  strictMono_of_deriv_pos (deriv_halfLine_pos b)

/-- The halves lie on either side of zero. -/
lemma halfLine_lt_zero_lt (x y : ℝ) : halfLine false x < 0 ∧ 0 < halfLine true y :=
  ⟨neg_neg_of_pos (Real.exp_pos _), Real.exp_pos _⟩

end Canon.Skein.PlaneGraphs

end
