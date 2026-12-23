/-
Tests for the framed links of the thickened torus given by the curves of the torus.
-/
import Canon.Published3.Skein.TorusSlopeLink
import Canon.Lemmas.Skein.TorusLinkClass
import Canon.Skein.FlatLift
import Canon.Skein.TorusLink

/-!
# Tests for `Published3.torusSlopeLink`

* The link `L_{1,0}` is the annulus of the points `((l, exp (i θ)), 0)`, `-1 ≤ θ ≤ 1`.
* The link `L_{p,q}` is a flat lift of the curve of slope `(p, q)` and of no other slope curve, and
  its class in the skein algebra of the torus is `(p, q)_T`.
* Its isotopy class is the class `Skein.torusLink p q` of a vertical annulus.
* `L_{p,q}` and `L_{r,s}` are isotopic exactly for `(r, s) = ± (p, q)`, and then equal.
-/

namespace Published3

namespace TorusSlopeLinkSanity

open Skein Set
open scoped Manifold ContDiff

/-- The points of `L_{1,0}`. -/
theorem mem_torusSlopeLink_one_zero (x : (Circle × Circle) × ℝ) :
    x ∈ torusSlopeLink 1 0 isCoprime_one_left ↔
      ∃ θ ∈ Icc (-1 : ℝ) 1, x.1.2 = Circle.exp θ ∧ x.2 = 0 := by
  constructor
  · rintro ⟨z, θ, hθ, rfl⟩
    exact ⟨θ, hθ, by simp, rfl⟩
  · rintro ⟨θ, hθ, h1, h2⟩
    exact ⟨x.1.1, θ, hθ, Prod.ext (Prod.ext (by simp) (by simpa using h1)) h2⟩

variable {p q r s : ℤ} (h : IsCoprime p q) (h' : IsCoprime r s)

/-- The link `L_{p,q}` is the curve of slope `(p, q)` with the blackboard framing. -/
theorem isFlatLift_torusSlopeLink : (torusSlopeLink p q h).IsFlatLift (torusCurve p q) 0 := by
  refine ⟨⟨inferInstance, inferInstance, 1, _,
    Export.isBandFamily_levelCopy (SlopeBand.isBandFamily_band h) 0,
    (SlopeBand.bandSet_level 0).symm, ?_⟩, ?_⟩
  · ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      refine ⟨0, Complex.arg (z : ℂ) / (2 * Real.pi),
        Prod.ext ((SlopeBand.band_apply _ _).trans ?_) (Eq.symm hy)⟩
      rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
      simp
    · rintro ⟨-, s, hx⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      exact ⟨⟨Circle.exp (2 * Real.pi * s), by simp [SlopeBand.band_apply]⟩, rfl⟩
  · rintro x ⟨z, θ, -, rfl⟩
    exact ⟨trivial, rfl⟩

/-- The isotopy class of `L_{p,q}` is that of the vertical annulus over the curve of slope `(p, q)`.
-/
theorem mk_torusSlopeLink_eq_torusLink :
    Quotient.mk (FramedLink.isotopySetoid _ _) (torusSlopeLink p q h) = torusLink p q := by
  obtain ⟨L, hL, hiso⟩ := Export.exists_bandIsotopic_prod_Icc_of_flat
    (Set.prod_singleton ▸ (isFlatLift_torusSlopeLink h).1) (isFlatLift_torusSlopeLink h).2
  refine (Quotient.sound hiso.isotopic).trans (congrArg _ ?_)
  exact FramedLink.ext (hL.trans (coe_ofSet_torusCurve_prod_Icc h (by norm_num)).symm)

/-- The class of `L_{p,q}` in the skein algebra of the torus is the element `(p, q)_T`. -/
theorem mk_torusSlopeLink (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A (torusSlopeLink p q h) =
      torusThreaded R A (p, q) := by
  obtain ⟨L, hL, hiso⟩ := Export.exists_bandIsotopic_prod_Icc_of_flat
    (Set.prod_singleton ▸ (isFlatLift_torusSlopeLink h).1) (isFlatLift_torusSlopeLink h).2
  rw [← mk_ofSet_torusCurve_prod_Icc R A h (by norm_num : (-1 : ℝ) < 1),
    SkeinModule.mk_eq_of_isotopic _ R A hiso.isotopic]
  exact congrArg _ (FramedLink.ext (hL.trans (coe_ofSet_torusCurve_prod_Icc h (by norm_num)).symm))

/-- A framed link has no direction: `L_{-p,-q}` is `L_{p,q}`. -/
theorem torusSlopeLink_neg (hn : IsCoprime (-p) (-q)) :
    torusSlopeLink (-p) (-q) hn = torusSlopeLink p q h := by
  refine FramedLink.ext (Set.ext fun x => ?_)
  constructor
  · rintro ⟨z, θ, hθ, rfl⟩
    exact ⟨z⁻¹, -θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
      by simp [neg_div, Circle.exp_neg]⟩
  · rintro ⟨z, θ, hθ, rfl⟩
    exact ⟨z⁻¹, -θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
      by simp [neg_div, Circle.exp_neg]⟩

/-- Two of the links are isotopic exactly when their pairs are equal or opposite. -/
theorem isotopicB_torusSlopeLink_iff :
    (torusSlopeLink p q h).IsotopicB (torusSlopeLink r s h') ↔
      (r, s) = (p, q) ∨ (r, s) = (-p, -q) := by
  have hne : ∀ {a b : ℤ}, IsCoprime a b → ((a, b) : ℤ × ℤ) ≠ 0 := fun hab e => by
    rw [Prod.mk_eq_zero] at e
    rw [e.1, e.2] at hab
    exact not_isCoprime_zero_zero hab
  constructor
  · intro hiso
    have he :=
      SkeinModule.mk_eq_of_isotopic (thickenedOrientation Surface.torusOrientation) ℚ 1 hiso
    rw [mk_torusSlopeLink, mk_torusSlopeLink] at he
    exact (torusThreaded_eq_iff ℚ 1 (hne h) (hne h')).1 he
  · rintro (e | e) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    · exact Relation.EqvGen.refl _
    · rw [torusSlopeLink_neg h]
      exact Relation.EqvGen.refl _

/-- The link `L_{1,0}` is no flat lift of the other one of the two standard curves. -/
theorem not_isFlatLift_torusSlopeLink :
    ¬ (torusSlopeLink 1 0 isCoprime_one_left).IsFlatLift (torusCurve 0 1) 0 := by
  rintro ⟨⟨-, -, n, b, -, hL, hK⟩, -⟩
  have hm : (((1, -1), 0) : (Circle × Circle) × ℝ) ∈ torusSlopeLink 1 0 isCoprime_one_left := by
    have hx : (((1, -1), 0) : (Circle × Circle) × ℝ) ∈ torusCurve 0 1 ×ˢ {(0 : ℝ)} :=
      ⟨⟨-1, by simp⟩, rfl⟩
    rw [hK] at hx
    obtain ⟨i, s, hs⟩ := hx
    exact hL.ge ⟨i, s, 0, by simp, hs⟩
  obtain ⟨θ, hθ, h1, -⟩ := (mem_torusSlopeLink_one_zero _).1 hm
  have h2 : Circle.exp Real.pi = -1 := Circle.ext (by simp)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h2.trans h1)
  have hπ := Real.pi_gt_three
  have h3 : (-1 : ℝ) < 1 - 2 * m ∧ (1 - 2 * m : ℝ) < 1 := by
    constructor <;> nlinarith [hθ.1, hθ.2]
  have h4 : -1 < 1 - 2 * m ∧ 1 - 2 * m < 1 := by exact_mod_cast h3
  omega

end TorusSlopeLinkSanity

end Published3
