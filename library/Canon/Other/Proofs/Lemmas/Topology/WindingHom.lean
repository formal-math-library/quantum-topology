import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Meridian
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct
import Canon.Other.Proofs.Lemmas.Topology.LoopCurve
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding

/-!
# The winding of a nowhere zero planar function on first homology

A nowhere zero function with values in the plane gives a homomorphism on the first homology of
its domain, which sends the class of a loop to the winding of the function along it.

## Main definitions

* `Canon.planarWindingHom`

## Main results

* `Canon.planarWindingHom_loopHomologyClass`
-/

noncomputable section

open Set Real
open scoped unitInterval

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The direction of a nowhere zero planar function. -/
def planarDirection (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) : C(X, Circle) :=
  ⟨fun x => ⟨f x / ‖f x‖, mem_sphere_zero_iff_norm.2 (by simp [hf x])⟩,
    Continuous.subtype_mk (f.continuous.div₀ (by fun_prop) fun x => by simp [hf x]) _⟩

/-- The winding of a nowhere zero planar function on the first homology. -/
def planarWindingHom (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) : singularHomology 1 X →+ ℤ :=
  GreatCircle.winding.comp (singularHomologyMap 1 (planarDirection f hf))

/-- The circle run `j` times has winding `j`. -/
lemma winding_loopHomologyClass_zpow (j : ℤ) :
    GreatCircle.winding (loopHomologyClass
      (⟨fun z : Circle => z ^ j, continuous_zpow j⟩ : C(Circle, Circle))) = j := by
  let p : ℤ → C(Circle, Circle) := fun j => ⟨fun z => z ^ j, continuous_zpow j⟩
  have hadd : ∀ i j, GreatCircle.winding (loopHomologyClass (p (i + j))) =
      GreatCircle.winding (loopHomologyClass (p i)) +
        GreatCircle.winding (loopHomologyClass (p j)) := fun i j => by
    have h := closedCurveClass_comp_prodMk
      (⟨fun q : Circle × Circle => q.1 * q.2, continuous_mul⟩ : C(Circle × Circle, Circle))
      (p i) (p j)
    simp only [closedCurveClass_eq_loopHomologyClass] at h
    rw [← map_add]
    refine congrArg _ (Eq.trans (congrArg loopHomologyClass ?_) (h.trans (congrArg₂ (· + ·)
      (congrArg loopHomologyClass ?_) (congrArg loopHomologyClass ?_))))
    · ext z; simp [p, zpow_add]
    · ext z; simp [p]
    · ext z; simp [p]
  have h1 : GreatCircle.winding (loopHomologyClass (p 1)) = 1 := by
    rw [show p 1 = ContinuousMap.id Circle from ContinuousMap.ext fun z => zpow_one z]
    exact GreatCircle.winding_turn
  have h := map_zsmul
    (AddMonoidHom.mk' (fun j => GreatCircle.winding (loopHomologyClass (p j))) hadd) j 1
  simp only [AddMonoidHom.mk'_apply, smul_eq_mul, mul_one, h1] at h
  exact h

/-- On the class of a loop it is the winding along the loop. -/
theorem planarWindingHom_loopHomologyClass {f : C(X, ℂ)} (hf : ∀ x, f x ≠ 0)
    {c : C(Circle, X)} {k : ℤ}
    (h : HasLogShift (fun t => f (c (Circle.exp (2 * π * t)))) k) :
    planarWindingHom f hf (loopHomologyClass c) = k := by
  obtain ⟨θ, hθc, hθ, hθ1⟩ := h
  let A := (planarDirection f hf).comp c
  let p : C(Circle, Circle) := ⟨fun z => z ^ k, continuous_zpow k⟩
  let u : Path (X := ℝ) (θ 0).im (θ 0).im :=
    { toFun := fun t => (θ t).im - 2 * π * k * t
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by
        have := hθ1 0
        rw [zero_add] at this
        simp [this]; ring }
  have key : ∀ w, A w = p w * Circle.exp (u.circleCurve w) := fun w => by
    obtain ⟨t, rfl⟩ : ∃ t : I, Circle.exp (2 * π * t) = w := by
      refine ⟨⟨Int.fract (Complex.arg (w : ℂ) / (2 * π)), Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩, ?_⟩
      show Circle.exp (2 * π * Int.fract _) = w
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity), Circle.exp_sub, Circle.exp_arg,
        show 2 * π * (⌊Complex.arg (w : ℂ) / (2 * π)⌋ : ℝ) =
          (⌊Complex.arg (w : ℂ) / (2 * π)⌋ : ℤ) * (2 * π) by ring, Circle.exp_int_mul_two_pi,
        div_one]
    rw [u.circleCurve_exp]
    show _ = Circle.exp (2 * π * t) ^ k * _
    rw [← Circle.exp_zsmul, ← Circle.exp_add]
    refine Subtype.ext ?_
    show f (c _) / (‖f (c _)‖ : ℂ) = _
    rw [show f (c (Circle.exp (2 * π * t))) = Complex.exp (θ t) from (hθ t).symm,
      Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub, Circle.coe_exp]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp [u]
    ring
  let H : ContinuousMap.Homotopy A p :=
    { toFun := fun q => p q.2 * Circle.exp ((1 - (q.1 : ℝ)) * u.circleCurve q.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun w => by simp [key w]
      map_one_left := fun w => by simp }
  rw [planarWindingHom, AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass,
    loopHomologyClass_eq_map, Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ⟨H⟩,
    ← loopHomologyClass_eq_map]
  exact winding_loopHomologyClass_zpow k

end Canon

end
