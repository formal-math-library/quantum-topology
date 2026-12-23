import Canon.Lemmas.Links2.Coxeter.ReflectionRepresentation
import Canon.Lemmas.Minkowski.TimelikeCone
import Canon.Published2.KleinModel
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The action of a hyperbolic reflection group on the sphere at infinity

The reflections in the walls of a Coxeter polyhedron of hyperbolic space act on Minkowski space and
on the lines of its light cone, which are the points of the sphere at infinity.

## Main definitions

* `Published2.Hyperbolic.boundaryAction`: the action of the Coxeter group on the sphere at infinity.
-/

noncomputable section

namespace Published2.Hyperbolic

open KleinModel MinkowskiSpace

variable {n : ℕ} {S W : Type*} [Group W] {M : CoxeterMatrix S} {e : S → Fin (n + 1) → ℝ}

/-- The time coordinate of a light-like vector does not vanish. -/
private theorem time_ne_zero {x : Fin (n + 1) → ℝ} (hx : form (n + 1) x x = 0) (h0 : x ≠ 0) :
    x 0 ≠ 0 := by
  refine fun h => h0 (funext fun i => Fin.cases h (fun i => ?_) i)
  rw [form_self_succ, h, zero_pow two_ne_zero, zero_sub, neg_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at hx
  exact pow_eq_zero_iff two_ne_zero |>.1 (hx i (Finset.mem_univ i))

/-- Proportional vectors have the same central projection. -/
private theorem centralProjection_smul {c : ℝ} (hc : c ≠ 0) (x : Fin (n + 1) → ℝ) :
    centralProjection (c • x) = centralProjection x := by
  simp only [centralProjection, Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  field_simp

/-- The action of a hyperbolic reflection group on the **sphere at infinity** of hyperbolic
`n`-space: an element of the Coxeter group of a Coxeter polyhedron acts on Minkowski space by its
reflection representation, and so on the lines of the light cone.  For `n = 2` the sphere is the
circle at infinity of the hyperbolic plane.

See more: standard textbooks
Convention: a line of the light cone is given by its vector with time coordinate one. -/
def boundaryAction (h : Coxeter.IsMirrorSystem (-form (n + 1)) M e) (cs : CoxeterSystem M W) :
    W →* (idealSphere n ≃ₜ idealSphere n) :=
  let ρ := h.reflectionRepresentation cs
  have null (w : W) (x : idealSphere n) : form (n + 1) (ρ w x) (ρ w x) = 0 := by
    simpa [x.2.1] using h.apply_reflectionRepresentation cs w x x
  have ne (w : W) (x : idealSphere n) : ρ w x 0 ≠ 0 := by
    refine time_ne_zero (null w x) fun h0 => ?_
    have h1 : ρ w⁻¹ (ρ w x) = x := by rw [← Module.End.mul_apply, ← map_mul]; simp
    exact zero_ne_one ((congrFun (h1.symm.trans (by rw [h0, map_zero])) 0).symm.trans x.2.2)
  let act (w : W) (x : idealSphere n) : idealSphere n :=
    ⟨centralProjection (ρ w x), by simp [centralProjection, null], by
      simp [centralProjection, ne]⟩
  have mul (w w' : W) (x : idealSphere n) : act (w * w') x = act w (act w' x) := by
    refine Subtype.ext ?_
    change centralProjection (ρ (w * w') x) = centralProjection (ρ w ((ρ w' x 0)⁻¹ • ρ w' x))
    rw [map_smul, centralProjection_smul (inv_ne_zero (ne w' x)), map_mul, Module.End.mul_apply]
  have one (x : idealSphere n) : act 1 x = x :=
    Subtype.ext (by simp [act, centralProjection, x.2.2])
  have cont (w : W) : Continuous (act w) := by
    have h1 : Continuous fun x : idealSphere n => ρ w x :=
      (ρ w).continuous_of_finiteDimensional.comp continuous_subtype_val
    exact ((((continuous_apply 0).comp h1).inv₀ (ne w)).smul h1).subtype_mk _
  { toFun w :=
      { toFun := act w
        invFun := act w⁻¹
        left_inv x := by rw [← mul, inv_mul_cancel, one]
        right_inv x := by rw [← mul, mul_inv_cancel, one]
        continuous_toFun := cont w
        continuous_invFun := cont w⁻¹ }
    map_one' := Homeomorph.ext one
    map_mul' w w' := Homeomorph.ext (mul w w') }

end Published2.Hyperbolic

end
