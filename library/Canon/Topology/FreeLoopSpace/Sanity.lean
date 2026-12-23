import Canon.Topology.FreeLoopSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
Tests for the free loop space with its circle action: the underlying space and its topology,
the formula for the action, its continuity, the fixed loops (the constant ones), the free loop
spaces of a point and of the empty space, and the orbit of the identity loop of the circle.
-/

noncomputable section

namespace TopCat.FreeLoopSpaceSanity

universe u

open CategoryTheory

/-- The loop `t · γ`, the value at `γ` of the action of `t` on the free loop space. -/
def rotate (X : TopCat.{u}) (t : Circle) (γ : C(Circle, X)) : C(Circle, X) :=
  ((freeLoopSpace X).ρ t).hom γ

section General

variable (X : TopCat.{u})

/-- Value: the underlying space of the free loop space is the space of continuous maps from the
circle to `X`, and its topology is the compact-open topology. -/
theorem freeLoopSpace_V :
    (freeLoopSpace X).V = TopCat.of C(Circle, X) ∧
      (inferInstance : TopologicalSpace (freeLoopSpace X).V) =
        (ContinuousMap.compactOpen : TopologicalSpace C(Circle, X)) :=
  ⟨rfl, rfl⟩

/-- Value: `t` acts on a loop `γ` by `(t · γ)(s) = γ(s * t)`. -/
theorem freeLoopSpace_ρ_apply (t : Circle) (γ : C(Circle, X)) (s : Circle) :
    rotate X t γ s = γ (s * t) := rfl

/-- Property: the action is an action: `1` acts trivially and `t₁ * t₂` acts as `t₂` followed
by `t₁`. -/
theorem freeLoopSpace_ρ_mul (t₁ t₂ : Circle) (γ : C(Circle, X)) :
    rotate X 1 γ = γ ∧ rotate X (t₁ * t₂) γ = rotate X t₁ (rotate X t₂ γ) :=
  ⟨ContinuousMap.ext fun s => congrArg γ (mul_one s),
    ContinuousMap.ext fun s => congrArg γ (mul_assoc s t₁ t₂).symm⟩

/-- Property: the action map `T × LX → LX` is continuous. -/
theorem continuous_freeLoopSpace_ρ :
    Continuous fun p : Circle × C(Circle, X) => rotate X p.1 p.2 := by
  let m : C(Circle, C(Circle, Circle)) :=
    ContinuousMap.curry ⟨fun q : Circle × Circle => q.2 * q.1, by fun_prop⟩
  have h : Continuous fun p : Circle × C(Circle, X) => (m p.1, p.2) := by fun_prop
  exact ContinuousMap.continuous_comp'.comp h

/-- Property: the evaluation map `T × LX → X`, `(s, γ) ↦ γ(s)`, is continuous, as it is for the
compact-open topology. -/
theorem continuous_eval_freeLoopSpace :
    Continuous fun p : Circle × C(Circle, X) => p.2 p.1 :=
  continuous_eval.comp continuous_swap

/-- Property: the loops fixed by every rotation are the constant loops. -/
theorem freeLoopSpace_fixed_iff (γ : C(Circle, X)) :
    (∀ t : Circle, rotate X t γ = γ) ↔ ∃ x : X, γ = ContinuousMap.const Circle x := by
  constructor
  · intro h
    refine ⟨γ 1, ContinuousMap.ext fun s => ?_⟩
    have hs := congrArg (fun δ : C(Circle, X) => δ 1) (h s)
    have hs' : γ (1 * s) = γ 1 := hs
    rw [one_mul] at hs'
    exact hs'
  · rintro ⟨x, rfl⟩ t
    rfl

end General

section Examples

/-- Example: the free loop space of a point is a point. -/
theorem freeLoopSpace_punit (γ δ : (freeLoopSpace (TopCat.of PUnit.{u + 1})).V) : γ = δ :=
  show (γ : C(Circle, PUnit.{u + 1})) = δ from ContinuousMap.ext fun _ => Subsingleton.elim _ _

/-- Example: the free loop space of the empty space is empty. -/
theorem isEmpty_freeLoopSpace_pempty : IsEmpty (freeLoopSpace (TopCat.of PEmpty.{u + 1})).V :=
  ⟨fun γ => ((show C(Circle, PEmpty.{u + 1}) from γ) 1).elim⟩

/-- Example: in the free loop space of the circle, `t` sends the identity loop to the rotation
`s ↦ s * t`; only `t = 1` fixes it, so its orbit is free. -/
theorem freeLoopSpace_circle_id (t : Circle) :
    (∀ s : Circle, rotate (TopCat.of Circle) t (ContinuousMap.id Circle) s = s * t) ∧
      (rotate (TopCat.of Circle) t (ContinuousMap.id Circle) = ContinuousMap.id Circle ↔
        t = 1) := by
  refine ⟨fun _ => rfl, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun δ : C(Circle, Circle) => δ 1) h
    have h2 : (1 : Circle) * t = 1 := h1
    rwa [one_mul] at h2
  · subst h
    exact ContinuousMap.ext fun s => mul_one s

end Examples

end TopCat.FreeLoopSpaceSanity

end
