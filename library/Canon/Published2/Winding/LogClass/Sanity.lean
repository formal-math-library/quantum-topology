/-
Tests for the relative class of the logarithm of a function without zeros.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Published2.Bruschlinsky.WindingPairing.Sanity
import Canon.Published2.RelativeCohomology.Values
import Canon.Published2.Winding.LogClass
import Canon.Published2.WindingCochain
import Canon.Published3.Topology.RelativeCohomologyMap

/-!
# Tests for the class of a logarithm

* On a path between base points the value is the change of a logarithm of the function.
* The class is additive, natural, and for a function with a logarithm the coboundary of it.
* On closed paths the values are winding numbers.
* Example: the identity of the plane without origin.
-/

namespace Published2.Winding.LogClassSanity

open AlgebraicTopology SingularSimplex
open scoped Real

universe u v w

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [Module R A] {S : Set X} {T : Set Y}

/-- The value on the simplex of a path. -/
theorem logCochain_ofPath (F : C(X, {z : ℂ // z ≠ 0})) (χ : ℂ →+ A) {x y : X} (γ : Path x y) :
    logCochain F χ (ofPath γ) = χ (logChange (F.comp γ)) := by
  refine congrArg (fun δ => χ (logChange δ)) (ContinuousMap.ext fun t => congrArg F ?_)
  change toMap (ofPath γ) (stdSimplexHomeomorphUnitInterval.symm t) = γ t
  rw [toMap_ofPath]
  exact congrArg γ (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)

/-- **Values.** On a path between base points the class takes the change of the logarithm. -/
theorem pathValue_logClass (hS : ∀ x y : S, Joined x y → x = y) (F : C(X, {z : ℂ // z ≠ 0}))
    (χ : ℂ →+ A) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y) :
    RelativeCohomology.pathValue R A S hx hy γ (logClass R hS F χ) = χ (logChange (F.comp γ)) :=
  logCochain_ofPath F χ γ

/-- On the simplices of a function with the continuous logarithm `g` the cochain is the coboundary
of `g`. -/
theorem logCochain_of_exp (g : C(X, ℂ)) (F : C(X, {z : ℂ // z ≠ 0}))
    (hF : ∀ x, Complex.exp (g x) = F x) (χ : ℂ →+ A) {x y : X} (γ : Path x y) :
    logCochain F χ (ofPath γ) = χ (g y) - χ (g x) := by
  rw [logCochain_ofPath, logChange_eq_sub (l := fun t => g (γ t)) (by fun_prop) fun t => hF _,
    γ.source, γ.target, map_sub]

/-- **A function with a logarithm** has the class of the coboundary of the logarithm. So the class
is zero if the logarithm vanishes at the base points, and the absolute class is zero. -/
theorem logClass_of_exp (hS : ∀ x y : S, Joined x y → x = y) (g : C(X, ℂ))
    (F : C(X, {z : ℂ // z ≠ 0})) (hF : ∀ x, Complex.exp (g x) = F x) (χ : ℂ →+ A) :
    logClass R hS F χ = relativeCohomology.coboundaryClass R hS fun x => χ (g x) := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  rw [← ofPath_edgePath σ]
  refine (logCochain_of_exp g F hF χ _).trans ?_
  change _ = singularCoboundary R X A 0 (functionCochain A _) (ofPath _)
  rw [singularCoboundary_zero_ofPath, functionCochain_vertexAt, functionCochain_vertexAt]

/-- The class of a product of functions is the sum of their classes. -/
theorem logClass_mul (hS : ∀ x y : S, Joined x y → x = y) (F G H : C(X, {z : ℂ // z ≠ 0}))
    (h : ∀ x, (H x : ℂ) = F x * G x) (χ : ℂ →+ A) :
    logClass R hS H χ = logClass R hS F χ + logClass R hS G χ := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  obtain ⟨l, hl⟩ := exists_log (F.comp (edgePath σ))
  obtain ⟨m, hm⟩ := exists_log (G.comp (edgePath σ))
  refine (congrArg χ (logChange_eq_sub (l := fun t => l t + m t) (by fun_prop) fun t => ?_)).trans ?_
  · rw [Complex.exp_add, hl, hm]
    exact (h _).symm
  · change _ = χ _ + χ _
    rw [logChange_eq_sub l.continuous hl, logChange_eq_sub m.continuous hm, ← map_add]
    congr 1
    ring

/-- The class is additive in the homomorphism to the coefficients. -/
theorem logClass_add (hS : ∀ x y : S, Joined x y → x = y) (F : C(X, {z : ℂ // z ≠ 0}))
    (χ χ' : ℂ →+ A) : logClass R hS F (χ + χ') = logClass R hS F χ + logClass R hS F χ' :=
  rfl

/-- **Naturality.** A map of pairs pulls the class of a function back to that of the composite. -/
theorem map_logClass (hS : ∀ x y : S, Joined x y → x = y) (hT : ∀ x y : T, Joined x y → x = y)
    (f : C(X, Y)) (hf : Set.MapsTo f S T) (F : C(Y, {z : ℂ // z ≠ 0})) (χ : ℂ →+ A) :
    Published3.RelativeCohomology.pullback R A 1 f hf (logClass R hT F χ) =
      logClass R hS (F.comp f) χ :=
  rfl

/-- **Winding numbers.** For a map to the circle the value on a closed path is `2πi` times the
winding number, which is the pairing of the homotopy class of the map with the homology class of the
path. -/
theorem pathValue_circle (hS : ∀ x y : S, Joined x y → x = y) (u : C(X, Circle)) (χ : ℂ →+ A)
    {x : X} (hx : x ∈ S) (γ : Path x x) :
    RelativeCohomology.pathValue R A S hx hx γ
        (logClass R hS ⟨fun y => ⟨u y, (u y).coe_ne_zero⟩, by fun_prop⟩ χ) =
      χ (2 * π * Complex.I * Bruschlinsky.windingPairing x (Bruschlinsky.homotopyClass u)
        (Additive.ofMul (Abelianization.of
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) := by
  obtain ⟨θ, hθ⟩ := exists_angle (u.comp γ)
  have h := (Bruschlinsky.WindingPairingSanity.windingPairing_eq_iff u γ θ hθ _).1 rfl
  rw [pathValue_logClass]
  refine congrArg χ ((logChange_circle (u.comp γ)).trans ?_)
  rw [angleChange_eq_sub θ.continuous hθ, h]
  push_cast
  exact (mul_assoc _ _ _).trans (mul_comm _ _)

/-- The winding cochain of a function without zeros is the logarithmic cochain, with the imaginary
part divided by `2π` as the homomorphism to the real numbers. -/
theorem logCochain_eq_windingCochain (F : C(X, {z : ℂ // z ≠ 0})) :
    logCochain F ((AddMonoidHom.mulRight (2 * π)⁻¹).comp Complex.imAddGroupHom) =
      WindingCochain.windingCochain ⟨fun x => F x, by fun_prop⟩ := by
  funext σ
  obtain ⟨l, hl⟩ := exists_log (F.comp (edgePath σ))
  refine Eq.trans ?_ (dif_pos fun t => (F _).2).symm
  refine Eq.trans ?_ (windingNumber_eq_of_exp l.continuous fun t => (hl t).trans (sub_zero _).symm).symm
  rw [logCochain, logChange_eq_sub l.continuous hl]
  exact (div_eq_mul_inv _ _).symm

/-- **Example.** For the identity of the plane without the origin and a path `t ↦ exp (t c)` the
value is `c`. -/
theorem pathValue_exp (c : ℂ) {S : Set {z : ℂ // z ≠ 0}} (hS : ∀ x y : S, Joined x y → x = y)
    {x y : {z : ℂ // z ≠ 0}} (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) = Complex.exp (t * c)) :
    RelativeCohomology.pathValue ℤ ℂ S hx hy γ (logClass ℤ hS (.id _) (.id ℂ)) = c := by
  rw [pathValue_logClass, logChange_eq_sub (γ := (ContinuousMap.id _).comp γ) (l := fun t => t * c)
    (by fun_prop) fun t => (hγ t).symm]
  simp

end Published2.Winding.LogClassSanity
