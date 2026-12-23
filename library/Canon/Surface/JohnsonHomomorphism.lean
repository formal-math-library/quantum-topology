/-
The Johnson homomorphism of the Torelli group of a surface with a base point on its boundary.
-/
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold.HomologyIntersectionForm
import Canon.Surface.TorelliGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The Johnson homomorphism

Let `S` be an oriented surface with a base point `x₀` on its boundary, `π` its fundamental group
there, `Γ₃ = [π, [π, π]]` and `H = H₁(S; ℤ)`.  A diffeomorphism `f` fixing the boundary and
acting trivially on `H` determines `x ↦ f_*(x) x⁻¹`, from `π` to `[π, π] / Γ₃ ≅ Λ²H`; read by
the intersection form `Q` this is an element of `H ⊗ Λ²H`, in the image of `Λ³H`.

An element `t` of `Λ³H` is seen in `H ⊗ Λ²H` by
`a ∧ b ∧ c ↦ a ⊗ (b ∧ c) + b ⊗ (c ∧ a) + c ⊗ (a ∧ b)` and `H` in `Hom(H, ℤ)` by `a ↦ Q(a, ·)`;
so the value of `t` at `h` is the contraction of `t` with the functional `a ↦ Q(a, h)`.

## Main definitions

* `Surface.IsJohnsonValue h Q θ t`: the condition that `t` is the value at the endomorphism `θ`
  of a group, with `h` the map to the abelianisation.
* `Surface.IsJohnsonHomomorphism o x₀ hx₀ τ`: `τ` is the Johnson homomorphism.
-/

open scoped Manifold ContDiff commutatorElement
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Surface

/-- The element `t` of `Λ³A` describes the displacement of the self-map `θ` of the group `G`:
for every `x` there are commutators with `θ x * x⁻¹ ≡ ∏ ⁅y i, z i⁆` modulo the second term of
the lower central series and `∑ h (y i) ∧ h (z i)` equal to the contraction of `t` with
`a ↦ Q a (h x)`. -/
def IsJohnsonValue {G A : Type*} [Group G] [AddCommGroup A] [Module ℤ A] (h : G → A)
    (Q : LinearMap.BilinForm ℤ A) (θ : G → G) (t : ⋀[ℤ]^3 A) : Prop :=
  ∀ x : G, ∃ (n : ℕ) (y z : Fin n → G),
    θ x * x⁻¹ * ((List.ofFn fun i => ⁅y i, z i⁆).prod)⁻¹ ∈
        (⊤ : Subgroup G).lowerCentralSeries 2 ∧
      ∑ i, ExteriorAlgebra.ι ℤ (h (y i)) * ExteriorAlgebra.ι ℤ (h (z i)) =
        CliffordAlgebra.contractLeft (Q.flip (h x)) (t : ExteriorAlgebra ℤ A)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The homomorphism `τ` from the Torelli group to `Λ³H₁(S; ℤ)` is the **Johnson homomorphism**
at the base point `x₀` on the boundary.  With `Q` the intersection form, for a diffeomorphism
`f` in the Torelli group and every loop `x` at `x₀`, the class of `f_*(x) x⁻¹` in
`[π, π] / [π, [π, π]] ≅ Λ²H`, where `⁅y, z⁆` has the class `[y] ∧ [z]`, is the value at `[x]` of
the element `τ f` of `Λ³H ⊆ H ⊗ Λ²H = Hom(H, Λ²H)`, `a` standing for `Q(a, ·)`: so `a ∧ b ∧ c`
sends `x` to `Q(a,x) b∧c + Q(b,x) c∧a + Q(c,x) a∧b`.

See more: putman-johnson-homomorphism-its p.13
See more: putman-johnson-homomorphism-its p.2
See more: hain-looijenga-mapping-class-groups p.22
Convention: loops compose as paths; ⁅y,z⁆ = yzy⁻¹z⁻¹; H → Hom(H,ℤ): a ↦ Q(a,·), no factor 1/3 (Q(·,a) negates τ); for a compact surface with one boundary circle it is the source's τ exactly; on other oriented manifolds with boundary, by default the same relation, maybe no or many solutions. -/
def IsJohnsonHomomorphism (x₀ : S) (hx₀ : x₀ ∈ I.boundary S)
    (τ : torelliGroup o →*
      Multiplicative (⋀[ℤ]^3 (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))) : Prop :=
  ∃ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)),
    Manifold.IsHomologyIntersectionForm o (k := 1) Q ∧
    ∀ (φ : torelliGroup o) (f : diffeoGroup o (∅ : Set S)),
      (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ →
      IsJohnsonValue (A := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
        (fun x : (FundamentalGroup S x₀)ᵐᵒᵖ =>
          Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul x.unop))
        Q
        (fun x => MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
          (f.2.1.2 x₀ hx₀) x.unop))
        (Multiplicative.toAdd (τ φ))

end Surface
