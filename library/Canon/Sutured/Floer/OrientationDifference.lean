/-
The difference of two coherent systems of orientations of a sutured diagram.
-/
import Canon.Sutured.Floer

/-!
# The difference of two coherent systems of a sutured diagram

Two coherent systems of orientations on a balanced diagram of `(M, γ)` differ by signs over the
classes of disks from a generator to itself.  The domain of such a class, closed by discs,
represents a class in `H₂(M; ℤ)`, which is `H¹(M, ∂M; ℤ)`, the group of homotopy classes of maps
`M/∂M → S¹`.  So for every `Spin^c` structure the difference is a homomorphism from this group to
`{1, -1}`.  It does not name the diagram, and so differences of systems on different diagrams can
be compared.

## Main definitions

* `Sutured.SurfaceFloerData.IsDifference or or' δ`: the difference of `or` and `or'` is `δ`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The map `θ : M/∂M → S¹` is Poincaré dual to the class of disks `φ`, closed by discs: along
every trajectory from `R₋` to `R₊` it winds as often as the multiplicity of `φ` at the point where
the trajectory crosses the surface. -/
def BalancedDiagram.IsDual (D : BalancedDiagram γ) [Nonempty D.Surface] {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
    (θ : C(OnePoint ((𝓡∂ 3).interior M), Circle)) : Prop :=
  ∀ (c : ℝ → M) (a b : ℝ) (f : ℝ → ℝ) (p : D.Surface) (n : ℤ),
    IsMIntegralCurveOn c D.field (Icc a b) → c a ∈ γ.rMinus → c b ∈ γ.rPlus →
    ContinuousOn f (Icc a b) →
    (∀ t ∈ Icc a b, ∀ q : (𝓡∂ 3).interior M, c t = q → θ q = Circle.exp (2 * Real.pi * f t)) →
    D.inclusion p ∈ c '' Icc a b →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p φ n →
      f b - f a = n

/-- The homomorphisms `δ s`, one for each `Spin^c` structure `s`, are the *difference* of the
coherent systems of orientations `or`, `or'`: over each class of disks from a generator of `s` to
itself, which represents the class of `H¹(M, ∂M; ℤ)` of a map `θ` dual to it, the section of the
second system is the one of the first times `δ s θ`.

See more: ozsvath-szabo-holomorphic-disks p.40 ; juhasz-holomorphic-discs-sutured p.17
Convention: Hom(H¹(Y), ℤ/2) becomes Hom(H¹(M, ∂M), {±1}), as periodic domains of a sutured diagram give classes in H₂(M) = H¹(M, ∂M); a class there is a homotopy class of maps M/∂M → S¹, and M/∂M is the one-point compactification of the interior; a null homotopic map is a square. -/
def SurfaceFloerData.IsDifference {D : BalancedDiagram γ} [Nonempty D.Surface]
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (or or' : T.Orientations)
    (δ : γ.Spinc → C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ) : Prop :=
  ∀ (x : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s →
    ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x)
      (θ : C(OnePoint ((𝓡∂ 3).interior M), Circle)), D.IsDual φ θ →
      ∀ J ∈ T.paths, ∀ (r : StripRep D.size D.SymProduct) (b : StripBorder D.size), r.IsOver φ →
        b.IsFraming (r.operator J) (stripSections D.size) (stripTargets D.size)
          (stripForms D.size) →
        or'.sign φ J r b = δ s θ * or.sign φ J r b

end Sutured

end
