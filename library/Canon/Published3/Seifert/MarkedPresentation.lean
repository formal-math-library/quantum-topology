/-
Generators of the group of a closed Seifert fibre space, marked at a regular fibre.
-/
import Canon.Manifold3.SeifertInvariants
import Canon.Published3.Seifert.Group
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Presentations marked at a regular fibre

The space that remains when a regular fibre is removed from a closed Seifert fibre space has the
standard generators with all standard relations but the last.  The word of the last relation is
there an inverse meridian of the removed fibre times a power of the fibre, so that the last relation
is what the removed fibre adds.

## Main definitions

* `Published3.Seifert.torusClass V m n`: the classes of the boundary torus of a fibred solid torus,
  in the complement of its core.
* `Published3.Seifert.IsMarkedPresentation`: standard generators marked at a regular fibre.
-/

open Manifold3
open scoped Manifold unitInterval

noncomputable section

namespace Published3.Seifert

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- The loop on the torus that runs `m` times round the first circle and `n` times round the
second, counterclockwise. -/
def torusLoop (m n : ℤ) : Path (1 : Circle × Circle) 1 where
  toFun t := (Circle.exp (m * (2 * Real.pi * t)), Circle.exp (n * (2 * Real.pi * t)))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp only [Set.Icc.coe_one, mul_one, Circle.exp_int_mul_two_pi]; rfl

/-- The boundary torus of a fibred solid torus, in the complement of its core. -/
def boundaryTorus (V : S.FibredTube) : C(Circle × Circle, ↥V.coreᶜ) where
  toFun x := ⟨V.boundaryPoint x, by
    rintro ⟨y, hy : (y.1 : ℂ) = 0, h⟩
    rw [V.isClosedEmbedding.injective h] at hy
    exact Circle.coe_ne_zero x.1 hy⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (V.isClosedEmbedding.continuous.comp ?_) _
    fun_prop

/-- The class, in the complement of the core of the fibred solid torus `V`, of the loop on the
boundary torus that runs `m` times in the direction of the meridian and `n` times along the solid
torus. -/
def torusClass (V : S.FibredTube) (m n : ℤ) : FundamentalGroup ↥V.coreᶜ (boundaryTorus V 1) :=
  FundamentalGroup.map (boundaryTorus V) 1
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusLoop m n)))

/-- **Standard generators marked at a regular fibre** of the oriented Seifert fibre space `M` whose
fibration `S` has the invariants `(b, Σ; (α₁, β₁), …, (α_r, β_r))`, the pairs being those of the
exceptional fibres.  The regular fibre is the core of the positive fibred solid torus `V`, and `y`
gives a loop in its complement for each generator of the orbifold fundamental group of the base.
With the class `h` of a fibre on the boundary torus of `V` these loops satisfy, in the complement,
the relations `x⁻¹ h x = h ^ sign x` and `a_i ^ α_i h ^ β_i = 1`, and the long relator is
`μ⁻¹ h ^ b`, where `μ` is the positive meridian of `V`.  In `M`, where `μ` is trivial, they give the
standard presentation of the fundamental group.

See more: wilkes-profinite-rigidity-seifert p.24
Convention: the source's presentation of the closed manifold, its generators taken in the manifold with boundary that a regular fibre leaves, where all relations but the last hold; orientations as in `SeifertFibration.HasInvariants`: the `a_i` go round the exceptional fibres in the positive sense, so the long relator goes round the removed fibre in the negative one; base point on the boundary torus; the surface Σ is given by its orientability and its genus; wider: 0 < β_i < α_i is dropped, as in `SeifertFibration.HasInvariants`. -/
structure IsMarkedPresentation [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (V : S.FibredTube) {orientable : Bool} {g r : ℕ} (b : ℤ)
    (p : Fin r → ℕ × ℤ)
    (y : Generator g r orientable → FundamentalGroup ↥V.coreᶜ (boundaryTorus V 1)) : Prop where
  /-- The fibration has these invariants. -/
  hasInvariants : S.HasInvariants o ⟨b, orientable, g, Finset.univ.val.map p⟩
  isPositive : V.IsPositive o
  isRegular : V.α = 1
  conj_fibre : ∀ x, (y x)⁻¹ * torusClass V V.p V.α * y x = torusClass V V.p V.α ^ (x.sign : ℤ)
  cone : ∀ i, y (.a i) ^ (p i).1 * torusClass V V.p V.α ^ (p i).2 = 1
  long : FreeGroup.lift y (orbifoldWord g r orientable) =
    (torusClass V 1 0)⁻¹ * torusClass V V.p V.α ^ b
  exists_equiv : ∃ e : SeifertGroup orientable g b p ≃* FundamentalGroup M (boundaryTorus V 1 : M),
    ∀ x, e (PresentedGroup.of x) = FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩
      (boundaryTorus V 1) (x.elim (torusClass V V.p V.α) y)

end Published3.Seifert
