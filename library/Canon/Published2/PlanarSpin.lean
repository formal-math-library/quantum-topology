/-
The spin structure of a surface immersed in the plane.
-/
import Canon.Lemmas.Links2.PlanarSpin.Direction
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Topology.CircleClass
import Canon.Surface.SpinStructure
import Canon.Topology.FibersOverCircle

/-!
# The spin structure of a surface immersed in the plane

An immersion of a connected surface in the plane identifies its tangent planes with the plane.  A
loop of nonzero tangent vectors becomes a loop of nonzero vectors of the plane, and the parity of
its winding number around the origin is a spin structure on the surface.  The identity of the plane
gives the spin structure of the plane, and the inclusion of an open subset that of a planar domain.

## Main definition

* `Published2.PlanarSpin.spinStructure f hf hf' v₀`: the spin structure of the immersion `f`.
-/

open scoped Manifold ContDiff
open Manifold

namespace Published2.PlanarSpin

universe u

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S]

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- The *spin structure of a surface immersed in the plane*.  Let `f` be an immersion of the
connected surface `S` in the complex plane, a map of class `C¹` with injective differentials.  A
loop of nonzero tangent vectors `w` of `S` is sent to `(-1) ^ n`, where `n` is the winding number
around the origin of the loop of the nonzero complex numbers `df(w)`, that is, of their directions
`df(w) / ‖df(w)‖` in the unit circle.

See more: standard textbooks
Convention: for an open subset of the plane `f` is the inclusion, and for the plane itself the identity. -/
noncomputable def spinStructure (f : S → ℂ) (hf : ContMDiff I 𝓘(ℝ, ℂ) 1 f)
    (hf' : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, ℂ) f p)) (v₀ : PuncturedTangentBundle I S) :
    Surface.SpinStructureB I S v₀ where
  toMonoidHom := (zpowersHom ℤˣ (-1)).comp
    ((Circle.windingNumber (PuncturedTangentBundle.planeDirection f hf hf' v₀)).comp
      (FundamentalGroup.map (PuncturedTangentBundle.planeDirection f hf hf') v₀))
  map_fibreCircle v e h _ hg :=
    (congrArg (zpowersHom ℤˣ (-1)) (Circle.ofAdd_round_monodromy_exp _ _)).trans
      (FundamentalGroup.windingSign_eq_neg_one_of_antipodal _ hg
        (PuncturedTangentBundle.planeDirection_fibreCircle_neg f hf hf' v e h))
  isOrientable :=
    (Surface.isOrientable_of_hasGlobalChart 𝓘(ℝ, ℂ) ℂ).of_bijective_mfderiv hf fun p =>
      ⟨hf' p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv I 𝓘(ℝ, ℂ) f p).toLinearMap)
        ((Fact.out : Module.finrank ℝ E = 2).trans Complex.finrank_real_complex.symm)).1 (hf' p)⟩

end Published2.PlanarSpin
