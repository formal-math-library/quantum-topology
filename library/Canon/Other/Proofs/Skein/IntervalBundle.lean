import Canon.Other.Proofs.Skein.CurveLift
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Interval bundles over a surface and links along their zero section

The skein module of an oriented interval bundle is based on the links lying in the zero section.
For the product bundle these carry the vertical framing; in general a framing is chosen for each.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

variable (I J) in
/-- `p : M → F` is a smooth interval bundle with zero section `s`: `p` and `s` are smooth, `s` is
a section, and over a neighbourhood of each point of `F` there is a trivialisation onto the
product with an interval carrying the section to the middle height.


-/
def IsIntervalBundleWithZeroSection (p : M → F) (s : F → M) : Prop :=
  ∃ hp : ContMDiff J I ∞ p, ContMDiff I J ∞ s ∧ (∀ x, p (s x) = x) ∧
    ∀ b : F, ∃ (U : TopologicalSpace.Opens F)
      (e : (⟨p ⁻¹' U, U.isOpen.preimage hp.continuous⟩ : TopologicalSpace.Opens M)
        ≃ₘ^∞⟮J, I.prod 𝓘(ℝ)⟯ U × openUnitInterval),
      b ∈ U ∧ (∀ x, ((e x).1 : F) = p x) ∧
        ∀ (y : U) (hy : p (s y) ∈ U), e ⟨s y, hy⟩ = (y, middleHeight)

namespace SimpleDiagram

variable [IsManifold J ∞ M]

/-- The framed link `L` is the simple diagram `D` lying in the zero section `s` of an interval
bundle over `F`, equipped with some framing: its components are, one for one and parameter for
parameter, the images under `s` of those of `D`.


-/
def IsFramedLift (D : SimpleDiagram I F) (s : F → M) (L : FramedLink J M) : Prop :=
  (∃ p : M → F, IsIntervalBundleWithZeroSection I J p s) ∧
    ∃ e : Fin D.numComponents ≃ Fin L.numComponents,
      ∀ i t, L.curve (e i) t = s (D.component i t)

end SimpleDiagram

end Canon
