import Canon.Skein.Stated.Basic
import Canon.Skein.QuantumTrace.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

noncomputable section

open Set unitInterval CombinatorialTriangulation
open scoped Manifold TensorProduct

section Surfaces

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

section FramedLinkAlgebra

variable (G : Type*) [TopologicalSpace G] (R : Type*) [CommRing R]

/-- The framed link algebra `K(G)` over `R` (Bonahon–Wong take `R = ℂ`). It is the quotient of
the free algebra on the classes `[L]` of framed links in `G × (-1,1)`, with `[L₁][L₂] = [L]`
whenever `L₁` lies in `G × (0,1)`, `L₂` lies in `G × (-1,0)` and `L` is their union, and with
`[∅] = 1`. So `x · y` stacks `x` above `y`; the sources' `K₁K₂` puts `K₁` below. No skein
relation is imposed.
See more: bonahon-wong-representations-I, §2, unnumbered.
See more: takenov-small-surfaces, §1, prose.
Catalogue: qt-def-framed-link-algebra. -/
abbrev FramedLinkAlgebra : Type _ :=
  RingQuot fun x y : FreeAlgebra R (FramedLinkClass (G × Ioo (-1 : ℝ) 1)) =>
    (∃ L₁ L₂ L : FramedLink (G × Ioo (-1 : ℝ) 1), (∀ p ∈ L₁.ribbon, 0 < (p.2 : ℝ)) ∧
      (∀ p ∈ L₂.ribbon, (p.2 : ℝ) < 0) ∧ L.ribbon = L₁.ribbon ∪ L₂.ribbon ∧
      x = FreeAlgebra.ι R (Quot.mk _ L₁ : FramedLinkClass (G × Ioo (-1 : ℝ) 1)) *
        FreeAlgebra.ι R (Quot.mk _ L₂ : FramedLinkClass (G × Ioo (-1 : ℝ) 1)) ∧
      y = FreeAlgebra.ι R (Quot.mk _ L : FramedLinkClass (G × Ioo (-1 : ℝ) 1))) ∨
    ∃ L : FramedLink (G × Ioo (-1 : ℝ) 1), L.ribbon = ∅ ∧
      x = FreeAlgebra.ι R (Quot.mk _ L : FramedLinkClass (G × Ioo (-1 : ℝ) 1)) ∧ y = 1

/-- The generator `[L] ∈ K(G)` of a framed link `L` in `G × (-1,1)`.
See more: bonahon-wong-representations-I, §2, unnumbered.
See more: takenov-small-surfaces, §1, prose.
Catalogue: qt-def-framed-link-algebra. -/
def FramedLinkAlgebra.of (L : FramedLink (G × Ioo (-1 : ℝ) 1)) : FramedLinkAlgebra G R :=
  RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (Quot.mk _ L : FramedLinkClass (G × Ioo (-1 : ℝ) 1)))

end FramedLinkAlgebra

namespace ArcMarkedSurface

variable {S : ArcMarkedSurface 𝓝 F}

/-- `L` is the stacked product `L₁L₂` of stated tangles. `L₁` is squeezed into `Σ × [0,1]` above
`L₂`, which is squeezed into `Σ × [-1,0]`, and `L` is their union with the states carried along.
See more: le-triangular, §2.5, unnumbered.
See more: korinman-unicity-reduced-stated, §2.1, unnumbered (prose + Figure 2, p.4).
Catalogue: qt-con-product-on-ss-s-by-stacking. -/
def StatedTangle.IsStack (L₁ L₂ L : S.StatedTangle) : Prop :=
  L.ribbon = thickeningHalf F true '' L₁.ribbon ∪ thickeningHalf F false '' L₂.ribbon ∧
    ∀ z v, L.HasState z v ↔ (∃ w, thickeningHalf F true w = z ∧ L₁.HasState w v) ∨
      ∃ w, thickeningHalf F false w = z ∧ L₂.HasState w v

end ArcMarkedSurface

namespace Kauffman

open ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (ω : Rˣ)

/-- The stacking product of `S_A(Σ)` as an `R`-bilinear map: `(x, y) ↦ x · y`, where
`[L₁] · [L₂] = [L₁L₂]` for `L₁` stacked above `L₂` (`StatedTangle.IsStack`). This product is the
multiplication of the presentation `StatedSkeinAlgebra`.
See more: le-triangular, §2.5, unnumbered.
See more: korinman-unicity-reduced-stated, §2.1, unnumbered (prose + Figure 2, p.4).
Catalogue: qt-con-product-on-ss-s-by-stacking. -/
def StatedSkeinAlgebra.stackingProduct :
    StatedSkeinAlgebra S o R ω →ₗ[R] StatedSkeinAlgebra S o R ω →ₗ[R] StatedSkeinAlgebra S o R ω :=
  LinearMap.mul R _

/-- States as tensor factors. Let `τ : S_A(Σ) → M` be a linear map, for example the quantum trace
`(QuantumTrace.toAlgHom).toLinearMap`. For a tangle `K`, `stateTensor` is the linear map
`⨂_{x ∈ ∂K} V_x → M` with `V_x = R^{{±1}}` and preferred basis `v_± = Pi.single (±1) 1`. It sends
`⊗_x v_{s(x)}` to `τ[K, s]`. The end `x` runs over the pairs `(a, e)`: the end `e` of the arc `a`.
See more: bonahon-wong-representations-I, Remark 20.
Catalogue: qt-con-states-as-tensor-factors-and-the-quantum-trace-as-a-contract. -/
def stateTensor {M : Type*} [AddCommGroup M] [Module R M]
    (τ : StatedSkeinAlgebra S o R ω →ₗ[R] M) (K : S.Tangle) :
    (⨂[R] _ : K.κ × Bool, ℤˣ → R) →ₗ[R] M :=
  (Basis.piTensorProduct fun _ => Pi.basisFun R ℤˣ).constr R fun s =>
    τ (StatedSkeinAlgebra.of S o R ω ⟨K, fun a e => s (a, e)⟩)

end Kauffman

end Surfaces
