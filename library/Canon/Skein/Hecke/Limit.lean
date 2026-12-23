import Canon.Skein.Hecke.RibbonCategory
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Vacua
import Canon.Topology.MappingClassGroup.CentralExtension
import Mathlib.Algebra.Colimit.Module

open CategoryTheory YoungDiagram Homfly.LabelledFramedPoints HeckeAlgebra
open scoped Manifold

universe u v w

noncomputable section

namespace Homfly.CompletedHeckeCategory

variable {k : Type*} [Field k] {x : kˣ} {N K : ℕ} (C : CompletedHeckeCategory x N K)
  (T : ∀ ℓ, MarkovTrace x N ℓ) (h : box ∈ admissible N K)

/-- `tr_{N,K}(a) = tr_n^{N,K}(a) / tr_n^{N,K}(Id)` on `H_n`, where `tr_n^{N,K}` is the skein
trace of the image of `a` in `H(n, n)` (`0` when `tr_n^{N,K}(Id) = 0`, where the source's
quotient is undefined).
See more: Andersen–Ueno, Construction of the RT TQFT from CFT, p. 16, prose.
Catalogue: qt-def-the-normalised-trace-tr-n-k-on-hn. -/
def normalizedTrace (n : ℕ) : SlNParam x N n →ₗ[k] k :=
  ((T (boxes n h).expand).toFun (HeckeCategory.id x N _))⁻¹ •
    ((T (boxes n h).expand).toFun ∘ₗ C.heckeRep n h)

end Homfly.CompletedHeckeCategory

namespace LabeledSurface

variable {C : Type v}

/-- `Σ` is `Σ_{g,1}`: connected, with one boundary circle and `H₁(Σ; ℤ) ≅ ℤ^{2g}` (for a compact
oriented surface with one boundary circle, the genus is half the rank of `H₁`).
See more: lyubashenko-invariants-mcg, §6.4.1, unnumbered.
Catalogue: qt-con-oriented-net-presentations-of-g-1-figures-3-5. -/
def IsGenusWithOneHole (g : ℕ) (S : LabeledSurface.{u} C) : Prop :=
  ConnectedSpace S ∧ Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = 1 ∧
    Nonempty (AlgebraicTopology.integralSingularHomology 1 S ≃+ (Fin (2 * g) → ℤ))

end LabeledSurface
