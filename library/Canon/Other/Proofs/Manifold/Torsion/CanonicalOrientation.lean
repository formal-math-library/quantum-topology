import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ClopenPart
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RationalCoefficients
import Canon.Other.Proofs.Manifold.FundamentalCycle
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The canonical homology orientation of a closed oriented 3-manifold

The orientation of a closed 3-manifold orients its total real homology: classes of points, one in
each component, a basis of the first homology, the dual basis of the second, and the fundamental
classes of the components form a basis whose orientation does not depend on the choices.

## Main definitions

* `capOne`: the cap product of a 1-cochain with chains.
* `IsCanonicalHomologyOrientation`: the canonical homology orientation.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The cap product of an integral 1-cochain with a chain: the value on the first edge of a
simplex times the face opposite the first vertex. -/
def capOne (f : SingularSimplex X 1 → ℤ) (n : ℕ) :
    singularChains X (n + 1) →+ singularChains X n :=
  evalChain fun σ =>
    f (σ.comp ⟨stdSimplex.map (Fin.castLE (show 1 + 1 ≤ n + 1 + 1 by omega)),
      stdSimplex.continuous_map _⟩) • (σ.face 0).toChain

/-- The integral chain `c` is a cycle whose class in the total real homology is `v`. -/
def IsRealClassOf (c : Σ n, singularChains X n) (v : TotalRealHomology X) : Prop :=
  ∃ z : (singularChainsOver ℝ X).cycles c.1,
    ((singularChainsOver ℝ X).iCycles c.1).hom z = coeffChain ℝ c.1 c.2 ∧
      v = DirectSum.of
        (fun n => (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
          (ModuleCat.of ℝ ℝ)).obj (TopCat.of X) : Type))
        c.1 (((singularChainsOver ℝ X).homologyπ c.1).hom z)

/-- The integral 1-cocycles `f j` are dual to the chains `h i`: `f j` is `1` on `h j` and `0` on
the other `h i`. -/
def IsDualCocycles {b : ℕ} (h : Fin b → singularChains X 1)
    (f : Fin b → SingularSimplex X 1 → ℤ) : Prop :=
  (∀ j w, evalChain (f j) (singularBoundary X 1 w) = 0) ∧
    ∀ i j, evalChain (f j) (h i) = if i = j then 1 else 0

/-- The points `p k`, the loops `h i`, their duals `f i ⌢ c` and the parts of `c` in the components
of the points, listed by increasing degree. -/
def dualCycleList {m : ℕ} (p : Fin m → X) (c : singularChains X 3) {b : ℕ}
    (h : Fin b → singularChains X 1) (f : Fin b → SingularSimplex X 1 → ℤ) :
    Fin (m + b + b + m) → Σ n, singularChains X n :=
  Fin.append
    (Fin.append (Fin.append (fun k => ⟨0, Hurewicz.pointChain (p k)⟩) fun i => ⟨1, h i⟩)
      fun i => ⟨2, capOne (f i) 2 c⟩)
    fun k => ⟨3, chainPart (connectedComponent (p k)) 3 c⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The homology orientation of a closed 3-manifold that its orientation determines: that of the
basis formed by the classes of points `p k`, one in each component, classes `h i` forming a basis
of the first real homology, the classes of the surfaces dual to them for the intersection pairing,
and the fundamental classes of the components of the `p k`.


-/
def IsCanonicalHomologyOrientation (o : ManifoldOrientation (𝓡 3) M)
    (η : HomologyOrientation M) : Prop :=
  ∃ (m : ℕ) (p : Fin m → M) (c : singularChains M 3) (b : ℕ) (h : Fin b → singularChains M 1)
    (f : Fin b → SingularSimplex M 1 → ℤ)
    (hN : m + b + b + m = Module.finrank ℝ (TotalRealHomology M))
    (B : Module.Basis (Fin (Module.finrank ℝ (TotalRealHomology M))) ℝ (TotalRealHomology M)),
    Function.Bijective (fun k => ConnectedComponents.mk (p k)) ∧ IsFundamentalCycle o c ∧
      IsDualCocycles h f ∧ B.orientation = η ∧
      ∀ i, IsRealClassOf (dualCycleList p c h f i) (B (finCongr hN i))

end Canon

end
