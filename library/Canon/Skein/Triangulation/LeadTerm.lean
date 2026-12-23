import Canon.Skein.QuantumTrace.Basic
import Canon.Skein.Stated.Reduced
import Canon.Skein.Torus.Basic
import Canon.Skein.Triangulation.Realization
import Canon.Topology.Covering.Deck

noncomputable section

open unitInterval Set SurfaceFramedLink
open scoped Manifold

variable {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
variable {S : Type*} [TopologicalSpace S] [ChartedSpace K S]
variable {V' K' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
variable [TopologicalSpace K'] {J' : ModelWithCorners ℝ V' K'}
variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace K' S']
variable {Y : Type*} [TopologicalSpace Y]
variable (B : Type*) [CommRing B] {N : ℕ}

namespace CombinatorialTriangulation

variable (τ : CombinatorialTriangulation)

def lexKey (e : τ.Edge ≃ Fin N) (a : WithBot τ.balancedMaps) : WithBot (Lex (Fin N → ℤ)) :=
  a.map fun g => toLex (g.1 ∘ e.symm)

open scoped Classical in
def lexValuation (w : Bˣ) (e : τ.Edge ≃ Fin N)
    (x : τ.BalancedChekhovFock B w) : WithBot τ.balancedMaps :=
  let dominates := fun u =>
    x ∈ Submodule.span B (τ.balancedMonomial B w '' {g | τ.lexKey e g ≤ τ.lexKey e u})
  if h : ∃ u, dominates u ∧ ∀ v, dominates v → τ.lexKey e u ≤ τ.lexKey e v then
    h.choose
  else
    ⊥

def lowerOrderTerms (w : Bˣ) (a : τ.balancedMaps) : Submodule B (τ.BalancedChekhovFock B w) :=
  Submodule.span B (τ.balancedMonomial B w '' {g | g.1 < a.1})

variable {τ}

def IdealRealization.diagramKey
    (ρ : τ.IdealRealization S) (e : τ.Edge ≃ Fin N)
    (ℓ : FramedLinkClass (S × Ioo (-1 : ℝ) 1)) : Lex (Fin N → ℕ) :=
  toLex fun j =>
    (⨅ L : {L // IsSimpleDiagram L ∧ Quot.mk _ L = ℓ},
      geometricIntersection (ρ.edge (e.symm j)) (⋃ s, range (core L.1 s))).toNat

end CombinatorialTriangulation

open CombinatorialTriangulation

namespace Kauffman

def SkeinAlgebra.leadTerm {τ : CombinatorialTriangulation}
    [FiniteDimensional ℝ V] [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) S]
    [SecondCountableTopology S] [Fact (Module.finrank ℝ V = 2)]
    (or : ManifoldOrientation (J.prod 𝓘(ℝ, ℝ)) (S × Ioo (-1 : ℝ) 1))
    (q : Bˣ) (ρ : τ.IdealRealization S) (e : τ.Edge ≃ Fin N)
    (β : Module.Basis (simpleDiagrams S) B (SkeinAlgebra S or B q))
    (_hβ : ∀ d, β d = SkeinAlgebra.of S or B q d.1.out)
    (y : SkeinAlgebra S or B q) : SkeinAlgebra S or B q :=
  Finsupp.linearCombination B β
    (Finsupp.leadingTerm (fun s => ρ.diagramKey e s.1) (β.repr y))

end Kauffman
