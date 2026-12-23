import Canon.Skein.Stated.Groupoid
import Canon.Surface.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

noncomputable section

open Set unitInterval CategoryTheory
open scoped Manifold MatrixGroups TensorProduct

namespace Matrix.SpecialLinearGroup

variable (k : Type*) [Field k]

def bruhatBigCell : Set SL(2, k) := {g | g 0 0 ≠ 0}

def bruhatSmallCell : Set SL(2, k) := {g | g 0 0 = 0}

end Matrix.SpecialLinearGroup

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))

def IsBoundaryHolonomy (a : S.FundamentalGroupoid) (γ : a ⟶ a) : Prop :=
  ∃ δ : Path (S.basepoint a) (S.basepoint a), pathClass δ = γ ∧
    range δ = connectedComponentIn (𝓝.boundary F) (S.basepoint a) ∧ InjOn δ (Iio 1) ∧
    ∃ t₀ : I, 0 < t₀ ∧ ∀ t, 0 < t → t < t₀ →
      δ t ∈ range (S.edge a) ∧ S.EdgeLT o a (δ t) (S.basepoint a)

def BoundaryHolonomy (a : S.FundamentalGroupoid) : Type _ :=
  {γ : a ⟶ a // S.IsBoundaryHolonomy o a γ}

variable {S o}

def momentMap {k : Type*} [Field k] {a : S.FundamentalGroupoid} (α : S.BoundaryHolonomy o a)
    (ρ : S.FundamentalGroupoid ⥤ SingleObj SL(2, k)) : SL(2, k) :=
  ρ.map α.1

variable (S o) in
def IsCornerHolonomy (a b : S.FundamentalGroupoid) (γ : a ⟶ b) : Prop :=
  ∃ (c : C(I, F)) (p : Path (S.basepoint a) (c 0)) (q : Path (c 1) (S.basepoint b)),
    IsCornerCurve o b a c ∧ (∀ t, p t ∈ range (S.edge a)) ∧ (∀ t, q t ∈ range (S.edge b)) ∧
      pathClass ((p.trans ⟨c, rfl, rfl⟩).trans q) = γ

variable (S o) in
def reducedRepresentationVariety (k : Type*) [Field k] :
    Set (S.FundamentalGroupoid ⥤ SingleObj SL(2, k)) :=
  {ρ | ∀ (a b : S.FundamentalGroupoid) (γ : a ⟶ b), S.IsCornerHolonomy o a b γ →
    ρ.map γ ∈ Matrix.SpecialLinearGroup.bruhatSmallCell k}

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
def IsSigmaZeroStar (g n : ℕ) : Prop :=
  haveI := S.compactSpace
  HasGenusBoundary 𝓝 F g (n + 1) ∧ Nat.card S.Edge = 2 ∧
    ∀ a b, S.basepoint b ∈ connectedComponentIn (𝓝.boundary F) (S.basepoint a)

end ArcMarkedSurface

/-- The marked surface `Σ(g, n)`, whose stated skein algebra is the quantum moduli algebra
`L_{g,n}`: a compact surface of genus `g` with `n + 1` boundary circles and exactly one boundary
edge. The circles without the edge are the inner punctures. The surface is orientable, but no
orientation is part of this condition, and the edge may run in either direction.
See more: karuo-korinman-semi-weight, §8.4, p. 44. -/
def ComplementaryLemmas.IsQuantumModuliSurface (S : ArcMarkedSurface 𝓝 F) (g n : ℕ) : Prop :=
  Surface.IsOfType F g (n + 1) 0 ∧ Nat.card S.Edge = 1

namespace Kauffman

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (ω : Rˣ)

/-- The Heisenberg double of quantum `SL₂`: the stated skein algebra of the torus with one hole and
one boundary edge, which is the quantum moduli algebra `L_{1,0}`. The fundamental group of this
surface is free on two loops, and the algebra has two matrices of generators, one for each loop; the
generators and their relations are not part of this definition.
The name is that of the Poisson structure on `SL₂ × SL₂` which this algebra deforms. Gunningham,
Jordan and Safronov call the algebra the elliptic double and find it inside the Heisenberg double of
the quantum group.
Karuo and Korinman print the torus with one hole and two boundary edges, `Σ(1, 0)*`
(`ArcMarkedSurface.IsSigmaZeroStar 1 0`), and give its algebra by two matrices of generators. The
groupoid of that surface has three generators, so the two do not agree; the surface taken here is
the one to which two matrices belong.
See more: gjs-finiteness-skein-modules, Introduction, pp. 2-3.
See more: karuo-korinman-semi-weight, §8.4, p. 45. -/
abbrev HeisenbergDouble (_h : ComplementaryLemmas.IsQuantumModuliSurface S 1 0) : Type _ :=
  StatedSkeinAlgebra S o R ω

end Kauffman
