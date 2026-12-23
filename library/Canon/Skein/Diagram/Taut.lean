import Canon.Skein.Diagram.Curve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.Subpath

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D : CurveDiagram I S P)

/-- The component `c` as a continuous map `ℝ → S`: `φ` on a loop, `φ ∘ proj_{[0, 1]}` on an arc.
A device of the formalization, used to state the definitions below.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7.
Catalogue: qt-def-segment-turn-k-chain-associated-loop. -/
noncomputable def curve : Fin D.nA ⊕ Fin D.nL → C(ℝ, S)
  | .inl i => ⟨fun s ↦ D.path (.inl i) (projIcc 0 1 zero_le_one s),
      (D.contMDiffOn (.inl i)).continuousOn.comp_continuous
        (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
        fun s ↦ (projIcc 0 1 zero_le_one s).2⟩
  | .inr j => ⟨D.path (.inr j), continuousOn_univ.1 (D.contMDiffOn (.inr j)).continuousOn⟩

/-- `s` may end a (weak) segment of `c`: it lies over a crossing, or it is an end of an arc.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7.
Catalogue: qt-def-weak-segment-of-a-diagram. -/
def IsSegmentEnd (c : Fin D.nA ⊕ Fin D.nL) (s : ℝ) : Prop :=
  D.path c s ∈ D.cross ∨ c.isLeft ∧ (s = 0 ∨ s = 1)

/-- A weak segment: the immersed interval of `X` from `src` to `tgt` on the component `comp`,
ends over crossings or at arc ends; on a loop it may wrap more than once round.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7 (weak segment).
Catalogue: qt-def-weak-segment-of-a-diagram. -/
structure WeakSegment where
  /-- The component of `X` carrying the segment. -/
  comp : Fin D.nA ⊕ Fin D.nL
  /-- The parameter of its start. -/
  src : ℝ
  /-- The parameter of its end. -/
  tgt : ℝ
  src_mem : src ∈ dom comp
  tgt_mem : tgt ∈ dom comp
  src_ne_tgt : src ≠ tgt
  isSegmentEnd_src : D.IsSegmentEnd comp src
  isSegmentEnd_tgt : D.IsSegmentEnd comp tgt

variable {D}

/-- A segment: a weak segment that is an embedded subinterval of `X` (less than once round a loop).
On a loop `(src, tgt)` and `(src + n, tgt + n)`, `n : ℤ`, name the same printed segment,
so Lean segments are finer; a weak segment once round a loop (`|tgt - src| = 1`) is not a segment.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7.
Catalogue: qt-def-segment-turn-k-chain-associated-loop. -/
def WeakSegment.IsSegment (σ : D.WeakSegment) : Prop := σ.comp.isLeft ∨ |σ.tgt - σ.src| < 1

/-- Two weak segments are disjoint as subsets of `X` (parameters on a loop are taken mod `1`).
See more: Thurston, Positive basis for surface skein algebras, Definition 2.7.
Catalogue: qt-def-segment-turn-k-chain-associated-loop. -/
def WeakSegment.IsDisjoint (σ τ : D.WeakSegment) : Prop :=
  σ.comp ≠ τ.comp ∨ ∀ s ∈ uIcc σ.src σ.tgt, ∀ t ∈ uIcc τ.src τ.tgt, ∀ n : ℤ,
    (σ.comp.isLeft → n = 0) → s ≠ t + n

variable (D) in
/-- The parameter `s` of the component `c` and the parameter `s'` of `c'` are one point of `X`:
`c = c'`, and `s' - s` is an integer, `0` on an arc (a loop is `1`-periodic).
Catalogue: qt-def-weak-k-chain. -/
def SameStrandPt (c c' : Fin D.nA ⊕ Fin D.nL) (s s' : ℝ) : Prop :=
  c = c' ∧ ∃ n : ℤ, (c.isLeft → n = 0) ∧ s' = s + n

variable (D)

/-- `D` is simple: no crossings and no trivial components.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.8.
Catalogue: qt-def-taut-diagram-minimal-position. -/
def IsSimple : Prop := D.cross = ∅ ∧ ∀ c, ¬ D.IsTrivialComponent c

/-- `D` is taut: no trivial components, and no diagram homotopic to `D` has fewer crossings.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.8.
Catalogue: qt-def-taut-diagram-minimal-position. -/
def IsTaut : Prop :=
  (∀ D' : CurveDiagram I S P, D.Homotopic D' → D.cross.ncard ≤ D'.cross.ncard) ∧
    ∀ c, ¬ D.IsTrivialComponent c

/-- `D` is weakly positive: regularly isotopic to a taut diagram.
See more: Thurston, Positive basis for surface skein algebras, Definition 2.20.
Catalogue: qt-def-weakly-positive-and-strongly-positive-diagram. -/
def IsWeaklyPositive : Prop :=
  ∃ D' : CurveDiagram I S P, D'.IsTaut ∧
    (Quot.mk _ D : RegularIsotopyClass I S P) = Quot.mk _ D'

end CurveDiagram

/-- The holonomy in `π₁(X, x)` of a loop `L` at `y` joined to `x` by `δ`: the class of `δ L δ⁻¹`
(on a marked surface, `X = S \ P`).
See more: Thurston, Positive basis for surface skein algebras, §2 (holonomy).
Catalogue: qt-def-holonomy-2. -/
noncomputable def FundamentalGroup.holonomy {X : Type*} [TopologicalSpace X] {x y : X}
    (δ : Path x y) (L : Path y y) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.trans (L.trans δ.symm)))

/-- A basis `(xᵢ)` of a ring `A`, free over `ℤ`, is positive: `xᵢ xⱼ = Σₖ mᵏᵢⱼ xₖ`, all `mᵏᵢⱼ ≥ 0`.
See more: Thurston, Positive basis for surface skein algebras, Definition 1.2.
Catalogue: qt-def-positive-basis-nonnegative-structure-constants. -/
def Module.Basis.IsPositive {ι A : Type*} [Ring A] (b : Module.Basis ι ℤ A) : Prop :=
  ∀ i j k, 0 ≤ b.repr (b i * b j) k
