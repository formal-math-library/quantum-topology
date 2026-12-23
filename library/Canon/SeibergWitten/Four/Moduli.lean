/-
The moduli space of Seiberg-Witten solutions on a four-manifold and its smooth structure.
-/
import Canon.SeibergWitten.Four.Gauge
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# The Seiberg-Witten moduli space in dimension four

The configurations carry the `C^∞` topology, the moduli space of a perturbation is the space of
solutions modulo gauge with the quotient topology, and its irreducible part is the image of the
irreducible solutions.  A smooth structure on the irreducible part is the moduli structure when
it has smooth local lifts to solutions and every smooth family of irreducible solutions maps
smoothly to it; there is at most one such structure.

## Main definitions

* `Manifold.SpincStructureFour.Configuration.smoothTopology S`: the `C^∞` topology.
* `Manifold.SpincStructureFour.moduliSpace S η`: the solutions modulo gauge.
* `Manifold.SpincStructureFour.irreducibleModuliSpace S η`: its irreducible part.
* `Manifold.SpincStructureFour.IsSmoothFamily J c W`: a smooth family of configurations.
* `Manifold.SpincStructureFour.IsSmoothModuliStructure S η d`: a charted space structure on the
  irreducible part is its smooth structure.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M}

/-- The part of the image of the chart at `x₀` over the domain of the frame `i`. -/
def chartDomain (S : SpincStructureFour g o) (i : S.Index) (x₀ : M) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  (extChartAt (𝓡 4) x₀).target ∩ (extChartAt (𝓡 4) x₀).symm ⁻¹' S.baseSet i

/-- The **`C^∞` topology** on configurations: the coarsest topology for which, for every frame
`i`, every preferred chart and every order `j`, the `j`-th derivatives of the connection form of
the frame and of the coordinates of the spinor in it, read in the chart over the domain of the
frame, depend continuously on the configuration for uniform convergence on compact sets.

See more: standard notion (C^∞ topology on smooth connections and sections, uniform convergence of all derivatives on compact sets)
Convention: on a closed manifold it is the Fréchet topology; what connection forms do outside their open sets does not count, so configurations differing only there cannot be told apart. -/
instance Configuration.smoothTopology {S : SpincStructureFour g o} :
    TopologicalSpace (Configuration S) :=
  ⨅ (i : S.Index) (x₀ : M) (j : ℕ),
    TopologicalSpace.induced
      (fun c : Configuration S =>
        (UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ S.chartDomain i x₀}
          (iteratedFDerivWithin ℝ j (formInChartB (𝓡 4) x₀ (c.connection.form i))
            (S.chartDomain i x₀)),
        UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ S.chartDomain i x₀}
          (iteratedFDerivWithin ℝ j
            (fun z => S.plusCoord i c.spinor.1 ((extChartAt (𝓡 4) x₀).symm z))
            (S.chartDomain i x₀))))
      inferInstance

variable (S : SpincStructureFour g o)

/-- The **Seiberg-Witten moduli space** of the perturbation `η`: the solutions of the perturbed
equations modulo gauge equivalence, with the quotient of the `C^∞` topology.

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (Becker, On the Riemannian geometry of Seiberg-Witten moduli spaces, arXiv:0709.2084,
§2: the moduli space of solutions modulo gauge; Salamon, Spin Geometry and Seiberg-Witten
Invariants, 7.2)
Convention: smooth solutions modulo smooth gauge transformations, which for smooth `η` give the same space as the Sobolev completions; the quotient is by the relation of gauge equivalence, an equivalence relation. -/
abbrev moduliSpace (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) : Type :=
  TopCat.of (Quot fun a b : {c : Configuration S // c.IsMonopole η} =>
    Configuration.GaugeEquivalent a.1 b.1)

/-- The point of the moduli space given by a solution. -/
def moduliMk (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)
    (c : {c : Configuration S // c.IsMonopole η}) : S.moduliSpace η :=
  Quot.mk _ c

/-- The **irreducible part** of the Seiberg-Witten moduli space of `η`: the gauge classes of the
solutions whose spinor is not identically zero.

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (Salamon, Spin Geometry and Seiberg-Witten Invariants, §7.2 (before Theorem 7.16):
the moduli space of irreducible solutions)
Convention: a subset of the moduli space, with the subspace topology. -/
def irreducibleModuliSpace (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    Set (S.moduliSpace η) :=
  S.moduliMk η '' {c | c.1.IsIrreducible}

variable {S}

/-- The configurations `c p`, for `p` in the subset `W` of a manifold `P`, form a **smooth
family**: in every frame and chart the connection forms and the coordinates of the spinors are
jointly smooth in `p` and in the point of `X`.

See more: standard notion (smooth family of connections and sections)
Convention: smoothness is asked on `W` times the domain of each frame; what connection forms do outside their open sets does not count. -/
def IsSmoothFamily {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
    [TopologicalSpace H] (J : ModelWithCorners ℝ F H) {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] (c : P → Configuration S) (W : Set P) : Prop :=
  (∀ i x₀, ContMDiffOn (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) ∞
      (fun p : P × EuclideanSpace ℝ (Fin 4) =>
        formInChartB (𝓡 4) x₀ ((c p.1).connection.form i) p.2)
      (W ×ˢ S.chartDomain i x₀)) ∧
    ∀ i, ContMDiffOn (J.prod (𝓡 4)) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun p : P × M => S.plusCoord i (c p.1).spinor.1 p.2) (W ×ˢ S.baseSet i)

variable (S)

/-- A charted space structure of dimension `d` on `T`, whose points are represented by elements of
`C`, is the one defined by smooth families: its changes of charts are smooth, near every point it
has a family of representatives in the sense of `isFamily`, and every map into `T` which has a
representing family in the sense of `isEuclideanFamily` on an open subset of some `ℝᵏ` is smooth
there. -/
def IsSmoothStructureOfFamilies {C T : Type*} [TopologicalSpace T] (d : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) T] (represents : C → T → Prop)
    (isFamily : (T → C) → Set T → Prop)
    (isEuclideanFamily : ∀ k : ℕ,
      (EuclideanSpace ℝ (Fin k) → C) → Set (EuclideanSpace ℝ (Fin k)) → Prop) : Prop :=
  IsManifold (𝓡 d) ∞ T ∧ (∀ q : T, ∃ (W : Set T) (s : T → C),
      IsOpen W ∧ q ∈ W ∧ isFamily s W ∧ ∀ p ∈ W, represents (s p) p) ∧
    ∀ (k : ℕ) (V : Set (EuclideanSpace ℝ (Fin k))) (c : EuclideanSpace ℝ (Fin k) → C)
      (f : EuclideanSpace ℝ (Fin k) → T),
      IsOpen V → isEuclideanFamily k c V → (∀ p ∈ V, represents (c p) (f p)) →
        ContMDiffOn (𝓡 k) (𝓡 d) ∞ f V

/-- The configuration is a solution whose gauge class is the point `q` of the irreducible moduli
space. -/
def RepresentsClass (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration S)
    (q : S.irreducibleModuliSpace η) : Prop :=
  ∃ h : c.IsMonopole η, S.moduliMk η ⟨c, h⟩ = q.1

/-- The charted space structure on the irreducible moduli space of `η` is its **smooth
structure** as a manifold of dimension `d`: its changes of charts are smooth, near every class
there is a smooth family of solutions lifting the classes, and the map to the moduli space of
every smooth family of irreducible solutions, parametrised by an open subset of some `ℝᵏ`, is
smooth.  These two
properties determine the smooth structure.

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (Salamon, Spin Geometry and Seiberg-Witten Invariants, Theorem 7.16: the smooth
structure of the irreducible moduli space at regular perturbations; smooth local lifts and smooth
families)
Convention: the structure is characterised by smooth families and local lifts rather than by a gauge slice; that one exists is a claim of the theorem which uses it. -/
def IsSmoothModuliStructure (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) (d : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) (S.irreducibleModuliSpace η)] : Prop :=
  IsSmoothStructureOfFamilies d (S.RepresentsClass η)
    (fun s W => IsSmoothFamily (𝓡 d) s W) (fun k c V => IsSmoothFamily (𝓡 k) c V)

end Manifold.SpincStructureFour
