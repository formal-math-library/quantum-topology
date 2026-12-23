import Canon.Topology.CWComplex.Classical.CellularApproximation
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.GroupTheory.Finiteness

universe u

open Set Topology CategoryTheory AlgebraicTopology

/-- A based space `(X, x₀)` is *`n`-connected* if `πᵢ(X, x₀) = 0` for `0 ≤ i ≤ n`. For `n = 0`
this is path-connectedness, and for `n = 1` it is simple connectedness.
See more: May, A Concise Course in Algebraic Topology, Ch. 10 §4, Definition.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.68.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §53.1, Definition before Theorem 53.5.
See more: May, A concise course in algebraic topology, Definition, §9.4, unnumbered (p. 76).
Catalogue: ht-def-n-connected. -/
def IsNConnectedAt (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) : Prop :=
  ∀ i ≤ n, Subsingleton (π_ i X x)

/-- A space `X` is *`n`-connected* if `(X, x₀)` is `n`-connected for some basepoint `x₀`
(equivalently for all, since `n`-connected spaces are path-connected); the empty space is not.
See more: May, A Concise Course in Algebraic Topology, Ch. 10 §4, Definition.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.68.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §53.1, Definition before Theorem 53.5.
See more: May, A concise course in algebraic topology, Definition, §9.4, unnumbered (p. 76).
Catalogue: ht-def-n-connected. -/
def IsNConnected (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ x : X, IsNConnectedAt n X x

/-- A space `X` satisfies `IsPiFinite` if its homotopy groups are finite in number and all
finitely generated. That is, `π₀(X)` is finite, and for some `N`, at every basepoint `x`,
`πᵢ(X, x)` is finitely generated for `i ≥ 1` and trivial for `i > N`.
Original citation: May, Ponto, More Concise Algebraic Topology, §13.6.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-finite-and-h-finite-spaces. -/
def IsPiFinite (X : Type u) [TopologicalSpace X] : Prop :=
  Finite (ZerothHomotopy X) ∧
    ∃ N : ℕ, ∀ (x : X) (i : ℕ), Group.FG (π_ (i + 1) X x) ∧ (N ≤ i → Subsingleton (π_ (i + 1) X x))

/-- A space `X` satisfies `IsHFinite` if it has only finitely many nonzero integral singular
homology groups `Hᵢ(X; ℤ)`, all of them finitely generated. That is, for some `N`, each `Hᵢ` is
finitely generated and vanishes for `i ≥ N`.
Original citation: May, Ponto, More Concise Algebraic Topology, §13.6.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-finite-and-h-finite-spaces. -/
def IsHFinite (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ N : ℕ, ∀ i : ℕ,
    let H := ((singularHomologyFunctor (ModuleCat.{u} ℤ) i).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)
    Module.Finite ℤ H ∧ (N ≤ i → Subsingleton H)

namespace Topology

/-- A *tower of `n`-connected CW models* of a pair `(X, A)`, `A` a CW complex: for every `n` an
`n`-connected CW model `fₙ : (Zₙ, A) → (X, A)` (a relative CW complex `(Zₙ, A)`, an `n`-connected
pair, with `fₙ|A` the inclusion and `fₙ* : πᵢ(Zₙ, z) → πᵢ(X, fₙ z)` bijective for `i > n` and
injective for `i = n` at every `z`), and maps `pₙ : Zₙ₊₁ → Zₙ` with `pₙ|A = id` and
`fₙ ∘ pₙ ≃ fₙ₊₁` rel `A`, the tower `⋯ → Zₙ → Zₙ₋₁ → ⋯ → Z₀` over `X`.
Original citation: Hatcher, Algebraic Topology, §4.1.
See more: Maxim, Lecture Notes on Homotopy Theory and Applications, Definition 1.8.1, Remark 1.8.10.
Catalogue: ht-con-tower-of-n-connected-cw-models. -/
structure NConnectedCWModelTower {X : Type u} [TopologicalSpace X] (A : Set X) [CWSpace A] where
  /-- The model `Zₙ`. -/
  space : ℕ → Type u
  /-- The topology of `Zₙ`. -/
  [topologicalSpace : ∀ n, TopologicalSpace (space n)]
  /-- `Zₙ` is Hausdorff, as a CW complex. -/
  [t2Space : ∀ n, T2Space (space n)]
  /-- The inclusion `ιₙ : A → Zₙ`. -/
  incl : ∀ n, C(A, space n)
  /-- `ιₙ` is a closed embedding. -/
  isClosedEmbedding_incl : ∀ n, IsClosedEmbedding (incl n)
  /-- `Zₙ` is obtained from `A` by attaching cells, so `(Zₙ, A)` is a CW pair. -/
  relCWComplex : ∀ n, RelCWComplex (univ : Set (space n)) (range (incl n))
  /-- The model map `fₙ : Zₙ → X`. -/
  map : ∀ n, C(space n, X)
  /-- `fₙ` restricts to the inclusion `A ⊆ X`. -/
  map_comp_incl : ∀ n, (map n).comp (incl n) = ⟨Subtype.val, continuous_subtype_val⟩
  /-- `(Zₙ, A)` is an `n`-connected pair. -/
  isNConnectedPair : ∀ n, IsNConnectedPair n (range (incl n))
  /-- `fₙ* : πᵢ(Zₙ, z) → πᵢ(X, fₙ z)` is injective for `i ≥ n` and surjective for `i > n`. -/
  homotopyGroup_map : ∀ (n : ℕ) (z : space n) (i : ℕ), n ≤ i →
    let φ : π_ i (space n) z → π_ i X (map n z) :=
      Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin i) z)
        (s₂ := GenLoop.Homotopic.setoid (Fin i) (map n z))
        (fun p => (⟨(map n).comp p.1, fun t ht => congrArg (map n) (p.2 t ht)⟩ :
          GenLoop (Fin i) X (map n z)))
        (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap (map n)⟩)
    Function.Injective φ ∧ (n < i → Function.Surjective φ)
  /-- The tower map `pₙ : Zₙ₊₁ → Zₙ`. -/
  proj : ∀ n, C(space (n + 1), space n)
  /-- `pₙ` is the identity on `A`. -/
  proj_comp_incl : ∀ n, (proj n).comp (incl (n + 1)) = incl n
  /-- The triangle `fₙ ∘ pₙ ≃ fₙ₊₁` commutes up to homotopy rel `A`. -/
  homotopicRel : ∀ n, ((map n).comp (proj n)).HomotopicRel (map (n + 1)) (range (incl (n + 1)))

attribute [instance] NConnectedCWModelTower.topologicalSpace NConnectedCWModelTower.t2Space

end Topology
