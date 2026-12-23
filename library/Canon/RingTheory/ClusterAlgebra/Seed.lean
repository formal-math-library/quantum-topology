import Canon.RingTheory.ClusterAlgebra.Basic
import Canon.RingTheory.ClusterAlgebra.Geometric
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Card

noncomputable section

open MvPolynomial

/-- `B` is acyclic: its rows and columns can be simultaneously permuted so that every entry above
the diagonal is `≥ 0` and every entry below it is `≤ 0`. The permutation is a strict total order
`lt` on `I` (`i` comes before `j` when `lt i j`); for finite `I` these are exactly the simultaneous
permutations, and for every `I` the zero matrix is acyclic (every type carries a well-order).
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, p. 46, prose.
See more: Berenstein–Zelevinsky, Quantum cluster algebras, §7, unnumbered, following
[2, Definition 1.14].
See more: Muller, Skein and cluster algebras of marked surfaces, §8.6, unnumbered (definition
preceding Proposition 8.17).
Catalogue: qt-def-acyclic-quiver-cluster-algebra. -/
def Matrix.IsAcyclicByPermutation {I : Type*} (B : Matrix I I ℤ) : Prop :=
  ∃ lt : I → I → Prop, IsStrictTotalOrder I lt ∧ ∀ i j, lt i j → 0 ≤ B i j ∧ B j i ≤ 0

namespace SimpleGraph

variable {V : Type*}

/-- `G` has polynomial growth at `v`: the number of vertices at distance at most `n` from `v` is
bounded by a polynomial in `n`, `C (n + 1)^d`. An infinite ball violates every bound.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, §11, unnumbered,
prose.
Catalogue: qt-def-polynomial-growth. -/
def HasPolynomialGrowth (G : SimpleGraph V) (v : V) : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, {w | G.edist v w ≤ n}.encard ≤ ((C * (n + 1) ^ d : ℕ) : ℕ∞)

/-- `G` has exponential growth at `v`: the number of vertices at distance at most `n` from `v` is
at least `C cⁿ` for some constants `C > 0` and `c > 1`.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, §11, unnumbered,
prose.
Catalogue: qt-def-exponential-growth. -/
def HasExponentialGrowth (G : SimpleGraph V) (v : V) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, ((⌈C * c ^ n⌉₊ : ℕ) : ℕ∞) ≤ {w | G.edist v w ≤ n}.encard

end SimpleGraph

namespace ClusterAlgebra.ExchangePattern

section General

variable {P I : Type*} [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I]

/-- The set `X` of cluster variables: every entry `x_i(t)` of every cluster, `t ∈ 𝕋_n`.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 5.2.
Catalogue: qt-def-cluster-algebra-2. -/
def clusterVariables (M : ExchangePattern P I) : Set (AmbientField P I) :=
  ⋃ t, Set.range (M.cluster t)

/-- `t` and `t'` are `M`-equivalent: for a permutation `σ` of `I`, `x_i(t') = x_{σ(i)}(t)`, and for
the edges `t —σ(j)— t₁`, `t' —j— t'₁`: `M_j(t')(x(t')) = M_{σ(j)}(t)(x(t))` and
`M_j(t'₁)(x(t')) = M_{σ(j)}(t₁)(x(t))`. The pattern need not be normalized.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 7.1.
Catalogue: qt-def-m-equivalence-of-vertices-of-the-exchange-tree. -/
def Equivalent (M : ExchangePattern P I) (t t' : RegularTree I) : Prop :=
  ∃ σ : Equiv.Perm I, (∀ i, M.cluster t' i = M.cluster t (σ i)) ∧ ∀ j,
    aeval (M.cluster t') (M.mono t' j).toMvPolynomial =
        aeval (M.cluster t) (M.mono t (σ j)).toMvPolynomial ∧
      aeval (M.cluster t') (M.mono (t'.step j) j).toMvPolynomial =
        aeval (M.cluster t) (M.mono (t.step (σ j)) (σ j)).toMvPolynomial

/-- The vertices of `Γ_M`, the seeds up to relabelling: the `M`-equivalence classes of `𝕋_n`.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 7.4.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 5.4.
Catalogue: qt-def-exchange-graph-2. -/
abbrev SeedClass (M : ExchangePattern P I) : Type _ :=
  ExchangeGraphVertex (fun t t' : RegularTree I => ∃ i, t' = t.step i) M.Equivalent .root

/-- The exchange graph `Γ_M`: the `M`-equivalence classes, two joined by an edge when they have
adjacent representatives in `𝕋_n`.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 7.4.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 5.4.
Catalogue: qt-def-exchange-graph-2. -/
def exchangeGraph (M : ExchangePattern P I) : SimpleGraph M.SeedClass :=
  _root_.ClusterAlgebra.exchangeGraph _ _ _

/-- The vertex `[t]` of `Γ_M` of a vertex `t` of `𝕋_n`: its `M`-equivalence class. Every vertex of
`𝕋_n` is reached from `t₀`, reading its reduced word from the oldest letter.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 7.4.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 5.4.
Catalogue: qt-def-exchange-graph-2. -/
def seedClassMk (M : ExchangePattern P I) (t : RegularTree I) : M.SeedClass :=
  Quot.mk _ ⟨t, by
    obtain ⟨w, hw⟩ := t
    induction w with
    | nil => exact .refl
    | cons j w ih =>
      refine .tail (ih hw.tail) ⟨j, ?_⟩
      cases w with
      | nil => rfl
      | cons k w =>
        simp only [RegularTree.step, (List.isChain_cons_cons.1 hw).1.symm, ↓reduceDIte]
        rfl⟩

/-- The vertex of `Γ_M` of the initial seed: the class `[t₀]` of the root.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 7.4.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 5.4.
Catalogue: qt-def-exchange-graph-2. -/
def initialSeed (M : ExchangePattern P I) : M.SeedClass :=
  M.seedClassMk .root

/-- Two elements of `F` are compatible cluster variables: they lie in a common cluster `x(t)`.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, p. 19, prose,
unnumbered (before Conjecture 5.5).
Catalogue: qt-def-compatibility-cluster-variables. -/
def Compatible (M : ExchangePattern P I) (y z : AmbientField P I) : Prop :=
  ∃ t, y ∈ Set.range (M.cluster t) ∧ z ∈ Set.range (M.cluster t)

/-- The cluster complex: the simplicial complex on the cluster variables whose faces are the
nonempty finite subsets of a cluster, so that its maximal simplices are the clusters.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 5.4.
Catalogue: qt-def-cluster-complex-2. -/
def clusterComplex (M : ExchangePattern P I) : AbstractSimplicialComplex M.clusterVariables where
  faces := {s | s.Nonempty ∧ ∃ t, ∀ y ∈ s, (y : AmbientField P I) ∈ Set.range (M.cluster t)}
  isRelLowerSet_faces := fun _ ⟨hs, t, ht⟩ =>
    ⟨hs, fun _ hb hbn => ⟨hbn, t, fun y hy => ht y (hb hy)⟩⟩
  singleton_mem y := by
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 y.2
    exact ⟨Finset.singleton_nonempty _, t, fun z hz => by rw [Finset.mem_singleton.1 hz]; exact ht⟩

/-- `𝒜(S)` has polynomial growth: the seeds reached from the initial seed by at most `n`
mutations are at most polynomially many in `n` (balls of `Γ_M` about the initial seed).
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, §11, unnumbered,
prose.
Catalogue: qt-def-polynomial-growth. -/
def HasPolynomialGrowth (M : ExchangePattern P I) : Prop :=
  M.exchangeGraph.HasPolynomialGrowth M.initialSeed

/-- `𝒜(S)` has exponential growth: the seeds reached from the initial seed by at most `n`
mutations are at least `C cⁿ` in number, for some `C > 0` and `c > 1`.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, §11, unnumbered,
prose.
Catalogue: qt-def-exponential-growth. -/
def HasExponentialGrowth (M : ExchangePattern P I) : Prop :=
  M.exchangeGraph.HasExponentialGrowth M.initialSeed

end General

variable {P I : Type*} [CoefficientSemifield P] [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I]

/-- The normalized cluster algebra `𝒜(S)` of the mutation class `S` carried by a normalized
pattern `M` with skew-symmetrizable `B(t₀)`, over a subring with unit `R ⊆ ℤP` containing every
`p_j(t)` (the `p_x^±` of every seed of `S`): the subring of the ambient field `F` generated by
`R` and the set `X` of cluster variables. It is FZ's `𝒜_R(M)`, `M.clusterAlgebra R hR`, stated
only for normalized `M` with skew-symmetrizable `B(t₀)`.
See more: Fomin–Shapiro–Thurston, Cluster algebras and triangulated surfaces I, Definition 5.2.
Catalogue: qt-def-cluster-algebra-2. -/
def normalizedClusterAlgebra (M : ExchangePattern P I) (_hM : M.IsNormalized)
    (_hB : (M.exchangeMatrix .root).IsSkewSymmetrizable) (R : Subring (MonoidAlgebra ℤ P))
    (hR : ∀ t j, MonoidAlgebra.of ℤ P (M.mono t j).coeff ∈ R) : Subring (AmbientField P I) :=
  M.clusterAlgebra R hR

end ClusterAlgebra.ExchangePattern
