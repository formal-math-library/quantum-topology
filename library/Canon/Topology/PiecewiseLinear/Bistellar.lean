import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι]

/-- The *stellar subdivision* of `K` at `σ` with new vertex `a`: the faces of `K` not containing
`σ`, together with the cone from `a` on the faces `t` with `σ ∪ t ∈ K` and `σ ⊄ t`; that is,
the open star of `σ` is replaced by the join `a * ∂σ * lk σ`. It is meant for
`σ ∈ K` and `a` a new vertex, as recorded in `IsStellarSubdivision`.
See more: Barrett–Westbury, Invariants of piecewise-linear 3-manifolds, Definition 4.3.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §3.2, p. 60,
prose.
Catalogue: qt-def-stellar-subdivision. -/
def stellarSubdivision (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) (a : ι) :
    PreAbstractSimplicialComplex ι where
  faces := {t | t ∈ K.faces ∧ ¬σ ⊆ t} ∪ insert a '' {t | σ ∪ t ∈ K.faces ∧ ¬σ ⊆ t}
  isRelLowerSet_faces := by
    rintro s (⟨hs, hσ⟩ | ⟨t, ⟨ht, hσ⟩, rfl⟩)
    · exact ⟨(K.isRelLowerSet_faces hs).1, fun u hu hne =>
        Or.inl ⟨(K.isRelLowerSet_faces hs).2 hu hne, fun h => hσ (h.trans hu)⟩⟩
    · refine ⟨Finset.insert_nonempty _ _, fun u hu hne => ?_⟩
      have hσne : σ.Nonempty :=
        Finset.nonempty_iff_ne_empty.2 fun h => hσ (h ▸ Finset.empty_subset _)
      have hut : u.erase a ⊆ t := Finset.subset_insert_iff.1 hu
      by_cases ha : a ∈ u
      · refine Or.inr ⟨u.erase a, ⟨(K.isRelLowerSet_faces ht).2
          (Finset.union_subset_union_right hut) (hσne.mono Finset.subset_union_left),
          fun h => hσ (h.trans hut)⟩, Finset.insert_erase ha⟩
      · rw [Finset.erase_eq_of_notMem ha] at hut
        exact Or.inl ⟨(K.isRelLowerSet_faces ht).2 (hut.trans Finset.subset_union_right) hne,
          fun h => hσ (h.trans hut)⟩

/-- `L` is a *stellar subdivision* of `K`: `L = K.stellarSubdivision σ a` for a face `σ` of `K` and
a vertex `a` lying in no face of `K`.
See more: Barrett–Westbury, Invariants of piecewise-linear 3-manifolds, Definition 4.3.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §3.2, p. 60,
prose.
Catalogue: qt-def-stellar-subdivision. -/
def IsStellarSubdivision (K L : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ σ ∈ K.faces, ∃ a, (∀ t ∈ K.faces, a ∉ t) ∧ L = K.stellarSubdivision σ a

/-- *Stellar equivalence*: `K` is finite and there is a finite zigzag `K = X₀, X₁, …, Xₙ = L` in
which each consecutive pair is related by a stellar subdivision in one direction or the other
(every `Xᵢ` is then finite). The vertex type is infinite, as the source's supply of new vertices
is: over a finite `ι` a complex using every vertex has no subdivision, and the relation would
separate isomorphic complexes.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, section 3.2,
unnumbered (p. 60, prose).
Catalogue: qt-def-stellar-equivalence. -/
def StellarEquivalent [Infinite ι] (K L : PreAbstractSimplicialComplex ι) : Prop :=
  K.faces.Finite ∧
    Relation.ReflTransGen (fun X Y => IsStellarSubdivision X Y ∨ IsStellarSubdivision Y X) K L

/-- The *bistellar flip* of `K` along `(A, B)`: the faces of `K` not containing `A`, together with
the faces of `∂A * B̄` (nonempty `t ⊆ A ∪ B` with `A ⊄ t`). It is a Pachner move when
`IsBistellarPair K A B`, where it glues in the other side `∂A * B` of `∂(A * B)` in place of
`A * ∂B`.
See more: Carqueville–Runkel–Schaumann, Orbifolds of n-dimensional defect TQFTs, §3.1, unnumbered,
eq. (3.8).
See more: Barrett–Westbury, Invariants of piecewise-linear 3-manifolds, Definition 4.6.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §3.2, prose
(before Theorem 3.2.2).
Catalogue: qt-def-elementary-move-bistellar-move. -/
def bistellarFlip (K : PreAbstractSimplicialComplex ι) (A B : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {t | t ∈ K.faces ∧ ¬A ⊆ t} ∪ {t | t.Nonempty ∧ t ⊆ A ∪ B ∧ ¬A ⊆ t}
  isRelLowerSet_faces := by
    rintro s (⟨hs, hA⟩ | ⟨hne, hs, hA⟩)
    · exact ⟨(K.isRelLowerSet_faces hs).1, fun u hu hne =>
        Or.inl ⟨(K.isRelLowerSet_faces hs).2 hu hne, fun h => hA (h.trans hu)⟩⟩
    · exact ⟨hne, fun u hu hne => Or.inr ⟨hne, hu.trans hs, fun h => hA (h.trans hu)⟩⟩

/-- `(A, B)` *supports a bistellar move* in `K`: `A` is a face, `B` is nonempty, disjoint from `A`
and not a face, and `lk A = ∂B` (a nonempty `t` disjoint from `A` has `A ∪ t ∈ K` iff
`t ⊊ B`); so `K` contains `A * ∂B` as the closed star of `A`.
See more: Carqueville–Runkel–Schaumann, Orbifolds of n-dimensional defect TQFTs, §3.1, unnumbered,
eq. (3.8).
See more: Barrett–Westbury, Invariants of piecewise-linear 3-manifolds, Definition 4.6.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §3.2, prose
(before Theorem 3.2.2).
Catalogue: qt-def-elementary-move-bistellar-move. -/
def IsBistellarPair (K : PreAbstractSimplicialComplex ι) (A B : Finset ι) : Prop :=
  A ∈ K.faces ∧ B.Nonempty ∧ Disjoint A B ∧ B ∉ K.faces ∧
    ∀ t : Finset ι, t.Nonempty → Disjoint A t → (A ∪ t ∈ K.faces ↔ t ⊂ B)

/-- `L` is obtained from `K` by a *bistellar (Pachner) move*: `L = K.bistellarFlip A B` for a pair
`(A, B)` supporting a bistellar move in `K`.
See more: Carqueville–Runkel–Schaumann, Orbifolds of n-dimensional defect TQFTs, §3.1, unnumbered,
eq. (3.8).
See more: Barrett–Westbury, Invariants of piecewise-linear 3-manifolds, Definition 4.6.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §3.2, prose
(before Theorem 3.2.2).
Catalogue: qt-def-elementary-move-bistellar-move. -/
def IsBistellarMove (K L : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ A B, K.IsBistellarPair A B ∧ L = K.bistellarFlip A B

/-- `L` is obtained from `K` by the *model bistellar move* `(n, β)`: a copy `φ` of the vertices
`Fin (n + 2)` of `Δⁿ⁺¹` in `K` replaces the facets `I` of `∂Δⁿ⁺¹` omitting a vertex of `β` (the
closed star of `φ(βᶜ)`) by the complementary facets `J`; a `(|β|, n + 2 - |β|)`-move.
See more: Carqueville–Runkel–Schaumann, Orbifolds of n-dimensional defect TQFTs, §3.1, unnumbered,
eq. (3.8).
See more: Barrett–Westbury, Invariants of piecewise-linear 3-manifolds, Definition 4.6.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §3.2, prose
(before Theorem 3.2.2).
Catalogue: qt-def-elementary-move-bistellar-move. -/
def IsStdBistellarMove (n : ℕ) (β : Finset (Fin (n + 2))) (K L : PreAbstractSimplicialComplex ι) :
    Prop :=
  ∃ φ : Fin (n + 2) ↪ ι, K.IsBistellarPair (βᶜ.map φ) (β.map φ) ∧
    L = K.bistellarFlip (βᶜ.map φ) (β.map φ)

/-- The *(1,5)-bistellar move*: on `∂Δ⁵` with ordered vertices `0, …, 5`, the 4-simplex
`I₄ = {⟨01235⟩}` is replaced by `J₄ = {⟨01234⟩, ⟨01245⟩, ⟨01345⟩, ⟨02345⟩, ⟨12345⟩}`, i.e. the
stellar subdivision of `⟨01235⟩` at the new vertex `4`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §4.3.2,
Figure 10.
Catalogue: qt-def-the-1-5-bistellar-move. -/
def IsBistellarMove₁₅ (K L : PreAbstractSimplicialComplex ι) : Prop :=
  IsStdBistellarMove 4 {4} K L

/-- The *(2,4)-bistellar move*: on `∂Δ⁵` with ordered vertices `0, …, 5`, `I₄ = {⟨01235⟩, ⟨01345⟩}`
is replaced by `J₄ = {⟨01234⟩, ⟨01245⟩, ⟨02345⟩, ⟨12345⟩}`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §4.3.2,
Figure 9.
Catalogue: qt-def-the-2-4-bistellar-move. -/
def IsBistellarMove₂₄ (K L : PreAbstractSimplicialComplex ι) : Prop :=
  IsStdBistellarMove 4 {2, 4} K L

/-- The *(3,3)-bistellar move*: on `∂Δ⁵` with ordered vertices `0, …, 5`,
`I₄ = {⟨01235⟩, ⟨01345⟩, ⟨12345⟩}` is replaced by `J₄ = {⟨01234⟩, ⟨01245⟩, ⟨02345⟩}`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §4.3.2,
Figure 8.
Catalogue: qt-def-the-3-3-bistellar-move. -/
def IsBistellarMove₃₃ (K L : PreAbstractSimplicialComplex ι) : Prop :=
  IsStdBistellarMove 4 {0, 2, 4} K L

/-- *Bistellar equivalence*: `K` is finite and `L` is obtained from `K` by a finite series of
bistellar moves and simplicial isomorphisms, the latter being injective relabellings `X.map e` by a
permutation `e` of `ι` (every isomorphism of finite complexes on `ι` extends to one). The source's
moves remove and glue in subcomplexes up to isomorphism, so the chain is taken up to relabelling;
the vertex type is infinite, so that moves can draw new vertices. Inverse moves are moves and
inverse relabellings are relabellings, so the relation is symmetric.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §3.2, prose
(before Theorem 3.2.2).
Catalogue: qt-def-bistellar-equivalence. -/
def BistellarEquivalent [Infinite ι] (K L : PreAbstractSimplicialComplex ι) : Prop :=
  K.faces.Finite ∧
    Relation.ReflTransGen (fun X Y => IsBistellarMove X Y ∨ ∃ e : Equiv.Perm ι, Y = X.map e) K L

end PreAbstractSimplicialComplex
