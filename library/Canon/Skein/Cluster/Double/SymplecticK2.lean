import Canon.Skein.Cluster.Double.K2Class

/-!
# The element `W` of the symplectic double of a feed

A feed `(I, ε, d)` consists of a finite set `I`, an integer matrix `ε` and positive integers
`d_i` such that `ε̃_ij = d_i ε_ij` is skew-symmetric. The torus that the symplectic double
assigns to the feed is `(G_m)^(I ⊕ I)` over `ℚ`, with coordinates `B_i` and `X_i`; its field of
rational functions is `ℚ(B_i, X_i : i ∈ I)`. The feed gives the element
`W = -∑ ε̃_ij · (B_i ∧ B_j) - ∑ d_i · (B_i ∧ X_i)` of the exterior square of the multiplicative
group of that field, the first sum over the unordered pairs of distinct indices.

## Main definitions

* `ClusterAlgebra.feedDoubleK2Term ε d i j`: the term `ε̃_ij · (B_i ∧ B_j)`.
* `ClusterAlgebra.feedDoubleK2Element ε d skew`: the element `W`.
-/

noncomputable section

namespace ClusterAlgebra

variable {I : Type*}

/-- The term `ε̃_ij · (B_i ∧ B_j)` of the pair `(i, j)`, with `ε̃_ij = d_i ε_ij`, in the exterior
square of the multiplicative group of the field of rational functions `ℚ(B, X)`. -/
def feedDoubleK2Term (ε : Matrix I I ℤ) (d : I → ℤ) (i j : I) :
    ⋀[ℤ]^2 (Additive (FractionRing (MvPolynomial (I ⊕ I) ℚ))ˣ) :=
  (d i * ε i j) •
    exteriorPower.ιMulti ℤ 2 ![torusCoordinate (Sum.inl i), torusCoordinate (Sum.inl j)]

/-- When `ε̃` is skew-symmetric the term of a pair is the same for both of its orderings. -/
theorem feedDoubleK2Term_comm {ε : Matrix I I ℤ} {d : I → ℤ}
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) (i j : I) :
    feedDoubleK2Term ε d i j = feedDoubleK2Term ε d j i := by
  have h : ![torusCoordinate (Sum.inl j : I ⊕ I), torusCoordinate (Sum.inl i)] =
      ![torusCoordinate (Sum.inl i), torusCoordinate (Sum.inl j)] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext k
    fin_cases k <;> rfl
  rw [feedDoubleK2Term, feedDoubleK2Term, skew i j, h,
    AlternatingMap.map_swap _ _ (by decide : (0 : Fin 2) ≠ 1), neg_smul, smul_neg, neg_neg]

variable [Fintype I] [DecidableEq I]

/-- The element `W = -∑ ε̃_ij · (B_i ∧ B_j) - ∑ d_i · (B_i ∧ X_i)` of the exterior square
`Λ² ℚ(B, X)ˣ` of the multiplicative group of the field of rational functions of the torus of the
symplectic double of a feed `(I, ε, d)`: an integer matrix `ε` and integers `d_i` such that
`ε̃_ij = d_i ε_ij` is skew-symmetric. The first sum runs over the unordered pairs `{i, j}` of
distinct elements of `I`; the term of a pair is the same for both of its orderings. The exterior
square is that of the group as a `ℤ`-module, the quotient of the tensor square by the elements
`a ⊗ a`, so no halving takes place in it.

See more: standard textbooks
Convention: the torus is `(G_m)^(I ⊕ I)` over `ℚ`, with `B_i` the coordinate of `Sum.inl i` and `X_i` that of `Sum.inr i`; the multiplicative group of `ℚ(B, X)` is written additively; positivity of the `d_i` is not assumed. -/
def feedDoubleK2Element (ε : Matrix I I ℤ) (d : I → ℤ)
    (skew : ∀ i j, d j * ε j i = -(d i * ε i j)) :
    ⋀[ℤ]^2 (Additive (FractionRing (MvPolynomial (I ⊕ I) ℚ))ˣ) :=
  -(∑ s ∈ Finset.univ.filter (fun s : Sym2 I => ¬ s.IsDiag),
      Sym2.lift ⟨feedDoubleK2Term ε d, feedDoubleK2Term_comm skew⟩ s) -
    ∑ i, d i •
      exteriorPower.ιMulti ℤ 2 ![torusCoordinate (Sum.inl i), torusCoordinate (Sum.inr i)]

end ClusterAlgebra
