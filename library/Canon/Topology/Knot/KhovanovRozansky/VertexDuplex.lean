import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Canon.Topology.Knot.KhovanovRozansky.MOY

/-!
# The factorization at a vertex of a MOY graph

Khovanov and Rozansky attach to a trivalent vertex `v` of a MOY graph a factorization `C_v` over
the ring `R_v` of the vertex, whose potential `w_v` is the sum of the powers `x_jⁿ⁺¹` of the
variables of the edges at `v`, with the sign `+` for an edge directed out of `v` and `-` for an
edge directed into `v`. Write `σ_k(out)` and `σ_k(in)` for the elementary symmetric polynomials in
the variables of the outgoing and of the incoming edges. The potential lies in the ideal of the
differences `σ_k(out) - σ_k(in)`, and `C_v` is the Koszul factorization of a chosen sequence
`g_1, g_2, …` with `w_v = ∑ g_k (σ_k(out) - σ_k(in))` and of the sequence of these differences.

## Main definitions

* `MOYGraph.vertexDuplex.esymmOf`, `MOYGraph.vertexDuplex.sigmaOf`,
  `MOYGraph.vertexDuplex.potentialOf`, `MOYGraph.vertexDuplex.lengthOf`: for variables of which
  some are marked as outgoing, the elementary symmetric polynomials of the outgoing and of the
  incoming ones, their differences, the signed sum of powers and the larger of the two numbers of
  variables.
* `MOYGraph.vertexDuplex.potential`, `MOYGraph.vertexDuplex.sigma`, `MOYGraph.vertexDuplex.length`:
  the potential `w_v`, the differences `σ_k(out) - σ_k(in)` as elements of `R_v`, and the number of
  tensor factors of `C_v`.
* `MOYGraph.vertexDuplex`: the factorization `C_v`.
-/

universe u

open MvPolynomial

namespace MOYGraph

namespace vertexDuplex

section Variables

variable (k : Type u) [CommRing k] {ι : Type} [Fintype ι] (out : ι → Bool)

/-- The `i`-th elementary symmetric polynomial in those variables `x` for which `out x = b`: the
sum of the products of `i` distinct ones of these variables. -/
noncomputable def esymmOf (b : Bool) (i : ℕ) : MvPolynomial ι k :=
  ∑ t ∈ Finset.powersetCard i (Finset.univ.filter fun x => out x = b), ∏ x ∈ t, X x

/-- The difference `σ_i(out) - σ_i(in)` of the `i`-th elementary symmetric polynomials in the
variables marked as outgoing and in the other ones. -/
noncomputable def sigmaOf (i : ℕ) : MvPolynomial ι k :=
  esymmOf k out true i - esymmOf k out false i

/-- The sum of the `N`-th powers of the variables marked as outgoing minus the sum of the `N`-th
powers of the other ones. -/
noncomputable def potentialOf (N : ℕ) : MvPolynomial ι k :=
  ∑ x ∈ Finset.univ.filter (fun x => out x = true), X x ^ N -
    ∑ x ∈ Finset.univ.filter (fun x => out x = false), X x ^ N

/-- The larger of the number of variables marked as outgoing and the number of the other ones. -/
def lengthOf : ℕ :=
  max (Finset.univ.filter fun x => out x = true).card
    (Finset.univ.filter fun x => out x = false).card

variable {out}

/-- A permutation of the variables that respects the marking maps the variables with a given
mark onto themselves. -/
theorem map_filter_eq (φ : Equiv.Perm ι) (hφ : ∀ x, out (φ x) = out x) (b : Bool) :
    (Finset.univ.filter fun x => out x = b).map φ.toEmbedding =
      Finset.univ.filter fun x => out x = b := by
  ext x
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hφ (φ.symm x), Equiv.apply_symm_apply]

/-- The elementary symmetric polynomials in the variables with a given mark are fixed by every
permutation of the variables that respects the marking. -/
theorem rename_esymmOf (φ : Equiv.Perm ι) (hφ : ∀ x, out (φ x) = out x) (b : Bool) (i : ℕ) :
    rename φ (esymmOf k out b i) = esymmOf k out b i := by
  simp only [esymmOf, map_sum, map_prod, rename_X]
  conv_rhs => rw [← map_filter_eq φ hφ b, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (Finset.prod_map t φ.toEmbedding fun x => (X x : MvPolynomial ι k)).symm

/-- The signed sum of powers is fixed by every permutation of the variables that respects the
marking. -/
theorem rename_potentialOf (φ : Equiv.Perm ι) (hφ : ∀ x, out (φ x) = out x) (N : ℕ) :
    rename φ (potentialOf k out N) = potentialOf k out N := by
  simp only [potentialOf, map_sub, map_sum, map_pow, rename_X]
  conv_rhs => rw [← map_filter_eq φ hφ true, ← map_filter_eq φ hφ false, Finset.sum_map,
    Finset.sum_map]
  rfl

end Variables

variable {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] (v : Γ.V)

/-- Whether a variable of the ring of the vertex `v` belongs to an edge directed out of `v`: its
dart is the tail of its edge. -/
def isOut (x : Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1)) : Bool :=
  !x.1.1.2

/-- The potential `w_v = ∑ ± x_jⁿ⁺¹` of the vertex `v`, an element of `R_v`: the sum over the
variables of the edges at `v`, with the sign `+` on the edges directed out of `v` and the sign `-`
on the edges directed into `v`. -/
noncomputable def potential : Γ.vertexRing k v :=
  ⟨potentialOf k (isOut Γ v) (n + 1), mem_blockSymmetric_of_rename_eq fun _ =>
    rename_potentialOf k _ (fun _ => rfl) _⟩

/-- The difference `σ_i(out) - σ_i(in)`, an element of `R_v`, of the `i`-th elementary symmetric
polynomial in the variables of the edges directed out of `v` and the one in the variables of the
edges directed into `v`. -/
noncomputable def sigma (i : ℕ) : Γ.vertexRing k v :=
  ⟨sigmaOf k (isOut Γ v) i, mem_blockSymmetric_of_rename_eq fun _ => by
    rw [sigmaOf, map_sub, rename_esymmOf k _ (fun _ => rfl), rename_esymmOf k _ (fun _ => rfl)]⟩

/-- The number of tensor factors of `C_v`: the larger of the number of variables on the edges
directed out of `v` and the number of variables on the edges directed into `v`. -/
def length : ℕ :=
  lengthOf (isOut Γ v)

/-- The Koszul factorization of a sequence `g_1, …, g_m` in `R_v` and of the sequence of the
differences `σ_1(out) - σ_1(in), …, σ_m(out) - σ_m(in)`: the tensor product over `R_v` of the
factorizations `R_v --g_i--> R_v --σ_i(out) - σ_i(in)--> R_v`. -/
noncomputable def koszul (m : ℕ) (g : Fin m → Γ.vertexRing k v) :
    Duplex.{u} (Γ.vertexRing k v) (∑ i, g i * sigma Γ k v (i + 1)) :=
  Duplex.koszulFactorization m g fun i => sigma Γ k v (i + 1)

end vertexDuplex

variable {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]

/-- The factorization `C_v` that Khovanov and Rozansky attach to a vertex `v` of a MOY graph `Γ`,
a factorization over the ring `R_v` of the vertex with the potential `w_v = ∑ ± x_jⁿ⁺¹` (sign `+`
on the edges directed out of `v`, sign `-` on the edges directed into `v`). It depends on a choice
of elements `g_1, …, g_m` of `R_v` with `w_v = ∑ g_i (σ_i(out) - σ_i(in))`, where `σ_i(out)` and
`σ_i(in)` are the elementary symmetric polynomials in the variables of the edges directed out of
`v` and into `v`, and it is the tensor product over `R_v` of the factorizations
`K(g_i, σ_i(out) - σ_i(in)) = (R_v --g_i--> R_v --σ_i(out) - σ_i(in)--> R_v)`.

At a vertex that all three edges leave the second entries are the `σ_i` of all the variables; at
a vertex that all three edges enter they are the `-σ_i`; at a vertex with two edges out and one
in, or two in and one out, they are the differences of the `σ_i` of the two sides. The number `m`
of factors is the number of variables on the side that has more of them: the sum `n` of the three
labels in the first two cases, when the labels are at most `n/2`, and the label of the third edge
in the last two, when it is the sum of the other two labels.

Wider than the source, which has `n` even, the labels at most `n/2` and rational coefficients:
here `Γ` is any MOY graph for `sl_n` and `k` any commutative ring.
See more: khovanov-rozansky-matrix-factorizations-i p.102
See more: khovanov-rozansky-matrix-factorizations-i p.103
See more: khovanov-rozansky-matrix-factorizations-i p.104
See more: khovanov-rozansky-matrix-factorizations-i p.103
Convention: K(a, b) has first map a; the factors are taken for i = 1, 2, … and bracketed from the left; outside the source's domain the number of factors is the larger of the numbers of outgoing and of incoming variables. -/
noncomputable def vertexDuplex (v : Γ.V) (g : Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v)
    (hg : ∑ i, g i * vertexDuplex.sigma Γ k v (i + 1) = vertexDuplex.potential Γ k v) :
    Duplex.{u} (Γ.vertexRing k v) (vertexDuplex.potential Γ k v) where
  X₀ := (vertexDuplex.koszul Γ k v _ g).X₀
  X₁ := (vertexDuplex.koszul Γ k v _ g).X₁
  d₀ := (vertexDuplex.koszul Γ k v _ g).d₀
  d₁ := (vertexDuplex.koszul Γ k v _ g).d₁
  d₁_comp_d₀ := by rw [← hg]; exact (vertexDuplex.koszul Γ k v _ g).d₁_comp_d₀
  d₀_comp_d₁ := by rw [← hg]; exact (vertexDuplex.koszul Γ k v _ g).d₀_comp_d₁

end MOYGraph
