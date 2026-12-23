import Canon.Topology.Knot.KhovanovRozansky.VertexDuplex
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# The homology of a MOY graph

Khovanov and Rozansky attach to a MOY graph `Γ` for `sl_n` the tensor product `C(Γ)` of the
factorizations `C_v` of its vertices, the factors that meet along an edge `e` being tensored over
the ring `S(e)` of symmetric polynomials in the variables of `e`, and one more tensor factor
`H*(Gr(i, n))` for every loop labelled `i`. It is a 2-periodic complex over the tensor product of
the rings `S(e)`, and `H(Γ)` is its homology, graded by `ℤ/2` and, with every variable in degree
`2`, by `ℤ`.

Each `C_v` is the tensor product of the factorizations `R_v --g_i--> R_v --σ_i--> R_v` for a
sequence `g_1, g_2, …` in the ring `R_v` of the vertex and the differences
`σ_i = σ_i(out) - σ_i(in)` of elementary symmetric polynomials. The tensor product of such
factorizations over a ring is the exterior algebra of the free module with one generator for each
factor, with the differential `x ↦ (∑ gᵢ eᵢ) ∧ x + (∑ σᵢ eᵢ*) ⌟ x`, and this is the form in which
`C(Γ)` is written here: the exterior algebra has one generator `e_{v,i}` for each vertex `v` and
each factor of `C_v`.

## Main definitions

* `MOYGraph.gradedHomology.symmetricRing`, `MOYGraph.gradedHomology.Coefficients`: the tensor
  product of the rings `S(e)` of the edges and of the rings of symmetric polynomials of the loops,
  and its quotient by the relations that turn the factor of each loop labelled `i` into
  `H*(Gr(i, n))`.
* `MOYGraph.gradedHomology.differential`: the differential of `C(Γ)`.
* `MOYGraph.gradedHomology.IsChoice`: the conditions on the sequences that enter the
  factorizations `C_v`: the `g_i` are homogeneous and `w_v = ∑ g_i σ_i`.
* `MOYGraph.gradedHomology.degree`: the elements of `C(Γ)` of a given `ℤ`-degree.
* `MOYGraph.gradedHomology.cycles`, `MOYGraph.gradedHomology.boundaries`: the cycles and the
  boundaries of `C(Γ)` of a given parity and a given `ℤ`-degree.
* `MOYGraph.gradedHomology`: the homology `H(Γ)` in a given `ℤ/2`-degree and `ℤ`-degree.
-/

universe u

open MvPolynomial

namespace MOYGraph

namespace gradedHomology

variable {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]

/-- The number of variables of an edge or of a loop: its label. -/
abbrev size : Γ.E ⊕ Γ.O → ℕ
  | .inl e => Γ.label e
  | .inr o => Γ.loopLabel o

/-- The ring of the polynomials in the variables of all the edges and all the loops of `Γ` that
are symmetric in the variables of each edge and in the variables of each loop: the tensor product
of the rings `S(e)` of the edges and of the rings of symmetric polynomials in `i` variables of the
loops labelled `i`. -/
noncomputable abbrev symmetricRing : Subalgebra k (MvPolynomial (Σ c, Fin (size Γ c)) k) :=
  blockSymmetric k (size Γ)

/-- The complete homogeneous symmetric polynomial of degree `n - i + 1 + j` in the `i` variables
of a loop labelled `i`, for `j = 0, …, i - 1`: these are the relations of the presentation
`H*(Gr(i, n)) = Sym(x₁, …, x_i) / (h_{n-i+1}, …, h_n)` of the cohomology ring of the
Grassmannian. -/
noncomputable def loopRelation (o : Γ.O) (j : Fin (Γ.loopLabel o)) : symmetricRing Γ k :=
  ⟨rename (Sigma.mk (Sum.inr o)) (hsymm (Fin (Γ.loopLabel o)) k (n - Γ.loopLabel o + 1 + j)),
    mem_blockSymmetric_of_rename_eq fun φ => by
      have h : (Equiv.sigmaCongrRight φ : _ → _) ∘ Sigma.mk (Sum.inr o) =
          Sigma.mk (Sum.inr o) ∘ φ (Sum.inr o) := rfl
      rw [rename_rename, h, ← rename_rename, hsymm_isSymmetric]⟩

/-- The ring of coefficients of `C(Γ)`: the tensor product of the rings `S(e)` of the edges of
`Γ` and of the rings `H*(Gr(i, n))` of its loops, the quotient of the ring of the polynomials
symmetric in the variables of each edge and of each loop by the relations of the loops. -/
def Coefficients : Type u :=
  symmetricRing Γ k ⧸
    Ideal.span (Set.range fun x : Σ o, Fin (Γ.loopLabel o) => loopRelation Γ k x.1 x.2)

noncomputable instance : CommRing (Coefficients Γ k) :=
  inferInstanceAs (CommRing (symmetricRing Γ k ⧸ Ideal.span _))

noncomputable instance : Algebra k (Coefficients Γ k) :=
  inferInstanceAs (Algebra k (symmetricRing Γ k ⧸ Ideal.span _))

/-- The class of a polynomial, symmetric in the variables of each edge and of each loop, in the
ring of coefficients of `C(Γ)`. -/
noncomputable def toCoefficients : symmetricRing Γ k →ₐ[k] Coefficients Γ k :=
  Ideal.Quotient.mkₐ k _

/-- The map from the ring `R_v` of a vertex to the ring of coefficients of `C(Γ)` that identifies
the variables of each edge at `v` with the variables of that edge in the ring of `Γ`. -/
noncomputable def ofVertex (v : Γ.V) : Γ.vertexRing k v →ₐ[k] Coefficients Γ k :=
  (toCoefficients Γ k).comp <| AlgHom.codRestrict
    ((rename fun x : Σ d : Γ.DartsAt v, Fin (Γ.label d.1.1) =>
      (⟨Sum.inl x.1.1.1, x.2⟩ : Σ c, Fin (size Γ c))).comp (Γ.vertexRing k v).val) _ fun p =>
    mem_blockSymmetric_of_rename_eq fun φ => by
      have hp := p.2
      simp only [vertexRing, blockSymmetric, Algebra.mem_iInf, AlgHom.mem_equalizer,
        AlgHom.id_apply] at hp
      show rename _ (rename _ p.1) = rename _ p.1
      rw [rename_rename]
      conv_rhs => rw [← hp fun d => φ (Sum.inl d.1.1), rename_rename]
      rfl

/-- The generators of `C(Γ)`: one for each vertex `v` and each tensor factor of `C_v`. -/
abbrev Index : Type :=
  Σ v : Γ.V, Fin (vertexDuplex.length Γ v)

/-- The module underlying `C(Γ)`: the exterior algebra, over the ring of coefficients, of the
free module with one generator for each vertex `v` and each tensor factor of `C_v`. -/
abbrev Space : Type u :=
  ExteriorAlgebra (Coefficients Γ k) (Index Γ → Coefficients Γ k)

/-- The generator `e_{v,i}` of `C(Γ)` that belongs to the vertex `v` and to the factor
`R_v --g_i--> R_v --σ_i--> R_v` of `C_v`, the factors being counted from `i = 0`. -/
noncomputable def basisVector (p : Index Γ) : Space Γ k :=
  ExteriorAlgebra.ι (Coefficients Γ k) (Pi.single p 1)

variable {Γ k} in
/-- The differential of `C(Γ)` for a choice of sequences `g_0(v), g_1(v), …` in the rings of the
vertices: the sum of the exterior product with the vector `∑ g_i(v) e_{v,i}` and of the
contraction with the linear form that sends `e_{v,i}` to `σ_{i+1}(out) - σ_{i+1}(in)`, the
difference of the elementary symmetric polynomials of degree `i + 1` in the variables of the edges
directed out of `v` and in those of the edges directed into `v`. -/
noncomputable def differential (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) :
    Space Γ k →ₗ[k] Space Γ k :=
  (LinearMap.mulLeft (Coefficients Γ k)
      (ExteriorAlgebra.ι (Coefficients Γ k) fun p : Index Γ => ofVertex Γ k p.1 (g p.1 p.2)) +
    CliffordAlgebra.contractLeft (∑ p : Index Γ,
      ofVertex Γ k p.1 (vertexDuplex.sigma Γ k p.1 (p.2 + 1)) • LinearMap.proj p)).restrictScalars k

variable {Γ k} in
/-- Sequences `g_0(v), g_1(v), …` in the rings of the vertices are a choice for the factorizations
`C_v` when every `g_i(v)` is homogeneous of degree `2(n - i)`, every variable having degree `2`,
and the potential of every vertex `v` is `w_v = ∑ g_i(v) σ_{i+1}(v)`, the sum of the products
with the differences of the elementary symmetric polynomials of degree `i + 1` in the variables
of the edges directed out of `v` and in those of the edges directed into `v`. -/
def IsChoice (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) : Prop :=
  ∀ v, (∀ i : Fin (vertexDuplex.length Γ v),
      g v i ∈ evenGrading (Γ.vertexRing k v) (2 * ((n : ℤ) - (i : ℕ)))) ∧
    ∑ i, g v i * vertexDuplex.sigma Γ k v (i + 1) = vertexDuplex.potential Γ k v

/-- The elements of degree `j` of the ring of coefficients of `C(Γ)`, every variable having
degree `2`: the classes of the polynomials that are homogeneous of degree `j`. -/
noncomputable def coefficientsDegree (j : ℤ) : Submodule k (Coefficients Γ k) :=
  (evenGrading (symmetricRing Γ k) j).map (toCoefficients Γ k).toLinearMap

/-- The degree `2i + 1 - n` of the generator `e_{v,i}` of `C(Γ)`. -/
def shift (p : Index Γ) : ℤ :=
  2 * (p.2 : ℕ) + 1 - n

/-- The elements of degree `j` of `C(Γ)`: the combinations of the products `r e_{p₁} ∧ ⋯ ∧ e_{p_m}`
of generators and of a coefficient `r` whose degree, added to the degrees of the generators
`e_{p₁}, …, e_{p_m}`, gives `j`. -/
noncomputable def degree (j : ℤ) : Submodule k (Space Γ k) :=
  Submodule.span k {x | ∃ (l : List (Index Γ)) (r : Coefficients Γ k),
    r ∈ coefficientsDegree Γ k (j - (l.map (shift Γ)).sum) ∧
      x = r • (l.map (basisVector Γ k)).prod}

variable {Γ k} in
/-- The cycles of `C(Γ)` of parity `e` and of degree `j`: the elements of the even part (for
`e = 0`) or of the odd part (for `e = 1`) of the exterior algebra that have degree `j` and are
sent to zero by the differential. -/
noncomputable def cycles (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v) (e : ZMod 2)
    (j : ℤ) : Submodule k (Space Γ k) :=
  (CliffordAlgebra.evenOdd 0 e).restrictScalars k ⊓ degree Γ k j ⊓ LinearMap.ker (differential g)

variable {Γ k} in
/-- The boundaries of `C(Γ)` of parity `e` and of degree `j`: the cycles of parity `e` and of
degree `j` that are the images under the differential of elements of `C(Γ)`. -/
noncomputable def boundaries (g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v)
    (e : ZMod 2) (j : ℤ) : Submodule k ↥(cycles g e j) :=
  (LinearMap.range (differential g)).comap (cycles g e j).subtype

end gradedHomology

variable {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k]

/-- The homology `H(Γ)` of a MOY graph `Γ` in the `ℤ/2`-degree `e` and the `ℤ`-degree `j`: the
cycles of parity `e` and degree `j` of the complex `C(Γ)` modulo the boundaries.

The complex `C(Γ)` is the tensor product of the factorizations `C_v` of the vertices of `Γ`, the
factors that meet along an edge being tensored over the ring of symmetric polynomials in the
variables of that edge, and of one factor `H*(Gr(i, n))` for each loop labelled `i`. As each `C_v`
is the tensor product of the factorizations `R_v --g_i--> R_v --σ_i--> R_v` for a chosen sequence
`g_i = g_i(v)` of homogeneous elements with `w_v = ∑ g_i σ_i`, the complex `C(Γ)` is the exterior
algebra, over the tensor product of these rings, on one generator `e_{v,i}` for each vertex `v`
and each factor of `C_v`, with the differential
`D : x ↦ (∑ g_i(v) e_{v,i}) ∧ x + (∑ σ_i(v) e_{v,i}*) ⌟ x`. With the variables in degree `2` and
the factors counted from `i = 0`, the element `g_i` has degree `2(n - i)` and `e_{v,i}` has degree
`2i + 1 - n`, and `D` is homogeneous of degree `n + 1`. If `k` contains `ℚ`, two choices of the
`g_i(v)` give isomorphic homology.

The source takes `n` even, with labels at most `n/2`, and rational coefficients. Here `n`, `Γ`
and the commutative ring `k` are arbitrary. For odd `n` the same formulas give a default, which is
not the source's variant with a variable `x_v`.
See more: khovanov-rozansky-matrix-factorizations-i p.104
See more: khovanov-rozansky-matrix-factorizations-i p.104
Convention: C(Γ) = Λ(e_{v,i}), d = g ∧ + σ ⌟, deg e_{v,i} = 2i+1-n; g: the source's choice of g_i(v), all giving isomorphic H if ℚ ⊆ k. Default outside the source's domain (n even, k = ℚ): same formulas; odd n: even recipe, not the source's x_v variant. -/
abbrev gradedHomology
    (g : {g : ∀ v, Fin (vertexDuplex.length Γ v) → Γ.vertexRing k v // gradedHomology.IsChoice g})
    (e : ZMod 2) (j : ℤ) : Type u :=
  ↥(gradedHomology.cycles g.1 e j) ⧸ gradedHomology.boundaries g.1 e j

end MOYGraph
