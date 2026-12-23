/-
Ideal simplices decorated by vectors up to sign, with logarithms at their edges.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Decorated ideal simplices

A coset `gN` in `PSL(2, ℂ)`, `N` the group of the upper unitriangular matrices, is the same as a
nonzero vector of `ℂ²` up to sign, the first column of `g`. A decorated ideal simplex has such a
vector at each vertex, no two of them proportional, and at each edge a logarithm of the determinant
of the two vectors at its ends, which is a number up to sign. The chains forget the logarithms: they
are the integral combinations of the generic tuples of cosets.

## Main definitions

* `Published3.SignedVector`: the nonzero vectors of `ℂ²` up to sign.
* `Published3.SignedVector.ofMatrix`: the first column of a matrix of `SL(2, ℂ)`, up to sign.
* `Published3.SignedVector.IsGeneric`: the generic tuples of cosets.
* `Published3.DecoratedSimplex`: the decorated ideal simplices.
* `Published3.DecoratedSimplex.comap`: the restriction to some of the vertices.
* `Published3.DecoratedSimplex.ofVertices`: the simplex of given vectors.
* `Published3.DecoratedSimplex.Chain`: the chains of generic tuples of cosets.
* `Published3.DecoratedSimplex.boundary`: their boundary map.
-/

noncomputable section

namespace Published3

/-- The relation on the nonzero vectors of `ℂ²` that identifies `v` with `-v`. -/
def signSetoid : Setoid {v : Fin 2 → ℂ // v ≠ 0} where
  r u v := u.1 = v.1 ∨ u.1 = -v.1
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := by rintro _ _ (h | h) <;> simp [h]
      trans := by rintro _ _ _ (h | h) (h' | h') <;> simp [h, h'] }

/-- The nonzero vectors of `ℂ²` up to sign. They are the cosets `gN` of the group `N` of the upper
unitriangular matrices in `PSL(2, ℂ)`: the coset of `g` is the first column of `g`.

See more: gtz-complex-volume-sl p.24
Convention: the cosets of the cited page, for `n = 2`, are written as vectors up to sign; the first column of a matrix, taken up to sign, determines the coset. -/
def SignedVector : Type :=
  Quotient signSetoid

namespace SignedVector

/-- The vector `g (1, 0)` up to sign, for a matrix `g` of `SL(2, ℂ)`: its first column, which stands
for the coset `gN` in `PSL(2, ℂ)`.

See more: gtz-complex-volume-sl p.24 -/
def ofMatrix (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : SignedVector :=
  Quotient.mk signSetoid ⟨fun i => g.1 i 0, fun h => by
    have := g.det_coe
    rw [Matrix.det_fin_two, congrFun h 0, congrFun h 1] at this
    simp at this⟩

/-- The square of the determinant of two vectors up to sign. -/
def detSq : SignedVector → SignedVector → ℂ :=
  Quotient.lift₂ (fun u v => (u.1 0 * v.1 1 - u.1 1 * v.1 0) ^ 2) (by
    rintro _ _ _ _ (h | h) (h' | h') <;> simp only [h, h', Pi.neg_apply] <;> ring)

theorem detSq_comm (u v : SignedVector) : detSq u v = detSq v u :=
  Quotient.inductionOn₂ u v fun u v => by
    change (_ : ℂ) ^ 2 = _ ^ 2
    ring

/-- A tuple of cosets of `N` in `PSL(2, ℂ)`, given by vectors up to sign, is **generic** if its
Ptolemy coordinates, the determinants of any two of the vectors up to sign, are not zero. So no two
of the vectors are proportional.

See more: gtz-complex-volume-sl p.17 ; gtz-complex-volume-sl p.24
Convention: the case `n = 2` of the group `pSL(n, ℂ)`; the Ptolemy coordinates of single cosets, which are `1`, are left out; any set may index the tuple. -/
def IsGeneric {ι : Type*} (v : ι → SignedVector) : Prop :=
  Pairwise fun i j => (v i).detSq (v j) ≠ 0

/-- A part of a generic tuple is generic. -/
theorem IsGeneric.comp {ι κ : Type*} {v : ι → SignedVector} (hv : IsGeneric v) {f : κ → ι}
    (hf : Function.Injective f) : IsGeneric fun i => v (f i) :=
  hv.comp_of_injective hf

end SignedVector

/-- A **decorated ideal simplex** with the vertex set `ι`: a coset of `N` in `PSL(2, ℂ)`, that is a
nonzero vector of `ℂ²` up to sign, at each vertex, and at each edge a number `c` with
`exp c = ± det (u, v)` for the vectors `u` and `v` at its ends. So no two of the vectors are
proportional. The numbers `± det (u, v)` are the Ptolemy coordinates, and the numbers `c` a lift of
them to logarithms.

See more: gtz-complex-volume-sl p.24 ; gtz-complex-volume-sl p.27
Convention: the case `n = 2` of the group `pSL(n, ℂ)`, where the Ptolemy coordinates are numbers up to sign and lifts have their exponential in the class `±c`; the cosets are kept with the lift, and any set may index the vertices. -/
@[ext]
structure DecoratedSimplex (ι : Type*) where
  /-- The vector at a vertex. -/
  vertex : ι → SignedVector
  /-- The logarithm at the edge between two vertices. -/
  edgeLog : ∀ i j : ι, i ≠ j → ℂ
  /-- It does not depend on a direction of the edge. -/
  edgeLog_comm : ∀ i j h, edgeLog i j h = edgeLog j i h.symm
  /-- It is a logarithm of the determinant up to sign. -/
  exp_edgeLog : ∀ i j h, Complex.exp (2 * edgeLog i j h) = (vertex i).detSq (vertex j)

namespace DecoratedSimplex

variable {ι κ : Type*}

/-- The vectors of a decorated simplex are a generic tuple. -/
theorem isGeneric (S : DecoratedSimplex ι) : SignedVector.IsGeneric S.vertex := fun i j h =>
  (S.exp_edgeLog i j h).symm.trans_ne (Complex.exp_ne_zero _)

/-- The restriction of a decorated simplex to some of its vertices, with their vectors and the
logarithms at the edges between them. For the increasing injection that omits the vertex `i` it is
the `i`-th face.

See more: gtz-complex-volume-sl p.21
Convention: defined for every injective map of vertices; the cited page has the faces of a simplex. -/
def comap (S : DecoratedSimplex κ) (f : ι ↪ κ) : DecoratedSimplex ι where
  vertex i := S.vertex (f i)
  edgeLog i j h := S.edgeLog (f i) (f j) (f.injective.ne h)
  edgeLog_comm _ _ _ := S.edgeLog_comm _ _ _
  exp_edgeLog _ _ _ := S.exp_edgeLog _ _ _

/-- The decorated simplex of a generic tuple of vectors up to sign: the logarithm at an edge is
`log (x²) / 2`, where `± x` is the determinant of the vectors at its ends and `log` the principal
logarithm.

See more: gtz-complex-volume-sl p.24 -/
def ofVertices (v : ι → SignedVector) (hv : SignedVector.IsGeneric v) : DecoratedSimplex ι where
  vertex := v
  edgeLog i j _ := Complex.log ((v i).detSq (v j)) / 2
  edgeLog_comm i j _ := by rw [SignedVector.detSq_comm]
  exp_edgeLog i j h := by rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log (hv h)]

/-- The group `C_k^gen(PSL(2, ℂ) / N)` of the **`k`-chains**: the free abelian group on the generic
tuples `(g₀N, …, g_kN)` of cosets of `N` in `PSL(2, ℂ)`.

See more: gtz-complex-volume-sl p.17 ; gtz-complex-volume-sl p.20 ; gtz-complex-volume-sl p.24
Convention: the group for `pSL(n, ℂ)` of p.24, in the case `n = 2`. -/
abbrev Chain (k : ℕ) : Type :=
  {v : Fin (k + 1) → SignedVector // SignedVector.IsGeneric v} →₀ ℤ

/-- The boundary map on chains: it sends a generic tuple `(g₀N, …, g_kN)` to the alternating sum of
the tuples `(g₀N, …, gᵢ₋₁N, gᵢ₊₁N, …, g_kN)` in which one coset is left out.

See more: gtz-complex-volume-sl p.21 ; gtz-complex-volume-sl p.12 -/
def boundary (k : ℕ) : Chain (k + 1) →+ Chain k :=
  Finsupp.liftAddHom fun v => zmultiplesHom (Chain k) (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
    Finsupp.single ⟨fun j => v.1 (i.succAbove j), v.2.comp i.succAbove_right_injective⟩ 1)

end DecoratedSimplex

end Published3

end
