/-
The classical and quantum multiplicative moment maps of a quiver.
-/
import Canon.Lemmas.ChainFactorization.QuiverLocalization
import Canon.QuantumGroup.QuantumQuiver.Framed
import Canon.QuantumGroup.QuantumQuiver.Localization
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Sort
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span

/-!
# Moment maps of the quantised and classical framed representation spaces

At a vertex `v` both moment maps are an ordered product, the largest arrow first, of one matrix
for each arrow `e : s → t`: for an arrow between different vertices `(1 + c X D)⁻¹` if `v = s` and
`1 + c D X` if `v = t`, for a loop at `v` the commutator `D A⁻¹ D⁻¹ A`, and `1` otherwise.  For the
quantum map `c = q - q⁻¹`, for the classical one `c = 1`.

## Main definitions

* `QuantumGroup.DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v`,
  `QuantumGroup.FramedCoordinateRing.momentMap k Q d v`: the two moment maps.
* `QuantumGroup.DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d ξ`: the quantum moment map ideal.
* `QuantumGroup.FramedCoordinateRing.fibreIdeal k Q d g`: the ideal of a fibre of the classical
  moment map.
-/

noncomputable section

universe u v w

namespace QuantumGroup

open SourceTargetQuiver

section Product

variable {k : Type w} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
  {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}

/-- A square matrix at the vertex `x` read at an equal vertex `v`. -/
def atVertexMatrix {x v : Q.I₀} (h : x = v) (M : Matrix (Fin (d x)) (Fin (d x)) B) :
    Matrix (Fin (d v)) (Fin (d v)) B :=
  M.submatrix (Fin.cast (congrArg d h.symm)) (Fin.cast (congrArg d h.symm))

/-- The moment matrix of the arrow `e` at the vertex `v`, made of the factors with coefficient `c`
and their inverses `Gs`, `Gt`. -/
def arrowMoment (c : k) (G : Q.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) (v : Q.I₀) (e : Q.I₁) :
    Matrix (Fin (d v)) (Fin (d v)) B :=
  if hs : Q.s e = v then
    if ht : Q.t e = v then
      atVertexMatrix ht (targetFactor c G e) * atVertexMatrix hs (Gs e) *
        atVertexMatrix ht (Gt e) * atVertexMatrix hs (sourceFactor c G e)
    else atVertexMatrix hs (Gs e)
  else if ht : Q.t e = v then atVertexMatrix ht (targetFactor c G e) else 1

/-- The product of the moment matrices of all arrows at the vertex `v`, the largest arrow
first. -/
def momentProduct [LinearOrder Q.I₁] [Fintype Q.I₁] (c : k) (G : Q.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) (v : Q.I₀) :
    Matrix (Fin (d v)) (Fin (d v)) B :=
  ((Finset.univ : Finset Q.I₁).sort.reverse.map (arrowMoment c G Gs Gt v)).prod

end Product

variable {k : Type w} [CommRing k] (q : kˣ) (Q : SourceTargetQuiver.{u, v}) (d : Q.I₀ → ℕ)
  [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]

/-- The **quantum moment map** `μ_q : O_q(GL_d) → D_q(Mat(Q, d))°`, given by the matrix of images
of the generators at each vertex: the product over the arrows, the largest first, of
`(1 + (q - q⁻¹) X D)⁻¹` at the source and `1 + (q - q⁻¹) D X` at the target of an arrow between
different vertices, and of the commutator `D A⁻¹ D⁻¹ A` for a loop.  The matrices form a quantum
moment map from `O_q(GL_d)`: `QuantumGroup.QuiverFrobenius.exists_isQuantumMomentMap_momentMap`.
All these matrices are invertible because the quantum determinants have been inverted.  The
commutator is the product `(1 + (q - q⁻¹) ∂ x) (1 + (q - q⁻¹) x ∂)⁻¹` of the same two factors for
`x = D⁻¹` and `(q - q⁻¹) ∂ = D (A⁻¹ - 1)`.

Convention: `X` is `N × M` for an arrow `N → M` (5.6), `x` in 5.15 `M × N`: so `X D` stands for `∂x`, which multiplies the map by `q^(2 n_v)`, the same up to scalars (Prop 2.17). At a loop, where none is printed, the commutator, no power of `q` in front: 5.15 at `x = D⁻¹`, `(q - q⁻¹) ∂ = D (A⁻¹ - 1)`. Arrows descending. The inverse at the rows of `X`, as the reflection equation forces.

As in Definition 5.15 the inverse stands at the source of an arrow.  The letters `∂ x` printed there
belong to a matrix `x` with its rows at the target; that of Definition 5.6 is an `N × M` matrix for
an arrow from dimension `N` to dimension `M`, so only `X D` has the size of the source.  With the
letters in the printed order all the same, the factors are `q^(2 d_t) (1 + (q - q⁻¹) X D)` and
`q^(-2 d_s) (1 + (q - q⁻¹) D X)`: this multiplies the map at the vertex `v` by `q^(-2 n_v)`, where
`n_v` is the sum of the dimensions at the ends of the arrows of the doubled quiver that start at
`v`.

See more: ganev-jordan-safronov p.48 -/
def DetLocalizedQuantumQuiverAlgebra.momentMap (v : Q.I₀) :
    Matrix (Fin (d v)) (Fin (d v)) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  momentProduct ((q : k) - ↑q⁻¹) (DetLocalizedQuantumQuiverAlgebra.gen q Q d)
    (fun e => ↑(DetLocalizedQuantumQuiverAlgebra.isUnit_factors (q := q) (d := d) e).1.unit⁻¹)
    (fun e => ↑(DetLocalizedQuantumQuiverAlgebra.isUnit_factors (q := q) (d := d) e).2.unit⁻¹) v

/-- The **quantum moment map ideal** `I_q = D_q · μ_q(ker ξ_q)` of the character `ξ_q` of
`O_q(GL_d)` taking the matrix of generators at each vertex `v` to the scalar matrix `ξ_v`: the left
ideal generated by the entries of `μ_q(v) - ξ_v`, that is the submodule of `D_q` as a left module
over itself that they span.  That this is `D_q · μ_q(ker ξ_q)` is
`Supplements.QuantumQuiver.momentIdeal_eq_span_image_ker`.  It is not asked to be a right ideal.
So `ξ = 1` is the counit.

See more: ganev-jordan-safronov p.58
See more: ganev-jordan-safronov p.59
Convention: `ξ` are the values of `ξ_q`, with no power of `q` in front; for the map printed in Definition 5.15 those of the same ideal are `q^(-2 n_v) ξ_v`, `n_v` as for `momentMap`. `μ_q` is given by the images of the generators, so the left ideal `D_q · μ_q(ker ξ_q)` is generated by these less their values. -/
def DetLocalizedQuantumQuiverAlgebra.momentIdeal (ξ : Q.I₀ → k) :
    Submodule (DetLocalizedQuantumQuiverAlgebra q Q d) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  Submodule.span (DetLocalizedQuantumQuiverAlgebra q Q d)
    {z | ∃ v i j, z = (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v -
    ξ v • (1 : Matrix (Fin (d v)) (Fin (d v)) (DetLocalizedQuantumQuiverAlgebra q Q d))) i j}

variable (k)

/-- The **multiplicative moment map** `μ̃` of the quantised locus to `GL_d`: the matrix of functions
at each vertex: the product over the arrows, the largest first, of `(1 + X D)⁻¹` at the source
and `1 + D X` at the target of an arrow between different vertices, and of the commutator
`D A⁻¹ D⁻¹ A` for a loop.  The row vectors span the dual spaces, on which `g` acts by the inverse
transpose: so this is display (5.1), `1 + X^∨ X` at the start of an arrow and the inverse at its
end, written in contragredient matrices, and at a loop in the chart
`(A, D) ↦ (D⁻¹, D (A⁻¹ - 1))`: the map (5.1) itself is `FramedLocusRing.momentMap`, and a chart
takes it to this one (`ShortProofs.QuiverReduction.map_momentMap`).

See more: ganev-jordan-safronov p.45
See more: ganev-jordan-safronov p.48
See more: ganev-jordan-safronov p.58
Convention: (5.1) and Definition 5.15 invert opposite factors, and Theorem 5.31 has `μ̃` as the restriction of `μ_q`: so as in Definition 5.15, the inverse transposes of (5.1), matrices acting on rows; at a loop the commutator of `GL_N × GL_N` (Theorem 5.21(2), Prop 4.4); arrows descending. -/
def FramedCoordinateRing.momentMap (v : Q.I₀) :
    Matrix (Fin (d v)) (Fin (d v)) (FramedCoordinateRing k Q d) :=
  momentProduct (1 : k) (FramedCoordinateRing.gen k Q d)
    (fun e => (sourceFactor (1 : k) (FramedCoordinateRing.gen k Q d) e)⁻¹)
    (fun e => (targetFactor (1 : k) (FramedCoordinateRing.gen k Q d) e)⁻¹) v

/-- The **ideal of the fibre** `μ̃⁻¹(g)` of the multiplicative moment map over the scalar matrices
`g`: it is generated by the entries of `μ̃(v) - g_v`.  The complex points at which it vanishes are
those that `μ̃` sends to `g` (`FurtherProofs.QuiverAzumaya.forall_mem_fibreIdeal_iff`).

See more: ganev-jordan-safronov p.45
See more: ganev-jordan-safronov p.58
Convention: `g` is the value on `O(GL_d)` of a character of `O_q(GL_d)`, `μ̃` being the restriction of `μ_q` (Theorem 5.31), where (5.1) inverts the opposite factors: there the scalar, on column vectors, is `g⁻¹`; over scalar points only, with the scheme structure; loops give `GL_N × GL_N`. -/
def FramedCoordinateRing.fibreIdeal (g : Q.I₀ → k) : Ideal (FramedCoordinateRing k Q d) :=
  Ideal.span {z | ∃ v i j, z = (FramedCoordinateRing.momentMap k Q d v -
    g v • (1 : Matrix (Fin (d v)) (Fin (d v)) (FramedCoordinateRing k Q d))) i j}

end QuantumGroup

end
