/-
The chain complex of a simplicial complex with coefficients in a local system of free modules.
-/
import Canon.AlgebraicTopology.SimplicialComplex.ChainComplex
import Canon.Published2.SimplicialCocycle
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Chains with coefficients in a local system

A local system of free modules of rank `r` on a simplicial complex `K`, with a basis of each of its
fibres, is given by an invertible matrix for every edge of `K`, multiplicatively around the
triangles: it is a `1`-cocycle with values in `GL_r(R)`.  A chain has a vector of coefficients at
each simplex, in the fibre over its first vertex.

## Main definitions

* `Published2.SimplicialLocalSystem.boundary c n`: the boundary of `(n + 1)`-chains.
* `Published2.SimplicialLocalSystem.chainComplex c`: the chain complex.
* `Published2.SimplicialLocalSystem.basis c n`: its basis of simplices with basis vectors.
-/

noncomputable section

open Matrix

namespace Published2.SimplicialLocalSystem

universe u v

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} {R : Type v} [CommRing R]
  {r : ℕ}

/-- The **boundary** of simplicial chains with coefficients in a local system of free modules of
rank `r` on the simplicial complex `K`.  The local system is given by a `1`-cocycle `c`: the matrix
`c w v` carries the fibre over `v` along the edge to the fibre over `w`.  A simplex with a
coefficient in the fibre over its first vertex goes to the alternating sum of its faces, each with
the coefficient that is carried to the first vertex of the face.  Only the face opposite to the
first vertex of the simplex has another first vertex.

See more: Kwasik, Sun, Local Coefficients Revisited, arXiv:1801.01148; Goresky, Lecture notes on sheaves
and perverse sheaves, arXiv:2105.12045 (after Steenrod, 1943) -/
def boundary (c : SimplicialCocycle K (GL (Fin r) R)) (n : ℕ) :
    (K.Simplex (n + 1) →₀ Fin r → R) →ₗ[R] K.Simplex n →₀ Fin r → R :=
  Finsupp.lsum R fun s => ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
    Finsupp.lsingle (s.deleteVertex m) ∘ₗ
      (c ((s.deleteVertex m).vertex 0) (s.vertex 0)).1.mulVecLin

/-- The boundary of a simplex with a vector of coefficients. -/
theorem boundary_single (c : SimplicialCocycle K (GL (Fin r) R)) (n : ℕ) (s : K.Simplex (n + 1))
    (a : Fin r → R) : boundary c n (Finsupp.single s a) = ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
      Finsupp.single (s.deleteVertex m)
        ((c ((s.deleteVertex m).vertex 0) (s.vertex 0)).1 *ᵥ a) := by
  rw [boundary, Finsupp.lsum_single, LinearMap.sum_apply]
  rfl

/-- The boundary of a boundary vanishes. -/
theorem boundary_comp_boundary (c : SimplicialCocycle K (GL (Fin r) R)) (n : ℕ) :
    boundary c n ∘ₗ boundary c (n + 1) = 0 := by
  refine Finsupp.lhom_ext fun s a => ?_
  have hc : ∀ j i, c (((s.deleteVertex j).deleteVertex i).vertex 0) ((s.deleteVertex j).vertex 0) *
      c ((s.deleteVertex j).vertex 0) (s.vertex 0) =
        c (((s.deleteVertex j).deleteVertex i).vertex 0) (s.vertex 0) := fun j i => by
    have hj := Finset.mem_of_mem_erase ((s.deleteVertex j).vertex_mem 0)
    have hi := Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (((s.deleteVertex j).deleteVertex i).vertex_mem 0))
    exact (mul_eq_one_iff_eq_inv.1 (c.isFlat _ _ _ ((K.isRelLowerSet_faces s.mem).2
      (Finset.insert_subset hi (Finset.insert_subset hj
        (Finset.singleton_subset_iff.2 (s.vertex_mem 0)))) (Finset.insert_nonempty _ _)))).trans
      (c.map_swap _ _).symm
  rw [LinearMap.comp_apply, boundary_single, map_sum, LinearMap.zero_apply]
  simp only [map_zsmul, boundary_single, Finset.smul_sum, smul_smul, ← pow_add, mulVec_mulVec,
    ← Units.val_mul, hc]
  refine Fin.sum_sum_neg_one_pow_smul_eq_zero
    (fun j i => Finsupp.single ((s.deleteVertex j).deleteVertex i)
      ((c (((s.deleteVertex j).deleteVertex i).vertex 0) (s.vertex 0)).1 *ᵥ a)) fun j i hji => ?_
  rw [show (s.deleteVertex j).deleteVertex i = (s.deleteVertex i.succ).deleteVertex
    (j.castLT (lt_of_le_of_lt hji i.is_lt)) from
      AbstractSimplicialComplex.Simplex.ext
        (Finset.erase_erase_orderEmbOfFin s.vertices s.card_eq j i hji _ _)]

/-- The **chain complex** of the simplicial complex `K` with coefficients in the local system of
free modules of rank `r` given by the cocycle `c`.  Its homology is the homology of `K` with these
local coefficients.

See more: Kwasik, Sun, Local Coefficients Revisited, arXiv:1801.01148; Goresky, Lecture notes on sheaves
and perverse sheaves, arXiv:2105.12045 (after Steenrod, 1943) -/
def chainComplex (c : SimplicialCocycle K (GL (Fin r) R)) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (K.Simplex n →₀ Fin r → R))
    (fun n => ModuleCat.ofHom (boundary c n))
    (fun n => ModuleCat.hom_ext (boundary_comp_boundary c n))

/-- The basis that makes the chain complex with local coefficients a **based chain complex**: the
simplices `s` with the basis vectors `e_i` of the fibre as coefficients.

See more: Kwasik, Sun, Local Coefficients Revisited, arXiv:1801.01148; Goresky, Lecture notes on sheaves
and perverse sheaves, arXiv:2105.12045 (after Steenrod, 1943) -/
def basis (c : SimplicialCocycle K (GL (Fin r) R)) (n : ℕ) :
    Module.Basis (K.Simplex n × Fin r) R ((chainComplex c).X n) :=
  (Finsupp.basis fun _ : K.Simplex n => Pi.basisFun R (Fin r)).reindex (Equiv.sigmaEquivProd _ _)

end Published2.SimplicialLocalSystem
