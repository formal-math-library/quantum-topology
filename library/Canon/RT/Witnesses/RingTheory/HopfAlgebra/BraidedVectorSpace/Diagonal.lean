import Canon.RingTheory.HopfAlgebra.BraidedVectorSpace.Diagonal
import Canon.RingTheory.HopfAlgebra.BraidedVectorSpace.Diagonal.Sanity

open TensorProduct BraidedVectorSpace

namespace RT.Witnesses.RingTheory.HopfAlgebra.BraidedVectorSpace.Diagonal

/-- The `B_2` braided vector space of Cartan type over `ℚ`, `q = 2`, `d = (1, 2)`. -/
noncomputable abbrev b2Space : BraidedVectorSpace ℚ (Fin 2 →₀ ℚ) :=
  cartanType b2 d2 two

/-- The standard basis of the `B_2` space of Cartan type is a diagonal basis, with matrix
`q_ij = 2 ^ (d_i a_ij)` (Andruskiewitsch–Schneider, Example 4.1, Definition 1.6). -/
noncomputable def b2DiagonalBasis : b2Space.DiagonalBasis (Fin 2) :=
  diagonalBasisOf _

/-- The diagonal endomorphism `x_j ↦ q_ij x_j` of `ℚ²` attached to the `B_2` braiding. -/
noncomputable def b2G (i : Fin 2) : Module.End ℚ (Fin 2 →₀ ℚ) :=
  Finsupp.lsum ℚ fun j => ((b2.cartanBraiding d2 two i j : ℚˣ) : ℚ) • Finsupp.lsingle j

/-- Group-type data of the `B_2` space of Cartan type: the standard basis with
`g_i(x_j) = q_ij x_j` (Andruskiewitsch–Schneider, Definition 1.6). -/
noncomputable def b2GroupTypeBasis : b2Space.GroupTypeBasis (Fin 2) where
  basis := Finsupp.basisSingleOne
  g := b2G
  braiding_tmul i j := by
    have h := (diagonalBasisOf (k := ℚ) (b2.cartanBraiding d2 two)).braiding_tmul i j
    simp only [diagonalBasisOf, Finsupp.coe_basisSingleOne] at h
    simp only [Finsupp.coe_basisSingleOne, b2Space, cartanType, h, b2G, Finsupp.coe_lsum,
      LinearMap.coe_smul, Pi.smul_apply, Finsupp.lsingle_apply, Finsupp.single_zero, smul_zero,
      Finsupp.sum_single_index, smul_tmul']

end RT.Witnesses.RingTheory.HopfAlgebra.BraidedVectorSpace.Diagonal

