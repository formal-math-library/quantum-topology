import Canon.Gauge.Connection
import Canon.JonesRep.PathModel
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.JonesRep.LieClosure
import Canon.Lemmas.JonesRep.PathModel
import Canon.Skein.TemperleyLieb.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The Jones representation on the sectors of the path model

Let `r ≥ 3`. The Temperley–Lieb algebra with loop value `2 cos(π/r)` acts on the combinations of
the walks of `n` steps, from the vertex `1`, on the line graph with the vertices `1, …, r - 1`. Its
elements do not change the end of a walk. So the space is the direct sum of its sectors, one for
each end `ℓ`, and an operator of the algebra is a family of matrices, one for each sector. The
braid group `B_n` acts through the Temperley–Lieb algebra by unitary matrices. This is the Jones
representation at the root of unity `e^{2πi/r}`.

## Main definitions

* `Published.JonesRep.tlHom r n`: the Temperley–Lieb algebra acting on all sectors.
* `Published.JonesRep.sector r n ℓ`: the unitary representation of `B_n` on the sector of `ℓ`.
* `Published.JonesRep.rep r n`: the Jones representation of `B_n`, the direct sum of its sectors.
* `Published.JonesRep.closedImage r n`: the closure of the image of the Jones representation.
* `Published.JonesRep.closedImageLie r n`: the Lie algebra of this closed group.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Published.JonesRep

/-- The path model representation `Φ` of the Temperley–Lieb algebra `TL_n(d)` on all sectors at
once, where `d = 2 cos(π/r)`. It is the homomorphism of algebras that sends the generator `E_{i+1}`
to the family of the matrices `Φ_{i+1}`, which are `JonesRep.tl r n ℓ i` in the basis of the walks
from `1` to `ℓ`.

See more: aharonov-jones-landau p.13 ; aharonov-jones-landau p.14
Convention: generators are numbered from 0; an operator that keeps the ends of walks is given by its blocks, one for each `ℓ < r`, and a block without walks is the zero algebra. -/
def tlHom (r n : ℕ) :
    TemperleyLieb ℂ ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) n →ₐ[ℂ]
      ∀ ℓ : Fin r, Matrix (JonesRep.Path r n ℓ) (JonesRep.Path r n ℓ) ℂ :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ fun i (ℓ : Fin r) => (JonesRep.tl r n ℓ i).map Complex.ofReal, by
      rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
      · rw [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        exact funext fun ℓ => JonesRep.tl_map_mul_self i
      · rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        rcases h with h | h
        · exact funext fun ℓ => JonesRep.tl_map_mul_mul_self h.symm
        · exact funext fun ℓ => JonesRep.tl_map_mul_mul_self' h.symm
      · rw [map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        exact funext fun ℓ => JonesRep.tl_map_comm_of_add_two_le h⟩

/-- The unitary path model representation of the braid group `B_n` on the sector of `ℓ`, the space
with the walks of `n` steps from `1` to `ℓ` as an orthonormal basis. The Artin generator `σ_{i+1}`
acts by the matrix `A Φ_{i+1} + A⁻¹` with `A = i e^{-πi/(2r)}`.

See more: aharonov-jones-landau p.13 ; aharonov-jones-landau p.16
Convention: the normalisation is that of Aharonov, Jones and Landau, where a generator has the eigenvalues `A⁻¹` and `-A³`; Freedman, Larsen and Wang multiply it by the scalar `A⁻³`, which gives the eigenvalues `q = A⁻⁴ = e^{2πi/r}` and `-1`. -/
def sector (r n ℓ : ℕ) : Braid.BraidGroup n →* Matrix.unitaryGroup (JonesRep.Path r n ℓ) ℂ :=
  Braid.BraidGroup.lift
    (fun i => ⟨JonesRep.braidMatrix r n ℓ i, JonesRep.braidMatrix_mem_unitaryGroup i⟩)
    (fun _ _ h => Subtype.ext (JonesRep.braidMatrix_comm_of_add_two_le h))
    (fun _ _ h => Subtype.ext (JonesRep.braidMatrix_braid h.symm))

/-- The Jones representation of the braid group `B_n` at the root of unity `e^{2πi/r}`: the direct
sum of its sectors, with values in the product of the unitary groups of the sectors.

See more: aharonov-jones-landau p.13 ; flw-two-eigenvalue-problem p.10
Convention: the sectors are indexed by the ends `ℓ < r` of walks; the end `ℓ` stands for the Young diagram with at most two rows, `n` boxes and the difference `ℓ - 1` of its rows. The normalisation is that of Aharonov, Jones and Landau, as in `sector`. -/
def rep (r n : ℕ) :
    Braid.BraidGroup n →* ∀ ℓ : Fin r, Matrix.unitaryGroup (JonesRep.Path r n ℓ) ℂ :=
  MonoidHom.pi fun ℓ => sector r n ℓ

/-- The closed image of the Jones representation: the closure of the image of the braid group `B_n`
in the product of the unitary groups of the sectors, a compact group.

See more: aharonov-jones-landau p.13 ; flw-two-eigenvalue-problem p.2
Convention: the normalisation is that of Aharonov, Jones and Landau, as in `sector`; that of Freedman, Larsen and Wang multiplies the image of each generator by `A⁻³`, and so changes the group by scalars. -/
def closedImage (r n : ℕ) :
    Subgroup (∀ ℓ : Fin r, Matrix.unitaryGroup (JonesRep.Path r n ℓ) ℂ) :=
  (rep r n).range.topologicalClosure

/-- The homomorphism that regards a family of unitary matrices as a family of matrices. -/
def toMatrices (r n : ℕ) : (∀ ℓ : Fin r, Matrix.unitaryGroup (JonesRep.Path r n ℓ) ℂ) →*
    ∀ ℓ : Fin r, Matrix (JonesRep.Path r n ℓ) (JonesRep.Path r n ℓ) ℂ :=
  MonoidHom.pi fun ℓ =>
    (Matrix.unitaryGroup (JonesRep.Path r n ℓ) ℂ).subtype.comp (Pi.evalMonoidHom _ ℓ)

/-- The closed image is closed in the algebra of the families of matrices. -/
theorem isClosed_map_toMatrices (r n : ℕ) :
    IsClosed (((closedImage r n).toSubmonoid.map (toMatrices r n) : Submonoid _) :
      Set (∀ ℓ : Fin r, Matrix (JonesRep.Path r n ℓ) (JonesRep.Path r n ℓ) ℂ)) :=
  (Topology.IsClosedEmbedding.piMap fun ℓ : Fin r =>
    (isClosed_unitary (R := Matrix (JonesRep.Path r n ℓ)
      (JonesRep.Path r n ℓ) ℂ)).isClosedEmbedding_subtypeVal).isClosedMap _
    (Subgroup.isClosed_topologicalClosure (rep r n).range)

attribute [local instance] LieRing.ofAssociativeRing in
/-- The Lie algebra of the closed image of the Jones representation, a real Lie algebra of families
of matrices, one for each sector, with the commutator as its bracket. It consists of the families
`X` such that `exp (t X)` lies in the closed image for every real number `t`.

See more: standard textbooks -/
def closedImageLie (r n : ℕ) :
    LieSubalgebra ℝ (∀ ℓ : Fin r, Matrix (JonesRep.Path r n ℓ) (JonesRep.Path r n ℓ) ℂ) where
  carrier := Gauge.lieAlgebra ((closedImage r n).toSubmonoid.map (toMatrices r n))
  add_mem' hX hY := JonesRep.lieSet_add_mem (isClosed_map_toMatrices r n)
    (fun _ ha _ hb => mul_mem ha hb) hX hY
  zero_mem' t := by
    rw [smul_zero, NormedSpace.exp_zero]
    exact one_mem _
  smul_mem' c _ hX := JonesRep.lieSet_smul_mem c hX
  lie_mem' hX hY := JonesRep.lieSet_bracket_mem (isClosed_map_toMatrices r n)
    (fun _ ha _ hb => mul_mem ha hb) hX hY

end Published.JonesRep
