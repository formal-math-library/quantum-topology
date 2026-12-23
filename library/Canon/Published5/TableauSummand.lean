/-
The summands of the tensor powers of the vector comodule of quantum `SL_n` cut out by standard
tableaux.
-/
import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Published5.MatrixUnit
import Canon.Lemmas.Published5.VectorRMatrix

/-!
# Summands of tensor powers of the vector comodule

Let `V` be the vector comodule of the quantized coordinate ring `O_q(SL_n)` over a field `k`.
Jimbo's R-matrix in neighbouring factors makes the Hecke algebra `H_m(q²)` act on `V^{⊗m}` by maps
of comodules. If `q²` is generic, the path idempotents of the standard tableaux with `m` cells cut
`V^{⊗m}` into subcomodules, and the matrix units are isomorphisms between those of the tableaux of
the same shape.

## Main definitions

* `Published5.OqSL.heckeAction q n m`: the action of the Hecke algebra on `V^{⊗m}`.
* `Published5.OqSL.tableauSummand n hq hμ T`: the summand of `V^{⊗m}` of a standard tableau `T`,
  with its inclusion `summandInclusion` and the projection `summandProjection` onto it.
* `Published5.OqSL.tableauSummandIso n hq hμ S T`: the isomorphism between the summands of two
  standard tableaux of the same shape.
-/

universe u

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumGroup QuantumGroup.OqSL
open HeckeAlgebraB.Seminormal BraidRep

namespace OqSL

variable {k : Type u} [Field k] {q : kˣ} {m : ℕ} {μ : YoungDiagram}

/-- The automorphism `q • Ř` of the square `V ⊗ V` of the vector comodule of `O_q(SL_n)`, with
Jimbo's R-matrix `Ř`: its eigenvalues are `q ^ 2` and `-1`. -/
noncomputable def heckeOperator (q : kˣ) (n : ℕ) :
    vectorComodule q n ⊗ vectorComodule q n ≅ vectorComodule q n ⊗ vectorComodule q n :=
  FDComod.isoOfLinearEquiv
    (LinearEquiv.ofBijective ((q : k) • jimboRMatrix q n) (VectorRMatrix.bijective q n))
    (VectorRMatrix.smul_comm_coact q n)

/-- The linear map underlying the automorphism `q • Ř`. -/
theorem toLinearMap_heckeOperator_hom (q : kˣ) (n : ℕ) :
    FDComod.Hom.toLinearMap (heckeOperator q n).hom = (q : k) • jimboRMatrix q n :=
  rfl

/-- The quadratic relation of the automorphism `q • Ř`. -/
theorem heckeOperator_quadratic (q : kˣ) (n : ℕ) :
    (heckeOperator q n).hom ≫ (heckeOperator q n).hom =
      ((q : k) ^ 2 - 1) • (heckeOperator q n).hom + (q : k) ^ 2 • 𝟙 _ :=
  FDComod.hom_ext (VectorRMatrix.smul_jimboRMatrix_mul_self q n)

/-- The **action of the Hecke algebra `H_m(q²)` on the tensor power `V^{⊗m}`** of the vector
comodule of `O_q(SL_n)`, by maps of comodules: the generator `T_i` acts as `q • Ř` on the factors
`i` and `i + 1`, counted from `0`, and as the identity on the others, where `Ř` is Jimbo's R-matrix.

See more: jordans-sl-n-type p.10
See more: jordans-sl-n-type p.11
Convention: the source's `μ` and `q` are `q` and `q²` here, its basis is numbered backwards, and its representations of `SU_μ(d)` are comodules of `O_q(SL_n)` over any field, for any unit `q`; generators and factors are counted from `0`. -/
noncomputable def heckeAction (q : kˣ) (n : ℕ) : (m : ℕ) →
    HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m →ₐ[k] End (tensorPow (vectorComodule q n) m)
  | 0 => HeckeAlgebraB.lift _ _ (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      fun i => i.elim0
  | m + 1 => HeckeAlgebraB.lift _ _ (fun i : Fin m => (atPair (heckeOperator q n) m i).hom)
      (fun i => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Pair.atPair_quadratic (heckeOperator q n) _ _ (heckeOperator_quadratic q n) m i)
      (fun i j h => Pair.atPair_braid (heckeOperator q n)
        (VectorRMatrix.first_braid _ (toLinearMap_heckeOperator_hom q n)) m i j h.symm)
      fun i j h => (Pair.atPair_comm (heckeOperator q n) m i j h).symm

/-- The action of a generator of the Hecke algebra on a tensor power. -/
theorem heckeAction_T (q : kˣ) (n m : ℕ) (i : Fin m) :
    heckeAction q n (m + 1) (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := m + 1) i) =
      (atPair (heckeOperator q n) m i).hom := by
  rw [heckeAction]
  exact HeckeAlgebraB.lift_T _ _ _ _ _ _ _

/-- The path idempotent of a standard tableau `T` with `m` cells, acting on the tensor power
`V^{⊗m}` of the vector comodule. -/
noncomputable def summandIdempotent (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (T : StandardYoungTableau μ) :
    tensorPow (vectorComodule q n) m ⟶ tensorPow (vectorComodule q n) m :=
  heckeAction q n m (matrixUnit hq.isUnit hμ T T)

/-- The **summand of the tensor power `V^{⊗m}` of the vector comodule of `O_q(SL_n)` cut out by a
standard tableau** `T` with `m` cells: the subcomodule that is the image of the path idempotent
`matrixUnit T T` of the Hecke algebra `H_m(q²)`, which is a minimal idempotent.

See more: liu-peng-proof-labastida-marino p.14
Convention: of the source's minimal projections those of the standard tableaux, `p_t` in blanchet-hecke-algebras-modular, p. 8; the summand is a comodule of `O_q(SL_n)` where the source has a module of `U_q(sl_N)`, and it is zero if the shape has more than `n` rows. -/
noncomputable def tableauSummand (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (T : StandardYoungTableau μ) : FDComod k (OqSL k q n).1 :=
  image (summandIdempotent n hq hμ T)

/-- The inclusion of the summand of a standard tableau into the tensor power. -/
noncomputable def summandInclusion (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (T : StandardYoungTableau μ) :
    tableauSummand n hq hμ T ⟶ tensorPow (vectorComodule q n) m :=
  image.ι (summandIdempotent n hq hμ T)

/-- The projection of the tensor power onto the summand of a standard tableau. -/
noncomputable def summandProjection (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (T : StandardYoungTableau μ) :
    tensorPow (vectorComodule q n) m ⟶ tableauSummand n hq hμ T :=
  factorThruImage (summandIdempotent n hq hμ T)

/-- The projection onto a summand followed by its inclusion is the path idempotent. -/
@[reassoc]
theorem summandProjection_inclusion (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (T : StandardYoungTableau μ) :
    summandProjection n hq hμ T ≫ summandInclusion n hq hμ T =
      heckeAction q n m (matrixUnit hq.isUnit hμ T T) :=
  image.fac _

/-- The inclusion of a summand followed by the projection onto it is the identity. -/
@[reassoc]
theorem summandInclusion_projection (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (T : StandardYoungTableau μ) :
    summandInclusion n hq hμ T ≫ summandProjection n hq hμ T = 𝟙 _ := by
  have : Mono (summandInclusion n hq hμ T) := inferInstanceAs (Mono (image.ι _))
  have : Epi (summandProjection n hq hμ T) := inferInstanceAs (Epi (factorThruImage _))
  rw [← cancel_epi (summandProjection n hq hμ T), ← cancel_mono (summandInclusion n hq hμ T)]
  simp only [Category.assoc, summandProjection_inclusion, summandProjection_inclusion_assoc,
    Category.comp_id, ← End.mul_def, ← map_mul, matrixUnit_mul_matrixUnit hq]

/-- The matrix units of the Hecke algebra on a tensor power compose. -/
@[reassoc]
theorem heckeAction_matrixUnit_comp (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (S T U : StandardYoungTableau μ) :
    heckeAction q n m (matrixUnit hq.isUnit hμ T S) ≫
        heckeAction q n m (matrixUnit hq.isUnit hμ U T) =
      heckeAction q n m (matrixUnit hq.isUnit hμ U S) := by
  rw [← End.mul_def, ← map_mul, matrixUnit_mul_matrixUnit hq]

/-- The **isomorphism between the summands of two standard tableaux** `S` and `T` of the same shape:
it is given by the matrix unit `matrixUnit T S` of the Hecke algebra, its inverse by
`matrixUnit S T`, so that the path idempotents of the two tableaux are equivalent.

See more: tuba-wenzl-braided p.24
See more: blanchet-hecke-algebras-modular p.8
Convention: the isomorphism of the images of two equivalent idempotents, for the idempotents of two standard tableaux and the matrix units between them. -/
noncomputable def tableauSummandIso (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (S T : StandardYoungTableau μ) : tableauSummand n hq hμ S ≅ tableauSummand n hq hμ T where
  hom := summandInclusion n hq hμ S ≫ heckeAction q n m (matrixUnit hq.isUnit hμ T S) ≫
    summandProjection n hq hμ T
  inv := summandInclusion n hq hμ T ≫ heckeAction q n m (matrixUnit hq.isUnit hμ S T) ≫
    summandProjection n hq hμ S
  hom_inv_id := by
    simp only [Category.assoc, summandProjection_inclusion_assoc,
      heckeAction_matrixUnit_comp_assoc n hq]
    rw [← summandProjection_inclusion_assoc, summandInclusion_projection,
      summandInclusion_projection_assoc]
  inv_hom_id := by
    simp only [Category.assoc, summandProjection_inclusion_assoc,
      heckeAction_matrixUnit_comp_assoc n hq]
    rw [← summandProjection_inclusion_assoc, summandInclusion_projection,
      summandInclusion_projection_assoc]

end OqSL

end Published5
