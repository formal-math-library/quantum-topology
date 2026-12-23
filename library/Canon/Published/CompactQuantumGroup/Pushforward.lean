import Canon.Lemmas.QuantumGroup.CompactMatrix.Coefficient
import Canon.Published.CompactQuantumGroup.Morphism
import Canon.QuantumGroup.Corepresentation

/-!
# Push-forward of corepresentations

A morphism of compact matrix quantum groups, applied to the entries of a matrix, carries the
finite-dimensional unitary corepresentations of one quantum group to corepresentations of the other
one, with the same intertwiners. For compact groups this is the restriction of representations along
a homomorphism of groups.

## Main definitions

* `Published.CompactQuantumGroup.Morphism.mapCorep φ V`: the corepresentation `(φ (v_ij))`.
* `Published.CompactQuantumGroup.Morphism.functor φ`: the functor between the categories of
  finite-dimensional unitary corepresentations.
-/

noncomputable section

open CategoryTheory

universe u v

namespace Published.CompactQuantumGroup

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{v} m}

/-- The matrix `(v_ij)` of a finite-dimensional unitary corepresentation, with its entries in the
Hopf `*`-algebra of coefficients. -/
def coefficientMatrix (V : UnitaryCorep G) :
    Matrix (Fin V.dim) (Fin V.dim) G.coefficientAlgebra :=
  Matrix.of fun i j => ⟨V.mat i j, CompactMatrixQuantumGroup.mem_coefficientAlgebra_of_isCorepMat
    (.of_comul V.mat_mem_unitary V.comul_mat) i j⟩

/-- The matrix of coefficients is unitary. -/
theorem coefficientMatrix_mem_unitary (V : UnitaryCorep G) :
    coefficientMatrix V ∈ unitary (Matrix (Fin V.dim) (Fin V.dim) G.coefficientAlgebra) := by
  have hinj : Function.Injective fun M : Matrix (Fin V.dim) (Fin V.dim) G.coefficientAlgebra =>
      M.map G.coefficientAlgebra.subtype := Matrix.map_injective Subtype.val_injective
  have h := Unitary.mem_iff.1 V.mat_mem_unitary
  have h1 : (1 : Matrix (Fin V.dim) (Fin V.dim) G.coefficientAlgebra).map
      G.coefficientAlgebra.subtype = 1 := Matrix.map_one _ rfl rfl
  exact Unitary.mem_iff.2 ⟨hinj (Matrix.map_mul.trans (h.1.trans h1.symm)),
    hinj (Matrix.map_mul.trans (h.2.trans h1.symm))⟩

/-- An intertwiner `T` from `v` to `w` relates the coefficients by `T v = w T`. -/
theorem sum_smul_coefficientMatrix {V W : UnitaryCorep G} (f : V ⟶ W) (i : Fin W.dim)
    (j : Fin V.dim) :
    ∑ k, UnitaryCorep.Hom.matrix f i k • coefficientMatrix V k j =
      ∑ k, UnitaryCorep.Hom.matrix f k j • coefficientMatrix W i k := by
  refine Subtype.ext ?_
  have h := congrFun (congrFun (UnitaryCorep.Hom.comm f) i) j
  simp only [Matrix.mul_apply, Matrix.map_apply, ← Algebra.smul_def,
    ← Algebra.commutes, UnitaryCorep.scalarMat] at h
  simpa [coefficientMatrix] using h

namespace Morphism

variable (φ : Morphism G H)

/-- The **push-forward of a corepresentation** along a morphism `φ` of compact matrix quantum
groups: the unitary corepresentation with the matrix `(φ (v_ij))`, on the same space `ℂ^d`.

See more: standard textbooks -/
def mapCorep (V : UnitaryCorep G) : UnitaryCorep H where
  dim := V.dim
  mat := Matrix.of fun i j => (φ.toStarAlgHom (coefficientMatrix V i j) : H.carrier)
  mat_mem_unitary := by
    have h := Unitary.mem_iff.1 (coefficientMatrix_mem_unitary V)
    let f := H.coefficientAlgebra.subtype.comp φ.toStarAlgHom
    have hs : star ((coefficientMatrix V).map f) = (star (coefficientMatrix V)).map f :=
      Matrix.ext fun i j => (map_star f _).symm
    have h1 : (1 : Matrix (Fin V.dim) (Fin V.dim) G.coefficientAlgebra).map f = 1 :=
      Matrix.map_one f (map_zero f) (map_one f)
    exact Unitary.mem_iff.2 ⟨(congrArg (· * (coefficientMatrix V).map f) hs).trans
        (Matrix.map_mul.symm.trans ((congrArg (Matrix.map · f) h.1).trans h1)),
      (congrArg ((coefficientMatrix V).map f * ·) hs).trans
        (Matrix.map_mul.symm.trans ((congrArg (Matrix.map · f) h.2).trans h1))⟩
  comul_mat i j := φ.comul_apply (coefficientMatrix V i j) V.dim (fun k => coefficientMatrix V i k)
    (fun k => coefficientMatrix V k j) (V.comul_mat i j)

/-- The matrix of an intertwiner of corepresentations also intertwines their push-forwards. -/
theorem matrix_mem_intertwiners {V W : UnitaryCorep G} (f : V ⟶ W) :
    UnitaryCorep.Hom.matrix f ∈ UnitaryCorep.intertwiners (φ.mapCorep V) (φ.mapCorep W) := by
  refine UnitaryCorep.mem_intertwiners.2 (Matrix.ext fun (i : Fin W.dim) (j : Fin V.dim) => ?_)
  have h := congrArg (fun x => (φ.toStarAlgHom x : H.carrier)) (sum_smul_coefficientMatrix f i j)
  simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
  refine ((Finset.sum_congr rfl fun k _ => ?_).trans h).trans (Finset.sum_congr rfl fun k _ => ?_)
  · exact (Algebra.smul_def _ _).symm
  · exact (Algebra.smul_def _ _).trans (Algebra.commutes _ _)

/-- The **functor of a morphism** `φ` of compact matrix quantum groups, from the finite-dimensional
unitary corepresentations of `G` to those of `H`: it pushes corepresentations forward along `φ` and
leaves the intertwiners as they are.

See more: standard textbooks -/
def functor : UnitaryCorep G ⥤ UnitaryCorep H where
  obj V := φ.mapCorep V
  map {V W} f := UnitaryCorep.homMk (V := φ.mapCorep V) (W := φ.mapCorep W)
    (UnitaryCorep.Hom.matrix (V := V) (W := W) f) (φ.matrix_mem_intertwiners f)
  map_id _ := rfl
  map_comp _ _ := rfl

end Morphism

end Published.CompactQuantumGroup
