import Canon.AlgebraicTopology.TQFT.Invertible.Classification
import Canon.AlgebraicTopology.TQFT.Invertible.Classification.Sanity

namespace QT.Witnesses.AlgebraicTopology.TQFT.Invertible.Classification

/-- The 2-vector space `Vect² = Mod_fd(ℚ²)` over `ℚ`, the object `2` of the Kapranov–Voevodsky
2-category `Vect₂` (two simple objects).
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, prose. -/
def vectSq : KV2Vect ℚ := ⟨2⟩

/-- The object `vectSq` has two simple objects. -/
theorem vectSq_rank : vectSq.rank = 2 := rfl

/-- The layer of `Vect₂` over `ℚ`: for objects `m`, `m'` the hom-tower of `m × m'` matrices of
finite-dimensional vector spaces, identity matrices, and composition by matrix multiplication
with `⊕`, `⊗`.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 10, prose. -/
def vectTwoLayer :
    GlobularTower.Layer (GlobularTower.{0} 1) GlobularTower.Obj (KVVect ℚ 2).Obj :=
  (KVVect ℚ 2).layer

/-- The 1-cells `m → m'` of `vectTwoLayer` are `m × m'` matrices of vector spaces. -/
theorem vectTwoLayer_hom (m m' : ℕ) :
    (vectTwoLayer.hom ⟨m⟩ ⟨m'⟩).Obj = (Fin m × Fin m' → FGModuleCat.{0} ℚ) :=
  rfl

/-- `Vect₁` over `ℚ` (finite-dimensional vector spaces) with its zero `0`, unit `ℚ`, direct sum
`V × W` and tensor product `V ⊗ W`.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 10, prose. -/
def vectOneSumTensor : (KVVect ℚ 1).SumTensor :=
  (KVVect.withSumTensor ℚ 1).2

/-- The tensor product of `vectOneSumTensor` is the tensor product of vector spaces. -/
theorem vectOneSumTensor_tensor (V W : FGModuleCat.{0} ℚ) :
    vectOneSumTensor.tensor V W = CategoryTheory.MonoidalCategory.tensorObj V W :=
  rfl

end QT.Witnesses.AlgebraicTopology.TQFT.Invertible.Classification

