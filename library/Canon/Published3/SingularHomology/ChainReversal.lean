import Canon.AlgebraicTopology.SingularChainComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Tactic

/-!
# Reversal of the vertices of singular simplices

Reading the vertices of the standard simplex in the opposite order turns a singular simplex `σ`
into another one, `σ̄`. With the sign `(-1) ^ (n * (n + 1) / 2)` in dimension `n`, which is the sign
of the reversal of `n + 1` letters, this is a chain map. It carries the product of two cochains to
their product in the other order, and so it is the map by which one sees that the cup product is
graded commutative.

## Main definitions

* `Published3.SingularHomology.reverseSimplex σ`: the singular simplex `σ̄`.
* `Published3.SingularHomology.chainReversal R X`: the chain map `σ ↦ (-1) ^ (n * (n + 1) / 2) • σ̄`
  of the singular chain complex `S_*(X; R)`.
-/

universe u v

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

namespace Published3.SingularHomology

/-- The singular `n`-simplex `σ̄` with the vertices of `σ` in the opposite order: `σ` after the
affine map of the standard `n`-simplex that sends its vertex `i` to the vertex `n - i`. -/
noncomputable def reverseSimplex {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm
    ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ).comp
      ⟨stdSimplex.map Fin.rev, stdSimplex.continuous_map _⟩)

/-- The `i`-th face of the reversed simplex is the reversal of the face at the opposite place. -/
theorem δ_reverseSimplex {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (reverseSimplex σ) =
      reverseSimplex ((TopCat.toSSet.obj (TopCat.of X)).δ i.rev σ) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).injective
  ext x
  change TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n + 1⦌) σ
      (stdSimplex.map Fin.rev (stdSimplex.map i.succAbove x)) =
    TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n + 1⦌) σ
      (stdSimplex.map i.rev.succAbove (stdSimplex.map Fin.rev x))
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  congr 2
  funext j
  simp [Fin.succAbove_rev_left]

/-- The sign `(-1) ^ (n * (n + 1) / 2)` of the reversal of `n + 1` letters. -/
def reversalSign (n : ℕ) : ℤ := (-1) ^ (n * (n + 1) / 2)

/-- The sign in the next dimension. -/
theorem reversalSign_succ (n : ℕ) :
    reversalSign (n + 1) = reversalSign n * (-1) ^ (n + 1) := by
  have h : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ two_pos]
  simp only [reversalSign, h]
  ring

/-- The map of `n`-chains that sends each singular simplex `σ` to
`(-1) ^ (n * (n + 1) / 2) • σ̄`. -/
noncomputable def reversalHom (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R (ULift.{u} R))).X n ⟶
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R (ULift.{u} R))).X n :=
  ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan
    (ModuleCat.of R (ULift.{u} R)) n).desc (Cofan.mk _ fun σ =>
      reversalSign n •
        (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (reverseSimplex σ))

/-- The value of the map of `n`-chains on a singular simplex. -/
theorem ι_reversalHom (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ reversalHom R X n =
      reversalSign n •
        (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (reverseSimplex σ) :=
  ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan
    (ModuleCat.of R (ULift.{u} R)) n).fac _ ⟨σ⟩

/-- The maps of chains commute with the boundary. -/
theorem reversalHom_comm (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] (n : ℕ) :
    reversalHom R X (n + 1) ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
        (ModuleCat.of R (ULift.{u} R))).d (n + 1) n =
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of R (ULift.{u} R))).d (n + 1) n ≫
        reversalHom R X n := by
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [← Category.assoc, ι_reversalHom, Preadditive.zsmul_comp, SSet.ιChainComplex_d,
    ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp, Finset.smul_sum,
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, ι_reversalHom, δ_reverseSimplex, smul_smul, smul_smul,
    Fin.revPerm_apply, Fin.rev_rev, reversalSign_succ]
  congr 1
  have hi : (i : ℕ) ≤ n + 1 := Nat.lt_succ_iff.1 i.isLt
  rw [Fin.val_rev, mul_assoc, ← pow_add,
    show n + 1 + (n + 2 - ((i : ℕ) + 1)) = 2 * (n + 1 - i) + i by omega, pow_add, pow_mul,
    neg_one_sq, one_pow, one_mul, mul_comm]

/-- The **reversal** of singular chains: the chain map `ρ` of the singular chain complex `S_*(X; R)`
to itself that sends a singular `n`-simplex `σ` to `(-1) ^ (n * (n + 1) / 2) • σ̄`, where `σ̄` is
`σ` with the vertices in the opposite order.

See more: standard notion (Friedl, Algebraic Topology I–VI, §81.2, proof of Prop 81.8) -/
noncomputable def chainReversal (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] :
    singularChainComplexB R X ⟶ singularChainComplexB R X where
  f n := reversalHom R X n
  comm' := by
    rintro _ n rfl
    exact reversalHom_comm R X n

end Published3.SingularHomology
