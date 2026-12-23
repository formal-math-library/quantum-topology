import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleDual
import Canon.Subfactor.SmallIndex.Proofs.ComplexConjugateInvariant
import Canon.Subfactor.SmallIndex.Proofs.Foundations.GraphTransport

/-!
# A subfactor with the graphs `2221` is self-dual and chiral

An extremal inclusion of index `(5 + √21) / 2` with both principal graphs `2221` has the dual of
its standard invariant as standard invariant, and no complex conjugate of it has the same one.

## Main results

* `SmallIndexSubfactors.haveDual_self_izumi2221`
* `SmallIndexSubfactors.not_haveIsomorphic_conjugate_izumi2221`
* `SmallIndexSubfactors.exists_selfDual_chiral_izumi2221`
-/

open VonNeumannAlgebra (jonesIndex)
open Subfactor PointedGraph

namespace SmallIndexSubfactors

universe u

/-- The lattice of commuting squares of the dual is a dual of that of the lattice. -/
theorem isDual_toCommutingSquareLattice_dual {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄) :
    L.toCommutingSquareLattice.IsDual L.dual.toCommutingSquareLattice := by
  refine ⟨L.dualCarrier.subtype, Subtype.val_injective, fun i j x => Iff.rfl, fun i j y hy => ?_,
    fun j hj => L.dual_e hj, fun i j x y h => ?_, fun i j x y h => ?_⟩
  · obtain ⟨x, -, hx⟩ := L.exists_dualCarrier_eq hy
    exact ⟨x, hx⟩
  · exact congrArg (fun z => L.cond (i + 1) (j + 1) z) h
  · exact congrArg (fun z => L.cond (i + 1 + 1) (j + 1) z) h

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} (hext : IsExtremal N M)
  (hidx : jonesIndex N M = ENNReal.ofReal ((5 + √21) / 2))
  (hΓ : N.IsPrincipalGraph M izumi2221) (hΓ' : N.IsDualPrincipalGraph M izumi2221)
include hext hidx hΓ hΓ'

/-- The tracial lattice of the inclusion, with what the square needs. -/
theorem exists_lambdaLattice_izumi2221 :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (L : LambdaLattice 𝔄), IsStandardInvariant N M L.toCommutingSquareLattice ∧ L.IsStandard ∧
        L.modulus = q2221Modulus ∧ izumi2221.Isomorphic L.principalGraph ∧
          izumi2221.Isomorphic L.dual.principalGraph := by
  obtain ⟨𝔄, i₁, i₂, i₃, i₄, L, hst, hL, heq⟩ := exists_lambdaLattice_of_isExtremal hext
  refine ⟨𝔄, i₁, i₂, i₃, i₄, L, hL, hst, ?_, (isPrincipalGraph_iff_lattice hL).1 hΓ,
    (isDualPrincipalGraph_iff_lattice hL).1 hΓ'⟩
  rw [hidx, ENNReal.ofReal_eq_ofReal_iff (by positivity) (sq_nonneg _)] at heq
  rw [q2221Modulus, heq, Real.sqrt_sq L.modulus_pos.le]

/-- **The inclusion is self-dual.** -/
theorem haveDual_self_izumi2221 : HaveDualStandardInvariants N M N M := by
  obtain ⟨𝔄, _, _, _, _, L, hL, hst, hd, h, h'⟩ :=
    exists_lambdaLattice_izumi2221 hext hidx hΓ hΓ'
  refine (haveDual_iff hL hL).2 ((isDual_toCommutingSquareLattice_dual L).congr
    ((LambdaLattice.isomorphic_toCommutingSquareLattice_iff (L := L) (L' := L)).2
      ⟨StarAlgEquiv.refl ℂ 𝔄, fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩)
    ((LambdaLattice.isomorphic_toCommutingSquareLattice_iff (L := L.dual) (L' := L)).2
      (q2221_isomorphic_dual hst hd h h').symm))

/-- **No complex conjugate of the inclusion has its standard invariant.** -/
theorem not_haveIsomorphic_conjugate_izumi2221 {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P Q : VonNeumannAlgebra K}
    {θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra} (hθ : IsComplexConjugateVia N M P Q θ) :
    ¬ HaveIsomorphicStandardInvariants N M P Q := by
  obtain ⟨𝔄, _, _, _, _, L, hL, hst, hd, h, h'⟩ :=
    exists_lambdaLattice_izumi2221 hext hidx hΓ hΓ'
  exact not_haveIsomorphic_of_isComplexConjugateVia hL
    (q2221_not_isomorphic_conjugate hst hd h h') hθ

/-- The inclusion is self-dual and the inclusion on the conjugate space is a complex conjugate
with another standard invariant. -/
theorem exists_selfDual_chiral_izumi2221 :
    HaveDualStandardInvariants N M N M ∧
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (P Q : VonNeumannAlgebra K)
        (θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra),
        IsComplexConjugateVia N M P Q θ ∧ ¬ HaveIsomorphicStandardInvariants N M P Q :=
  ⟨haveDual_self_izumi2221 hext hidx hΓ hΓ', _, _, _, inferInstance, _, _, _,
    isComplexConjugateVia_complexConjugateEquiv hΓ.2.2.1,
    not_haveIsomorphic_conjugate_izumi2221 hext hidx hΓ hΓ'
      (isComplexConjugateVia_complexConjugateEquiv hΓ.2.2.1)⟩

end SmallIndexSubfactors
