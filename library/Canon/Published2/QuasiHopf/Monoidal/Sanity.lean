/-
Tests for the monoidal category of representations of a quasi-bialgebra.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Hopf.AdicQuasiBialgebra
import Canon.Lemmas.Links2.QuasiHopf.PointRep
import Canon.Lemmas.Links2.QuasiHopf.Rep
import Canon.Published2.QuasiHopf.Monoidal

/-!
# Tests for the monoidal category of representations of a quasi-bialgebra

For a bialgebra this is the known monoidal category. For the functions on the group of order two
with the nontrivial 3-cocycle the associativity isomorphism of three copies of one representation is
multiplication by `-1`.
-/

namespace Published2.QuasiHopfMonoidalSanity

open scoped TensorProduct in
/-- A bialgebra over `k` as a quasi-bialgebra over `k`, with associator `1`. -/
noncomputable def baseOfBialgebra (k : Type*) [CommRing k] (H : Type*) [Ring H]
    [Bialgebra k H] : Hopf.QuasiBialgebra k H where
  comul := Bialgebra.comulAlgHom k H
  counit := Bialgebra.counitAlgHom k H
  associator := 1
  comul_associator h := by
    rw [Units.val_one, mul_one, one_mul]
    exact Coalgebra.coassoc_symm_apply (R := k) h
  pentagon := by
    simp only [Units.val_one, map_one, mul_one, one_mul]
    rfl
  counit_comul h := by
    have h1 : Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H)
        (Bialgebra.comulAlgHom k H h) = 1 ⊗ₜ[k] h :=
      Coalgebra.rTensor_counit_comul (R := k) h
    rw [h1]
    simp
  comul_counit h := by
    have h1 : Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H)
        (Bialgebra.comulAlgHom k H h) = h ⊗ₜ[k] 1 :=
      Coalgebra.lTensor_counit_comul (R := k) h
    rw [h1]
    simp
  counit_associator := by simp

open CategoryTheory TensorProduct QuasiHopf Hopf.AdicQuasiBialgebra

/-- Value. For a bialgebra over a field the monoidal category of representations is the known
one. -/
theorem monoidalCategory_baseOfBialgebra {k H : Type*} [Field k] [Ring H]
    [Bialgebra k H] : monoidalCategory (baseOfBialgebra k H) = Hopf.FDRep.monoidalCategory := by
  have h (M N P : Hopf.FDRep k H) :
      (monoidalCategory (baseOfBialgebra k H)).associator M N P = Hopf.FDRep.associator M N P := by
    refine Iso.ext (Hopf.FDRep.hom_ext ?_)
    show (TensorProduct.assoc k M.V N.V P.V).toLinearMap ∘ₗ outerRep (outerRep M.ρ N.ρ) P.ρ 1 = _
    rw [map_one]
    rfl
  have h' : (monoidalCategory (baseOfBialgebra k H)).toMonoidalCategoryStruct =
      Hopf.FDRep.monoidalCategory.toMonoidalCategoryStruct :=
    congrArg (fun a : ∀ M N P : Hopf.FDRep k H,
        Hopf.FDRep.tensor (Hopf.FDRep.tensor M N) P ≅ Hopf.FDRep.tensor M (Hopf.FDRep.tensor N P) =>
      ({ Hopf.FDRep.monoidalCategory.toMonoidalCategoryStruct with associator := a } :
        MonoidalCategoryStruct (Hopf.FDRep k H))) (funext fun M => funext fun N => funext (h M N))
  revert h'
  generalize monoidalCategory (baseOfBialgebra k H) = M
  generalize (Hopf.FDRep.monoidalCategory : MonoidalCategory (Hopf.FDRep k H)) = M'
  intro h'
  cases M
  cases M'
  congr

/-- Value. For the functions on a finite monoid with a 3-cocycle `ω`, the associativity isomorphism
of the representations by the values at `a`, `b` and `c` is multiplication by `ω(a, b, c)`. -/
theorem associator_pointRep {k M : Type} [Field k] [Fintype M] [DecidableEq M] [Monoid M]
    (ω : M → M → M → kˣ)
    (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
    (hn : ∀ a c, ω a 1 c = 1) (a b c : M) (r s t : k) :
    ((monoidalCategory (baseOfCocycle ω hω hn)).associator ⟨k, pointRep k a⟩ ⟨k, pointRep k b⟩
      ⟨k, pointRep k c⟩).hom.1 ((r ⊗ₜ s) ⊗ₜ t) = (ω a b c : k) • r ⊗ₜ (s ⊗ₜ t) := by
  refine (congrArg (TensorProduct.assoc k k k k) (outerRep_outerRep_pointRep a b c _ _)).trans ?_
  rw [map_smul]
  exact congrArg (· • _) (Hopf.FunAlg.evalThree_unitThree ω a b c)

end Published2.QuasiHopfMonoidalSanity
