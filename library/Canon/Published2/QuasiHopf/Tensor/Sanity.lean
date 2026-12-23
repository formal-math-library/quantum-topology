/-
Tests for the tensor product of representations of a quasi-bialgebra.
-/
import Canon.Hopf.Representation
import Canon.Lemmas.Hopf.AdicQuasiBialgebra
import Canon.Lemmas.Links2.QuasiHopf.Coherence
import Canon.Lemmas.Links2.QuasiHopf.PointRep
import Canon.Published2.QuasiHopf.Tensor

/-!
# Tests for the tensor product of representations of a quasi-bialgebra

A bialgebra is a quasi-bialgebra with associator `1`, and then the tensor product and the
reassociation are the known ones. For the functions on a finite monoid with a 3-cocycle `ω` the
points of the monoid give representations on the ground ring: their tensor products follow the
multiplication of the monoid, and the associativity constraint is multiplication by `ω`.
-/

namespace Published2.QuasiHopfTensorSanity

open TensorProduct QuasiHopf Hopf.AdicQuasiBialgebra

section Bialgebra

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

variable {k H V W X : Type*} [CommRing k] [Ring H] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup X] [Module k X]

/-- Value. For a bialgebra the tensor product of representations is the known one. -/
theorem tensorRep_baseOfBialgebra [Bialgebra k H] (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) :
    tensorRep (baseOfBialgebra k H) ρ σ = Hopf.tensorRep ρ σ :=
  rfl

/-- Value. For a bialgebra the associativity constraint only moves the brackets. -/
theorem assoc_baseOfBialgebra [Bialgebra k H] (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X) :
    assoc (baseOfBialgebra k H) ρ σ τ = TensorProduct.assoc k V W X := by
  refine LinearEquiv.toLinearMap_injective ?_
  show (TensorProduct.assoc k V W X).toLinearMap ∘ₗ outerRep (outerRep ρ σ) τ 1 = _
  rw [map_one]
  rfl

/-- Property. The associativity constraint commutes with the actions. -/
theorem assoc_tensorRep [Algebra k H] (Q : Hopf.QuasiBialgebra k H) (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X) (a : H) (x : (V ⊗[k] W) ⊗[k] X) :
    assoc Q ρ σ τ (tensorRep Q (tensorRep Q ρ σ) τ a x) =
      tensorRep Q ρ (tensorRep Q σ τ) a (assoc Q ρ σ τ x) :=
  LinearMap.congr_fun (assoc_isRepHom Q ρ σ τ a) x

end Bialgebra

section Monoid

variable {k M : Type*} [CommRing k] [Nontrivial k] [Fintype M] [DecidableEq M] [Monoid M]
  (ω : M → M → M → kˣ)
  (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
  (hn : ∀ a c, ω a 1 c = 1)

/-- Value. For the functions on a finite monoid the tensor product of the representations by the
values at `a` and at `b` is the one by the value at `a b`. -/
theorem tensorRep_pointRep (a b : M) (f : M → k) (t : k ⊗[k] k) :
    tensorRep (baseOfCocycle ω hω hn) (pointRep k a) (pointRep k b) f t = f (a * b) • t :=
  (outerRep_pointRep a b _ t).trans (congrArg (· • t) (Hopf.FunAlg.evalTwo_comul _ f a b))

/-- Value. For the functions on a finite monoid with a 3-cocycle `ω` the associativity constraint of
the representations by the values at `a`, `b` and `c` is multiplication by `ω(a, b, c)`. -/
theorem assoc_pointRep (a b c : M) (r s t : k) :
    assoc (baseOfCocycle ω hω hn) (pointRep k a) (pointRep k b) (pointRep k c) ((r ⊗ₜ s) ⊗ₜ t) =
      (ω a b c : k) • r ⊗ₜ (s ⊗ₜ t) := by
  refine (congrArg (TensorProduct.assoc k k k k) (outerRep_outerRep_pointRep a b c _ _)).trans ?_
  rw [map_smul]
  exact congrArg (· • _) (Hopf.FunAlg.evalThree_unitThree ω a b c)

end Monoid

end Published2.QuasiHopfTensorSanity
