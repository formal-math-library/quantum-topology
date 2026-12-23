/-
Tests for the action of a Hopf algebra on linear maps.
-/
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Links3.Hopf.HomRep
import Canon.Published3.Hopf.Cotrace
import Canon.Published3.Hopf.HomRep
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the action of a Hopf algebra on linear maps

* The invariant linear maps are the homomorphisms of representations, and tensors of vectors and
  linear forms give linear maps.
* For a group algebra this is Mathlib's action of the group on linear maps, and for linear forms it
  is the dual representation.
* An example over Sweedler's Hopf algebra, which is not cocommutative.
-/

namespace Published3.HomRepSanity

open Coalgebra HopfAlgebra TensorProduct

section

variable {R A V W : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Defining property. A linear map is invariant if and only if it is a homomorphism of
representations. -/
theorem forall_homRep_eq_iff (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (f : V →ₗ[R] W) :
    (∀ a, homRep ρ σ a f = counit (R := R) a • f) ↔ Hopf.IsRepHom ρ σ f := by
  have h := isRepHom_lift_iff (Hopf.trivialRep R A) ρ σ (LinearMap.toSpanSingleton R _ f)
  have e : TensorProduct.lift (LinearMap.toSpanSingleton R _ f) =
      f ∘ₗ (TensorProduct.lid R V).toLinearMap := TensorProduct.ext' fun r v => by simp
  rw [e] at h
  refine Iff.trans ⟨fun H a => ?_, fun H a => ?_⟩ (h.symm.trans ⟨fun H => ?_, fun H => ?_⟩)
  · ext1
    simpa [Hopf.trivialRep] using (H a).symm
  · simpa [Hopf.trivialRep] using (LinearMap.congr_fun (H a) 1).symm
  · have := H.comp (Hopf.isRepHom_lid ρ).symm
    rwa [LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.comp_id] at this
  · exact H.comp (Hopf.isRepHom_lid ρ)

/-- The action on linear forms is the dual representation. -/
theorem homRep_trivialRep (ρ : A →ₐ[R] Module.End R V) :
    homRep ρ (Hopf.trivialRep R A) = Hopf.dualRep ρ := by
  ext a φ v
  have h := congrArg (fun b => φ (ρ (antipode R b) v)) (sum_counit_smul (ℛ R a))
  simpa [homRep_apply _ _ (ℛ R a).eq, Hopf.trivialRep, Hopf.dualRep_apply_apply] using h

/-- The map `W ⊗ V* → Hom(V, W)` that sends `w ⊗ φ` to `v ↦ φ(v) w` is a homomorphism. -/
theorem isRepHom_dualTensorHom (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    Hopf.IsRepHom (Hopf.tensorRep σ (Hopf.dualRep ρ)) (homRep ρ σ)
      (dualTensorHom R V W ∘ₗ (TensorProduct.comm R W (Module.Dual R V)).toLinearMap) := by
  refine fun a => TensorProduct.ext' fun w φ => ?_
  ext v
  simp [homRep_apply _ _ (ℛ R a).eq, Hopf.tensorRep_eq_sum]

end

/-- For a group algebra the group acts by conjugation. -/
theorem homRep_asAlgebraHom {k G V W : Type*} [CommSemiring k] [Group G] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) :
    homRep ρ.asAlgebraHom σ.asAlgebraHom = (ρ.linHom σ).asAlgebraHom := by
  refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
  rw [← MonoidAlgebra.of_apply, Representation.asAlgebraHom_of]
  ext f v
  simp [homRep, precompRep, MonoidAlgebra.of_apply]

/-- Averaging over an element is its action on linear maps. -/
theorem integralAverage_eq_homRep {k H V W : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) (a : H) (f : V →ₗ[k] W) :
    integralAverage ρ σ a f = homRep ρ σ a f := by
  rw [homRep_apply ρ σ (ℛ k a).eq, integralAverage, ← (ℛ k a).eq, map_sum]
  rfl

/-- Example. Over Sweedler's Hopf algebra, with `Δ x = x ⊗ g + 1 ⊗ x` and `S x = g x`, the element
`x` acts on a linear endomorphism `f` of the regular representation by
`a ↦ x f(g a) + f(g x a)`. -/
theorem homRep_sweedler {R : Type*} [CommRing R] (f : Hopf.Sweedler R →ₗ[R] Hopf.Sweedler R)
    (a : Hopf.Sweedler R) :
    homRep (Algebra.lmul R (Hopf.Sweedler R)) (Algebra.lmul R _) Hopf.Sweedler.x f a =
      Hopf.Sweedler.x * f (Hopf.Sweedler.g * a) + f (Hopf.Sweedler.gx * a) := by
  simp [homRep, precompRep]

end Published3.HomRepSanity
