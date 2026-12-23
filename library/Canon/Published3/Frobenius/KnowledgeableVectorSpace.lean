import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra
import Canon.Lemmas.Frobenius.ModuleCatKnowledgeable

/-!
# Knowledgeable Frobenius algebras in the category of vector spaces

A knowledgeable Frobenius algebra in the symmetric monoidal category of vector spaces over a field
consists of two finite-dimensional algebras with nondegenerate forms, a central algebra map between
them and the adjoint of this map.

## Main definition

* `Published3.KnowledgeableFrobenius.toAlgebra P`: these data.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Module
open scoped TensorProduct ModuleCat.MonModuleEquivalenceAlgebra

universe u

noncomputable section

namespace Published3.KnowledgeableFrobenius

variable {k : Type u} [Field k] (P : KnowledgeableFrobenius (ModuleCat.{u} k))

attribute [local instance] ModuleCat.coalgebraOfComonObj

/-- The commutative ring of closed states: the product and unit of `C`. -/
private abbrev closedRing : CommRing P.C where
  __ := (inferInstance : Ring P.C)
  mul_comm a b := (LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.1 (IsCommMonObj.mul_comm (X := P.C))) (b ⊗ₜ[k] a) :)

attribute [local instance] closedRing

/-- **A knowledgeable Frobenius algebra** `(A, C, ι, ι*)` **in vector spaces as a pair of algebras
with forms**: the products and units of `A` and `C` are those of the vector spaces of this name,
the forms are their counits, the closed-to-open map is `ι` and the open-to-closed map is `ι*`.

See more: lauda-pfeiffer-open-closed-strings p.7, lauda-pfeiffer-open-closed-strings p.8 -/
def toAlgebra : OpenClosed.KnowledgeableAlgebra.{u, u} k where
  closedAlgebra :=
    { carrier := P.C
      form := ε[P.C].hom
      isFrobeniusForm := by
        obtain ⟨hf, h⟩ := ModuleCat.finiteDimensional_and_nondegenerate P.C
        exact ⟨hf, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx =>
          h x fun b => hI _ (I.mul_mem_right b hx)⟩ }
  openAlgebra := P.A
  openFinite := (ModuleCat.finiteDimensional_and_nondegenerate P.A).1
  openCounit := ε[P.A].hom
  isNondegenerateTrace := by
    obtain ⟨hf, h⟩ := ModuleCat.finiteDimensional_and_nondegenerate P.A
    have hs := ModuleCat.counit_mul_comm P.A (IsSymmetricFrobeniusObj.braiding_mul_counit P.A)
    refine ⟨fun a b => by rw [map_sub]; exact sub_eq_zero.2 (hs a b), ?_⟩
    let L : P.A →ₗ[k] Dual k P.A := (LinearMap.mul k P.A).compr₂ ε[P.A].hom
    have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun a ha =>
      h a fun b => LinearMap.congr_fun ha b
    exact ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hL⟩
  toOpen := AlgHom.ofLinearMap P.ι.hom
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.one_hom P.ι)) (1 : k) :)
    fun c d => (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.mul_hom P.ι))
      (c ⊗ₜ[k] d) :)
  central c a := (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
    (IsKnowledgeable.knowledge (A := P.A) (C := P.C) (ι := P.ι) (ιStar := P.ιStar)))
    (c ⊗ₜ[k] a) :)
  toClosed := P.ιStar.hom
  adjoint_spec a c := by
    have hs := ModuleCat.counit_mul_comm P.A (IsSymmetricFrobeniusObj.braiding_mul_counit P.A)
    have := ModuleCat.adjoint_of_duality
      (IsKnowledgeable.duality (A := P.A) (C := P.C) (ι := P.ι) (ιStar := P.ιStar)) a c
    rw [mul_comm]
    exact this.trans (hs _ _)
  cardy n e e' h a := by
    have hs := ModuleCat.counit_mul_comm P.A (IsSymmetricFrobeniusObj.braiding_mul_counit P.A)
    exact ModuleCat.cardy_sum hs
      (IsKnowledgeable.cardy (A := P.A) (C := P.C) (ι := P.ι) (ιStar := P.ιStar)) e e'
      (fun i j => by rw [hs]; exact (h j i).trans (if_congr eq_comm rfl rfl)) a

end Published3.KnowledgeableFrobenius
