import Canon.Published2.BimoduleForm.Adjoint.Sanity
import Canon.Published2.BimoduleForm.Summand
import Canon.Published2.BimoduleForm.Tensor

/-!
# Tests for the inner product of a direct summand

* The images of a frame under the projection are a frame of the summand.
* For the restricted inner product the projection onto the summand is the adjoint of the inclusion,
  and no other inner product of the summand has this property.
* The whole bimodule as a summand has the given inner product.
* Every self-adjoint idempotent endomorphism is the projection onto such a summand, its image; for
  example a central projection `z` of `A` cuts out of `A` the ideal `z A`.
-/

namespace Published2.BimoduleSummandTests

open CategoryTheory TensorProduct MulOpposite Subfactor BimoduleForm BimoduleAdjointTests

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}
  (φ : BimodPairing X) {i : Y ⟶ X} {p : X ⟶ Y} (hi : i ≫ p = 𝟙 Y)
  (hp : adjoint φ φ (p ≫ i) = p ≫ i)

include hi hp in
/-- The images of a frame are a frame of the summand. -/
theorem isFrame_summand {ι : Type*} [Fintype ι] {u : ι → X} (hu : IsFrame φ u) :
    IsFrame (summand φ hi hp) fun j => p.hom (u j) :=
  sum_smul_summand φ hi hp hu

/-- The projection is the adjoint of the inclusion. -/
theorem adjoint_inclusion : adjoint (summand φ hi hp) φ i = p := by
  refine (adjoint_eq_iff _ _ _ _).2 fun x y => ?_
  have h := (adjoint_eq_iff φ φ (p ≫ i) _).1 hp x (i.hom y)
  have hiy : p.hom (i.hom y) = y := congrArg (fun f => f.hom y) hi
  exact h.trans (congrArg (fun z => φ x (i.hom z)) hiy)

/-- The restricted inner product is the only one for which the projection is the adjoint of the
inclusion. -/
theorem eq_summand {ψ : BimodPairing Y} (h : adjoint ψ φ i = p) : ψ = summand φ hi hp := by
  refine Subtype.ext (funext fun y => funext fun y' => ?_)
  have hiy : p.hom (i.hom y) = y := congrArg (fun f => f.hom y) hi
  exact (congrArg (fun z => ψ z y') hiy.symm).trans ((adjoint_eq_iff ψ φ i p).1 h (i.hom y) y')

/-- The whole bimodule has the given inner product. -/
theorem summand_id :
    summand φ (i := 𝟙 X) (p := 𝟙 X) (Category.comp_id _)
      ((congrArg (adjoint φ φ) (Category.comp_id _)).trans
        ((adjoint_id φ).trans (Category.comp_id _).symm)) = φ :=
  rfl

/-- The image of a self-adjoint idempotent endomorphism is such a summand. -/
theorem exists_summand {e : X ⟶ X} (he : e ≫ e = e) (hadj : adjoint φ φ e = e) :
    ∃ (Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)) (i : Y ⟶ X) (p : X ⟶ Y) (_ : i ≫ p = 𝟙 Y)
      (_ : adjoint φ φ (p ≫ i) = p ≫ i), p ≫ i = e ∧ Set.range i.hom = Set.range e.hom := by
  refine ⟨ModuleCat.of _ (LinearMap.range e.hom), ModuleCat.ofHom (Submodule.subtype _),
    ModuleCat.ofHom e.hom.rangeRestrict, ?_, hadj, rfl, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun ⟨_, x, hx⟩ => Subtype.ext ?_)
    subst hx
    exact congrArg (fun f => f.hom x) he
  · exact Subtype.range_coe_subtype

/-- A central projection `z` of `A` gives a self-adjoint idempotent endomorphism of `A`, the
multiplication by `z`. -/
theorem exists_projection {z : A} (hc : ∀ a, z * a = a * z) (hz : z * z = z) (hs : star z = z) :
    ∃ e : regularBimod ℂ A ⟶ regularBimod ℂ A, e ≫ e = e ∧ adjoint (unit A) (unit A) e = e ∧
      ∀ a, e.hom (regularBimod.equiv ℂ A a) = regularBimod.equiv ℂ A (z * a) := by
  have hsmul : ∀ a, (z ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • regularBimod.equiv ℂ A a = regularBimod.equiv ℂ A (z * a) :=
    fun a => by rw [regularBimod.smul_equiv, unop_one, mul_one]
  let e : regularBimod ℂ A ⟶ regularBimod ℂ A := bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun x => (z ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x) (smul_add _)) fun a b x => by
      change (z ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • (a ⊗ₜ[ℂ] b) • x = (a ⊗ₜ[ℂ] b) • (z ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x
      rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hc]
  refine ⟨e, ?_, adjoint_smul (unit A) (z := z) (fun _ => rfl) fun _ => by rw [hs]; rfl, hsmul⟩
  ext x
  change (z ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • (z ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x = (z ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, hz, one_mul]

end Published2.BimoduleSummandTests
