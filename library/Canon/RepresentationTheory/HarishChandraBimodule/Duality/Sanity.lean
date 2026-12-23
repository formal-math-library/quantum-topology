import Canon.RepresentationTheory.HarishChandraBimodule.Duality

universe u v

open CategoryTheory TensorProduct Opposite

namespace ModuleCat.Sanity

variable {R : Type u} [CommRing R] (A : Type v) [Ring A] [Algebra R A]

/-- The regular `A`-bimodule structure on `A`: `(a ⊗ op b) • x = a * x * b`. (Helper.) -/
abbrev regularModule : Module (A ⊗[R] Aᵐᵒᵖ) A :=
  Module.compHom A (Algebra.TensorProduct.lift (Algebra.lsmul R R A : A →ₐ[R] Module.End R A)
    (Algebra.lsmul R R A : Aᵐᵒᵖ →ₐ[R] Module.End R A)
    fun a b => LinearMap.ext fun x => smul_comm a b x).toRingHom

attribute [local instance] regularModule bimoduleRight

/-- The regular bimodule `A`, the unit of the source's `HCℏ^{fr}`. (Helper.) -/
abbrev regularBimodule : ModuleCat.{v} (A ⊗[R] Aᵐᵒᵖ) := ModuleCat.of (A ⊗[R] Aᵐᵒᵖ) A

set_option backward.isDefEq.respectTransparency false in
/-- Degenerate case: the dual of the zero bimodule is zero.
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
theorem bimoduleDual_zero :
    Limits.IsZero ((bimoduleDual A).obj (op (ModuleCat.of (A ⊗[R] Aᵐᵒᵖ) PUnit.{v + 1}))) :=
  @ModuleCat.isZero_of_subsingleton _ _ _
    (⟨fun φ ψ => DFunLike.ext _ _ fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩ :
      Subsingleton (BimoduleDual (ModuleCat.of (A ⊗[R] Aᵐᵒᵖ) PUnit.{v + 1})))

set_option backward.isDefEq.respectTransparency false in
/-- Characterisation in its easiest instance: `D(A) ≅ A` for the regular bimodule `A`, through
`φ ↦ φ(1)` (a right `A`-linear `φ : A → A` is `x ↦ φ(1) x`; the actions match, `a φ(b) = a φ(1) b`).
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
theorem bimoduleDual_regular :
    Nonempty ((bimoduleDual A).obj (op (regularBimodule (R := R) A)) ≅ regularBimodule A) := by
  have key : ∀ (φ : BimoduleDual (regularBimodule (R := R) A)) (m : A), φ m = φ 1 * m := by
    intro φ m
    have h : ((1 : A) ⊗ₜ[R] MulOpposite.op m) • (1 : A) = m := by
      change (1 : A) * ((1 : A) * m) = m
      rw [one_mul, one_mul]
    conv_lhs => rw [← h]
    rw [BimoduleDual.map_tmul_smul, MulOpposite.unop_op]
  refine ⟨LinearEquiv.toModuleIso
    { toFun := fun φ => φ 1
      invFun := fun x => @LinearMap.mk Aᵐᵒᵖ Aᵐᵒᵖ _ _ (RingHom.id Aᵐᵒᵖ)
        (regularBimodule (R := R) A) A _ _ (bimoduleRight (regularBimodule (R := R) A)) _
        ⟨fun m => x * m, mul_add x⟩ fun c m => by
          change x * ((1 : A) * (m * c.unop)) = x * m * c.unop
          rw [one_mul, mul_assoc]
      map_add' := fun _ _ => rfl
      map_smul' := fun t φ => ?_
      left_inv := fun φ => DFunLike.ext _ _ fun m => (key φ m).symm
      right_inv := fun x => mul_one x }⟩
  induction t using TensorProduct.induction_on with
  | zero => exact (congrArg (fun ψ : BimoduleDual (regularBimodule (R := R) A) => ψ 1)
      (zero_smul (A ⊗[R] Aᵐᵒᵖ) φ)).trans (zero_smul (A ⊗[R] Aᵐᵒᵖ) (φ 1)).symm
  | tmul a b =>
    change a * φ (b.unop * ((1 : A) * 1)) = a * (φ 1 * b.unop)
    rw [mul_one, mul_one, key]
  | add s t hs ht =>
    simp only [RingHom.id_apply] at hs ht ⊢
    rw [add_smul, add_smul, ← hs, ← ht]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- `D` is additive on morphisms: it sends the zero map `M → N` to the zero map `D(N) → D(M)`.
Catalogue: rt-con-duality-functor-d-harish-chandra-bimodules. -/
theorem bimoduleDual_map_zero (M N : ModuleCat.{v} (A ⊗[R] Aᵐᵒᵖ)) :
    (bimoduleDual A).map (0 : M ⟶ N).op = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun (φ : BimoduleDual N) =>
    DFunLike.ext (F := BimoduleDual M) _ _ fun _ => map_zero φ)

end ModuleCat.Sanity
