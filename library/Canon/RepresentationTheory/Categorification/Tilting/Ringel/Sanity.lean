import Canon.RepresentationTheory.Categorification.Tilting.Ringel
import Canon.Algebra.MonoidAlgebra.GroupRing
import Canon.CategoryTheory.Abelian.SerreSubcategory
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

universe u

open CategoryTheory TensorProduct

namespace RingelSanity

section BasicProperties

/-- Two maps out of a zero module agree. -/
theorem hom_ext_of_subsingleton_left {R : Type u} [Ring R] {X Y : ModuleCat.{u} R}
    (hX : Subsingleton X) (f g : X ⟶ Y) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    rw [@Subsingleton.elim _ hX x 0, map_zero, map_zero])

/-- Two maps into a zero module agree. -/
theorem hom_ext_of_subsingleton_right {R : Type u} [Ring R] {X Y : ModuleCat.{u} R}
    (hY : Subsingleton Y) (f g : X ⟶ Y) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => @Subsingleton.elim _ hY _ _)

/-- `0 ⊗_{A₂} P = 0`. -/
instance subsingleton_tensorFunctor_obj_punit (A₁ A₂ : Type u) [Ring A₁] [Ring A₂]
    (P : ModuleCat.{u} A₂) : Subsingleton ((Bimodule.tensorFunctor A₁ A₂ PUnit.{u + 1}).obj P) := by
  change Subsingleton (_ ⧸ _)
  exact ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
    rw [Subsingleton.elim a b]⟩

/-- `ZMod 2` with its right `ℤ`-action, through `ℤᵐᵒᵖ → ℤ → ZMod 2`. -/
local instance : Module ℤᵐᵒᵖ (ZMod 2) :=
  Module.compHom (ZMod 2) ((Int.castRingHom (ZMod 2)).fromOpposite fun _ _ => Commute.all _ _)

/-- `n ⊗ p ↦ p • n` on `ZMod 2 ⊗_ℤ ℤ`, which kills the balancing relations. -/
def evalZModTwo : Bimodule.balancedTensor ℤ ℤ (ZMod 2) ℤ →ₗ[ℤ] ZMod 2 :=
  (Bimodule.balancingRelations ℤ ℤ (ZMod 2) ℤ).liftQ
    (TensorProduct.lift (LinearMap.mk₂ ℤ (fun (n : ZMod 2) (p : ℤ) => p • n)
      (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => smul_comm _ _ _)
      (fun _ _ _ => add_smul _ _ _) (fun _ _ _ => smul_assoc _ _ _)))
    (Submodule.span_le.2 fun x ⟨b, n, p, hx⟩ => by
      have hop : MulOpposite.op b • n = (b : ZMod 2) * n := rfl
      rw [SetLike.mem_coe, LinearMap.mem_ker, hx]
      simp only [map_sub, TensorProduct.lift.tmul, LinearMap.mk₂_apply, hop, zsmul_eq_mul]
      push_cast
      ring)

/-- The regular bimodule `R` has the double centralizer property (`End_R(R) = R` on both sides). -/
theorem hasDoubleCentralizerProperty_self (R : Type u) [Ring R] :
    Bimodule.HasDoubleCentralizerProperty R R R := by
  unfold Bimodule.HasDoubleCentralizerProperty
  refine ⟨⟨fun a b h => ?_, fun f => ⟨f 1, ?_⟩⟩, ⟨fun a b h => ?_, fun f => ⟨.op (f 1), ?_⟩⟩⟩
  · simpa using LinearMap.congr_fun h 1
  · ext
    simp
  · exact MulOpposite.unop_injective
      (by simpa [MulOpposite.smul_eq_mul_unop] using LinearMap.congr_fun h 1)
  · ext
    simp

/-- The `(ℤ, ℚ)`-bimodule `ℚ` fails the double centralizer property: `End_ℚ(ℚ) = ℚ ≠ ℤ`
(although `End_ℤ(ℚ) = ℚ`). -/
theorem not_hasDoubleCentralizerProperty_int_rat :
    ¬ Bimodule.HasDoubleCentralizerProperty ℤ ℚ ℚ := by
  rintro ⟨⟨-, hsurj⟩, -⟩
  obtain ⟨n, hn⟩ := hsurj (Module.toModuleEnd ℚᵐᵒᵖ (S := ℚ) ℚ (1 / 2))
  have h := LinearMap.congr_fun hn 1
  simp only [Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply, smul_eq_mul, mul_one,
    zsmul_eq_mul] at h
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [h]; norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- Degenerate case: the zero `(ℤ, ℤ)`-bimodule fails the double centralizer property
(`ℤ → End(0) = 0` is not injective). -/
theorem not_hasDoubleCentralizerProperty_zero :
    ¬ Bimodule.HasDoubleCentralizerProperty ℤ ℤ PUnit.{1} := fun h => by
  have := h.1.1 (a₁ := 0) (a₂ := 1) (LinearMap.ext fun _ => Subsingleton.elim _ _)
  exact zero_ne_one this

/-- `ℚ` with the right `ℤ`-action by multiplication, through `ℤᵐᵒᵖ → ℤ → ℚ`. -/
local instance ratIntOpModule : Module ℤᵐᵒᵖ ℚ :=
  Module.compHom ℚ ((Int.castRingHom ℚ).comp (RingEquiv.toOpposite ℤ).symm.toRingHom)

/-- The left `ℚ`-action and the right `ℤ`-action on `ℚ` commute. -/
local instance ratIntOpSMulComm : SMulCommClass ℚ ℤᵐᵒᵖ ℚ :=
  ⟨fun a b c => mul_left_comm a ((MulOpposite.unop b : ℤ) : ℚ) c⟩

/-- The `(ℚ, ℤ)`-bimodule `ℚ` fails the double centralizer property on its second half: `ℚ` is
`End_ℤ(ℚ)`, but `ℤ` is not `End_ℚ(ℚ) = ℚ` (no integer acts as `1/2`). Catches a predicate that
asks only `A = End_B(M)`.
Catalogue: qt-def-double-centralizer-property. -/
theorem not_hasDoubleCentralizerProperty_rat_int_rat :
    ¬ Bimodule.HasDoubleCentralizerProperty ℚ ℤ ℚ := by
  rintro ⟨-, -, hsurj⟩
  obtain ⟨n, hn⟩ := hsurj ((2⁻¹ : ℚ) • LinearMap.id)
  have h := LinearMap.congr_fun hn 1
  change ((MulOpposite.unop n : ℤ) : ℚ) * 1 = 2⁻¹ * 1 at h
  have h2 : ((2 * MulOpposite.unop n : ℤ) : ℚ) = 1 := by
    push_cast
    rw [mul_one, mul_one] at h
    rw [h]
    norm_num
  have h3 : 2 * MulOpposite.unop n = 1 := by exact_mod_cast h2
  omega

/-- The zero bimodule is Frobenius: `0 ⊗_{A₂} -` is the zero functor, biadjoint to zero. -/
theorem isFrobenius_punit (A₁ A₂ : Type u) [Ring A₁] [Ring A₂] :
    Bimodule.IsFrobenius A₁ A₂ PUnit.{u + 1} := by
  have hP : Subsingleton (ModuleCat.of A₂ PUnit.{u + 1}) := inferInstanceAs (Subsingleton PUnit)
  refine ⟨(Functor.const _).obj (ModuleCat.of A₂ PUnit.{u + 1}), ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => ⟨fun _ => 0, fun _ => 0,
        fun _ => hom_ext_of_subsingleton_left inferInstance _ _,
        fun _ => hom_ext_of_subsingleton_right hP _ _⟩
      homEquiv_naturality_left_symm := fun _ _ => hom_ext_of_subsingleton_left inferInstance _ _
      homEquiv_naturality_right := fun _ _ => hom_ext_of_subsingleton_right hP _ _ }⟩,
    ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => ⟨fun _ => 0, fun _ => 0,
        fun _ => hom_ext_of_subsingleton_left hP _ _,
        fun _ => hom_ext_of_subsingleton_right inferInstance _ _⟩
      homEquiv_naturality_left_symm := fun _ _ => hom_ext_of_subsingleton_left hP _ _
      homEquiv_naturality_right := fun _ _ => hom_ext_of_subsingleton_right inferInstance _ _ }⟩⟩

/-- The regular `(ℤ, ℤ)`-bimodule `ℤ` is Frobenius: `ℤ ⊗_ℤ -` is isomorphic to the identity
functor (`n ⊗ p ↦ n p`), which is its own biadjoint. Catches a predicate that only the zero
bimodule meets.
Catalogue: qt-def-frobenius-bimodule. -/
theorem isFrobenius_int : Bimodule.IsFrobenius ℤ ℤ ℤ := by
  have key : ∀ (R : Type) [Ring R], Bimodule.IsFrobenius R R R := by
    intro R _
    let e : ∀ P : ModuleCat.{0} R, (Bimodule.tensorFunctor R R R).obj P ≃ₗ[R] P := fun P =>
      have bal : ∀ (b n : R) (p : P), (Submodule.Quotient.mk ((MulOpposite.op b • n) ⊗ₜ[ℤ] p) :
          (Bimodule.tensorFunctor R R R).obj P) = Submodule.Quotient.mk (n ⊗ₜ[ℤ] (b • p)) :=
        fun b n p => (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨b, n, p, rfl⟩)
      let F₀ : R ⊗[ℤ] P →ₗ[ℤ] P := TensorProduct.lift (LinearMap.mk₂ ℤ
        (fun (s : R) (x : P) => s • x) add_smul (fun c s x => smul_assoc c s x) smul_add
        (fun c s x => smul_comm s c x))
      let F : R ⊗[ℤ] P →ₗ[R] P :=
        { F₀ with
          map_smul' := fun a t => by
            induction t using TensorProduct.induction_on with
            | zero =>
              change F₀ (a • 0) = a • F₀ 0
              rw [smul_zero, map_zero, smul_zero]
            | tmul n p =>
              change (a • n) • p = a • n • p
              exact smul_assoc a n p
            | add t₁ t₂ h₁ h₂ =>
              change F₀ (a • t₁) = a • F₀ t₁ at h₁
              change F₀ (a • t₂) = a • F₀ t₂ at h₂
              change F₀ (a • (t₁ + t₂)) = a • F₀ (t₁ + t₂)
              rw [smul_add, map_add, map_add, smul_add, h₁, h₂] }
      let f : (Bimodule.tensorFunctor R R R).obj P →ₗ[R] P :=
        (Bimodule.balancingRelations R R R P).liftQ F (Submodule.span_le.2 (by
          rintro _ ⟨b, n, p, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
          change (MulOpposite.op b • n) • p - n • b • p = 0
          rw [op_smul_eq_mul, mul_smul, sub_self]))
      let g : P →ₗ[R] (Bimodule.tensorFunctor R R R).obj P :=
        { toFun := fun p => Submodule.Quotient.mk ((1 : R) ⊗ₜ[ℤ] p)
          map_add' := fun p q => by rw [TensorProduct.tmul_add]; rfl
          map_smul' := fun a p => by
            change Submodule.Quotient.mk ((1 : R) ⊗ₜ[ℤ] (a • p)) =
              Submodule.Quotient.mk ((a • (1 : R)) ⊗ₜ[ℤ] p)
            rw [← bal a 1 p, op_smul_eq_mul, smul_eq_mul, one_mul, mul_one] }
      LinearEquiv.ofLinearMap f g
        (LinearMap.ext fun p => by change (1 : R) • p = p; exact one_smul R p)
        (Submodule.linearMap_qext _ (AlgebraTensorModule.ext fun n p => by
          change Submodule.Quotient.mk ((1 : R) ⊗ₜ[ℤ] (n • p)) =
            Submodule.Quotient.mk (n ⊗ₜ[ℤ] p)
          rw [← bal n 1 p, op_smul_eq_mul, one_mul]))
    let iso : Bimodule.tensorFunctor R R R ≅ 𝟭 (ModuleCat.{0} R) :=
      NatIso.ofComponents (fun P => (e P).toModuleIso) fun f => ModuleCat.hom_ext <|
        Submodule.linearMap_qext _ <| AlgebraTensorModule.ext fun n p => by
          change n • f.hom p = f.hom (n • p)
          rw [map_smul]
    exact ⟨𝟭 _, ⟨Adjunction.id.ofNatIsoLeft iso.symm⟩, ⟨Adjunction.id.ofNatIsoRight iso.symm⟩⟩
  exact key ℤ

/-- The functor `N ⊗_{A₂} -` of a Frobenius bimodule has adjoints on both sides. -/
theorem Bimodule.IsFrobenius.isLeftAdjoint_and_isRightAdjoint {A₁ A₂ : Type u} [Ring A₁] [Ring A₂]
    {N : Type u} [AddCommGroup N] [Module A₁ N] [Module A₂ᵐᵒᵖ N] [SMulCommClass A₁ A₂ᵐᵒᵖ N]
    (h : Bimodule.IsFrobenius A₁ A₂ N) :
    (Bimodule.tensorFunctor A₁ A₂ N).IsLeftAdjoint ∧
      (Bimodule.tensorFunctor A₁ A₂ N).IsRightAdjoint := by
  obtain ⟨G, ⟨hl⟩, ⟨hr⟩⟩ := h
  exact ⟨hl.isLeftAdjoint, hr.isRightAdjoint⟩

/-- The balanced tensor product is balanced: `n b ⊗ p = n ⊗ b p` in `N ⊗_{A₂} P`. -/
theorem balancedTensor_op_smul_tmul (A₁ A₂ : Type u) [Ring A₁] [Ring A₂] (N : Type u)
    [AddCommGroup N] [Module A₁ N] [Module A₂ᵐᵒᵖ N] [SMulCommClass A₁ A₂ᵐᵒᵖ N] (P : Type u)
    [AddCommGroup P] [Module A₂ P] (b : A₂) (n : N) (p : P) :
    (Submodule.Quotient.mk ((MulOpposite.op b • n) ⊗ₜ[ℤ] p) : Bimodule.balancedTensor A₁ A₂ N P) =
      Submodule.Quotient.mk (n ⊗ₜ[ℤ] (b • p)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨b, n, p, rfl⟩)

/-- `ℤ ⊗_ℤ ℤ ≠ 0`: `1 ⊗ 1` survives the balancing relations (multiplication sends it to `1`).
Catches relations identifying `n b ⊗ p` with `n ⊗ p`, which (at `b = 0`) kill every tensor.
Catalogue: qt-def-frobenius-bimodule. -/
theorem balancedTensor_int_mk_one_tmul_one_ne_zero :
    (Submodule.Quotient.mk ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) : Bimodule.balancedTensor ℤ ℤ ℤ ℤ) ≠ 0 := by
  intro h
  let ev : Bimodule.balancedTensor ℤ ℤ ℤ ℤ →ₗ[ℤ] ℤ :=
    (Bimodule.balancingRelations ℤ ℤ ℤ ℤ).liftQ (TensorProduct.lift (LinearMap.mul ℤ ℤ))
      (Submodule.span_le.2 fun x ⟨b, n, p, hx⟩ => by
        rw [SetLike.mem_coe, LinearMap.mem_ker, hx]
        simp [MulOpposite.smul_eq_mul_unop, mul_assoc])
  have h1 : ev (Submodule.Quotient.mk ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = 1 := rfl
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The `A₁`-span of the balancing relations, restricted to `ℤ`, is the `ℤ`-span
`BalancedTensorProduct.balancingSubmodule` (ht-def-tensor-product-of-modules-over-a-ring): the
`ℤ`-span is already `A₁`-stable because the two actions on `N` commute, so
`Bimodule.balancedTensor` is `BalancedTensorProduct A₂ N P` with its `A₁`-module structure. -/
theorem Bimodule.balancingRelations_restrictScalars (A₁ A₂ : Type u) [Ring A₁] [Ring A₂]
    (N : Type u) [AddCommGroup N] [Module A₁ N] [Module A₂ᵐᵒᵖ N] [SMulCommClass A₁ A₂ᵐᵒᵖ N]
    (P : Type u) [AddCommGroup P] [Module A₂ P] :
    (Bimodule.balancingRelations A₁ A₂ N P).restrictScalars ℤ =
      BalancedTensorProduct.balancingSubmodule A₂ N P := by
  apply le_antisymm
  · intro x hx
    change x ∈ Submodule.span A₁ _ at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, n, p, rfl⟩ := hy
      exact Submodule.subset_span ⟨(n, b, p), rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul a y hy' hy =>
      clear hy'
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨⟨n, b, p⟩, rfl⟩ := hz
        refine Submodule.subset_span ⟨(a • n, b, p), ?_⟩
        simp only [smul_sub, TensorProduct.smul_tmul', smul_comm a (MulOpposite.op b) n]
      | zero => rw [smul_zero]; exact zero_mem _
      | add _ _ _ _ h₁ h₂ => rw [smul_add]; exact add_mem h₁ h₂
      | smul z y _ h => rw [smul_comm]; exact Submodule.smul_mem _ _ h
  · rw [BalancedTensorProduct.balancingSubmodule, Submodule.span_le]
    rintro _ ⟨⟨n, b, p⟩, rfl⟩
    exact Submodule.subset_span ⟨b, n, p, rfl⟩

/-- The balancing relations are those of `ModuleCat.balancingRelations`
(qt-def-tensor-representable-functor, `Canon.CategoryTheory.Abelian.SerreSubcategory`) for the
`(A₁, A₂)`-bimodule `N`: the same `A₁`-span, with the existentials reordered. -/
theorem Bimodule.balancingRelations_eq_moduleCatBalancingRelations (A₁ A₂ : Type u) [Ring A₁]
    [Ring A₂] (N : Type u) [AddCommGroup N] [Module A₁ N] [Module A₂ᵐᵒᵖ N]
    [SMulCommClass A₁ A₂ᵐᵒᵖ N] (P : Type u) [AddCommGroup P] [Module A₂ P] :
    Bimodule.balancingRelations A₁ A₂ N P =
      ModuleCat.balancingRelations (A := A₂) (B := A₁) N P := by
  unfold Bimodule.balancingRelations ModuleCat.balancingRelations
  congr 1
  ext x
  exact ⟨fun ⟨b, n, p, h⟩ => ⟨n, b, p, h⟩, fun ⟨n, b, p, h⟩ => ⟨b, n, p, h⟩⟩

/-- `N ⊗_{A₂} -` is naturally isomorphic to `ModuleCat.balancedTensorLeft N`
(qt-def-tensor-representable-functor): the components are the identity on `N ⊗_ℤ P` modulo the
equal balancing relations. -/
noncomputable def Bimodule.tensorFunctorIsoBalancedTensorLeft (A₁ A₂ : Type u) [Ring A₁]
    [Ring A₂] (N : Type u) [AddCommGroup N] [Module A₁ N] [Module A₂ᵐᵒᵖ N]
    [SMulCommClass A₁ A₂ᵐᵒᵖ N] :
    Bimodule.tensorFunctor A₁ A₂ N ≅ ModuleCat.balancedTensorLeft (A := A₂) (B := A₁) N :=
  NatIso.ofComponents
    (fun P => (Submodule.quotEquivOfEq _ _
      (Bimodule.balancingRelations_eq_moduleCatBalancingRelations A₁ A₂ N P)).toModuleIso)
    fun _ => ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
      AlgebraTensorModule.ext fun _ _ => rfl

/-- The `(ℤ, ℤ)`-bimodule `ZMod 2` is not Frobenius: `ZMod 2 ⊗_ℤ -` is not a right adjoint, since
it sends the monomorphism `2 : ℤ → ℤ` to the zero map on `ZMod 2 ⊗_ℤ ℤ = ZMod 2`. -/
theorem not_isFrobenius_zmod_two : ¬ Bimodule.IsFrobenius ℤ ℤ (ZMod 2) := by
  rintro ⟨G, -, ⟨adj⟩⟩
  have : (Bimodule.tensorFunctor ℤ ℤ (ZMod 2)).IsRightAdjoint := ⟨_, ⟨adj⟩⟩
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
  have : Mono f := (ModuleCat.mono_iff_injective f).2 fun a b h => by simp [f] at h; omega
  have hinj := (ModuleCat.mono_iff_injective
    ((Bimodule.tensorFunctor ℤ ℤ (ZMod 2)).map f)).1 inferInstance
  let x : (Bimodule.tensorFunctor ℤ ℤ (ZMod 2)).obj (ModuleCat.of ℤ ℤ) :=
    Submodule.Quotient.mk ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ))
  have hg : (MulOpposite.op (2 : ℤ) • (1 : ZMod 2)) ⊗ₜ[ℤ] (1 : ℤ) -
      (1 : ZMod 2) ⊗ₜ ((2 : ℤ) • (1 : ℤ)) ∈ Bimodule.balancingRelations ℤ ℤ (ZMod 2) ℤ :=
    Submodule.subset_span ⟨2, 1, 1, rfl⟩
  have h0 : MulOpposite.op (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  rw [h0, TensorProduct.zero_tmul, zero_sub, neg_mem_iff] at hg
  have hx : ((Bimodule.tensorFunctor ℤ ℤ (ZMod 2)).map f).hom x = 0 := by
    change Submodule.Quotient.mk ((1 : ZMod 2) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ))) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact hg
  have hx0 : x = 0 := hinj (hx.trans (map_zero _).symm)
  have h1 : evalZModTwo x = 1 := by
    change (1 : ℤ) • (1 : ZMod 2) = 1
    exact one_smul _ _
  have h0' : evalZModTwo x = 0 := by rw [hx0]; exact map_zero evalZModTwo
  exact zero_ne_one (h0'.symm.trans h1)

/-- The bimodule law is an argument of `Bimodule.IsFrobenius`: given the law that the actions of
`ℤ` and `ℤᵐᵒᵖ` on `ZMod 2` commute, the predicate is taken at it and is false. -/
theorem not_isFrobenius_zmod_two_of_smulCommClass :
    ∀ h : SMulCommClass ℤ ℤᵐᵒᵖ (ZMod 2), ¬ @Bimodule.IsFrobenius ℤ ℤ _ _ (ZMod 2) _ _ _ h :=
  fun _ => not_isFrobenius_zmod_two

/-- `C_k = 0` for `k > m`: `{1, …, m}` has no ordered partition into more than `m` nonempty
parts. -/
theorem subsingleton_orderedSetPartitionComplex_X (R : Type u) [CommRing R] (m k : ℕ)
    (h : m < k) : Subsingleton ((orderedSetPartitionComplex R m).X k) := by
  have : IsEmpty (OrderedSetPartition m k) := ⟨fun θ => by
    have := Fintype.card_le_of_surjective θ.1 θ.2
    simp only [Fintype.card_fin] at this
    omega⟩
  change Subsingleton (OrderedSetPartition m k →₀ R)
  infer_instance

/-- The empty set has exactly one ordered partition, the empty one (so `C_0 = R` for `m = 0`). -/
theorem card_orderedSetPartition_zero_zero : Fintype.card (OrderedSetPartition 0 0) = 1 := by
  decide

/-- For `m = 2`: `∂({1}, {2}) = ({1, 2})` (the first merge carries the sign `+1`). -/
theorem orderedSetPartitionComplex_two_d :
    ((orderedSetPartitionComplex ℤ 2).d (1 + 1) 1).hom
        (Finsupp.single ⟨id, Function.surjective_id⟩ 1) =
      Finsupp.single ⟨fun _ => 0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩ 1 := by
  rw [show (orderedSetPartitionComplex ℤ 2).d (1 + 1) 1 = ∑ p : Fin 1, ((-1 : ℤ) ^ (p : ℕ)) •
      ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (OrderedSetPartition.merge (m := 2) p)) from
    ChainComplex.of_d (fun k => ModuleCat.of ℤ (OrderedSetPartition 2 k →₀ ℤ))
      (fun n => ∑ p : Fin n, ((-1 : ℤ) ^ (p : ℕ)) •
        ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (OrderedSetPartition.merge (m := 2) p))) 1]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero, pow_zero,
    one_smul]
  change Finsupp.lmapDomain ℤ ℤ (OrderedSetPartition.merge (m := 2) (0 : Fin 1))
    (Finsupp.single ⟨id, Function.surjective_id⟩ 1) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 1
  exact Subtype.ext (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- `E^k = 0` for `k > m`. -/
theorem subsingleton_orderedSetPartitionCochainComplex_X (R : Type u) [CommRing R] (m k : ℕ)
    (h : m < k) : Subsingleton ((orderedSetPartitionCochainComplex R m).X k) := by
  have := subsingleton_orderedSetPartitionComplex_X R m k h
  change Subsingleton (Module.Dual R ((orderedSetPartitionComplex R m).X k))
  exact ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

/-- For `m = 2`, the coboundary is the transpose of `∂`: `(dχ)({1}, {2}) = χ({1, 2})`. -/
theorem orderedSetPartitionCochainComplex_two_d_apply
    (χ : Module.Dual ℤ (OrderedSetPartition 2 1 →₀ ℤ)) :
    @id (Module.Dual ℤ (OrderedSetPartition 2 (1 + 1) →₀ ℤ))
        (((orderedSetPartitionCochainComplex ℤ 2).d 1 (1 + 1)).hom χ)
        (Finsupp.single ⟨id, Function.surjective_id⟩ 1) =
      χ (Finsupp.single ⟨fun _ => 0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩ 1) := by
  simp only [orderedSetPartitionCochainComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
  exact congrArg χ orderedSetPartitionComplex_two_d

/-- With the printed last sign `(−1)^{k−1}`, the boundary is not a differential: at `m = 3`,
`∂₃ = m₁ + m₂` followed by `∂₂ = −m₁` (the printed sign at `k = 2`) sends `({1}, {2}, {3})` to
`−2 ({1, 2, 3})`, not `0`.
Catalogue: qt-con-chain-complex-c-k-of-ordered-set-partitions. -/
theorem printedSign_comp_ne_zero :
    (-(Finsupp.lmapDomain ℤ ℤ (OrderedSetPartition.merge (m := 3) (0 : Fin 1)))) ∘ₗ
      (Finsupp.lmapDomain ℤ ℤ (OrderedSetPartition.merge (m := 3) (0 : Fin 2)) +
        Finsupp.lmapDomain ℤ ℤ (OrderedSetPartition.merge (m := 3) (1 : Fin 2))) ≠ 0 := by
  intro h
  let θ : OrderedSetPartition 3 3 := ⟨id, Function.surjective_id⟩
  let ρ : OrderedSetPartition 3 1 := ⟨fun _ => 0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hρ : ∀ σ : OrderedSetPartition 3 1, σ = ρ ↔ True := fun σ =>
    iff_true_intro (Subtype.ext (funext fun _ => Subsingleton.elim _ _))
  have h1 := congrArg (fun g => g (Finsupp.single θ 1) ρ) h
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply, map_add,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, LinearMap.zero_apply, Finsupp.coe_neg,
    Finsupp.coe_add, Pi.neg_apply, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.single_apply, hρ, if_true] at h1
  norm_num at h1

end BasicProperties

/-- Merging at `p` replaces the adjacent parts `θ⁻¹(p)` and `θ⁻¹(p + 1)` by their union and keeps
the parts before and after them in order (so merging `({1}, {2}, {3})` at `p = 1` gives
`({1}, {2, 3})`): the parts of `OrderedSetPartition.merge`. -/
theorem merge_parts {m n : ℕ} (p : Fin n) (θ : OrderedSetPartition m (n + 1)) :
    (OrderedSetPartition.merge p θ).1 ⁻¹' {p} = θ.1 ⁻¹' {p.castSucc} ∪ θ.1 ⁻¹' {p.succ} ∧
      (∀ j : Fin n, j < p → (OrderedSetPartition.merge p θ).1 ⁻¹' {j} = θ.1 ⁻¹' {j.castSucc}) ∧
      (∀ j : Fin n, p < j → (OrderedSetPartition.merge p θ).1 ⁻¹' {j} = θ.1 ⁻¹' {j.succ}) := by
  have predAbove_eq_iff : ∀ (i : Fin (n + 1)) (j : Fin n),
      p.predAbove i = j ↔ (i = j.castSucc ∧ j ≤ p) ∨ (i = j.succ ∧ p ≤ j) := by
    intro i j
    constructor
    · rintro rfl
      rcases lt_or_ge p.castSucc i with h | h
      · rw [Fin.predAbove_of_castSucc_lt p i h]
        exact Or.inr ⟨(Fin.succ_pred i _).symm, Fin.le_def.2 (by
          have := Fin.lt_def.1 h
          simp only [Fin.val_castSucc, Fin.val_pred] at this ⊢
          omega)⟩
      · rw [Fin.predAbove_of_le_castSucc p i h]
        exact Or.inl ⟨(Fin.castSucc_castPred i _).symm, Fin.le_def.2 (by
          have := Fin.le_def.1 h
          simpa only [Fin.val_castSucc, Fin.coe_castPred] using this)⟩
    · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
      · exact Fin.predAbove_castSucc_of_le p j hj
      · exact Fin.predAbove_succ_of_le p j hj
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · ext x
    change p.predAbove (θ.1 x) = p ↔ θ.1 x = p.castSucc ∨ θ.1 x = p.succ
    rw [predAbove_eq_iff]
    simp only [le_refl, and_true]
  · ext x
    change p.predAbove (θ.1 x) = j ↔ θ.1 x = j.castSucc
    rw [predAbove_eq_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact h
      · exact absurd hj (not_lt.2 h)
    · exact fun h => Or.inl ⟨h, hj.le⟩
  · ext x
    change p.predAbove (θ.1 x) = j ↔ θ.1 x = j.succ
    rw [predAbove_eq_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd hj (not_lt.2 h)
      · exact h
    · exact fun h => Or.inr ⟨h, hj.le⟩

end RingelSanity
