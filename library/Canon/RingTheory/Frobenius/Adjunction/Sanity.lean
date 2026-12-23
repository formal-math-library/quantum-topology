import Canon.Lemmas.CategoryTheory.RightAdjointEquivIso
import Canon.RingTheory.Frobenius.Adjunction
import Canon.RingTheory.Frobenius.Form.Sanity
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Tests for `(Res, Ind)` adjunctions

* The two functors: the restriction lets `b` act as `b • 1` and leaves maps unchanged; the
  induction sends `M` to `A ⊗_B M` with `A` acting on the first factor, and is the functor
  `ModuleCat.induction`; for the action of `B` on `A` through a ring map `f`, the restriction is
  the restriction of scalars along `f`.
* Characterisation: giving a `(Res, Ind)` adjunction amounts to giving a natural isomorphism
  between `A ⊗_B (−)` and `Hom_B(A, −)`; in a `(Res, Ind)` adjunction the induction functor
  preserves injective maps.
* A Frobenius form `t` of `A` over `B` determines a `(Res, Ind)` adjunction, with counit
  `a ⊗ m ↦ t(a) m` and unit `n ↦ ∑ xᵢ ⊗ yᵢ n` for the Casimir element `∑ xᵢ ⊗ yᵢ` of `t`, which is
  the image of `1` under the unit at `A`; the form is recovered from the counit.
* Examples: a ring over itself, `ℚ × ℚ` over `ℚ`, the Hecke algebra of `GL₂` over the Laurent
  polynomials. Non-example: `ℤ/2` over `ℤ`.
-/

namespace ResIndAdjunctionSanity

universe u v w

open CategoryTheory TensorProduct Module

section Functors

variable {B : Type u} {A : Type v} [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- In the restriction of an `A`-module, `b` acts as `b • 1`. -/
theorem res_obj_smul (N : ModuleCat.{w} A) (b : B) (n : N) :
    (b • (show (ModuleCat.ResIndAdjunction.res B A).obj N from n) :
      (ModuleCat.ResIndAdjunction.res B A).obj N) = ((b • (1 : A)) • n : N) :=
  rfl

/-- The restriction functor leaves maps unchanged. -/
theorem res_map_apply {N N' : ModuleCat.{w} A} (f : N ⟶ N') (n : N) :
    ((ModuleCat.ResIndAdjunction.res B A).map f).hom n = f.hom n :=
  rfl

omit [IsScalarTower B A A] in
/-- On `A ⊗_B M` the ring `A` acts by left multiplication on the first factor. -/
theorem ind_obj_smul_mk_tmul (M : ModuleCat.{w} B) (c a : A) (m : M) :
    c • (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m) : (ModuleCat.ResIndAdjunction.ind B A).obj M) =
      Submodule.Quotient.mk ((c * a) ⊗ₜ[ℤ] m) :=
  rfl

omit [IsScalarTower B A A] in
/-- In `A ⊗_B M` the classes of `a b ⊗ m` and `a ⊗ b m` agree. -/
theorem ind_obj_mk_mul_smul_one_tmul (M : ModuleCat.{w} B) (a : A) (b : B) (m : M) :
    (Submodule.Quotient.mk ((a * (b • 1)) ⊗ₜ[ℤ] m) : (ModuleCat.ResIndAdjunction.ind B A).obj M) =
      Submodule.Quotient.mk (a ⊗ₜ[ℤ] (b • m)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(a, b, m), rfl⟩)

omit [IsScalarTower B A A] in
/-- The induction functor sends a `B`-linear map `g` to `a ⊗ m ↦ a ⊗ g(m)`. -/
theorem ind_map_mk_tmul {M N : ModuleCat.{w} B} (g : M ⟶ N) (a : A) (m : M) :
    ((ModuleCat.ResIndAdjunction.ind B A).map g).hom (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m)) =
      Submodule.Quotient.mk (a ⊗ₜ[ℤ] g.hom m) :=
  rfl

/-- The induction functor of this file is the functor `ModuleCat.induction`. -/
theorem ind_eq_induction :
    ModuleCat.ResIndAdjunction.ind.{u, v, w} B A = ModuleCat.induction B A :=
  rfl

/-- A `(Res, Ind)` adjunction is an adjunction between the restriction of scalars of Mathlib
along `b ↦ b • 1`, on the left, and the functor `ModuleCat.induction`, on the right. -/
theorem resIndAdjunction_eq :
    ModuleCat.ResIndAdjunction.{u, v, w} B A =
      (ModuleCat.restrictScalars.{max v w} (RingHom.smulOneHom : B →+* A) ⊣
        ModuleCat.induction.{u, v, max v w} B A) :=
  rfl

end Functors

section RingHom

variable {B : Type u} {A : Type v} [Ring B] [Ring A]

/-- The source's setting: for a ring map `f : B → A` and the action `b • a = f(b) a` of `B` on
`A`, a `(Res, Ind)` adjunction is an adjunction with left adjoint the restriction of scalars
along `f`. -/
theorem resIndAdjunction_compHom (f : B →+* A) :
    letI : Module B A := Module.compHom A f
    haveI : IsScalarTower B A A := ⟨fun b x y => mul_assoc (f b) x y⟩
    ModuleCat.ResIndAdjunction.{u, v, w} B A =
      (ModuleCat.restrictScalars.{max v w} f ⊣ ModuleCat.ResIndAdjunction.ind B A) := by
  let _ : Module B A := Module.compHom A f
  have : IsScalarTower B A A := ⟨fun b x y => mul_assoc (f b) x y⟩
  have h : (RingHom.smulOneHom : B →+* A) = f := RingHom.ext fun b => mul_one (f b)
  change (ModuleCat.restrictScalars.{max v w} (RingHom.smulOneHom : B →+* A) ⊣
    ModuleCat.ResIndAdjunction.ind B A) = _
  rw [h]

end RingHom

variable {B : Type u} {A : Type v} [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

section Characterisation

/-- Giving a `(Res, Ind)` adjunction amounts to giving a natural isomorphism between the
induction functor `A ⊗_B (−)` and the functor `Hom_B(A, −)`, on which `A` acts through the right
multiplication of `A` on itself: the comparison of the two right adjoints of the restriction
functor is a bijection from the adjunctions to these isomorphisms. -/
theorem bijective_rightAdjointUniq :
    Function.Bijective fun adj : ModuleCat.ResIndAdjunction.{u, v, w} B A =>
      Adjunction.rightAdjointUniq adj
        (ModuleCat.restrictCoextendScalarsAdj.{w} (RingHom.smulOneHom : B →+* A)) :=
  (Adjunction.rightAdjointEquivIso
    (ModuleCat.restrictCoextendScalarsAdj.{w} (RingHom.smulOneHom : B →+* A))).bijective

/-- There is a `(Res, Ind)` adjunction if and only if the induction functor `A ⊗_B (−)` is
naturally isomorphic to `Hom_B(A, −)`. -/
theorem nonempty_resIndAdjunction_iff :
    Nonempty (ModuleCat.ResIndAdjunction.{u, v, w} B A) ↔
      Nonempty (ModuleCat.ResIndAdjunction.ind.{u, v, max v w} B A ≅
        ModuleCat.coextendScalars (RingHom.smulOneHom : B →+* A)) :=
  (Adjunction.rightAdjointEquivIso
    (ModuleCat.restrictCoextendScalarsAdj.{w} (RingHom.smulOneHom : B →+* A))).nonempty_congr

/-- In a `(Res, Ind)` adjunction the induction functor is a right adjoint, so it sends injective
maps to injective maps. -/
theorem injective_ind_map (adj : ModuleCat.ResIndAdjunction.{u, v, w} B A)
    {M N : ModuleCat.{max v w} B} (g : M ⟶ N) (hg : Function.Injective g.hom) :
    Function.Injective ((ModuleCat.ResIndAdjunction.ind B A).map g).hom := by
  have adj' : ModuleCat.ResIndAdjunction.res.{u, v, max v w} B A ⊣
    ModuleCat.ResIndAdjunction.ind B A := adj
  have : Mono g := (ModuleCat.mono_iff_injective g).2 hg
  have := adj'.rightAdjoint_preservesLimits.{0, 0}
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

end Characterisation

section FrobeniusForm

/-- The map `a ⊗ m ↦ t(a) m` on `A ⊗_ℤ M`. -/
noncomputable def formTensorAux (t : FrobeniusForm B A) (M : Type w) [AddCommGroup M]
    [Module B M] : A ⊗[ℤ] M →ₗ[ℤ] M :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun x m => t.toLinearMap x • m)
    (fun x x' m => by rw [map_add, add_smul])
    (fun c x m => by rw [map_zsmul, smul_assoc])
    (fun x m m' => smul_add _ _ _)
    (fun c x m => smul_comm _ _ _))

/-- The map `a ⊗ m ↦ t(a) m` kills the relations of `A ⊗_B M`. -/
theorem formTensorAux_smul_eq_zero (t : FrobeniusForm B A) (M : Type w) [AddCommGroup M]
    [Module B M] {z : A ⊗[ℤ] M}
    (hz : z ∈ Submodule.span A (Set.range fun p : A × B × M =>
      (p.1 * (p.2.1 • 1)) ⊗ₜ[ℤ] p.2.2 - p.1 ⊗ₜ[ℤ] (p.2.1 • p.2.2))) :
    ∀ a : A, formTensorAux t M (a • z) = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨x, b, y⟩, rfl⟩ := hx
    intro a
    rw [smul_sub, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, ← mul_assoc, map_sub]
    change t.toLinearMap (a * x * (b • 1)) • y - t.toLinearMap (a * x) • (b • y) = 0
    rw [t.map_mul_smul_one, mul_smul, sub_self]
  | zero => intro a; rw [smul_zero, map_zero]
  | add x y _ _ hx hy => intro a; rw [smul_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => intro a; rw [smul_smul]; exact hx _

/-- The map `t ⊗ 1` from `A ⊗_B M` to `M`: it sends the class of `a ⊗ m` to `t(a) m`. -/
noncomputable def formTensor (t : FrobeniusForm B A) (M : Type w) [AddCommGroup M]
    [Module B M] : Induced B A M →ₗ[ℤ] M :=
  ((Submodule.span A (Set.range fun p : A × B × M =>
      (p.1 * (p.2.1 • 1)) ⊗ₜ[ℤ] p.2.2 - p.1 ⊗ₜ[ℤ] (p.2.1 • p.2.2))).restrictScalars ℤ).liftQ
    (formTensorAux t M) (fun z hz => LinearMap.mem_ker.2 <| by
      simpa using formTensorAux_smul_eq_zero t M ((Submodule.restrictScalars_mem ℤ _ _).1 hz) 1) ∘ₗ
  (Submodule.Quotient.restrictScalarsEquiv ℤ _).symm.toLinearMap

/-- The value of `t ⊗ 1` on the class of a pure tensor. -/
theorem formTensor_mk_tmul (t : FrobeniusForm B A) (M : Type w) [AddCommGroup M]
    [Module B M] (a : A) (m : M) :
    formTensor t M (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m)) = t.toLinearMap a • m :=
  rfl

/-- The map `t ⊗ 1` is `B`-linear for the action of `B` on `A ⊗_B M` through `b • 1`. -/
theorem formTensor_smul_one_smul (t : FrobeniusForm B A) (M : Type w) [AddCommGroup M]
    [Module B M] (b : B) (z : Induced B A M) :
    formTensor t M ((b • (1 : A)) • z) = b • formTensor t M z := by
  refine Submodule.Quotient.induction_on _ z fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero => rw [Submodule.Quotient.mk_zero, smul_zero, map_zero, smul_zero]
  | tmul x y =>
    rw [← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul, formTensor_mk_tmul,
      formTensor_mk_tmul, smul_one_mul, map_smul, smul_eq_mul, mul_smul]
  | add w w' hw hw' =>
    rw [Submodule.Quotient.mk_add, smul_add, map_add, map_add, hw, hw', smul_add]

/-- The counit at a `B`-module `M`: the `B`-linear map `A ⊗_B M → M` with `a ⊗ m ↦ t(a) m`. -/
noncomputable def counitApp (t : FrobeniusForm B A) (M : ModuleCat.{max v w} B) :
    (ModuleCat.ResIndAdjunction.res B A).obj ((ModuleCat.ResIndAdjunction.ind B A).obj M) ⟶ M :=
  ModuleCat.ofHom
    (X := (ModuleCat.ResIndAdjunction.res B A).obj ((ModuleCat.ResIndAdjunction.ind B A).obj M))
    { toFun := fun z => formTensor t M z
      map_add' := fun z z' => map_add _ z z'
      map_smul' := fun b z => formTensor_smul_one_smul t M b z }

/-- For an element `n` of an `A`-module `N`, the `B`-linear map `y ↦ y n` from `A` to the
restriction of `N`. -/
noncomputable def smulRight (N : ModuleCat.{w} A) (n : N) :
    A →ₗ[B] ((ModuleCat.ResIndAdjunction.res B A).obj N) where
  toFun := fun y => (y • n : N)
  map_add' := fun y y' => add_smul y y' n
  map_smul' := fun b y => by
    change (b • y) • n = (b • (1 : A)) • (y • n)
    rw [← smul_one_mul b y, mul_smul]

section InducedMap

variable {M : Type*} {N : Type*} {P : Type*} [AddCommGroup M] [Module B M] [AddCommGroup N]
  [Module B N] [AddCommGroup P] [Module B P]

omit [IsScalarTower B A A] in
/-- The value of the induced map on the class of a pure tensor. -/
theorem induced_map_mk_tmul (g : M →ₗ[B] N) (a : A) (m : M) :
    Induced.map B A g (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m)) =
      Submodule.Quotient.mk (a ⊗ₜ[ℤ] g m) :=
  rfl

omit [IsScalarTower B A A] in
/-- The induced map is additive in the `B`-linear map. -/
theorem induced_map_add (g g' : M →ₗ[B] N) (z : Induced B A M) :
    Induced.map B A (g + g') z = Induced.map B A g z + Induced.map B A g' z := by
  refine Submodule.Quotient.induction_on _ z fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero => simp only [Submodule.Quotient.mk_zero, map_zero, add_zero]
  | tmul a m =>
    rw [induced_map_mk_tmul, induced_map_mk_tmul, induced_map_mk_tmul, LinearMap.add_apply,
      tmul_add, Submodule.Quotient.mk_add]
  | add w w' hw hw' =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, hw, hw']
    abel

omit [IsScalarTower B A A] in
/-- The induced map of a composite is the composite of the induced maps. -/
theorem induced_map_comp (g : N →ₗ[B] P) (h : M →ₗ[B] N) (z : Induced B A M) :
    Induced.map B A (g ∘ₗ h) z = Induced.map B A g (Induced.map B A h z) := by
  refine Submodule.Quotient.induction_on _ z fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero => simp only [Submodule.Quotient.mk_zero, map_zero]
  | tmul a m => rfl
  | add w w' hw hw' => rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, hw, hw']

omit [IsScalarTower B A A] in
/-- The induced map of the identity is the identity. -/
theorem induced_map_id (z : Induced B A M) : Induced.map B A LinearMap.id z = z := by
  refine Submodule.Quotient.induction_on _ z fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero => simp only [Submodule.Quotient.mk_zero, map_zero]
  | tmul a m => rfl
  | add w w' hw hw' => rw [Submodule.Quotient.mk_add, map_add, hw, hw']

end InducedMap

/-- The map induced on `A ⊗_B A` by the right multiplication by `c` is the right multiplication
by `c` on the second factor. -/
theorem induced_map_mulRight (c : A) (z : Induced B A A) :
    Induced.map B A (LinearMap.mulRight B c) z = CasimirSanity.mulRightSnd c z :=
  rfl

/-- The unit at an `A`-module `N`: the `A`-linear map `N → A ⊗_B N` with `n ↦ ∑ xᵢ ⊗ yᵢ n`,
where `∑ xᵢ ⊗ yᵢ` is the Casimir element of `t`. -/
noncomputable def unitApp (t : FrobeniusForm B A) (N : ModuleCat.{max v w} A) :
    N ⟶ (ModuleCat.ResIndAdjunction.ind B A).obj ((ModuleCat.ResIndAdjunction.res B A).obj N) :=
  ModuleCat.ofHom
    { toFun := fun n => Induced.map B A (smulRight N n) t.casimir
      map_add' := fun n n' => by
        have h : smulRight (B := B) N (n + n') = smulRight N n + smulRight N n' :=
          LinearMap.ext fun y => smul_add y n n'
        rw [h, induced_map_add]
      map_smul' := fun c n => by
        have h : smulRight (B := B) N (c • n) = smulRight N n ∘ₗ LinearMap.mulRight B c :=
          LinearMap.ext fun y => (mul_smul y c n).symm
        rw [h, induced_map_comp, induced_map_mulRight, ← CasimirSanity.smul_casimir, map_smul]
        rfl }

/-- The map `t ⊗ 1` is natural in the `B`-module. -/
theorem formTensor_map (t : FrobeniusForm B A) {M M' : ModuleCat.{w} B} (g : M ⟶ M')
    (z : Induced B A M) :
    formTensor t M' (Induced.map B A g.hom z) = g.hom (formTensor t M z) := by
  refine Submodule.Quotient.induction_on _ z fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero => simp only [Submodule.Quotient.mk_zero, map_zero]
  | tmul a m => rw [induced_map_mk_tmul, formTensor_mk_tmul, formTensor_mk_tmul, map_smul]
  | add w w' hw hw' => rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, map_add, hw, hw']

/-- `(t ⊗ 1)(∑ xᵢ ⊗ yᵢ n) = (∑ t(xᵢ) yᵢ) n` for an element `∑ xᵢ ⊗ yᵢ` of `A ⊗_B A`. -/
theorem formTensor_map_smulRight (t : FrobeniusForm B A) (N : ModuleCat.{w} A) (n : N)
    (z : Induced B A A) :
    formTensor t ((ModuleCat.ResIndAdjunction.res B A).obj N) (Induced.map B A (smulRight N n) z) =
      (t.tensorOne z • n : N) := by
  refine Submodule.Quotient.induction_on _ z fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero =>
    simp only [Submodule.Quotient.mk_zero, map_zero]
    exact (zero_smul A n).symm
  | tmul x y =>
    rw [induced_map_mk_tmul, formTensor_mk_tmul, CasimirSanity.tensorOne_mk_tmul]
    change (t.toLinearMap x • (1 : A)) • (y • n) = (t.toLinearMap x • y) • n
    rw [← mul_smul, smul_one_mul]
  | add w w' hw hw' =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, hw, hw']
    exact (add_smul _ _ n).symm

/-- `(1 ⊗ (t ⊗ 1))(∑ xᵢ ⊗ yᵢ (a ⊗ m)) = (∑ xᵢ t(yᵢ a)) ⊗ m` for an element `∑ xᵢ ⊗ yᵢ` of
`A ⊗_B A`. -/
theorem map_counitApp_map_smulRight (t : FrobeniusForm B A) (M : ModuleCat.{max v w} B) (a : A)
    (m : M) (z : Induced B A A) :
    Induced.map B A (counitApp.{u, v, w} t M).hom
        (Induced.map B A (smulRight ((ModuleCat.ResIndAdjunction.ind B A).obj M)
          (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m))) z) =
      Submodule.Quotient.mk
        (CasimirSanity.oneTensor t (CasimirSanity.mulRightSnd a z) ⊗ₜ[ℤ] m) := by
  refine Submodule.Quotient.induction_on _ z fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero =>
    simp only [Submodule.Quotient.mk_zero, map_zero, zero_tmul]
  | tmul x y =>
    rw [CasimirSanity.mulRightSnd_mk_tmul, CasimirSanity.oneTensor_mk_tmul]
    exact (ind_obj_mk_mul_smul_one_tmul M x (t.toLinearMap (y * a)) m).symm
  | add w w' hw hw' =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, map_add, hw, hw', add_tmul,
      Submodule.Quotient.mk_add]

/-- The unit is natural. -/
theorem unitApp_naturality (t : FrobeniusForm B A) {N N' : ModuleCat.{max v w} A} (f : N ⟶ N') :
    f ≫ unitApp.{u, v, w} t N' =
      unitApp.{u, v, w} t N ≫
        (ModuleCat.ResIndAdjunction.ind B A).map ((ModuleCat.ResIndAdjunction.res B A).map f) :=
  ModuleCat.hom_ext <| LinearMap.ext fun n => by
    have h : smulRight (B := B) N' (f.hom n) =
        ((ModuleCat.ResIndAdjunction.res B A).map f).hom ∘ₗ smulRight N n :=
      LinearMap.ext fun y => (f.hom.map_smul y n).symm
    change Induced.map B A (smulRight N' (f.hom n)) t.casimir =
      Induced.map B A ((ModuleCat.ResIndAdjunction.res B A).map f).hom
        (Induced.map B A (smulRight N n) t.casimir)
    rw [h, induced_map_comp]

/-- The counit is natural. -/
theorem counitApp_naturality (t : FrobeniusForm B A) {M M' : ModuleCat.{max v w} B}
    (g : M ⟶ M') :
    (ModuleCat.ResIndAdjunction.res B A).map ((ModuleCat.ResIndAdjunction.ind B A).map g) ≫
        counitApp.{u, v, w} t M' =
      counitApp.{u, v, w} t M ≫ g :=
  ModuleCat.hom_ext <| LinearMap.ext fun z => formTensor_map t g z

/-- The first triangle identity: `n ↦ ∑ xᵢ ⊗ yᵢ n ↦ ∑ t(xᵢ) yᵢ n = n`. -/
theorem res_map_unitApp_comp_counitApp (t : FrobeniusForm B A) (N : ModuleCat.{max v w} A) :
    (ModuleCat.ResIndAdjunction.res B A).map (unitApp.{u, v, w} t N) ≫
        counitApp.{u, v, w} t ((ModuleCat.ResIndAdjunction.res B A).obj N) =
      𝟙 ((ModuleCat.ResIndAdjunction.res B A).obj N) :=
  ModuleCat.hom_ext <| LinearMap.ext fun n =>
    (formTensor_map_smulRight t N n t.casimir).trans <|
      (congrArg (fun a : A => (a • (show N from n) : N)) (CasimirSanity.tensorOne_casimir t)).trans
        (one_smul A (show N from n))

/-- The second triangle identity: `a ⊗ m ↦ ∑ xᵢ ⊗ yᵢ a ⊗ m ↦ ∑ xᵢ t(yᵢ a) ⊗ m = a ⊗ m`. -/
theorem unitApp_comp_ind_map_counitApp (t : FrobeniusForm B A) (M : ModuleCat.{max v w} B) :
    unitApp.{u, v, w} t ((ModuleCat.ResIndAdjunction.ind B A).obj M) ≫
        (ModuleCat.ResIndAdjunction.ind B A).map (counitApp.{u, v, w} t M) =
      𝟙 ((ModuleCat.ResIndAdjunction.ind B A).obj M) :=
  ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| AlgebraTensorModule.ext fun a m => by
    change Induced.map B A (counitApp.{u, v, w} t M).hom
      (Induced.map B A (smulRight ((ModuleCat.ResIndAdjunction.ind B A).obj M)
        (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m))) t.casimir) =
      Submodule.Quotient.mk (a ⊗ₜ[ℤ] m)
    rw [map_counitApp_map_smulRight, ← CasimirSanity.smul_casimir, map_smul,
      CasimirSanity.oneTensor_casimir, smul_eq_mul, mul_one]

/-- A Frobenius form `t` of `A` over `B` determines a `(Res, Ind)` adjunction: its unit at an
`A`-module `N` sends `n` to `∑ xᵢ ⊗ yᵢ n`, where `∑ xᵢ ⊗ yᵢ` is the Casimir element of `t`,
and its counit at a `B`-module `M` sends `a ⊗ m` to `t(a) m`. -/
noncomputable def ofFrobeniusForm (t : FrobeniusForm B A) :
    ModuleCat.ResIndAdjunction.{u, v, w} B A :=
  ({ unit :=
       { app := fun N => unitApp.{u, v, w} t N
         naturality := fun _ _ f => unitApp_naturality t f }
     counit :=
       { app := fun M => counitApp.{u, v, w} t M
         naturality := fun _ _ g => counitApp_naturality t g }
     left_triangle_components := fun N => res_map_unitApp_comp_counitApp t N
     right_triangle_components := fun M => unitApp_comp_ind_map_counitApp t M } :
    ModuleCat.ResIndAdjunction.res.{u, v, max v w} B A ⊣
      ModuleCat.ResIndAdjunction.ind.{u, v, max v w} B A)

/-- The adjunction of a Frobenius form, as an adjunction of functors. -/
noncomputable abbrev ofFrobeniusFormAdj (t : FrobeniusForm B A) :
    ModuleCat.ResIndAdjunction.res.{u, v, max v w} B A ⊣
      ModuleCat.ResIndAdjunction.ind.{u, v, max v w} B A :=
  ofFrobeniusForm.{u, v, w} t

/-- The counit of the `(Res, Ind)` adjunction of a Frobenius form `t` sends `a ⊗ m` to
`t(a) m`. -/
theorem ofFrobeniusForm_counit_app_apply (t : FrobeniusForm B A) (M : ModuleCat.{max v w} B)
    (a : A) (m : M) :
    ((ofFrobeniusFormAdj.{u, v, w} t).counit.app M).hom (Submodule.Quotient.mk (a ⊗ₜ[ℤ] m)) =
      t.toLinearMap a • m :=
  rfl

/-- The form is recovered from the counit of its `(Res, Ind)` adjunction at the `B`-module
`B`: the counit sends `a ⊗ 1` to `t(a)`. -/
theorem ofFrobeniusForm_counit_app_self (t : FrobeniusForm B A) (a : A) :
    ((ofFrobeniusFormAdj.{u, v, u} t).counit.app (ModuleCat.of B (ULift.{v} B))).hom
        (Submodule.Quotient.mk (a ⊗ₜ[ℤ] (ULift.up 1 : ULift.{v} B))) =
      ULift.up (t.toLinearMap a) :=
  ULift.ext _ _ (mul_one (t.toLinearMap a))

/-- The unit of the `(Res, Ind)` adjunction of a Frobenius form sends an element `n` of an
`A`-module to `∑ xᵢ ⊗ yᵢ n`, the image of the Casimir element `∑ xᵢ ⊗ yᵢ` under the map induced
by `y ↦ y n`. -/
theorem ofFrobeniusForm_unit_app_apply (t : FrobeniusForm B A) (N : ModuleCat.{max v w} A)
    (n : N) :
    ((ofFrobeniusFormAdj.{u, v, w} t).unit.app N).hom n =
      Induced.map B A (smulRight N n) t.casimir :=
  rfl

/-- The identity of `A`, as a `B`-linear map from the restriction of the `A`-module `A` to
`A` with its action of `B`. -/
noncomputable def resSelf :
    (ModuleCat.ResIndAdjunction.res B A).obj (ModuleCat.of A A) →ₗ[B] A where
  toFun := fun a => a
  map_add' := fun _ _ => rfl
  map_smul' := fun b a => smul_one_mul b (show A from a)

/-- The Casimir element of a Frobenius form is the image of `1` under the unit, at the
`A`-module `A`, of its `(Res, Ind)` adjunction. -/
theorem ofFrobeniusForm_unit_app_one (t : FrobeniusForm B A) :
    Induced.map B A resSelf
        (((ofFrobeniusFormAdj.{u, v, v} t).unit.app (ModuleCat.of A A)).hom (1 : A)) =
      t.casimir := by
  have h : resSelf ∘ₗ smulRight (B := B) (ModuleCat.of A A) (1 : A) = LinearMap.id :=
    LinearMap.ext fun y => mul_one y
  rw [ofFrobeniusForm_unit_app_apply, ← induced_map_comp, h, induced_map_id]

end FrobeniusForm

section Examples

/-- Example: a ring has a `(Res, Ind)` adjunction over itself. -/
theorem nonempty_resIndAdjunction_self (B : Type u) [Ring B] :
    Nonempty (ModuleCat.ResIndAdjunction.{u, u, w} B B) :=
  ⟨ofFrobeniusForm (FrobeniusFormSanity.self B)⟩

/-- Example: `ℚ × ℚ` has a `(Res, Ind)` adjunction over `ℚ`, given by the sum of the
coordinates. -/
theorem nonempty_resIndAdjunction_prod :
    Nonempty (ModuleCat.ResIndAdjunction.{0, 0, 0} ℚ (ℚ × ℚ)) := by
  obtain ⟨t, -⟩ := FrobeniusFormSanity.exists_frobeniusForm_fst_add_snd
  exact ⟨ofFrobeniusForm t⟩

/-- Example: the Hecke algebra of `GL₂` has a `(Res, Ind)` adjunction over the Laurent
polynomials in `q`, given by the coefficient of the longest element. -/
theorem nonempty_resIndAdjunction_heckeTwo :
    Nonempty (ModuleCat.ResIndAdjunction.{0, 0, 0} (LaurentPolynomial ℤ)
      (AdjoinRoot heckeTwoRel)) :=
  ⟨ofFrobeniusForm heckeTwoFrobeniusForm⟩

/-- Non-example: there is no `(Res, Ind)` adjunction for `ℤ/2` over `ℤ`: the induction functor
sends `ℤ` to `ℤ/2`, and `Hom_ℤ(ℤ/2, ℤ)` is zero. -/
theorem not_nonempty_resIndAdjunction_int_zmod_two :
    ¬ Nonempty (ModuleCat.ResIndAdjunction.{0, 0, 0} ℤ (ZMod 2)) := by
  intro h
  obtain ⟨e⟩ := nonempty_resIndAdjunction_iff.1 h
  obtain ⟨φ⟩ := InductionSanity.nonempty_linearEquiv_obj_self ℤ (ZMod 2)
  let ψ := (e.app (ModuleCat.of ℤ ℤ)).toLinearEquiv
  have key : ∀ g : (ModuleCat.coextendScalars (RingHom.smulOneHom : ℤ →+* ZMod 2)).obj
      (ModuleCat.of ℤ ℤ), g = 0 := fun g => by
    let g' : (ModuleCat.restrictScalars (RingHom.smulOneHom : ℤ →+* ZMod 2)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2)) →ₗ[ℤ] ℤ := g
    refine LinearMap.ext fun x => ?_
    have hx : x + x = 0 := (by decide : ∀ y : ZMod 2, y + y = 0) x
    have h2 := g'.map_add x x
    rw [hx, map_zero] at h2
    change g' x = 0
    omega
  have h01 : φ.symm 0 = φ.symm 1 := ψ.injective ((key _).trans (key _).symm)
  exact absurd (φ.symm.injective h01) (by decide)

end Examples

end ResIndAdjunctionSanity
