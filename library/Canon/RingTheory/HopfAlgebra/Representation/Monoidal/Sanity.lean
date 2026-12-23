import Canon.RingTheory.HopfAlgebra.Representation.Monoidal
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace HopfAlgebra.MonoidalSanity

/-- `ℚ[ℤˣ]`, the group algebra over `ℚ` of the cyclic group `ℤˣ = {±1}` of order two. -/
abbrev Q2 := MonoidAlgebra ℚ ℤˣ

/-- The sign character `±1 ↦ ±1` of `ℤˣ`, in `End ℚ ℚ`. -/
noncomputable def signHom : ℤˣ →* Module.End ℚ ℚ :=
  (algebraMap ℚ (Module.End ℚ ℚ) : ℚ →+* Module.End ℚ ℚ).toMonoidHom.comp
    ((Units.coeHom ℚ).comp (Units.map (Int.castRingHom ℚ).toMonoidHom))

/-- The sign representation of `ℚ[ℤˣ]` on `ℚ`. -/
noncomputable abbrev sign : FDRep ℚ Q2 where
  carrier := ℚ
  ρ := MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) ℤˣ signHom

/-- `g` acts on `sign` by the scalar `g = ±1`. -/
theorem sign_ρ_of (g : ℤˣ) (x : ℚ) : sign.ρ (MonoidAlgebra.of ℚ ℤˣ g) x = ((g : ℤ) : ℚ) * x := by
  have h : sign.ρ (MonoidAlgebra.of ℚ ℤˣ g) = signHom g := MonoidAlgebra.lift_of signHom g
  rw [h]
  simp [signHom]

/-- The basis elements `g` of `ℚ[ℤˣ]` are grouplike. -/
theorem isGroupLikeElem_of (g : ℤˣ) : IsGroupLikeElem ℚ (MonoidAlgebra.of ℚ ℤˣ g) :=
  MonoidAlgebra.isGroupLikeElem_of (R := ℚ) (A := ℚ) g

/-- A grouplike element acts on a trivial representation by `1`. -/
theorem trivial_ρ_of_isGroupLikeElem {k : Type u} {U : Type*} [Field k] [Ring U] [Bialgebra k U]
    (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V] {g : U}
    (hg : IsGroupLikeElem k g) : (FDRep.trivial V : FDRep k U).ρ g = 1 := by
  show Algebra.ofId k (Module.End k V) (Bialgebra.counitAlgHom k U g) = 1
  rw [Bialgebra.counitAlgHom_apply, hg.counit_eq_one, map_one]

/-- A grouplike `g` acts on `X ⊗ Y` by `ρ_X(g) ⊗ ρ_Y(g)`. -/
theorem tensor_ρ_of_isGroupLikeElem {k : Type u} {U : Type*} [Field k] [Ring U] [Bialgebra k U]
    (X Y : FDRep k U) {g : U} (hg : IsGroupLikeElem k g) (x : X) (y : Y) :
    (X ⊗ Y).ρ g (x ⊗ₜ[k] y) = X.ρ g x ⊗ₜ[k] Y.ρ g y := by
  show Module.endTensorEndAlgHom (S := k)
    (Algebra.TensorProduct.map X.ρ Y.ρ (Coalgebra.comul g)) (x ⊗ₜ[k] y) = _
  rw [hg.comul_eq_tmul_self]
  rfl

/-- `a` acts on the unit `𝟙_` by the scalar `ε(a)`. -/
theorem tensorUnit_ρ {k : Type u} {U : Type*} [Field k] [Ring U] [Bialgebra k U] (a : U) :
    (𝟙_ (FDRep k U)).ρ a = Coalgebra.counit (R := k) a • 1 := by
  show Algebra.ofId k (Module.End k k) (Bialgebra.counitAlgHom k U a) = _
  exact Algebra.algebraMap_eq_smul_one _

/-- Test (`intertwiners`): the only `U`-linear map `sign → 1` is zero. -/
theorem intertwiners_sign_trivial : FDRep.intertwiners sign (FDRep.trivial ℚ : FDRep ℚ Q2) = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot ℚ).2 (LinearMap.ext fun x => ?_)
  have hf' : ∀ a, f ∘ₗ sign.ρ a = (FDRep.trivial ℚ : FDRep ℚ Q2).ρ a ∘ₗ f := hf
  have h := LinearMap.congr_fun (hf' (MonoidAlgebra.of ℚ ℤˣ (-1))) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    trivial_ρ_of_isGroupLikeElem ℚ (isGroupLikeElem_of (-1)), sign_ρ_of, Module.End.one_apply,
    show (((-1 : ℤˣ) : ℤ) : ℚ) * x = (-1 : ℚ) • x by simp, map_smul] at h
  obtain ⟨y, hy⟩ : ∃ y : ℚ, f x = y := ⟨_, rfl⟩
  rw [hy] at h ⊢
  have h2 : (-1 : ℚ) * y = y := h
  change y = 0
  linarith

/-- Test (separating): the sign representation is not isomorphic to `𝟙_`. -/
theorem not_nonempty_sign_iso_unit : ¬ Nonempty (sign ≅ 𝟙_ (FDRep ℚ Q2)) := by
  rintro ⟨e⟩
  have h0 : e.hom.toLinearMap = 0 := by
    have : e.hom.toLinearMap ∈ FDRep.intertwiners sign (FDRep.trivial ℚ : FDRep ℚ Q2) := e.hom.comm
    rwa [intertwiners_sign_trivial, Submodule.mem_bot] at this
  have h1 := LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap e.hom_inv_id) (1 : ℚ)
  change e.inv.toLinearMap (e.hom.toLinearMap 1) = 1 at h1
  rw [h0, LinearMap.zero_apply, map_zero] at h1
  exact zero_ne_one h1

/-- Multiplication `ℚ ⊗ ℚ ≃ ℚ`, as a map of the carriers of `sign ⊗ sign` and `𝟙_`. -/
noncomputable def signMul : (sign ⊗ sign : FDRep ℚ Q2) ≃ₗ[ℚ] (𝟙_ (FDRep ℚ Q2) : FDRep ℚ Q2) :=
  TensorProduct.lid ℚ ℚ

/-- `signMul (x ⊗ y) = x y`. -/
theorem signMul_tmul (x y : sign) : signMul (x ⊗ₜ[ℚ] y) = x * y :=
  TensorProduct.lid_tmul y x

/-- `sign ⊗ sign → 𝟙_`, `a ⊗ b ↦ a b`, is `U`-linear (`(±1)² = 1`). -/
theorem signSq_comm (a : Q2) : signMul.toLinearMap ∘ₗ (sign ⊗ sign).ρ a =
    (𝟙_ (FDRep ℚ Q2)).ρ a ∘ₗ signMul.toLinearMap := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    refine TensorProduct.ext' fun x y => ?_
    have h1 : (sign ⊗ sign).ρ (MonoidAlgebra.of ℚ ℤˣ g) (x ⊗ₜ[ℚ] y) =
        sign.ρ (MonoidAlgebra.of ℚ ℤˣ g) x ⊗ₜ[ℚ] sign.ρ (MonoidAlgebra.of ℚ ℤˣ g) y :=
      tensor_ρ_of_isGroupLikeElem sign sign (isGroupLikeElem_of g) x y
    have h2 (z : (𝟙_ (FDRep ℚ Q2) : FDRep ℚ Q2)) :
        (𝟙_ (FDRep ℚ Q2)).ρ (MonoidAlgebra.of ℚ ℤˣ g) z = z := by
      rw [tensorUnit_ρ, (isGroupLikeElem_of g).counit_eq_one, one_smul, Module.End.one_apply]
    show signMul ((sign ⊗ sign).ρ (MonoidAlgebra.of ℚ ℤˣ g) (x ⊗ₜ[ℚ] y)) =
      (𝟙_ (FDRep ℚ Q2)).ρ (MonoidAlgebra.of ℚ ℤˣ g) (signMul (x ⊗ₜ[ℚ] y))
    rw [h1, h2, signMul_tmul, signMul_tmul, sign_ρ_of, sign_ρ_of]
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp <;> rfl
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, hx]

/-- The isomorphism `sign ⊗ sign ≅ 𝟙_` given by multiplication `ℚ ⊗ ℚ ≃ ℚ`. -/
noncomputable def signSqIso : sign ⊗ sign ≅ 𝟙_ (FDRep ℚ Q2) :=
  FDRep.isoMk signMul signSq_comm

/-- Test (separating): `sign ⊗ sign ≅ 𝟙_`. -/
theorem nonempty_sign_tensor_sign_iso_unit : Nonempty (sign ⊗ sign ≅ 𝟙_ (FDRep ℚ Q2)) :=
  ⟨signSqIso⟩

/-- Test (`isoMk`): the isomorphism built from `lid` sends `2 ⊗ 3` to `6`. -/
theorem signSqIso_hom_apply : signSqIso.hom.toLinearMap ((2 : ℚ) ⊗ₜ[ℚ] (3 : ℚ)) = (6 : ℚ) := by
  show signMul ((2 : ℚ) ⊗ₜ[ℚ] (3 : ℚ)) = (6 : ℚ)
  rw [signMul_tmul]
  exact (by norm_num : (2 : ℚ) * 3 = 6)

/-- Characterisation: the left unitor is `c ⊗ x ↦ c • x`. -/
theorem leftUnitor_hom_tmul {k : Type u} {U : Type*} [Field k] [Ring U] [Bialgebra k U]
    (X : FDRep k U) (c : k) (x : X) : (λ_ X).hom.toLinearMap (c ⊗ₜ[k] x) = c • x :=
  TensorProduct.lid_tmul x c

/-- Test (`forget`, and the `k`-linear structure): `forget (2 • 𝟙 sign)` is `x ↦ 2 x`. -/
theorem forget_map_two_smul :
    ((FDRep.forget ℚ Q2).map ((2 : ℚ) • 𝟙 sign)).hom (1 : ℚ) = (2 : ℚ) := by
  show ((2 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ) 1 = 2
  simp

/-- Agreement (`Preadditive`): `f + g` is the sum of the underlying linear maps. -/
theorem toLinearMap_add {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    {X Y : FDRep k U} (f g : X ⟶ Y) : (f + g).toLinearMap = f.toLinearMap + g.toLinearMap :=
  rfl

/-- Agreement (`Preadditive`): the zero morphism is the zero linear map. -/
theorem toLinearMap_zero {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    (X Y : FDRep k U) : (0 : X ⟶ Y).toLinearMap = 0 :=
  rfl

/-- Test (`Preadditive`): `𝟙 sign + 𝟙 sign` sends `1` to `2`. -/
theorem id_add_id_sign_apply_one : (𝟙 sign + 𝟙 sign).toLinearMap (1 : ℚ) = (2 : ℚ) := by
  show (1 : ℚ) + 1 = 2
  norm_num

/-- Agreement (`Linear k`): `c • f` is `c` times the underlying linear map. -/
theorem toLinearMap_smul {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    {X Y : FDRep k U} (c : k) (f : X ⟶ Y) : (c • f).toLinearMap = c • f.toLinearMap :=
  rfl

/-- Test (`forget`): `forget` of `sign ⊗ sign ≅ 𝟙_` sends `2 ⊗ 3` to `6`. -/
theorem forget_map_signSqIso_hom :
    ((FDRep.forget ℚ Q2).map signSqIso.hom).hom ((2 : ℚ) ⊗ₜ[ℚ] (3 : ℚ) : sign ⊗ sign) =
      (6 : ℚ) :=
  signSqIso_hom_apply

/-- Test (`forget`, `⊗`): the underlying space of `sign ⊗ sign` is `1`-dimensional. -/
theorem finrank_forget_sign_tensor_sign :
    Module.finrank ℚ ((FDRep.forget ℚ Q2).obj (sign ⊗ sign)) = 1 := by
  show Module.finrank ℚ (ℚ ⊗[ℚ] ℚ) = 1
  rw [Module.finrank_tensorProduct, Module.finrank_self, mul_one]

/-- Degenerate case: the zero representation absorbs `⊗`, `X ⊗ 0 ≅ 0`. -/
theorem nonempty_tensor_trivial_punit_iso {k : Type u} {U : Type*} [Field k] [Ring U]
    [Bialgebra k U] (X : FDRep k U) :
    Nonempty (X ⊗ FDRep.trivial PUnit.{u + 1} ≅ (FDRep.trivial PUnit.{u + 1} : FDRep k U)) :=
  ⟨FDRep.isoMk (X := X ⊗ FDRep.trivial PUnit.{u + 1}) (Y := FDRep.trivial PUnit.{u + 1})
    (LinearEquiv.ofSubsingleton (X ⊗[k] PUnit.{u + 1}) PUnit.{u + 1}) fun _ =>
      LinearMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩

/-- Agreement: `a` acts on `X ⊗ Y` by `act X Y (Δ a)`. -/
theorem tensor_ρ_eq_act {k : Type u} {U : Type*} [Field k] [Ring U] [Bialgebra k U]
    (X Y : FDRep k U) (a : U) : (X ⊗ Y).ρ a = FDRep.act X Y (Coalgebra.comul a) :=
  rfl

/-- Test (`act`): `(-1) ⊗ 1` acts on `sign ⊗ 𝟙_` by `-1` (by `+1` with the legs swapped). -/
theorem act_sign_unit :
    FDRep.act sign (𝟙_ (FDRep ℚ Q2)) (MonoidAlgebra.of ℚ ℤˣ (-1) ⊗ₜ[ℚ] 1) = -1 := by
  refine TensorProduct.ext' fun x y => ?_
  show sign.ρ (MonoidAlgebra.of ℚ ℤˣ (-1)) x ⊗ₜ[ℚ] (𝟙_ (FDRep ℚ Q2)).ρ 1 y = _
  rw [sign_ρ_of, map_one, Module.End.one_apply]
  simp [TensorProduct.neg_tmul]

/-- Agreement (`act` against `Module.endTensorEndAlgHom`) on `(-1) ⊗ 1` acting on `sign ⊗ 𝟙_`. -/
theorem act_eq_endTensorEndAlgHom :
    FDRep.act sign (𝟙_ (FDRep ℚ Q2)) (MonoidAlgebra.of ℚ ℤˣ (-1) ⊗ₜ[ℚ] 1) =
      Module.endTensorEndAlgHom (S := ℚ)
        (sign.ρ (MonoidAlgebra.of ℚ ℤˣ (-1)) ⊗ₜ[ℚ] (𝟙_ (FDRep ℚ Q2)).ρ 1) :=
  rfl

/-- Test (`act₃`): `((-1) ⊗ 1) ⊗ 1` acts on `(sign ⊗ 𝟙_) ⊗ 𝟙_` by `-1`. -/
theorem act₃_sign_unit_unit :
    FDRep.act₃ sign (𝟙_ (FDRep ℚ Q2)) (𝟙_ (FDRep ℚ Q2))
      ((MonoidAlgebra.of ℚ ℤˣ (-1) ⊗ₜ[ℚ] 1) ⊗ₜ[ℚ] 1) = -1 := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  show (sign.ρ (MonoidAlgebra.of ℚ ℤˣ (-1)) x ⊗ₜ[ℚ] (𝟙_ (FDRep ℚ Q2)).ρ 1 y) ⊗ₜ[ℚ]
    (𝟙_ (FDRep ℚ Q2)).ρ 1 z = _
  rw [sign_ρ_of, map_one]
  simp [TensorProduct.neg_tmul]

/-- Agreement (`act₃` against `Module.endTensorEndAlgHom`): `(b ⊗ c) ⊗ d` acts by
`act X Y (b ⊗ c) ⊗ ρ_Z(d)`. -/
theorem act₃_eq_endTensorEndAlgHom {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    (X Y Z : FDRep k U) (b c d : U) :
    FDRep.act₃ X Y Z ((b ⊗ₜ[k] c) ⊗ₜ[k] d) =
      Module.endTensorEndAlgHom (S := k) (FDRep.act X Y (b ⊗ₜ[k] c) ⊗ₜ[k] Z.ρ d) :=
  rfl

/-- Characterisation: `act (X ⊗ Y) Z` is `act₃ X Y Z` after `Δ ⊗ id`. -/
theorem act_tensor_left {k : Type u} {U : Type*} [Field k] [Ring U] [Bialgebra k U]
    (X Y Z : FDRep k U) : FDRep.act (X ⊗ Y) Z =
      (FDRep.act₃ X Y Z).comp
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k U) (AlgHom.id k U)) :=
  Algebra.TensorProduct.ext' fun _ _ => rfl

/-- Characterisation: `f ⊗ g` intertwines `act` for every `t : U ⊗ U`. -/
theorem act_naturality {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    {X X' Y Y' : FDRep k U} (f : X ⟶ X') (g : Y ⟶ Y') (t : U ⊗[k] U) :
    TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ FDRep.act X Y t =
      FDRep.act X' Y' t ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul b c =>
    refine TensorProduct.ext' fun x y => ?_
    have hf := LinearMap.congr_fun (f.comm b) x
    have hg := LinearMap.congr_fun (g.comm c) y
    simp only [LinearMap.comp_apply] at hf hg
    simp [FDRep.act, Module.endTensorEndAlgHom_apply, hf, hg]
  | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]

/-- Characterisation: the associator is `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)` and the right unitor is
`x ⊗ c ↦ c • x`, the constraints of vector spaces (the print
calls the associativity isomorphism ⸢the obvious one⸣ and is
silent on the unitors).
Catalogue: qt-con-monoidal-category-of-finite-dimensional-modules-over-a-bialgebra. -/
theorem associator_rightUnitor_tmul {k : Type u} {U : Type*} [Field k] [Ring U] [Bialgebra k U]
    (X Y Z : FDRep k U) (x : X) (y : Y) (z : Z) (c : k) :
    (α_ X Y Z).hom.toLinearMap ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) ∧
      (ρ_ X).hom.toLinearMap (x ⊗ₜ[k] c) = c • x :=
  ⟨rfl, TensorProduct.rid_tmul x c⟩

/-- Test (a sound, non-degenerate object): on `sign`, the associator sends `(2 ⊗ 3) ⊗ 5` to
`2 ⊗ (3 ⊗ 5)` and the right unitor sends `2 ⊗ 3` to `6`.
Catalogue: qt-con-monoidal-category-of-finite-dimensional-modules-over-a-bialgebra. -/
theorem assoc_rightUnitor_sign :
    (α_ sign sign sign).hom.toLinearMap (((2 : ℚ) ⊗ₜ[ℚ] (3 : ℚ)) ⊗ₜ[ℚ] (5 : ℚ)) =
        (2 : ℚ) ⊗ₜ[ℚ] ((3 : ℚ) ⊗ₜ[ℚ] (5 : ℚ)) ∧
      (ρ_ sign).hom.toLinearMap ((2 : ℚ) ⊗ₜ[ℚ] (3 : ℚ)) = (6 : ℚ) := by
  refine ⟨rfl, ?_⟩
  rw [(associator_rightUnitor_tmul sign sign sign (2 : ℚ) (3 : ℚ) (5 : ℚ) (3 : ℚ)).2]
  norm_num

/-- Test (separating): the right unitor of `sign` is not the zero map, since it sends `2 ⊗ 3`
to a nonzero value.
Catalogue: qt-con-monoidal-category-of-finite-dimensional-modules-over-a-bialgebra. -/
theorem rightUnitor_sign_ne_zero : (ρ_ sign).hom.toLinearMap ((2 : ℚ) ⊗ₜ[ℚ] (3 : ℚ)) ≠ 0 := by
  rw [assoc_rightUnitor_sign.2]
  norm_num

/-! ### `intertwiners`: the space of morphisms -/

/-- Characterisation (`intertwiners`): a linear map lies in `intertwiners X Y` exactly when it
is the underlying linear map of a morphism `X ⟶ Y` of the category. -/
theorem mem_intertwiners_iff_exists_hom {k : Type u} {U : Type*} [Field k] [Ring U]
    [Algebra k U] {X Y : FDRep k U} (f : X →ₗ[k] Y) :
    f ∈ FDRep.intertwiners X Y ↔ ∃ g : X ⟶ Y, g.toLinearMap = f := by
  constructor
  · intro hf
    exact ⟨⟨f, hf⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact g.comm

/-- Characterisation (`intertwiners`): the vector space of morphisms `X ⟶ Y` is
`intertwiners X Y`, by `f ↦ f.toLinearMap`; sums and scalar multiples of morphisms are those of
linear maps. -/
theorem exists_linearEquiv_hom_intertwiners {k : Type u} {U : Type*} [Field k] [Ring U]
    [Algebra k U] (X Y : FDRep k U) :
    ∃ e : (X ⟶ Y) ≃ₗ[k] FDRep.intertwiners X Y,
      ∀ f : X ⟶ Y, (e f : X →ₗ[k] Y) = f.toLinearMap :=
  ⟨{ toFun := fun f => ⟨f.toLinearMap, f.comm⟩
     invFun := fun f => ⟨f.1, f.2⟩
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- Example (`intertwiners`): the identity map is an intertwiner of every representation. -/
theorem id_mem_intertwiners {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    (X : FDRep k U) : LinearMap.id ∈ FDRep.intertwiners X X := by
  intro a
  rw [LinearMap.id_comp, LinearMap.comp_id]

/-- Property (`intertwiners`): intertwiners compose. -/
theorem comp_mem_intertwiners {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    {X Y Z : FDRep k U} {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z} (hf : f ∈ FDRep.intertwiners X Y)
    (hg : g ∈ FDRep.intertwiners Y Z) : g ∘ₗ f ∈ FDRep.intertwiners X Z := by
  intro a
  have hf' : f ∘ₗ X.ρ a = Y.ρ a ∘ₗ f := hf a
  have hg' : g ∘ₗ Y.ρ a = Z.ρ a ∘ₗ g := hg a
  rw [LinearMap.comp_assoc, hf', ← LinearMap.comp_assoc, hg', LinearMap.comp_assoc]

/-- Value (`intertwiners`): every linear map `ℚ → ℚ` intertwines the sign representation with
itself, so the space of intertwiners is one-dimensional. -/
theorem finrank_intertwiners_sign_sign :
    FDRep.intertwiners sign sign = ⊤ ∧ Module.finrank ℚ (FDRep.intertwiners sign sign) = 1 := by
  have h : FDRep.intertwiners sign sign = ⊤ := by
    refine eq_top_iff.2 fun f _ a => ?_
    refine LinearMap.ext_ring ?_
    have h1 : ∀ g h : ℚ →ₗ[ℚ] ℚ, g (h 1) = h 1 * g 1 := fun g h => by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    show f (sign.ρ a 1) = sign.ρ a (f 1)
    rw [h1 f (sign.ρ a), h1 (sign.ρ a) f, mul_comm]
  refine ⟨h, ?_⟩
  rw [h, finrank_top, Module.finrank_linearMap, Module.finrank_self, mul_one]

/-- `M₂(ℚ)`, the algebra of `2 × 2` rational matrices, which is not commutative. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℚ

/-- The standard representation of `M₂(ℚ)` on `ℚ²`: a matrix acts on column vectors. -/
noncomputable abbrev std : FDRep ℚ M2 where
  carrier := Fin 2 → ℚ
  ρ := (Matrix.toLinAlgEquiv' : M2 ≃ₐ[ℚ] _).toAlgHom

/-- Example (`intertwiners`): the identity of the standard representation of `M₂(ℚ)`. -/
theorem id_mem_intertwiners_std : LinearMap.id ∈ FDRep.intertwiners std std :=
  id_mem_intertwiners std

/-- Schur's lemma (`intertwiners`): the intertwiners of the standard representation of `M₂(ℚ)`
are the scalar maps, and only those. -/
theorem mem_intertwiners_std_iff (f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) :
    f ∈ FDRep.intertwiners std std ↔ ∃ c : ℚ, f = c • LinearMap.id := by
  constructor
  · intro hf
    have hM : LinearMap.toMatrix' f ∈ Set.range (Matrix.scalar (Fin 2)) := by
      refine Matrix.mem_range_scalar_iff_commute_single'.2 fun i j => ?_
      have h := congrArg LinearMap.toMatrix' (hf (Matrix.single i j (1 : ℚ)))
      have hρ : std.ρ (Matrix.single i j (1 : ℚ)) = Matrix.toLin' (Matrix.single i j (1 : ℚ)) :=
        rfl
      rw [hρ, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] at h
      exact h.symm
    obtain ⟨c, hc⟩ := hM
    refine ⟨c, ?_⟩
    have h2 : Matrix.toLin' (LinearMap.toMatrix' f) = f := Matrix.toLin'_toMatrix' f
    rw [← h2, ← hc]
    ext i j
    simp [Matrix.scalar_apply, Pi.single_apply, eq_comm]
  · rintro ⟨c, rfl⟩ a
    rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]

/-- Non-example (`intertwiners`): the action of the matrix unit `E₁₂` on the standard
representation of `M₂(ℚ)` is linear and is no intertwiner. -/
theorem not_mem_intertwiners_std :
    std.ρ (Matrix.single 0 1 (1 : ℚ)) ∉ FDRep.intertwiners std std := by
  intro h
  obtain ⟨c, hc⟩ := (mem_intertwiners_std_iff _).1 h
  have hρ : std.ρ (Matrix.single 0 1 (1 : ℚ)) = Matrix.toLin' (Matrix.single 0 1 (1 : ℚ)) := rfl
  rw [hρ] at hc
  have h0 := congrFun (LinearMap.congr_fun hc ![0, 1]) 0
  have h1 := congrFun (LinearMap.congr_fun hc ![0, 1]) 1
  simp [Matrix.mulVec, dotProduct, Matrix.single_apply] at h0 h1

/-! ### `isoMk`: isomorphisms of representations -/

/-- Characterisation (`isoMk`): the isomorphism `isoMk e h` acts by `e`, and its inverse by the
inverse of `e`. -/
theorem isoMk_hom_inv_apply {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    {X Y : FDRep k U} (e : X ≃ₗ[k] Y)
    (h : ∀ a, e.toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ e.toLinearMap) (x : X) (y : Y) :
    (FDRep.isoMk e h).hom.toLinearMap x = e x ∧
      (FDRep.isoMk e h).inv.toLinearMap y = e.symm y :=
  ⟨rfl, rfl⟩

/-- Property (`isoMk`): the identity equivalence gives the identity isomorphism. -/
theorem isoMk_refl {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U] (X : FDRep k U)
    (h : ∀ a, (LinearEquiv.refl k X).toLinearMap ∘ₗ X.ρ a =
      X.ρ a ∘ₗ (LinearEquiv.refl k X).toLinearMap) :
    FDRep.isoMk (LinearEquiv.refl k X) h = Iso.refl X :=
  Iso.ext rfl

/-- Property (`isoMk`): a composite of equivalences gives the composite isomorphism. -/
theorem isoMk_trans {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    {X Y Z : FDRep k U} (e₁ : X ≃ₗ[k] Y) (e₂ : Y ≃ₗ[k] Z)
    (h₁ : ∀ a, e₁.toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ e₁.toLinearMap)
    (h₂ : ∀ a, e₂.toLinearMap ∘ₗ Y.ρ a = Z.ρ a ∘ₗ e₂.toLinearMap)
    (h : ∀ a, (e₁.trans e₂).toLinearMap ∘ₗ X.ρ a = Z.ρ a ∘ₗ (e₁.trans e₂).toLinearMap) :
    FDRep.isoMk (e₁.trans e₂) h = FDRep.isoMk e₁ h₁ ≪≫ FDRep.isoMk e₂ h₂ :=
  Iso.ext rfl

/-- Characterisation (`isoMk`): every isomorphism of representations is `isoMk e h` for a
linear equivalence `e` that commutes with the actions. -/
theorem exists_eq_isoMk {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    {X Y : FDRep k U} (i : X ≅ Y) :
    ∃ (e : X ≃ₗ[k] Y) (h : ∀ a, e.toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ e.toLinearMap),
      i = FDRep.isoMk e h :=
  ⟨LinearEquiv.ofLinearMap i.hom.toLinearMap i.inv.toLinearMap
      (congrArg FDRep.Hom.toLinearMap i.inv_hom_id) (congrArg FDRep.Hom.toLinearMap i.hom_inv_id),
    i.hom.comm, Iso.ext rfl⟩

/-- Characterisation (`isoMk`): the associativity and unit isomorphisms of the monoidal
structure are built by `isoMk` from those of vector spaces, `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`,
`c ⊗ x ↦ c • x` and `x ⊗ c ↦ c • x`. -/
theorem constraints_eq_isoMk {k : Type u} {U : Type*} [Field k] [Ring U] [Bialgebra k U]
    (X Y Z : FDRep k U) :
    (∃ h, α_ X Y Z = FDRep.isoMk (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ (Y ⊗ Z))
        (TensorProduct.assoc k X Y Z) h) ∧
      (∃ h, λ_ X = FDRep.isoMk (X := 𝟙_ (FDRep k U) ⊗ X) (Y := X) (TensorProduct.lid k X) h) ∧
      ∃ h, ρ_ X = FDRep.isoMk (X := X ⊗ 𝟙_ (FDRep k U)) (Y := X) (TensorProduct.rid k X) h :=
  ⟨⟨(α_ X Y Z).hom.comm, Iso.ext rfl⟩, ⟨(λ_ X).hom.comm, Iso.ext rfl⟩,
    ⟨(ρ_ X).hom.comm, Iso.ext rfl⟩⟩

/-- Value (`isoMk`): on the sign representation the identity equivalence gives the identity
isomorphism, whose underlying map sends `1` to `1`. -/
theorem isoMk_refl_sign
    (h : ∀ a, (LinearEquiv.refl ℚ sign).toLinearMap ∘ₗ sign.ρ a =
      sign.ρ a ∘ₗ (LinearEquiv.refl ℚ sign).toLinearMap) :
    (FDRep.isoMk (LinearEquiv.refl ℚ sign) h).hom.toLinearMap (1 : ℚ) = (1 : ℚ) :=
  rfl

/-- Value (`isoMk`): on the sign representation multiplication by `2` gives an isomorphism that
sends `1` to `2` and whose inverse sends `1` to `1 / 2`. -/
theorem isoMk_two_sign
    (h : ∀ a, (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℚ) two_ne_zero) : sign ≃ₗ[ℚ] sign).toLinearMap
        ∘ₗ sign.ρ a = sign.ρ a ∘ₗ
      (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℚ) two_ne_zero) : sign ≃ₗ[ℚ] sign).toLinearMap) :
    (FDRep.isoMk (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℚ) two_ne_zero)) h :
        sign ≅ sign).hom.toLinearMap (1 : ℚ) = (2 : ℚ) :=
  (mul_one (2 : ℚ) : (2 : ℚ) * 1 = 2)

/-! ### `forget`: the underlying vector space -/

/-- Property (`forget`): the forgetful functor is faithful. -/
theorem forget_map_injective {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    (X Y : FDRep k U) :
    Function.Injective fun f : X ⟶ Y => (FDRep.forget k U).map f :=
  fun _ _ h => (FDRep.forget k U).map_injective h

/-- Non-example (`forget`): the forgetful functor is not full. The identity of `ℚ` is a linear
map from the underlying space of the sign representation to that of the unit, and it is the
image of no morphism. -/
theorem forget_not_full : ¬ (FDRep.forget ℚ Q2).Full := by
  intro hfull
  obtain ⟨g, hg⟩ := (FDRep.forget ℚ Q2).map_surjective (X := sign)
    (Y := (FDRep.trivial ℚ : FDRep ℚ Q2)) (ModuleCat.ofHom LinearMap.id)
  have h0 : g.toLinearMap = 0 := by
    have : g.toLinearMap ∈ FDRep.intertwiners sign (FDRep.trivial ℚ : FDRep ℚ Q2) := g.comm
    rwa [intertwiners_sign_trivial, Submodule.mem_bot] at this
  have h1 : g.toLinearMap = LinearMap.id := congrArg ModuleCat.Hom.hom hg
  rw [h0] at h1
  have h2 : (0 : ℚ) = 1 := LinearMap.congr_fun h1 (1 : ℚ)
  exact zero_ne_one h2

/-- Value (`forget`): the forgetful functor keeps the dimension. -/
theorem finrank_forget_obj {k : Type u} {U : Type*} [Field k] [Ring U] [Algebra k U]
    (X : FDRep k U) : Module.finrank k ((FDRep.forget k U).obj X) = Module.finrank k X :=
  rfl

/-- Characterisation (`forget`): the forgetful functor sends `⊗` and the unit object to the
tensor product and the unit object of vector spaces, and the tensor product of morphisms to
the tensor product of linear maps. -/
theorem forget_tensor {k : Type u} {U : Type*} [Field k] [Ring U] [Bialgebra k U]
    {X X' Y Y' : FDRep k U} (f : X ⟶ X') (g : Y ⟶ Y') :
    (FDRep.forget k U).obj (X ⊗ Y) = (FDRep.forget k U).obj X ⊗ (FDRep.forget k U).obj Y ∧
      (FDRep.forget k U).obj (𝟙_ (FDRep k U)) = 𝟙_ (ModuleCat k) ∧
      (FDRep.forget k U).map (f ⊗ₘ g) = (FDRep.forget k U).map f ⊗ₘ (FDRep.forget k U).map g :=
  ⟨rfl, rfl, rfl⟩

/-- Characterisation (`forget`): the forgetful functor sends the associativity and unit
isomorphisms of representations to those of vector spaces. -/
theorem forget_map_constraints {k : Type u} {U : Type*} [Field k] [Ring U] [Bialgebra k U]
    (X Y Z : FDRep k U) :
    (FDRep.forget k U).map (α_ X Y Z).hom =
        (α_ ((FDRep.forget k U).obj X) ((FDRep.forget k U).obj Y)
          ((FDRep.forget k U).obj Z)).hom ∧
      (FDRep.forget k U).map (λ_ X).hom = (λ_ ((FDRep.forget k U).obj X)).hom ∧
      (FDRep.forget k U).map (ρ_ X).hom = (ρ_ ((FDRep.forget k U).obj X)).hom :=
  ⟨ModuleCat.hom_ext <| TensorProduct.ext_threefold fun _ _ _ => rfl,
    ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl,
    ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl⟩

end HopfAlgebra.MonoidalSanity
