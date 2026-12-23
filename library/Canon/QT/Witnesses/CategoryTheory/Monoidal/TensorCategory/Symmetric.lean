import Canon.CategoryTheory.Monoidal.TensorCategory.Symmetric
import Canon.CategoryTheory.Monoidal.TensorCategory.Symmetric.Sanity
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj TensorProduct

namespace QT.Witnesses.CategoryTheory.Monoidal.TensorCategory.Symmetric

section Hopf

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- The algebra structure of `A` as a monoid object of `ModuleCat R`. -/
instance monObj : MonObj (ModuleCat.of R A) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of R A)

/-- The coalgebra structure of `A` as a comonoid object of `ModuleCat R`. -/
instance comonObj : ComonObj (ModuleCat.of R A) where
  counit := ModuleCat.ofHom Coalgebra.counit
  comul := ModuleCat.ofHom Coalgebra.comul
  counit_comul := ModuleCat.hom_ext <| by simpa using! Coalgebra.rTensor_counit_comp_comul
  comul_counit := ModuleCat.hom_ext <| by simpa using! Coalgebra.lTensor_counit_comp_comul
  comul_assoc := ModuleCat.hom_ext Coalgebra.coassoc.symm

/-- `(m ⊗ m) ∘ (1 ⊗ τ ⊗ 1)` is the multiplication of the algebra `A ⊗ A`. -/
theorem map_mul'_tensorTensorTensorComm (x y : A ⊗[R] A) :
    TensorProduct.map (LinearMap.mul' R A) (LinearMap.mul' R A)
      (TensorProduct.tensorTensorTensorComm R A A A A (x ⊗ₜ y)) = x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [TensorProduct.add_tmul, add_mul, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [TensorProduct.tmul_add, mul_add, hy, hy']
    | tmul c d => simp

/-- A bialgebra is a bimonoid object of `ModuleCat R`. -/
instance bimonObj : BimonObj (ModuleCat.of R A) where
  mul_comul := by
    rw [ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    change Coalgebra.comul (a * b) = TensorProduct.map (LinearMap.mul' R A) (LinearMap.mul' R A)
      (TensorProduct.tensorTensorTensorComm R A A A A
        (Coalgebra.comul a ⊗ₜ Coalgebra.comul b))
    rw [map_mul'_tensorTensorTensorComm, Bialgebra.comul_mul]
  one_comul := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Coalgebra.comul (algebraMap R A 1) = algebraMap R A 1 ⊗ₜ algebraMap R A 1
    simp [Algebra.TensorProduct.one_def]
  mul_counit := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    change Coalgebra.counit (a * b) = Coalgebra.counit (R := R) a * Coalgebra.counit b
    exact Bialgebra.counit_mul a b
  one_counit := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Coalgebra.counit (algebraMap R A 1) = (1 : R)
    simp

/-- A Hopf algebra is a Hopf object of `ModuleCat R`. -/
instance hopfObj : HopfObj (ModuleCat.of R A) where
  antipode := ModuleCat.ofHom (HopfAlgebra.antipode R)
  antipode_left := ModuleCat.hom_ext HopfAlgebra.mul_antipode_rTensor_comul
  antipode_right := ModuleCat.hom_ext HopfAlgebra.mul_antipode_lTensor_comul

/-- A commutative algebra is a commutative monoid object of `ModuleCat R`. -/
instance isCommMonObj : IsCommMonObj (ModuleCat.of R A) where
  mul_comm := ModuleCat.hom_ext (TensorProduct.ext' fun a b => mul_comm b a)

end Hopf

section MultiplicativeGroup

open LaurentPolynomial

/-- The multiplicative group `𝔾_m` over `ℚ` as an affine group scheme in `Vec`:
`O(𝔾_m) = ℚ[T, T⁻¹]` with `Δ T = T ⊗ T`, `ε T = 1`, `S T = T⁻¹`. -/
def multiplicativeGroup : InternalAffineGroupScheme (ModuleCat.{0} ℚ) where
  X := ModuleCat.of ℚ ℚ[T;T⁻¹]

/-- The coaction `r ↦ r ⊗ T` of the weight-one character of `𝔾_m`. -/
def weightOneCoaction : ℚ →ₗ[ℚ] ℚ ⊗[ℚ] ℚ[T;T⁻¹] :=
  (TensorProduct.mk ℚ ℚ ℚ[T;T⁻¹]).flip (T 1)

/-- The weight-one character `ℚ(1)` of `𝔾_m` (the defining representation of
`GL₁ = 𝔾_m`), `ρ(r) = r ⊗ T`, an object of `Rep(𝔾_m)`. -/
def weightOneCharacter : multiplicativeGroup.Comod where
  X := ModuleCat.of ℚ ℚ
  coact := ModuleCat.ofHom weightOneCoaction
  counit := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : ℚ) ⊗ₜ[ℚ] Coalgebra.counit (R := ℚ) (T 1 : ℚ[T;T⁻¹]) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)
    rw [counit_T]
  coassoc := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : ℚ) ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) (T 1 : ℚ[T;T⁻¹]) =
      (1 : ℚ) ⊗ₜ[ℚ] ((T 1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹]))
    rw [comul_T]

/-- The regular representation of `𝔾_m`: `ℚ[T, T⁻¹]` coacting on itself by `Δ`. -/
def regular : multiplicativeGroup.Comod where
  X := multiplicativeGroup.X
  coact := Δ[multiplicativeGroup.X]
  counit := ComonObj.comul_counit _
  coassoc := ComonObj.comul_assoc _

/-- The embedding `ℚ(1) → ℚ[T, T⁻¹]`, `r ↦ r T`, of the weight-one character into the
regular representation of `𝔾_m`, a morphism of `Rep(𝔾_m)`. -/
def weightOneToRegular : InternalAffineGroupScheme.Comod.Hom weightOneCharacter regular where
  hom := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ℚ[T;T⁻¹] (T 1))
  comm := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Coalgebra.comul (R := ℚ) ((1 : ℚ) • (T 1 : ℚ[T;T⁻¹])) =
      ((1 : ℚ) • (T 1 : ℚ[T;T⁻¹])) ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹])
    rw [one_smul, comul_T]

end MultiplicativeGroup

section GeneralLinear

open LaurentPolynomial
open scoped ModuleCat.MonModuleEquivalenceAlgebra

/-- `O(𝔾_m) = ℚ[T, T⁻¹]` as a commutative algebra in `Vec`. -/
abbrev laurentAlgebra : CommMon (ModuleCat.{0} ℚ) := ⟨ModuleCat.of ℚ ℚ[T;T⁻¹]⟩

/-- The object `𝟙* ⊗ 𝟙 = ℚ ⊗ ℚ` carrying the entries of a `1 × 1` matrix. -/
abbrev unitPair : ModuleCat.{0} ℚ := (𝟙_ (ModuleCat.{0} ℚ))ᘁ ⊗ 𝟙_ (ModuleCat.{0} ℚ)

/-- The element `1 ⊗ 1` of `𝟙* ⊗ 𝟙 = ℚ ⊗ ℚ`. -/
def oneTmulOne : unitPair :=
  (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)

/-- A morphism out of `𝟙* ⊗ 𝟙` is determined by its value at `1 ⊗ 1`. -/
theorem hom_ext_unit {M : ModuleCat.{0} ℚ}
    {f g : (𝟙_ (ModuleCat.{0} ℚ))ᘁ ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ M}
    (h : f.hom oneTmulOne = g.hom oneTmulOne) : f = g :=
  ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext_ring h)))

/-- The entry `𝟙* ⊗ 𝟙 → ℚ[T, T⁻¹]`, `r ⊗ s ↦ rs p`. -/
def entry (p : ℚ[T;T⁻¹]) : (𝟙_ (ModuleCat.{0} ℚ))ᘁ ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ laurentAlgebra.X :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ℚ[T;T⁻¹] p ∘ₗ LinearMap.mul' ℚ ℚ)

theorem entry_apply (p : ℚ[T;T⁻¹]) : (entry p).hom oneTmulOne = p := by
  change ((1 : ℚ) * 1) • p = p
  rw [mul_one, one_smul]

/-- The relations of `GL(𝟙)` on `x, y` say `xy = 1` in the ring `B`. -/
theorem glRel_unit_iff (B : CommMon (ModuleCat.{0} ℚ))
    (x y : (𝟙_ (ModuleCat.{0} ℚ))ᘁ ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ B.X) :
    glRel (𝟙_ (ModuleCat.{0} ℚ)) B x y ↔ x.hom oneTmulOne * y.hom oneTmulOne = 1 := by
  have hone : (ε_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))ᘁ ≫ η[B.X]).hom oneTmulOne =
      (1 : B.X) := by
    change η[B.X].hom ((1 : ℚ) • (1 : ℚ)) = η[B.X].hom 1
    rw [one_smul]
  constructor
  · rintro ⟨h, -⟩
    rw [← hone]
    exact congrArg (fun f => f.hom oneTmulOne) h
  · intro h
    refine ⟨hom_ext_unit ?_, hom_ext_unit ?_⟩ <;> rw [hone] <;> exact h

/-- The algebra map `ℚ[T, T⁻¹] → B`, `T ↦ u`. -/
def laurentLift (B : CommMon (ModuleCat.{0} ℚ)) (u : (B.X : Type)ˣ) : ℚ[T;T⁻¹] →ₐ[ℚ] B.X :=
  AddMonoidAlgebra.lift ℚ B.X ℤ ((Units.coeHom B.X).comp (zpowersHom (B.X : Type)ˣ u))

theorem laurentLift_T (B : CommMon (ModuleCat.{0} ℚ)) (u : (B.X : Type)ˣ) (n : ℤ) :
    laurentLift B u (T n) = ((u ^ n : (B.X : Type)ˣ) : B.X) := by
  rw [laurentLift, T, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- An algebra map out of `ℚ[T, T⁻¹]` is determined by the image of `T`. -/
theorem laurent_algHom_ext {A : Type} [Semiring A] [Algebra ℚ A] {f g : ℚ[T;T⁻¹] →ₐ[ℚ] A}
    (h : f (T 1) = g (T 1)) : f = g :=
  (AddMonoidAlgebra.lift ℚ A ℤ).symm.injective (MonoidHom.ext_mint h)

/-- An algebra map `ℚ[T, T⁻¹] → B` as a morphism of commutative algebras in `Vec`. -/
def homOfAlgHom (B : CommMon (ModuleCat.{0} ℚ)) (f : ℚ[T;T⁻¹] →ₐ[ℚ] B.X) :
    laurentAlgebra ⟶ B :=
  CommMon.homMk (Mon.Hom.mk' (ModuleCat.ofHom f.toLinearMap)
    (ModuleCat.hom_ext (LinearMap.ext_ring (by
      change f (algebraMap ℚ ℚ[T;T⁻¹] 1) = η[B.X].hom 1
      rw [map_one, map_one]
      rfl)))
    (ModuleCat.hom_ext (TensorProduct.ext' fun p q => map_mul f p q)))

/-- A morphism of commutative algebras `ℚ[T, T⁻¹] → B` in `Vec` as an algebra map. -/
def algHomOfHom (B : CommMon (ModuleCat.{0} ℚ)) (g : laurentAlgebra ⟶ B) :
    ℚ[T;T⁻¹] →ₐ[ℚ] B.X :=
  AlgHom.ofLinearMap g.hom.hom.hom
    (by
      have h := congrArg (fun f => f.hom (1 : ℚ)) (IsMonHom.one_hom g.hom.hom)
      change g.hom.hom.hom (algebraMap ℚ ℚ[T;T⁻¹] 1) = η[B.X].hom 1 at h
      rw [map_one] at h
      exact h)
    (fun p q => congrArg (fun f => f.hom (p ⊗ₜ[ℚ] q)) (IsMonHom.mul_hom g.hom.hom))

end GeneralLinear

section Vec

open Limits

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type u) [Field k]

/-- `Vec_k` is rigid: right duals, and left duals through the braiding. -/
instance fgModuleCatRigid : RigidCategory (FGModuleCat.{u} k) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k}

/-- `Hom(𝟙, W) ≃ W` in `Vec`, `f ↦ f 1`. -/
def homUnitEquiv (W : FGModuleCat.{u} k) : (𝟙_ (FGModuleCat.{u} k) ⟶ W) ≃ₗ[k] W where
  toFun f := f.hom.hom 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton k W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _))
  right_inv w := one_smul k w

/-- `Hom(X, ⨁ S) ≃ Π i, Hom(X, S i)` as `k`-modules. -/
def homBiproductEquiv {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [HasFiniteBiproducts C] {n : ℕ} (X : C) (S : Fin n → C) :
    (X ⟶ ⨁ S) ≃ₗ[k] ((i : Fin n) → (X ⟶ S i)) where
  toFun g i := g ≫ biproduct.π S i
  map_add' f g := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext i; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun i => by simp only [biproduct.lift_π]
  right_inv h := by funext i; simp only [biproduct.lift_π]

/-- A monomorphism of `Vec` is injective. -/
theorem injective_of_mono {X Y : FGModuleCat.{u} k} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  let ι : FGModuleCat.of k (LinearMap.ker f.hom.hom) ⟶ Y :=
    FGModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype
  have h : ι ≫ f = 0 ≫ f := by
    ext z
    simp only [ι, Limits.zero_comp]
    exact z.2
  exact congrArg (fun g => g.hom.hom ⟨y, hy⟩) ((cancel_mono f).1 h)

/-- The unit `k` of `Vec` is simple. -/
instance simple_unit : Simple (𝟙_ (FGModuleCat.{u} k)) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h
      subst h
      have h1 := IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ (FGModuleCat.{u} k))
      rw [Limits.comp_zero] at h1
      exact one_ne_zero (α := k) (congrArg (fun g => g.hom.hom (1 : k)) h1.symm)
    · intro hf
      have hs : Function.Surjective f.hom.hom := by
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra! h
          exact hf (by ext y; exact h y)
        intro c
        refine ⟨(f.hom.hom y)⁻¹ • c • y, ?_⟩
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm c, ← mul_assoc,
          inv_mul_cancel₀ hy, one_mul]
      let e := LinearEquiv.ofBijective f.hom.hom ⟨injective_of_mono f, hs⟩
      exact (e.toFGModuleCatIso).isIso_hom

/-- Every simple object of `Vec` is isomorphic to the unit `k`. -/
theorem nonempty_iso_unit_of_simple (X : FGModuleCat.{u} k) [Simple X] :
    Nonempty (X ≅ 𝟙_ (FGModuleCat.{u} k)) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  let f : 𝟙_ (FGModuleCat.{u} k) ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton k X x)
  have : Mono f := ⟨fun g h hgh => by
    ext y
    exact smul_left_injective k hx (congrArg (fun u => u.hom.hom y) hgh)⟩
  have hf : f ≠ 0 := fun h =>
    hx ((one_smul k x).symm.trans (congrArg (fun u => u.hom.hom (1 : k)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- `End(𝟙) ≃ k` in `Vec`. -/
def endUnitEquiv : (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) ≃ₗ[k] k :=
  homUnitEquiv (𝟙_ (FGModuleCat.{u} k))

/-- `dim ⨁_{i < n} k = n` in `Vec`. -/
theorem finrank_biproduct_unit (n : ℕ) :
    Module.finrank k (⨁ fun _ : Fin n => 𝟙_ (FGModuleCat.{u} k) : FGModuleCat.{u} k) = n := by
  rw [← (homUnitEquiv _).finrank_eq, (homBiproductEquiv (k := k) _ _).finrank_eq,
    (LinearEquiv.piCongrRight fun _ => endUnitEquiv).finrank_eq,
    Module.finrank_fin_fun]

/-- `Vec_k` is a fusion category, with the single simple object `k`. -/
theorem isFusionCategory_vec : IsFusionCategory k (FGModuleCat.{u} k) where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple X := by
    refine ⟨Module.finrank k X, fun _ => 𝟙_ _, fun _ => inferInstance, ⟨?_⟩⟩
    exact (LinearEquiv.ofFinrankEq X _
      (finrank_biproduct_unit (Module.finrank k X)).symm).toFGModuleCatIso
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun X _ => ⟨0, nonempty_iso_unit_of_simple X⟩⟩
  finrank_end_tensorUnit :=
    endUnitEquiv.finrank_eq.trans (Module.finrank_self k)

/-- `Vec_ℚ = Rep(1)`, finite-dimensional `ℚ`-vector spaces with the symmetric braiding
`v ⊗ w ↦ w ⊗ v`, is a positive symmetric fusion category: `dim V = dim_ℚ V ∈ ℕ`. -/
theorem isPositiveSymmetricFusion_vec : IsPositiveSymmetricFusion ℚ (FGModuleCat.{0} ℚ) where
  toIsFusionCategory := isFusionCategory_vec
  hasNatDims := _root_.CategoryTheory.SymmetricTensorSanity.hasNatDims_fgModuleCat ℚ

end Vec

section RepZModTwo

open Limits Module

attribute [local instance] Abelian.hasFiniteBiproducts

/-- `(⨁ S) ⊞ (⨁ T) ≅ ⨁ (S ⊔ T)`. -/
def biprodBiproductSumIso {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] {ι κ : Type} [Finite ι] [Finite κ] (S : ι → C) (T : κ → C) :
    (⨁ S) ⊞ (⨁ T) ≅ ⨁ Sum.elim S T where
  hom := biprod.desc (biproduct.desc (f := S) fun i => biproduct.ι (Sum.elim S T) (Sum.inl i))
    (biproduct.desc (f := T) fun j => biproduct.ι (Sum.elim S T) (Sum.inr j))
  inv := biproduct.desc fun
    | .inl i => biproduct.ι S i ≫ biprod.inl
    | .inr j => biproduct.ι T j ≫ biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext' <;> refine biproduct.hom_ext' _ _ fun i => ?_ <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.comp_id] <;>
      erw [biproduct.ι_desc_assoc, biproduct.ι_desc] <;> rfl
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rcases i with i | i <;> erw [biproduct.ι_desc_assoc, Category.comp_id]
    · change (biproduct.ι S i ≫ biprod.inl) ≫ _ = _
      rw [Category.assoc, biprod.inl_desc]
      exact biproduct.ι_desc _ _
    · change (biproduct.ι T i ≫ biprod.inr) ≫ _ = _
      rw [Category.assoc, biprod.inr_desc]
      exact biproduct.ι_desc _ _

variable {G : Type} [Group G]

/-- Isomorphic representations have the same dimension. -/
theorem fdRep_finrank_eq_of_iso {X Y : FDRep ℚ G} (e : X ≅ Y) :
    finrank ℚ X = finrank ℚ Y :=
  (FDRep.isoToLinearEquiv e).finrank_eq

/-- `dim (Y ⊞ Z) = dim Y + dim Z` in `Rep_ℚ(G)`. -/
theorem fdRep_finrank_biprod (Y Z : FDRep ℚ G) :
    finrank ℚ (Y ⊞ Z : FDRep ℚ G) = finrank ℚ Y + finrank ℚ Z := by
  let F := forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)
  have := preservesBinaryBiproducts_of_preservesBiproducts (Action.forget (FGModuleCat ℚ) G)
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  let e := F.mapIso ((Action.forget (FGModuleCat ℚ) G).mapBiprod Y Z) ≪≫ F.mapBiprod _ _ ≪≫
    ModuleCat.biprodIsoProd _ _
  have h : finrank ℚ (Y ⊞ Z : FDRep ℚ G) = finrank ℚ (Y × Z) := e.toLinearEquiv.finrank_eq
  rw [h, Module.finrank_prod]

/-- A representation of dimension `0` is a zero object. -/
theorem fdRep_isZero_of_finrank_eq_zero {X : FDRep ℚ G} (h : finrank ℚ X = 0) : IsZero X := by
  have : Subsingleton X := Module.finrank_zero_iff.1 h
  rw [IsZero.iff_id_eq_zero]
  ext x
  exact Subsingleton.elim _ _

/-- The source of a nonzero morphism has positive dimension. -/
theorem fdRep_finrank_pos_of_ne_zero {X Y : FDRep ℚ G} (f : Y ⟶ X) (hf : f ≠ 0) :
    0 < finrank ℚ Y := by
  refine Nat.pos_of_ne_zero fun h => hf ?_
  exact (fdRep_isZero_of_finrank_eq_zero h).eq_of_src _ _

/-- A monomorphism of `Rep_ℚ(G)` is injective. -/
theorem fdRep_injective_of_mono {X Y : FDRep ℚ G} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom.hom :=
  injective_of_mono ((Action.forget (FGModuleCat ℚ) G).map f)

/-- A monomorphism which is not an isomorphism lowers the dimension. -/
theorem fdRep_finrank_lt_of_mono {X Y : FDRep ℚ G} (f : Y ⟶ X) [Mono f] (hf : ¬ IsIso f) :
    finrank ℚ Y < finrank ℚ X := by
  have hi := fdRep_injective_of_mono f
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi) fun h => hf ?_
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hi
  let e := LinearEquiv.ofBijective f.hom.hom.hom ⟨hi, hs⟩
  have : IsIso f.hom := e.toFGModuleCatIso.isIso_hom
  exact Action.isIso_hom_mk f.hom f.comm

/-- `End(𝟙) = ℚ` in `Rep_ℚ(G)`. -/
theorem fdRep_finrank_end_unit : finrank ℚ (𝟙_ (FDRep ℚ G) ⟶ 𝟙_ (FDRep ℚ G)) = 1 := by
  apply le_antisymm
  · refine (LinearMap.finrank_le_finrank_of_injective
      (f := (forget₂ (FDRep ℚ G) (FGModuleCat ℚ)).mapLinearMap ℚ)
      (Functor.map_injective (forget₂ (FDRep ℚ G) (FGModuleCat ℚ)))).trans ?_
    exact ((endUnitEquiv (k := ℚ)).finrank_eq.trans (Module.finrank_self ℚ)).le
  · refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 _, fun h => ?_⟩
    exact one_ne_zero (α := ℚ) (congrArg (fun f => f.hom.hom.hom (1 : ℚ)) h)

variable [Finite G]

/-- The order of a finite group is invertible in `ℚ`. -/
instance neZero_card : NeZero (Nat.card G : ℚ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩

/-- Helper (Maschke): every object of `Rep_ℚ(G)`, `G` finite, is a finite biproduct of simple
objects, by induction on the dimension (every monomorphism splits, all objects being
injective). -/
theorem fdRep_exists_iso_biproduct_simple (n : ℕ) : ∀ X : FDRep ℚ G, finrank ℚ X = n →
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → FDRep ℚ G),
      (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX
  by_cases hz : IsZero X
  · refine ⟨Empty, inferInstance, (Empty.elim : Empty → FDRep ℚ G), fun i => i.elim, ⟨hz.iso ?_⟩⟩
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun i => i.elim
  by_cases hs : Nonempty (Simple X)
  · exact ⟨Unit, inferInstance, fun _ => X, fun _ => hs.some,
      ⟨(biproductUniqueIso (fun _ : Unit => X)).symm⟩⟩
  obtain ⟨Y, f, _, hf⟩ : ∃ (Y : FDRep ℚ G) (f : Y ⟶ X) (_ : Mono f), ¬ (IsIso f ↔ f ≠ 0) := by
    by_contra! h
    exact hs ⟨⟨@fun Y f hm => h Y f hm⟩⟩
  have hf0 : f ≠ 0 ∧ ¬ IsIso f := by
    by_cases hi : IsIso f
    · refine absurd ?_ hz
      have h0 : f = 0 := by by_contra h; exact hf ⟨fun _ => h, fun _ => hi⟩
      subst h0
      rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : Y ⟶ X), Limits.comp_zero]
    · exact ⟨fun h => hf ⟨fun h' => absurd h' hi, fun h' => absurd h h'⟩, hi⟩
  have : IsSplitMono f := IsSplitMono.mk' ⟨Injective.factorThru (𝟙 Y) f,
    Injective.comp_factorThru _ _⟩
  let e : X ≅ Y ⊞ cokernel f :=
    biprod.uniqueUpToIso _ _ (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel f))
  have hsum := (fdRep_finrank_eq_of_iso e).trans (fdRep_finrank_biprod _ _)
  have hY := fdRep_finrank_lt_of_mono f hf0.2
  have hY0 := fdRep_finrank_pos_of_ne_zero f hf0.1
  obtain ⟨ι, _, S, hS, ⟨eY⟩⟩ := ih _ (hX ▸ hY) Y rfl
  have hZ : finrank ℚ (cokernel f).V < n := by omega
  obtain ⟨κ, _, T, hT, ⟨eZ⟩⟩ := ih _ hZ (cokernel f) rfl
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim S T, fun | .inl i => hS i | .inr j => hT j,
    ⟨e ≪≫ biprod.mapIso eY eZ ≪≫ biprodBiproductSumIso S T⟩⟩

/-- The decomposition into simples, indexed by `Fin n`. -/
theorem fdRep_exists_iso_biproduct_simple_fin (X : FDRep ℚ G) :
    ∃ (n : ℕ) (S : Fin n → FDRep ℚ G), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  obtain ⟨ι, _, S, hS, ⟨e⟩⟩ := fdRep_exists_iso_biproduct_simple _ X rfl
  let eι := Fintype.equivFin ι
  exact ⟨Fintype.card ι, S ∘ eι.symm, fun i => hS _,
    ⟨e ≪≫ biproduct.whiskerEquiv eι fun i => eqToIso (congrArg S (eι.symm_apply_apply i))⟩⟩

end RepZModTwo

section RepZModTwo'

open Limits Module Multiplicative

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Every element of `ℤ/2` is `1` or the generator. -/
theorem zmodTwo_cases (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = ofAdd 1 := by
  obtain ⟨b, rfl⟩ : ∃ b : ZMod 2, ofAdd b = a := ⟨toAdd a, rfl⟩
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmodTwo_gen_ne_one : (ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide

theorem zmodTwo_gen_mul_gen : (ofAdd 1 : Multiplicative (ZMod 2)) * ofAdd 1 = 1 := by decide

/-- The sign representation of `ℤ/2` on `ℚ`: the generator acts by `-1`. -/
def signRep : Representation ℚ (Multiplicative (ZMod 2)) ℚ where
  toFun a := if a = 1 then LinearMap.id else -LinearMap.id
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
      ext <;> simp [zmodTwo_gen_mul_gen]

/-- The trivial representation `ℚ` of `ℤ/2`. -/
abbrev trivialRepZModTwo : FDRep ℚ (Multiplicative (ZMod 2)) :=
  FDRep.of (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ)

/-- The sign representation `ℚ_-` of `ℤ/2`. -/
abbrev signRepZModTwo : FDRep ℚ (Multiplicative (ZMod 2)) := FDRep.of signRep

/-- The morphism `ℚ_χ → X`, `c ↦ c w`, for a vector `w` on which `ℤ/2` acts by `χ`. -/
def lineHom (χ : Representation ℚ (Multiplicative (ZMod 2)) ℚ)
    (X : FDRep ℚ (Multiplicative (ZMod 2))) (w : X) (hw : ∀ a c, X.ρ a (c • w) = χ a c • w) :
    FDRep.of χ ⟶ X where
  hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X w)
  comm a := FGModuleCat.hom_ext (LinearMap.ext fun c => (hw a c).symm)

/-- A line `ℚ_χ → X` through a nonzero vector of a simple `X` is an isomorphism. -/
theorem nonempty_iso_of_simple (χ : Representation ℚ (Multiplicative (ZMod 2)) ℚ)
    (X : FDRep ℚ (Multiplicative (ZMod 2))) [Simple X] (w : X) (h0 : w ≠ 0)
    (hw : ∀ a c, X.ρ a (c • w) = χ a c • w) : Nonempty (X ≅ FDRep.of χ) := by
  let f := lineHom χ X w hw
  have : Mono f := ⟨fun u v huv => by
    ext y
    exact smul_left_injective ℚ h0 (congrArg (fun t => t.hom.hom.hom y) huv)⟩
  have hf : f ≠ 0 := fun h =>
    h0 ((one_smul ℚ w).symm.trans (congrArg (fun t => t.hom.hom.hom (1 : ℚ)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- Every simple object of `Rep_ℚ(ℤ/2)` is the trivial or the sign line. -/
theorem zmodTwo_iso_of_simple (X : FDRep ℚ (Multiplicative (ZMod 2))) [Simple X] :
    Nonempty (X ≅ trivialRepZModTwo) ∨ Nonempty (X ≅ signRepZModTwo) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  have hgg (v : X) : X.ρ (ofAdd 1) (X.ρ (ofAdd 1) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, zmodTwo_gen_mul_gen, map_one, Module.End.one_apply]
  by_cases hp : x + X.ρ (ofAdd 1) x = 0
  · right
    refine nonempty_iso_of_simple signRep X (x - X.ρ (ofAdd 1) x) (fun h => hx ?_) ?_
    · have h2 : (2 : ℚ) • x = (x + X.ρ (ofAdd 1) x) + (x - X.ρ (ofAdd 1) x) := by module
      rw [hp, h, add_zero] at h2
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    · intro a c
      rcases zmodTwo_cases a with rfl | rfl
      · simp [signRep]
      · simp only [signRep, MonoidHom.coe_mk, OneHom.coe_mk, if_neg zmodTwo_gen_ne_one,
          LinearMap.neg_apply, LinearMap.id_apply, map_smul, map_sub, hgg, neg_smul]
        module
  · left
    refine nonempty_iso_of_simple _ X (x + X.ρ (ofAdd 1) x) hp ?_
    intro a c
    rcases zmodTwo_cases a with rfl | rfl
    · simp
    · simp only [Representation.trivial, MonoidHom.one_apply, Module.End.one_apply, map_smul,
        map_add, hgg]
      module

/-- `Rep_ℚ(ℤ/2)` is a fusion category, with simple objects the trivial and sign lines
(Maschke: every object is a finite biproduct of simples). -/
theorem isFusionCategory_repZModTwo : IsFusionCategory ℚ (FDRep ℚ (Multiplicative (ZMod 2))) where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple := fdRep_exists_iso_biproduct_simple_fin
  exists_simple_representatives := by
    refine ⟨2, ![trivialRepZModTwo, signRepZModTwo], fun X _ => ?_⟩
    rcases zmodTwo_iso_of_simple X with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  finrank_end_tensorUnit := fdRep_finrank_end_unit

/-- `Rep_ℚ(ℤ/2)`, finite-dimensional rational representations of the group of order two
with the symmetric braiding `v ⊗ w ↦ w ⊗ v`, is a positive symmetric fusion category (EGNO §9.9:
`Rep(G)` of a finite group is positive, `dim V = dim_ℚ V ∈ ℕ`). Two simple objects, the trivial
and the sign line. -/
theorem isPositiveFusion_repZModTwo :
    IsPositiveSymmetricFusion ℚ (FDRep ℚ (Multiplicative (ZMod 2))) where
  toIsFusionCategory := isFusionCategory_repZModTwo
  hasNatDims := _root_.CategoryTheory.SymmetricTensorSanity.hasNatDims_fdRep_zmodTwo

end RepZModTwo'

end QT.Witnesses.CategoryTheory.Monoidal.TensorCategory.Symmetric
