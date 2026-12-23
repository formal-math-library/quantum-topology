import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

noncomputable section

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalRightAction

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel

variable {G : Type} [Group G]

/-- The forgetful functor `Rep ℚ G ⥤ Mod_ℚ` is monoidal (the tensorator is the identity). -/
def forgetCoreMonoidal : (forget₂ (Rep.{0} ℚ G) (ModuleCat.{0} ℚ)).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := by
    ext1; exact TensorProduct.ext' fun _ _ => rfl
  μIso_hom_natural_right _ _ := by
    ext1; exact TensorProduct.ext' fun _ _ => rfl
  associativity _ _ _ := by
    ext1; exact TensorProduct.ext_threefold fun _ _ _ => rfl
  left_unitality _ := by
    ext1; exact TensorProduct.ext' fun _ _ => rfl
  right_unitality _ := by
    ext1; exact TensorProduct.ext' fun _ _ => rfl

instance : (forget₂ (Rep.{0} ℚ G) (ModuleCat.{0} ℚ)).Monoidal :=
  forgetCoreMonoidal.toMonoidal

variable {X : Type} (π : X → G)

/-- The linear map `ℚ[X] → ℚ[X] ⊗ V`, `e_x ↦ e_x ⊗ π(x)·v`. -/
def eigenLin (V : Rep.{0} ℚ G) (v : V) :
    MonoidAlgebra ℚ X →ₗ[ℚ] TensorProduct ℚ (MonoidAlgebra ℚ X) V :=
  Finsupp.linearCombination ℚ (fun x => MonoidAlgebra.single x (1 : ℚ) ⊗ₜ V.ρ (π x) v) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem eigenLin_single (V : Rep.{0} ℚ G) (v : V) (x : X) (r : ℚ) :
    eigenLin π V v (MonoidAlgebra.single x r) = MonoidAlgebra.single x r ⊗ₜ V.ρ (π x) v := by
  simp [eigenLin, TensorProduct.smul_tmul']

variable [MulAction G X] {π} (hπ : ∀ (g : G) (x : X), π (g • x) = g * π x)

/-- `α_V(v) : ℚ[X] ⟶ ℚ[X] ⊗ V` as a morphism of representations. -/
def eigenHom (V : Rep.{0} ℚ G) (v : (forget₂ (Rep.{0} ℚ G) (ModuleCat.{0} ℚ)).obj V) :
    Rep.ofMulAction ℚ G X ⟶ Rep.ofMulAction ℚ G X ⊙ᵣ V :=
  ConcreteCategory.ofHom (C := Rep.{0} ℚ G) ⟨eigenLin π V v, fun g => by
    ext x
    simp [eigenLin_single, Representation.tprod_apply, hπ, map_mul]⟩

@[simp]
theorem eigenHom_apply (V : Rep.{0} ℚ G) (v : (forget₂ (Rep.{0} ℚ G) (ModuleCat.{0} ℚ)).obj V)
    (x : X) (r : ℚ) :
    (eigenHom hπ V v).hom (MonoidAlgebra.single x r) =
      MonoidAlgebra.single x r ⊗ₜ V.ρ (π x) v :=
  eigenLin_single π V v x r

/-- The Hecke eigen-object `ℚ[X]` for `Rep ℚ G` acting on itself, `ω` the fibre functor. -/
def freeEigen : HeckeEigenObject ℚ ℚ (forget₂ (Rep.{0} ℚ G) (ModuleCat.{0} ℚ)) (Rep.{0} ℚ G) where
  obj := Rep.ofMulAction ℚ G X
  zAction := Algebra.ofId ℚ _
  eigen V v := eigenHom hπ V v
  eigen_add V v v' := by
    ext x
    change eigenLin π V (v + v') (MonoidAlgebra.single x 1) =
      eigenLin π V v (MonoidAlgebra.single x 1) + eigenLin π V v' (MonoidAlgebra.single x 1)
    simp only [eigenLin_single, map_add, TensorProduct.tmul_add]
  eigen_smul V z v := by
    rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, End.one_def, Linear.smul_comp,
      Category.id_comp]
    ext x
    change eigenLin π V (z • v) (MonoidAlgebra.single x 1) =
      z • eigenLin π V v (MonoidAlgebra.single x 1)
    rw [eigenLin_single, eigenLin_single, map_smul, TensorProduct.tmul_smul]
  eigen_natural {U V} f u := by
    ext x
    change eigenLin π V (f.hom u) (MonoidAlgebra.single x 1) =
      LinearMap.lTensor _ f.hom.toLinearMap (eigenLin π U u (MonoidAlgebra.single x 1))
    rw [eigenLin_single, eigenLin_single, LinearMap.lTensor_tmul]
    exact congrArg (MonoidAlgebra.single x 1 ⊗ₜ[ℚ] ·) (Rep.hom_comm_apply f (π x) u).symm
  eigen_tensor U V u v := by
    ext x
    change eigenLin π (U ⊗ V) (u ⊗ₜ v) (MonoidAlgebra.single x 1) =
      TensorProduct.assoc ℚ _ _ _
        (LinearMap.rTensor _ (eigenLin π U u) (eigenLin π V v (MonoidAlgebra.single x 1)))
    rw [eigenLin_single, eigenLin_single, LinearMap.rTensor_tmul, eigenLin_single]
    rfl
  eigen_unit := by
    ext x
    change eigenLin π (𝟙_ (Rep.{0} ℚ G)) (1 : ℚ) (MonoidAlgebra.single x 1) =
      (TensorProduct.rid ℚ (MonoidAlgebra ℚ X)).symm (MonoidAlgebra.single x 1)
    rw [eigenLin_single, TensorProduct.rid_symm_apply]
    rfl

variable {Y : Type} [MulAction G Y] {πY : Y → G} (hπY : ∀ (g : G) (y : Y), πY (g • y) = g * πY y)
  {φ : X → Y} (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (hφπ : ∀ x, πY (φ x) = π x)

/-- A `G`-map `φ : X → Y` over `G` induces `ℚ[X] ⟶ ℚ[Y]`, `e_x ↦ e_{φ x}`. -/
def mapHom : Rep.ofMulAction ℚ G X ⟶ Rep.ofMulAction ℚ G Y :=
  ConcreteCategory.ofHom (C := Rep.{0} ℚ G)
    ⟨MonoidAlgebra.mapDomainLinearMap ℚ ℚ φ, fun g => by
      ext x
      simp [hφ]⟩

include hπY hφ hφπ in
/-- `ℚ[φ] : ℚ[X] ⟶ ℚ[Y]` is a morphism of Hecke eigen-objects. -/
def freeEigenHom : HeckeEigenObject.Hom (freeEigen hπ) (freeEigen hπY) where
  hom := mapHom hφ
  comm_zAction z := by
    change Algebra.ofId ℚ (End (Rep.ofMulAction ℚ G X)) z ≫ mapHom hφ =
      mapHom hφ ≫ Algebra.ofId ℚ (End (Rep.ofMulAction ℚ G Y)) z
    rw [Algebra.ofId_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, End.one_def, End.one_def,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  comm_eigen V v := by
    change eigenHom hπ V v ≫ mapHom hφ ▷ V = mapHom hφ ≫ eigenHom hπY V v
    ext x
    change LinearMap.rTensor _ (MonoidAlgebra.mapDomainLinearMap ℚ ℚ φ)
        (eigenLin π V v (MonoidAlgebra.single x 1)) =
      eigenLin πY V v (MonoidAlgebra.mapDomainLinearMap ℚ ℚ φ (MonoidAlgebra.single x 1))
    rw [eigenLin_single, LinearMap.rTensor_tmul, MonoidAlgebra.mapDomainLinearMap_single,
      eigenLin_single, hφπ]

end RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel

/-- The symmetric group `S₃`, the finite (non-abelian) dual group of the models. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The regular representation `ℚ[S₃]` (`= O(S₃)^∨`), `α_V(v) : e_g ↦ e_g ⊗ g·v`: the free
Hecke eigen-object of rank one for `Rep(S₃)` acting on itself, `ω` the fibre functor. -/
def regularEigen :
    HeckeEigenObject ℚ ℚ (forget₂ (Rep.{0} ℚ S3) (ModuleCat.{0} ℚ)) (Rep.{0} ℚ S3) :=
  freeEigen (X := S3) (π := id) fun _ _ => rfl

/-- The free Hecke eigen-object `ℚ[S₃ × S₃] = ℚ[S₃] ⊗ ℚ[S₃]_triv` of rank `6`,
`α_V(v) : e_{(g,h)} ↦ e_{(g,h)} ⊗ g·v`. -/
def regularEigenSq :
    HeckeEigenObject ℚ ℚ (forget₂ (Rep.{0} ℚ S3) (ModuleCat.{0} ℚ)) (Rep.{0} ℚ S3) :=
  freeEigen (X := S3 × S3) (π := Prod.fst) fun _ _ => rfl

/-- The fold map `ℚ[S₃ × S₃] → ℚ[S₃]`, `e_{(g,h)} ↦ e_g`, a morphism of Hecke eigen-objects. -/
def foldEigenHom : HeckeEigenObject.Hom regularEigenSq regularEigen :=
  freeEigenHom (X := S3 × S3) (Y := S3) (π := Prod.fst) (πY := id) (φ := Prod.fst)
    (hπ := fun _ _ => rfl) (hπY := fun _ _ => rfl) (hφ := fun _ _ => rfl) (hφπ := fun _ => rfl)

/-- `α_V(v)` of the regular eigen-object sends `e_g` to `e_g ⊗ g·v`. -/
theorem regularEigen_eigen_single (V : Rep.{0} ℚ S3)
    (v : (forget₂ (Rep.{0} ℚ S3) (ModuleCat.{0} ℚ)).obj V) (g : S3) :
    (regularEigen.eigen V v).hom (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g 1 ⊗ₜ V.ρ g v :=
  eigenLin_single id V v g 1

/-- The fold sends `e_{(g,h)}` to `e_g`. -/
theorem foldEigenHom_single (g h : S3) :
    foldEigenHom.hom.hom (MonoidAlgebra.single (g, h) 1) = MonoidAlgebra.single g 1 :=
  MonoidAlgebra.mapDomainLinearMap_single Prod.fst 1 (g, h)

end RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel
