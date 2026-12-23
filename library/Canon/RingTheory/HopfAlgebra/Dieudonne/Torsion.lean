import Canon.RingTheory.HopfAlgebra.Dieudonne.Connected
import Canon.RingTheory.HopfAlgebra.Dieudonne.Ring
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

noncomputable section

universe u v

open CategoryTheory Limits WithConv
open scoped TensorProduct

namespace CategoryTheory

variable (A : Type u) [Category.{v} A]

/-- A tensoring `⊗ : Ab × A → A`: small colimits preserved in each variable, `ℤ ⊗ -` the identity.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.4.1, p. 28.
Catalogue: ht-con-tensoring-of-an-abelian-category-over-abelian-groups. -/
structure AbTensoring where
  tensor : ModuleCat.{0} ℤ ⥤ A ⥤ A
  unitIso : tensor.obj (ModuleCat.of ℤ ℤ) ≅ 𝟭 A
  preservesColimits_left : ∀ C : A, PreservesColimitsOfSize.{0, 0} (tensor.flip.obj C)
  preservesColimits_right : ∀ M, PreservesColimitsOfSize.{0, 0} (tensor.obj M)

/-- `A` is `ℤ/pⁿℤ`-linear: every group `Hom_A(C, D)` is annihilated by `pⁿ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.4.1, p. 28.
Catalogue: ht-def-z-p-nz-linear-abelian-category. -/
def IsZModLinear [Preadditive A] (p n : ℕ) : Prop := ∀ ⦃C D : A⦄ (f : C ⟶ D), (p ^ n) • f = 0

variable {A}

/-- The induced tensoring over `Mod_{ℤ/pⁿℤ}`: `M ⊗ C` for `M` regarded as an abelian group.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.4.1, p. 28.
Catalogue: ht-def-z-p-nz-linear-abelian-category. -/
def AbTensoring.zmodTensor (T : AbTensoring A) (p n : ℕ) : ModuleCat.{0} (ZMod (p ^ n)) ⥤ A ⥤ A :=
  ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n))) ⋙ T.tensor

/-- Nonunital symmetric monoidal data on a tensor `S : A × A → A`: an associator and a braiding
satisfying the pentagon, the hexagon and symmetry (no unit).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
structure NonunitalSymmetricMonoidal (S : A ⥤ A ⥤ A) where
  associator : bifunctorComp₁₂ S S ≅ bifunctorComp₂₃ S S
  braiding : S ≅ S.flip
  pentagon : ∀ a b c d, (S.map (((associator.hom.app a).app b).app c)).app d ≫
      ((associator.hom.app a).app ((S.obj b).obj c)).app d ≫
      (S.obj a).map (((associator.hom.app b).app c).app d) =
    ((associator.hom.app ((S.obj a).obj b)).app c).app d ≫
      ((associator.hom.app a).app b).app ((S.obj c).obj d)
  hexagon : ∀ a b c, ((associator.hom.app a).app b).app c ≫
      (braiding.hom.app a).app ((S.obj b).obj c) ≫ ((associator.hom.app b).app c).app a =
    (S.map ((braiding.hom.app a).app b)).app c ≫ ((associator.hom.app b).app a).app c ≫
      (S.obj b).map ((braiding.hom.app a).app c)
  symmetry : ∀ a b, (braiding.hom.app a).app b ≫ (braiding.hom.app b).app a = 𝟙 _

/-- Symmetric monoidal data on a tensor `S : A × A → A`: nonunital symmetric monoidal data, a unit
and left and right unitors satisfying the triangle identity.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
structure UnitalSymmetricMonoidal (S : A ⥤ A ⥤ A) extends NonunitalSymmetricMonoidal S where
  unit : A
  leftUnitor : S.obj unit ≅ 𝟭 A
  rightUnitor : S.flip.obj unit ≅ 𝟭 A
  triangle : ∀ a b, ((associator.hom.app a).app unit).app b ≫ (S.obj a).map (leftUnitor.hom.app b) =
    (S.map (rightUnitor.hom.app a)).app b

variable (A) in
/-- The unitalization `A⁺ = Mod_{ℤ/pⁿℤ} × A`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
abbrev Unitalization (p n : ℕ) : Type _ := ModuleCat.{0} (ZMod (p ^ n)) × A

namespace Unitalization

open ZeroObject

variable (p n : ℕ)

variable (A) in
/-- The unit `(ℤ/pⁿℤ, 0)` of `A⁺`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def unit [HasZeroObject A] : Unitalization A p n := (ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n)), 0)

variable (A) in
/-- The inclusion `A → A⁺`, `C ↦ (0, C)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def incl : A ⥤ Unitalization A p n := ((Functor.const A).obj 0).prod' (𝟭 A)

/-- The hypotheses of Construction 1.4.2 on `(A, S)`: `A` is `ℤ/pⁿℤ`-linear and the nonunital
tensor `S` preserves small colimits in each variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
structure TensorHypotheses [Preadditive A] (S : A ⥤ A ⥤ A) : Prop where
  isZModLinear : IsZModLinear A p n
  preservesColimits_left : ∀ C : A, PreservesColimitsOfSize.{0, 0} (S.flip.obj C)
  preservesColimits_right : ∀ C : A, PreservesColimitsOfSize.{0, 0} (S.obj C)

/-- `(M, C) ⊗⁺ (M', C') = (M ⊗ M', (M ⊗ C' ⊕ M' ⊗ C) ⊕ S(C, C'))` for the nonunital tensor `S`,
under the hypotheses of Construction 1.4.2 (`A` is `ℤ/pⁿℤ`-linear, `S` preserves colimits).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def tensor [Preadditive A] [HasBinaryCoproducts A] (T : AbTensoring A) (S : A ⥤ A ⥤ A)
    (_hS : TensorHypotheses p n S) :
    Unitalization A p n ⥤ Unitalization A p n ⥤ Unitalization A p n :=
  Functor.curryObj <| Functor.prod'
    ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _ ⋙ Prod.fst _ _) ⋙
      MonoidalCategory.tensor _)
    (((((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _ ⋙ Prod.snd _ _) ⋙
        Functor.uncurry.obj (T.zmodTensor p n)).prod'
      ((Prod.snd _ _ ⋙ Prod.fst _ _).prod' (Prod.fst _ _ ⋙ Prod.snd _ _) ⋙
        Functor.uncurry.obj (T.zmodTensor p n)) ⋙ Functor.uncurry.obj coprod.functor).prod'
      ((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _ ⋙ Prod.snd _ _) ⋙
        Functor.uncurry.obj S)) ⋙ Functor.uncurry.obj coprod.functor)

/-- An extension of `F : A → B` along `A → A⁺`: colimit-preserving, restricting to `F`, carrying
`⊗⁺` to `⊗_B`; its coherence with the associators, braidings and unitors is
`TensorExtension.IsSymmetricMonoidal` below.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
structure TensorExtension [Preadditive A] [HasBinaryCoproducts A] (T : AbTensoring A)
    (S : A ⥤ A ⥤ A) (hS : TensorHypotheses p n S)
    {B : Type*} [Category B] (tensorB : B ⥤ B ⥤ B) (F : A ⥤ B) where
  functor : Unitalization A p n ⥤ B
  extendIso : incl A p n ⋙ functor ≅ F
  tensorIso : tensor p n T S hS ⋙ (Functor.whiskeringRight _ _ _).obj functor ≅
    functor ⋙ tensorB ⋙ (Functor.whiskeringLeft _ _ _).obj functor
  preservesColimits : PreservesColimitsOfSize.{0, 0} functor

section UnitorPlumbing

/-- The projection `ℤ → ℤ/pⁿ` in `Ab`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def zmodπ : ModuleCat.of ℤ ℤ ⟶
    (ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n)))).obj
      (ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n)))).obj
      (ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))))
    { toFun := fun k => (Int.cast k : ZMod (p ^ n))
      map_add' := fun a b => by
        change ((a + b : ℤ) : ZMod (p ^ n)) = (a : ZMod (p ^ n)) + (b : ZMod (p ^ n))
        exact Int.cast_add a b
      map_smul' := fun r k => by
        change ((r * k : ℤ) : ZMod (p ^ n)) = (r : ZMod (p ^ n)) * (k : ZMod (p ^ n))
        exact Int.cast_mul r k }

/-- The map `ℤ/pⁿ → Z` induced by `g : ℤ → Z` with `pⁿ g = 0`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def zmodπDesc {Z : ModuleCat.{0} ℤ} (g : ModuleCat.of ℤ ℤ ⟶ Z)
    (hg : ((p ^ n) • 𝟙 (ModuleCat.of ℤ ℤ)) ≫ g = 0) : ZMod (p ^ n) →+ Z :=
  ZMod.lift (p ^ n) ⟨g.hom.toAddMonoidHom, by
    have h : ((p ^ n • 𝟙 (ModuleCat.of ℤ ℤ)) ≫ g).hom (1 : ℤ) = 0 := by rw [hg]; rfl
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_nsmul,
      LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply, map_nsmul] at h
    change g.hom ((p ^ n : ℕ) : ℤ) = 0
    rw [← h, ← map_nsmul, nsmul_eq_mul, mul_one]⟩

/-- `zmodπDesc g` sends the class of `k` to `g k`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem zmodπDesc_intCast {Z : ModuleCat.{0} ℤ} (g : ModuleCat.of ℤ ℤ ⟶ Z)
    (hg : ((p ^ n) • 𝟙 (ModuleCat.of ℤ ℤ)) ≫ g = 0) (k : ℤ) :
    zmodπDesc p n g hg (k : ZMod (p ^ n)) = g.hom k :=
  ZMod.lift_coe _ _ _

/-- `ℤ/pⁿ` is the cokernel of `pⁿ : ℤ → ℤ` in `Ab`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def zmodπIsColimit :
    IsColimit (CokernelCofork.ofπ (f := (p ^ n) • 𝟙 (ModuleCat.of ℤ ℤ)) (zmodπ p n) (by
      ext
      change ((((p ^ n) • 𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ _).hom 1 : ℤ) :
        ZMod (p ^ n)) = 0
      rw [ModuleCat.hom_nsmul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply,
        nsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self])) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {Z} g hg => ModuleCat.ofHom (X := (ModuleCat.restrictScalars
        (Int.castRingHom (ZMod (p ^ n)))).obj (ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))))
      { toFun := zmodπDesc p n g hg
        map_add' := map_add _
        map_smul' := fun r x => by
          obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
          change zmodπDesc p n g hg ((r : ZMod (p ^ n)) * (k : ZMod (p ^ n))) = _
          rw [← Int.cast_mul, zmodπDesc_intCast, zmodπDesc_intCast]
          exact g.hom.map_smul r k })
    (fun {Z} g hg => by
      ext
      exact zmodπDesc_intCast p n g hg 1)
    (fun {Z} g hg m hm => by
      ext x
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      exact (congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶ _ => φ.hom k) hm).trans
        (zmodπDesc_intCast p n g hg k).symm)

variable [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A]

/-- `ℤ/pⁿ ⊗ C ≅ C`, naturally in `C`, on a `ℤ/pⁿℤ`-linear `A`: `T(-, C)` is additive (it preserves
binary coproducts), so it carries the cokernel `ℤ → ℤ/pⁿ` of `pⁿ` to a cokernel of `pⁿ = 0`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def zmodUnitIso (T : AbTensoring A) (hA : IsZModLinear A p n) :
    (T.zmodTensor p n).obj (ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) ≅ 𝟭 A :=
  have : ∀ C, IsIso ((T.tensor.map (zmodπ p n)).app C) := fun C => by
    have := T.preservesColimits_left C
    have : (T.tensor.flip.obj C).Additive := by
      have : HasBinaryBiproducts A := HasBinaryBiproducts.of_hasBinaryCoproducts
      have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (T.tensor.flip.obj C)
      exact Functor.additive_of_preservesBinaryBiproducts _
    have hc := CokernelCofork.mapIsColimit _ (zmodπIsColimit p n) (T.tensor.flip.obj C)
    exact CokernelCofork.IsColimit.isIso_π _ hc (by
      rw [Functor.map_nsmul]
      have h := hA ((T.tensor.flip.obj C).map (𝟙 (ModuleCat.of ℤ ℤ)))
      tauto)
  have : IsIso (T.tensor.map (zmodπ p n)) := NatIso.isIso_of_isIso_app _
  (asIso (T.tensor.map (zmodπ p n))).symm ≪≫ T.unitIso

/-- `X ⨿ I ≅ X` for `I` initial.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def coprodInitialIso {X I : A} (hI : IsInitial I) : X ⨿ I ≅ X where
  hom := coprod.desc (𝟙 X) (hI.to X)
  inv := coprod.inl
  hom_inv_id := coprod.hom_ext (by simp only [coprod.inl_desc_assoc, Category.id_comp,
    Category.comp_id]) (hI.hom_ext _ _)
  inv_hom_id := coprod.inl_desc _ _

/-- `I ⨿ X ≅ X` for `I` initial.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def initialCoprodIso {X I : A} (hI : IsInitial I) : I ⨿ X ≅ X where
  hom := coprod.desc (hI.to X) (𝟙 X)
  inv := coprod.inr
  hom_inv_id := coprod.hom_ext (hI.hom_ext _ _) (by simp only [coprod.inr_desc_assoc,
    Category.id_comp, Category.comp_id])
  inv_hom_id := coprod.inr_desc _ _

/-- `M ⊗ 0` is initial.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def zmodTensorZeroIsInitial (T : AbTensoring A) (M : ModuleCat.{0} (ZMod (p ^ n))) :
    IsInitial (((T.zmodTensor p n).obj M).obj 0) :=
  have := T.preservesColimits_right
    ((ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n)))).obj M)
  IsInitial.isInitialObj (T.tensor.obj
    ((ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n)))).obj M)) _
    (isZero_zero A).isInitial

end UnitorPlumbing

variable [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] (T : AbTensoring A)
  {S : A ⥤ A ⥤ A} (hS : TensorHypotheses p n S)

/-- `S(0, C)` is initial.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def sZeroLeftIsInitial (C : A) : IsInitial ((S.obj 0).obj C) :=
  have := hS.preservesColimits_left C
  IsInitial.isInitialObj (S.flip.obj C) _ (isZero_zero A).isInitial

/-- `S(C, 0)` is initial.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def sZeroRightIsInitial (C : A) : IsInitial ((S.obj C).obj 0) :=
  have := hS.preservesColimits_right C
  IsInitial.isInitialObj (S.obj C) _ (isZero_zero A).isInitial

/-- The left unitor `(ℤ/pⁿ, 0) ⊗⁺ X ≅ X` of `⊗⁺`, natural in `X`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def leftUnitor : (tensor p n T S hS).obj (unit A p n) ≅ 𝟭 (Unitalization A p n) :=
  NatIso.ofComponents (fun X =>
    Iso.prod (MonoidalCategory.leftUnitor X.1)
      (coprodInitialIso (X := ((T.zmodTensor p n).obj (unit A p n).1).obj X.2 ⨿
          ((T.zmodTensor p n).obj X.1).obj (unit A p n).2) (I := (S.obj (unit A p n).2).obj X.2)
          (sZeroLeftIsInitial p n hS X.2) ≪≫
        coprodInitialIso (X := ((T.zmodTensor p n).obj (unit A p n).1).obj X.2)
          (I := ((T.zmodTensor p n).obj X.1).obj (unit A p n).2)
          (zmodTensorZeroIsInitial p n T X.1) ≪≫
        (zmodUnitIso p n T hS.isZModLinear).app X.2))
    fun {X Y} f => by
      refine Prod.ext (MonoidalCategory.leftUnitor_naturality f.1) ?_
      dsimp [tensor, Functor.curryObj, Functor.uncurry, Iso.prod, coprodInitialIso,
        coprod.functor, Iso.trans]
      ext
      · simp only [coprod.inl_map_assoc, coprod.inl_desc_assoc, Category.assoc,
          Category.id_comp, Functor.map_id, NatTrans.id_app]
        erw [coprod.inl_desc_assoc, Category.id_comp]
        refine ((zmodUnitIso p n T hS.isZModLinear).hom.naturality f.2).trans ?_
        erw [← Category.assoc, ← Category.assoc, coprod.inl_desc, Category.id_comp]
        rfl
      · exact (zmodTensorZeroIsInitial p n T X.1).hom_ext _ _
      · exact (sZeroLeftIsInitial p n hS X.2).hom_ext _ _

/-- The right unitor `X ⊗⁺ (ℤ/pⁿ, 0) ≅ X` of `⊗⁺`, natural in `X`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def rightUnitor : (tensor p n T S hS).flip.obj (unit A p n) ≅ 𝟭 (Unitalization A p n) :=
  NatIso.ofComponents (fun X =>
    Iso.prod (MonoidalCategory.rightUnitor X.1)
      (coprodInitialIso (X := ((T.zmodTensor p n).obj X.1).obj (unit A p n).2 ⨿
          ((T.zmodTensor p n).obj (unit A p n).1).obj X.2) (I := (S.obj X.2).obj (unit A p n).2)
          (sZeroRightIsInitial p n hS X.2) ≪≫
        initialCoprodIso (X := ((T.zmodTensor p n).obj (unit A p n).1).obj X.2)
          (I := ((T.zmodTensor p n).obj X.1).obj (unit A p n).2)
          (zmodTensorZeroIsInitial p n T X.1) ≪≫
        (zmodUnitIso p n T hS.isZModLinear).app X.2))
    fun {X Y} f => by
      refine Prod.ext (MonoidalCategory.rightUnitor_naturality f.1) ?_
      dsimp [tensor, Functor.curryObj, Functor.uncurry, Iso.prod, coprodInitialIso,
        initialCoprodIso, coprod.functor, Iso.trans]
      ext
      · exact (zmodTensorZeroIsInitial p n T X.1).hom_ext _ _
      · simp only [coprod.inr_map_assoc, coprod.inl_map_assoc, coprod.inl_desc_assoc,
          Category.assoc, Category.id_comp, Functor.map_id, NatTrans.id_app]
        erw [coprod.inr_desc_assoc, Category.id_comp]
        refine ((zmodUnitIso p n T hS.isZModLinear).hom.naturality f.2).trans ?_
        erw [← Category.assoc, ← Category.assoc, coprod.inr_desc, Category.id_comp]
        rfl
      · exact (sZeroRightIsInitial p n hS X.2).hom_ext _ _

section AssociatorPlumbing

/-- `G(X ⨿ Y) ≅ G X ⨿ G Y` for `G` preserving small colimits.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def coprodDistribIso {B : Type u} [Category.{v} B] [HasBinaryCoproducts B] (G : B ⥤ B)
    (hG : PreservesColimitsOfSize.{0, 0} G) (X Y : B) : G.obj (X ⨿ Y) ≅ G.obj X ⨿ G.obj Y :=
  (PreservesColimitPair.iso G X Y).symm

/-- `(p ⨿ q) ⨿ (r ⨿ s) ≅ (p ⨿ r) ⨿ (q ⨿ s)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def coprodSwapMidIso {B : Type u} [Category.{v} B] [HasBinaryCoproducts B] (p q r s : B) :
    (p ⨿ q) ⨿ (r ⨿ s) ≅ (p ⨿ r) ⨿ (q ⨿ s) :=
  coprod.associator p q (r ⨿ s) ≪≫ coprod.mapIso (Iso.refl p) ((coprod.associator q r s).symm ≪≫
    coprod.mapIso (coprod.braiding q r) (Iso.refl s) ≪≫ coprod.associator r q s) ≪≫
  (coprod.associator p r (q ⨿ s)).symm

/-- `(a ⨿ ((b ⨿ c) ⨿ d)) ⨿ ((e ⨿ f) ⨿ g) ≅ (((a ⨿ b) ⨿ e) ⨿ c) ⨿ ((f ⨿ d) ⨿ g)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def coprodShuffleIso {B : Type u} [Category.{v} B] [HasBinaryCoproducts B] (a b c d e f g : B) :
    (a ⨿ ((b ⨿ c) ⨿ d)) ⨿ ((e ⨿ f) ⨿ g) ≅ (((a ⨿ b) ⨿ e) ⨿ c) ⨿ ((f ⨿ d) ⨿ g) :=
  coprod.mapIso (coprod.mapIso (Iso.refl a) (coprod.associator b c d) ≪≫
      (coprod.associator a b (c ⨿ d)).symm) (coprod.associator e f g) ≪≫
    coprodSwapMidIso (a ⨿ b) (c ⨿ d) e (f ⨿ g) ≪≫
    coprod.mapIso (Iso.refl _) (coprodSwapMidIso c d f g ≪≫ coprod.associator c f (d ⨿ g)) ≪≫
    (coprod.associator ((a ⨿ b) ⨿ e) c (f ⨿ (d ⨿ g))).symm ≪≫
    coprod.mapIso (Iso.refl _) (coprod.associator f d g).symm

end AssociatorPlumbing

/-- The monoidal hypotheses of Construction 1.4.2 on `(A, T, S)`: `S` is the tensor of a nonunital
symmetric monoidal structure on `A`; the induced `Mod_{ℤ/pⁿℤ}`-tensoring is a unital action
(`actionAssoc : (M ⊗ M') ⊗ C ≅ M ⊗ (M' ⊗ C)`, with the action pentagon against the associator of
`Mod_{ℤ/pⁿℤ}` and the unit laws against `ℤ/pⁿ ⊗ C ≅ C`, `zmodUnitIso`); and the action is
compatible with `S` (`actionCompat : S(M ⊗ C, C') ≅ M ⊗ S(C, C')`, coherent with `actionAssoc` and
with the associator of `S`, and, through the braidings of `S` and of `Mod_{ℤ/pⁿℤ}`, commuting with
the action on the second variable). These are the coherences of the source's canonical
isomorphisms.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
structure MonoidalHypotheses extends NonunitalSymmetricMonoidal S where
  actionAssoc : bifunctorComp₁₂ (MonoidalCategory.curriedTensor (ModuleCat.{0} (ZMod (p ^ n))))
    (T.zmodTensor p n) ≅ bifunctorComp₂₃ (T.zmodTensor p n) (T.zmodTensor p n)
  actionCompat : bifunctorComp₁₂ (T.zmodTensor p n) S ≅ bifunctorComp₂₃ (T.zmodTensor p n) S
  actionPentagon : ∀ (M M' M'' : ModuleCat.{0} (ZMod (p ^ n))) (C : A),
    ((T.zmodTensor p n).map (MonoidalCategory.associator M M' M'').hom).app C ≫
        ((actionAssoc.hom.app M).app (MonoidalCategory.tensorObj M' M'')).app C ≫
        ((T.zmodTensor p n).obj M).map (((actionAssoc.hom.app M').app M'').app C) =
      ((actionAssoc.hom.app (MonoidalCategory.tensorObj M M')).app M'').app C ≫
        ((actionAssoc.hom.app M).app M').app (((T.zmodTensor p n).obj M'').obj C)
  actionUnit_left : ∀ (M : ModuleCat.{0} (ZMod (p ^ n))) (C : A),
    ((actionAssoc.hom.app (ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n)))).app M).app C ≫
        (zmodUnitIso p n T hS.isZModLinear).hom.app (((T.zmodTensor p n).obj M).obj C) =
      ((T.zmodTensor p n).map (MonoidalCategory.leftUnitor M).hom).app C
  actionUnit_right : ∀ (M : ModuleCat.{0} (ZMod (p ^ n))) (C : A),
    ((actionAssoc.hom.app M).app (ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n)))).app C ≫
        ((T.zmodTensor p n).obj M).map ((zmodUnitIso p n T hS.isZModLinear).hom.app C) =
      ((T.zmodTensor p n).map (MonoidalCategory.rightUnitor M).hom).app C
  compat_actionAssoc : ∀ (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A),
    (S.map (((actionAssoc.hom.app M).app M').app C)).app C' ≫
        ((actionCompat.hom.app M).app (((T.zmodTensor p n).obj M').obj C)).app C' ≫
        ((T.zmodTensor p n).obj M).map (((actionCompat.hom.app M').app C).app C') =
      ((actionCompat.hom.app (MonoidalCategory.tensorObj M M')).app C).app C' ≫
        ((actionAssoc.hom.app M).app M').app ((S.obj C).obj C')
  compat_associator : ∀ (M : ModuleCat.{0} (ZMod (p ^ n))) (C C' C'' : A),
    (S.map (((actionCompat.hom.app M).app C).app C')).app C'' ≫
        ((actionCompat.hom.app M).app ((S.obj C).obj C')).app C'' ≫
        ((T.zmodTensor p n).obj M).map (((associator.hom.app C).app C').app C'') =
      ((associator.hom.app (((T.zmodTensor p n).obj M).obj C)).app C').app C'' ≫
        ((actionCompat.hom.app M).app C).app ((S.obj C').obj C'')
  compat_braiding : ∀ (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A),
    ((actionCompat.hom.app M).app C).app (((T.zmodTensor p n).obj M').obj C') ≫
        ((T.zmodTensor p n).obj M).map
          ((braiding.hom.app C).app (((T.zmodTensor p n).obj M').obj C') ≫
            ((actionCompat.hom.app M').app C').app C ≫
            ((T.zmodTensor p n).obj M').map ((braiding.hom.app C').app C)) =
      (braiding.hom.app (((T.zmodTensor p n).obj M).obj C)).app
          (((T.zmodTensor p n).obj M').obj C') ≫
        ((actionCompat.hom.app M').app C').app (((T.zmodTensor p n).obj M).obj C) ≫
        ((T.zmodTensor p n).obj M').map
          ((braiding.hom.app C').app (((T.zmodTensor p n).obj M).obj C) ≫
            ((actionCompat.hom.app M).app C).app C') ≫
        ((actionAssoc.inv.app M').app M).app ((S.obj C).obj C') ≫
        ((T.zmodTensor p n).map (β_ M' M).hom).app ((S.obj C).obj C') ≫
        ((actionAssoc.hom.app M).app M').app ((S.obj C).obj C')

variable {T} {hS} (hM : MonoidalHypotheses p n T hS)

/-- The braiding `X ⊗⁺ Y ≅ Y ⊗⁺ X` of `⊗⁺` at `X = (M, C)`, `Y = (M', C')`: the braiding of
`Mod_{ℤ/pⁿℤ}`, the swap of `M ⊗ C'` and `M' ⊗ C`, and the braiding of `S`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def braidingIso (X Y : Unitalization A p n) :
    ((tensor p n T S hS).obj X).obj Y ≅ ((tensor p n T S hS).obj Y).obj X :=
  Iso.prod (β_ X.1 Y.1) (coprod.mapIso (coprod.braiding _ _) ((hM.braiding.app X.2).app Y.2))

/-- The braiding of `⊗⁺` as a natural isomorphism `X ⊗⁺ Y ≅ Y ⊗⁺ X`, natural in `X` and in `Y`, with
components `braidingIso` (naturality from that of the braidings of `Mod_{ℤ/pⁿℤ}` and of `S`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def braidingNatIso : tensor p n T S hS ≅ (tensor p n T S hS).flip :=
  have e : ∀ {X X' Y Y' : Unitalization A p n} (f : X ⟶ X') (g : Y ⟶ Y'),
      (((tensor p n T S hS).map f).app Y ≫ ((tensor p n T S hS).obj X').map g).2 =
        coprod.map (coprod.map (((T.zmodTensor p n).map f.1).app Y.2 ≫
            ((T.zmodTensor p n).obj X'.1).map g.2)
          (((T.zmodTensor p n).map g.1).app X.2 ≫ ((T.zmodTensor p n).obj Y'.1).map f.2))
          ((S.map f.2).app Y.2 ≫ (S.obj X'.2).map g.2) := fun f g => by
    dsimp [tensor, Functor.curryObj, Functor.uncurry, coprod.functor]
    simp only [Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id, coprod.map_map,
      NatTrans.naturality]
  have b : ∀ X Y : Unitalization A p n, (braidingIso p n hM X Y).hom.2 =
      coprod.map (coprod.braiding (((T.zmodTensor p n).obj X.1).obj Y.2)
        (((T.zmodTensor p n).obj Y.1).obj X.2)).hom ((hM.braiding.hom.app X.2).app Y.2) :=
    fun _ _ => rfl
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => braidingIso p n hM X Y)
    fun {Y Y'} g => by
      refine Prod.ext ?_ ?_
      · exact BraidedCategory.braiding_naturality_right X.1 g.1
      have h := e (𝟙 X) g
      simp only [prod_id_fst, prod_id_snd, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp] at h
      have h' := e g (𝟙 X)
      simp only [prod_id_fst, prod_id_snd, CategoryTheory.Functor.map_id, Category.comp_id] at h'
      change (((tensor p n T S hS).obj X).map g).2 ≫ (braidingIso p n hM X Y').hom.2 =
        (braidingIso p n hM X Y).hom.2 ≫ (((tensor p n T S hS).map g).app X).2
      simp only [NatTrans.id_app, Category.id_comp, Category.comp_id] at h h'
      rw [h, h', b, b]
      erw [coprod.map_map, coprod.map_map]
      congr 1
      · ext <;> simp only [coprod.braiding, coprod.map_desc, coprod.desc_comp,
          coprod.inr_map, coprod.inl_map]
      · simp only [Functor.flip_obj_obj, NatTrans.naturality, Functor.flip_obj_map])
    fun {X X'} f => by
      refine NatTrans.ext (funext fun Y => ?_)
      refine Prod.ext ?_ ?_
      · exact BraidedCategory.braiding_naturality_left f.1 Y.1
      have h := e f (𝟙 Y)
      simp only [prod_id_fst, prod_id_snd, CategoryTheory.Functor.map_id, Category.comp_id] at h
      have h' := e (𝟙 Y) f
      simp only [prod_id_fst, prod_id_snd, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp] at h'
      change (((tensor p n T S hS).map f).app Y).2 ≫ (braidingIso p n hM X' Y).hom.2 =
        (braidingIso p n hM X Y).hom.2 ≫ (((tensor p n T S hS).obj Y).map f).2
      simp only [NatTrans.id_app, Category.id_comp, Category.comp_id] at h h'
      rw [h, h', b, b]
      erw [coprod.map_map, coprod.map_map]
      congr 1
      · ext <;> simp only [coprod.braiding, coprod.map_desc, coprod.desc_comp,
          coprod.inr_map, coprod.inl_map]
      · exact congrArg (fun t => NatTrans.app t Y.2) (hM.braiding.hom.naturality f.2)

/-- The associator `(X ⊗⁺ Y) ⊗⁺ Z ≅ X ⊗⁺ (Y ⊗⁺ Z)` of `⊗⁺` at `X = (M, C)`, `Y = (M', C')`,
`Z = (M'', C'')`: the associator of `Mod_{ℤ/pⁿℤ}`, and on the `A`-part the distributivity of `M ⊗ -`
and `S` over `⊕` followed by the seven summand isomorphisms (the action associativity, its
compatibility with `S`, and the associator and braiding of `S`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def associatorIso (X Y Z : Unitalization A p n) :
    ((tensor p n T S hS).obj (((tensor p n T S hS).obj X).obj Y)).obj Z ≅
      ((tensor p n T S hS).obj X).obj (((tensor p n T S hS).obj Y).obj Z) :=
  Iso.prod (MonoidalCategory.associator X.1 Y.1 Z.1)
    (coprod.mapIso (coprod.mapIso (Iso.refl _)
        (coprodDistribIso ((T.zmodTensor p n).obj Z.1) (T.preservesColimits_right _) _ _ ≪≫
          coprod.mapIso (coprodDistribIso ((T.zmodTensor p n).obj Z.1)
            (T.preservesColimits_right _) _ _) (Iso.refl _)))
      (coprodDistribIso (S.flip.obj Z.2) (hS.preservesColimits_left Z.2) _ _ ≪≫
          coprod.mapIso (coprodDistribIso (S.flip.obj Z.2) (hS.preservesColimits_left Z.2) _ _)
            (Iso.refl _)) ≪≫
    coprod.mapIso (coprod.mapIso (((hM.actionAssoc.app X.1).app Y.1).app Z.2)
        (coprod.mapIso (coprod.mapIso
          ((((hM.actionAssoc.app Z.1).app X.1).app Y.2).symm ≪≫
            ((T.zmodTensor p n).mapIso (β_ Z.1 X.1)).app Y.2 ≪≫
            ((hM.actionAssoc.app X.1).app Z.1).app Y.2)
          ((((hM.actionAssoc.app Z.1).app Y.1).app X.2).symm ≪≫
            ((T.zmodTensor p n).mapIso (β_ Z.1 Y.1)).app X.2))
          (((T.zmodTensor p n).obj Z.1).mapIso ((hM.braiding.app X.2).app Y.2) ≪≫
            (((hM.actionCompat.app Z.1).app Y.2).app X.2).symm ≪≫
            (hM.braiding.app (((T.zmodTensor p n).obj Z.1).obj Y.2)).app X.2)))
      (coprod.mapIso (coprod.mapIso (((hM.actionCompat.app X.1).app Y.2).app Z.2)
          (((hM.actionCompat.app Y.1).app X.2).app Z.2 ≪≫
            ((T.zmodTensor p n).obj Y.1).mapIso ((hM.braiding.app X.2).app Z.2) ≪≫
            (((hM.actionCompat.app Y.1).app Z.2).app X.2).symm ≪≫
            (hM.braiding.app (((T.zmodTensor p n).obj Y.1).obj Z.2)).app X.2))
        (((hM.associator.app X.2).app Y.2).app Z.2)) ≪≫
    coprodShuffleIso _ _ _ _ _ _ _ ≪≫
    (coprod.mapIso (coprod.mapIso
        (coprodDistribIso ((T.zmodTensor p n).obj X.1) (T.preservesColimits_right _) _ _ ≪≫
          coprod.mapIso (coprodDistribIso ((T.zmodTensor p n).obj X.1)
            (T.preservesColimits_right _) _ _) (Iso.refl _)) (Iso.refl _))
      (coprodDistribIso (S.obj X.2) (hS.preservesColimits_right X.2) _ _ ≪≫
          coprod.mapIso (coprodDistribIso (S.obj X.2) (hS.preservesColimits_right X.2) _ _)
            (Iso.refl _))).symm)

section AssociatorNaturality

open MonoidalCategory

/-- The inverse of `G(X ⨿ Y) ≅ G X ⨿ G Y` is the comparison map.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem distrib_inv {B : Type u} [Category.{v} B] [HasBinaryCoproducts B] (G : B ⥤ B)
    (hG : PreservesColimitsOfSize.{0, 0} G) (X Y : B) :
    (coprodDistribIso G hG X Y).inv = coprodComparison G X Y := rfl

/-- `G(inl)` followed by `G(X ⨿ Y) ≅ G X ⨿ G Y` is `inl`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inl_distrib {B : Type u} [Category.{v} B] [HasBinaryCoproducts B] (G : B ⥤ B)
    (hG : PreservesColimitsOfSize.{0, 0} G) (X Y : B) :
    G.map coprod.inl ≫ (coprodDistribIso G hG X Y).hom = coprod.inl := by
  rw [← coprodComparison_inl, ← distrib_inv G hG, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `G(inr)` followed by `G(X ⨿ Y) ≅ G X ⨿ G Y` is `inr`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inr_distrib {B : Type u} [Category.{v} B] [HasBinaryCoproducts B] (G : B ⥤ B)
    (hG : PreservesColimitsOfSize.{0, 0} G) (X Y : B) :
    G.map coprod.inr ≫ (coprodDistribIso G hG X Y).hom = coprod.inr := by
  rw [← coprodComparison_inr, ← distrib_inv G hG, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `inl` followed by `G X ⨿ G Y ≅ G(X ⨿ Y)` is `G(inl)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem inl_distrib_inv {B : Type u} [Category.{v} B] [HasBinaryCoproducts B] (G : B ⥤ B)
    (hG : PreservesColimitsOfSize.{0, 0} G) (X Y : B) :
    coprod.inl ≫ (coprodDistribIso G hG X Y).inv = G.map coprod.inl :=
  coprodComparison_inl G

/-- `inr` followed by `G X ⨿ G Y ≅ G(X ⨿ Y)` is `G(inr)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem inr_distrib_inv {B : Type u} [Category.{v} B] [HasBinaryCoproducts B] (G : B ⥤ B)
    (hG : PreservesColimitsOfSize.{0, 0} G) (X Y : B) :
    coprod.inr ≫ (coprodDistribIso G hG X Y).inv = G.map coprod.inr :=
  coprodComparison_inr G

/-- Maps out of `G(X ⨿ Y)`, `G` colimit-preserving, agree if they agree on `G(inl)`, `G(inr)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem map_coprod_hom_ext {B : Type u} [Category.{v} B] [HasBinaryCoproducts B] (G : B ⥤ B)
    (hG : PreservesColimitsOfSize.{0, 0} G) {X Y W : B} {a b : G.obj (X ⨿ Y) ⟶ W}
    (h₁ : G.map coprod.inl ≫ a = G.map coprod.inl ≫ b)
    (h₂ : G.map coprod.inr ≫ a = G.map coprod.inr ≫ b) : a = b := by
  rw [← cancel_epi (coprodDistribIso G hG X Y).inv, distrib_inv]
  ext
  · rw [coprodComparison_inl_assoc, coprodComparison_inl_assoc, h₁]
  · rw [coprodComparison_inr_assoc, coprodComparison_inr_assoc, h₂]

/-- `G(inl) ≫ G(a ⨿ b) = G(a) ≫ G(inl)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inl_map_coprod_map {B : Type u} [Category.{v} B] [HasBinaryCoproducts B] (G : B ⥤ B)
    {X Y X' Y' : B} (a : X ⟶ X') (b : Y ⟶ Y') :
    G.map coprod.inl ≫ G.map (coprod.map a b) = G.map a ≫ G.map coprod.inl := by
  rw [← G.map_comp, ← G.map_comp, coprod.inl_map]

/-- `G(inr) ≫ G(a ⨿ b) = G(b) ≫ G(inr)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inr_map_coprod_map {B : Type u} [Category.{v} B] [HasBinaryCoproducts B] (G : B ⥤ B)
    {X Y X' Y' : B} (a : X ⟶ X') (b : Y ⟶ Y') :
    G.map coprod.inr ≫ G.map (coprod.map a b) = G.map b ≫ G.map coprod.inr := by
  rw [← G.map_comp, ← G.map_comp, coprod.inr_map]

local notation "t" => tensor p n T S hS
local notation "τ" => T.zmodTensor p n

variable (T S) in
/-- The source of the `A`-part of the associator on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
abbrev assocSrc (X Y Z : Unitalization A p n) : A :=
  (((T.zmodTensor p n).obj (MonoidalCategory.tensorObj X.1 Y.1)).obj Z.2 ⨿
    ((T.zmodTensor p n).obj Z.1).obj ((((T.zmodTensor p n).obj X.1).obj Y.2 ⨿
      ((T.zmodTensor p n).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)) ⨿
    (S.obj ((((T.zmodTensor p n).obj X.1).obj Y.2 ⨿ ((T.zmodTensor p n).obj Y.1).obj X.2) ⨿
      (S.obj X.2).obj Y.2)).obj Z.2

variable (T S) in
/-- The target of the `A`-part of the associator on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
abbrev assocTgt (X Y Z : Unitalization A p n) : A :=
  (((T.zmodTensor p n).obj X.1).obj ((((T.zmodTensor p n).obj Y.1).obj Z.2 ⨿
      ((T.zmodTensor p n).obj Z.1).obj Y.2) ⨿ (S.obj Y.2).obj Z.2) ⨿
    ((T.zmodTensor p n).obj (MonoidalCategory.tensorObj Y.1 Z.1)).obj X.2) ⨿
    (S.obj X.2).obj ((((T.zmodTensor p n).obj Y.1).obj Z.2 ⨿ ((T.zmodTensor p n).obj Z.1).obj Y.2) ⨿
      (S.obj Y.2).obj Z.2)

variable (T) in
/-- Distributivity of `M ⊗ -` over `⨿`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def distT (M : ModuleCat.{0} (ZMod (p ^ n))) (C D : A) :
    ((τ).obj M).obj (C ⨿ D) ≅ ((τ).obj M).obj C ⨿ ((τ).obj M).obj D :=
  coprodDistribIso ((τ).obj M) (T.preservesColimits_right _) C D

variable (hS) in
/-- Distributivity of `S(-, E)` over `⨿`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def distSL (C D E : A) : (S.obj (C ⨿ D)).obj E ≅ (S.obj C).obj E ⨿ (S.obj D).obj E :=
  coprodDistribIso (S.flip.obj E) (hS.preservesColimits_left E) C D

variable (hS) in
/-- Distributivity of `S(E, -)` over `⨿`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def distSR (E C D : A) : (S.obj E).obj (C ⨿ D) ≅ (S.obj E).obj C ⨿ (S.obj E).obj D :=
  coprodDistribIso (S.obj E) (hS.preservesColimits_right E) C D

omit [Preadditive A] [HasZeroObject A] in
/-- An injection followed by the inverse distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem inl_distT_inv (M : ModuleCat.{0} (ZMod (p ^ n))) (C D : A) :
    coprod.inl ≫ (distT p n T M C D).inv = ((τ).obj M).map coprod.inl :=
  inl_distrib_inv _ _ _ _

omit [Preadditive A] [HasZeroObject A] in
/-- An injection under the functor followed by the distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inl_distT (M : ModuleCat.{0} (ZMod (p ^ n))) (C D : A) :
    ((τ).obj M).map coprod.inl ≫ (distT p n T M C D).hom = coprod.inl :=
  map_inl_distrib _ _ _ _

omit [Preadditive A] [HasZeroObject A] in
/-- An injection followed by the inverse distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem inr_distT_inv (M : ModuleCat.{0} (ZMod (p ^ n))) (C D : A) :
    coprod.inr ≫ (distT p n T M C D).inv = ((τ).obj M).map coprod.inr :=
  inr_distrib_inv _ _ _ _

omit [Preadditive A] [HasZeroObject A] in
/-- An injection under the functor followed by the distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inr_distT (M : ModuleCat.{0} (ZMod (p ^ n))) (C D : A) :
    ((τ).obj M).map coprod.inr ≫ (distT p n T M C D).hom = coprod.inr :=
  map_inr_distrib _ _ _ _

omit [HasZeroObject A] in
/-- An injection followed by the inverse distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem inl_distSL_inv (C D E : A) :
    coprod.inl ≫ (distSL p n hS C D E).inv = (S.map coprod.inl).app E :=
  inl_distrib_inv (S.flip.obj E) _ _ _

omit [HasZeroObject A] in
/-- An injection under the functor followed by the distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inl_distSL (C D E : A) :
    (S.map coprod.inl).app E ≫ (distSL p n hS C D E).hom = coprod.inl :=
  map_inl_distrib (S.flip.obj E) _ _ _

omit [HasZeroObject A] in
/-- An injection followed by the inverse distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem inr_distSL_inv (C D E : A) :
    coprod.inr ≫ (distSL p n hS C D E).inv = (S.map coprod.inr).app E :=
  inr_distrib_inv (S.flip.obj E) _ _ _

omit [HasZeroObject A] in
/-- An injection under the functor followed by the distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inr_distSL (C D E : A) :
    (S.map coprod.inr).app E ≫ (distSL p n hS C D E).hom = coprod.inr :=
  map_inr_distrib (S.flip.obj E) _ _ _

omit [HasZeroObject A] in
/-- An injection followed by the inverse distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem inl_distSR_inv (E C D : A) :
    coprod.inl ≫ (distSR p n hS E C D).inv = (S.obj E).map coprod.inl :=
  inl_distrib_inv _ _ _ _

omit [HasZeroObject A] in
/-- An injection under the functor followed by the distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inl_distSR (E C D : A) :
    (S.obj E).map coprod.inl ≫ (distSR p n hS E C D).hom = coprod.inl :=
  map_inl_distrib _ _ _ _

omit [HasZeroObject A] in
/-- An injection followed by the inverse distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem inr_distSR_inv (E C D : A) :
    coprod.inr ≫ (distSR p n hS E C D).inv = (S.obj E).map coprod.inr :=
  inr_distrib_inv _ _ _ _

omit [HasZeroObject A] in
/-- An injection under the functor followed by the distributivity isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inr_distSR (E C D : A) :
    (S.obj E).map coprod.inr ≫ (distSR p n hS E C D).hom = coprod.inr :=
  map_inr_distrib _ _ _ _

/-- `actionAssoc` on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def actionAssocApp (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    ((τ).obj (MonoidalCategory.tensorObj M M')).obj C ≅ ((τ).obj M).obj (((τ).obj M').obj C) :=
  ((hM.actionAssoc.app M).app M').app C

/-- `actionCompat` on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def actionCompatApp (M : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A) :
    (S.obj (((τ).obj M).obj C)).obj C' ≅ ((τ).obj M).obj ((S.obj C).obj C') :=
  ((hM.actionCompat.app M).app C).app C'

/-- The associator of `S` on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def sAssocApp (C C' C'' : A) : (S.obj ((S.obj C).obj C')).obj C'' ≅ (S.obj C).obj ((S.obj C').obj
    C'') :=
  ((hM.associator.app C).app C').app C''

/-- The braiding of `S` on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def sBraidApp (C C' : A) : (S.obj C).obj C' ≅ (S.obj C').obj C :=
  (hM.braiding.app C).app C'

/-- The braiding of `Mod_{ℤ/pⁿ}` acting on `C`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def modBraidApp (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    ((τ).obj (MonoidalCategory.tensorObj M M')).obj C ≅
      ((τ).obj (MonoidalCategory.tensorObj M' M)).obj C :=
  ((τ).mapIso (β_ M M')).app C

/-- The `A`-part of the associator on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def associatorSnd (X Y Z : Unitalization A p n) :
    assocSrc p n T S X Y Z ≅ assocTgt p n T S X Y Z :=
  coprod.mapIso (coprod.mapIso (Iso.refl _)
      (distT p n T Z.1 _ _ ≪≫ coprod.mapIso (distT p n T Z.1 _ _) (Iso.refl _)))
    (distSL p n hS _ _ Z.2 ≪≫ coprod.mapIso (distSL p n hS _ _ Z.2) (Iso.refl _)) ≪≫
  coprod.mapIso (coprod.mapIso (actionAssocApp p n hM X.1 Y.1 Z.2)
      (coprod.mapIso (coprod.mapIso
        ((actionAssocApp p n hM Z.1 X.1 Y.2).symm ≪≫ modBraidApp p n Z.1 X.1 Y.2 ≪≫ actionAssocApp
            p n hM X.1 Z.1 Y.2)
        ((actionAssocApp p n hM Z.1 Y.1 X.2).symm ≪≫ modBraidApp p n Z.1 Y.1 X.2))
        (((τ).obj Z.1).mapIso (sBraidApp p n hM X.2 Y.2) ≪≫ (actionCompatApp p n hM Z.1 Y.2
            X.2).symm ≪≫
          sBraidApp p n hM (((τ).obj Z.1).obj Y.2) X.2)))
    (coprod.mapIso (coprod.mapIso (actionCompatApp p n hM X.1 Y.2 Z.2)
        (actionCompatApp p n hM Y.1 X.2 Z.2 ≪≫ ((τ).obj Y.1).mapIso (sBraidApp p n hM X.2 Z.2) ≪≫
          (actionCompatApp p n hM Y.1 Z.2 X.2).symm ≪≫ sBraidApp p n hM (((τ).obj Y.1).obj Z.2)
              X.2))
      (sAssocApp p n hM X.2 Y.2 Z.2)) ≪≫
  coprodShuffleIso _ _ _ _ _ _ _ ≪≫
  (coprod.mapIso (coprod.mapIso
      (distT p n T X.1 _ _ ≪≫ coprod.mapIso (distT p n T X.1 _ _) (Iso.refl _)) (Iso.refl _))
    (distSR p n hS X.2 _ _ ≪≫ coprod.mapIso (distSR p n hS X.2 _ _) (Iso.refl _))).symm

/-- The `A`-part of `associatorIso` is `associatorSnd`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorIso_hom_snd (X Y Z : Unitalization A p n) :
    (associatorIso p n hM X Y Z).hom.2 = (associatorSnd p n hM X Y Z).hom := rfl

/-- A naturality square of isomorphisms gives the one of their inverses.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem inv_natural {B : Type u} [Category.{v} B] {P Q P' Q' : B} (e : P ≅ Q) (e' : P' ≅ Q')
    (a : P ⟶ P') (b : Q ⟶ Q') (h : a ≫ e'.hom = e.hom ≫ b) : b ≫ e'.inv = e.inv ≫ a := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Naturality of `actionAssocApp` in its first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_nat₁ {M N : ModuleCat.{0} (ZMod (p ^ n))} (f : M ⟶ N)
    (M' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    ((τ).map (f ▷ M')).app C ≫
        (actionAssocApp p n hM N M' C).hom = (actionAssocApp p n hM M M' C).hom ≫
            ((τ).map f).app (((τ).obj M').obj C) :=
  congrArg (fun φ => (φ.app M').app C) (hM.actionAssoc.hom.naturality f)

/-- Naturality of `actionAssocApp` (inverse) in its first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_inv_nat₁ {M N : ModuleCat.{0} (ZMod (p ^ n))} (f : M ⟶ N)
    (M' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    ((τ).map f).app (((τ).obj M').obj C) ≫
        (actionAssocApp p n hM N M' C).inv = (actionAssocApp p n hM M M' C).inv ≫
            ((τ).map (f ▷ M')).app C :=
  inv_natural _ _ _ _ (actionAssocApp_nat₁ ..)

/-- Naturality of `actionAssocApp` in its second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_nat₂ (M : ModuleCat.{0} (ZMod (p ^ n))) {M' N' : ModuleCat.{0} (ZMod (p ^
    n))} (f : M' ⟶ N') (C : A) :
    ((τ).map (M ◁ f)).app C ≫
        (actionAssocApp p n hM M N' C).hom = (actionAssocApp p n hM M M' C).hom ≫
            ((τ).obj M).map (((τ).map f).app C) :=
  congrArg (fun φ => φ.app C) ((hM.actionAssoc.hom.app M).naturality f)

/-- Naturality of `actionAssocApp` (inverse) in its second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_inv_nat₂ (M : ModuleCat.{0} (ZMod (p ^ n))) {M' N' : ModuleCat.{0} (ZMod (p
    ^ n))} (f : M' ⟶ N') (C : A) :
    ((τ).obj M).map (((τ).map f).app C) ≫
        (actionAssocApp p n hM M N' C).inv = (actionAssocApp p n hM M M' C).inv ≫
            ((τ).map (M ◁ f)).app C :=
  inv_natural _ _ _ _ (actionAssocApp_nat₂ ..)

/-- Naturality of `actionAssocApp` in its third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_nat₃ (M M' : ModuleCat.{0} (ZMod (p ^ n))) {C D : A} (u : C ⟶ D) :
    ((τ).obj (MonoidalCategory.tensorObj M M')).map u ≫
        (actionAssocApp p n hM M M' D).hom = (actionAssocApp p n hM M M' C).hom ≫
            ((τ).obj M).map (((τ).obj M').map u) :=
  ((hM.actionAssoc.hom.app M).app M').naturality u

/-- Naturality of `actionAssocApp` (inverse) in its third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_inv_nat₃ (M M' : ModuleCat.{0} (ZMod (p ^ n))) {C D : A} (u : C ⟶ D) :
    ((τ).obj M).map (((τ).obj M').map u) ≫
        (actionAssocApp p n hM M M' D).inv = (actionAssocApp p n hM M M' C).inv ≫
            ((τ).obj (MonoidalCategory.tensorObj M M')).map u :=
  inv_natural _ _ _ _ (actionAssocApp_nat₃ ..)

/-- Naturality of `actionCompatApp` in its first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_nat₁ {M N : ModuleCat.{0} (ZMod (p ^ n))} (f : M ⟶ N) (C C' : A) :
    (S.map (((τ).map f).app C)).app C' ≫
        (actionCompatApp p n hM N C C').hom = (actionCompatApp p n hM M C C').hom ≫
            ((τ).map f).app ((S.obj C).obj C') :=
  congrArg (fun φ => (φ.app C).app C') (hM.actionCompat.hom.naturality f)

/-- Naturality of `actionCompatApp` (inverse) in its first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_inv_nat₁ {M N : ModuleCat.{0} (ZMod (p ^ n))} (f : M ⟶ N) (C C' : A) :
    ((τ).map f).app ((S.obj C).obj C') ≫
        (actionCompatApp p n hM N C C').inv = (actionCompatApp p n hM M C C').inv ≫
            (S.map (((τ).map f).app C)).app C' :=
  inv_natural _ _ _ _ (actionCompatApp_nat₁ ..)

/-- Naturality of `actionCompatApp` in its second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_nat₂ (M : ModuleCat.{0} (ZMod (p ^ n))) {C D : A} (u : C ⟶ D) (C' : A) :
    (S.map (((τ).obj M).map u)).app C' ≫
        (actionCompatApp p n hM M D C').hom = (actionCompatApp p n hM M C C').hom ≫
            ((τ).obj M).map ((S.map u).app C') :=
  congrArg (fun φ => φ.app C') ((hM.actionCompat.hom.app M).naturality u)

/-- Naturality of `actionCompatApp` (inverse) in its second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_inv_nat₂ (M : ModuleCat.{0} (ZMod (p ^ n))) {C D : A} (u : C ⟶ D) (C' : A) :
    ((τ).obj M).map ((S.map u).app C') ≫
        (actionCompatApp p n hM M D C').inv = (actionCompatApp p n hM M C C').inv ≫
            (S.map (((τ).obj M).map u)).app C' :=
  inv_natural _ _ _ _ (actionCompatApp_nat₂ ..)

/-- Naturality of `actionCompatApp` in its third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_nat₃ (M : ModuleCat.{0} (ZMod (p ^ n))) (C : A) {C' D' : A} (u : C' ⟶ D') :
    (S.obj (((τ).obj M).obj C)).map u ≫
        (actionCompatApp p n hM M C D').hom = (actionCompatApp p n hM M C C').hom ≫
            ((τ).obj M).map ((S.obj C).map u) :=
  ((hM.actionCompat.hom.app M).app C).naturality u

/-- Naturality of `actionCompatApp` (inverse) in its third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_inv_nat₃ (M : ModuleCat.{0} (ZMod (p ^ n)))
    (C : A) {C' D' : A} (u : C' ⟶ D') :
    ((τ).obj M).map ((S.obj C).map u) ≫
        (actionCompatApp p n hM M C D').inv = (actionCompatApp p n hM M C C').inv ≫
            (S.obj (((τ).obj M).obj C)).map u :=
  inv_natural _ _ _ _ (actionCompatApp_nat₃ ..)

/-- Naturality of `sAssocApp` in its first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_nat₁ {C D : A} (u : C ⟶ D) (C' C'' : A) :
    (S.map ((S.map u).app C')).app C'' ≫
        (sAssocApp p n hM D C' C'').hom = (sAssocApp p n hM C C' C'').hom ≫
            (S.map u).app ((S.obj C').obj C'') :=
  congrArg (fun φ => (φ.app C').app C'') (hM.associator.hom.naturality u)

/-- Naturality of `sAssocApp` (inverse) in its first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_inv_nat₁ {C D : A} (u : C ⟶ D) (C' C'' : A) :
    (S.map u).app ((S.obj C').obj C'') ≫
        (sAssocApp p n hM D C' C'').inv = (sAssocApp p n hM C C' C'').inv ≫
            (S.map ((S.map u).app C')).app C'' :=
  inv_natural _ _ _ _ (sAssocApp_nat₁ ..)

/-- Naturality of `sAssocApp` in its second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_nat₂ (C : A) {C' D' : A} (u : C' ⟶ D') (C'' : A) :
    (S.map ((S.obj C).map u)).app C'' ≫
        (sAssocApp p n hM C D' C'').hom = (sAssocApp p n hM C C' C'').hom ≫
            (S.obj C).map ((S.map u).app C'') :=
  congrArg (fun φ => φ.app C'') ((hM.associator.hom.app C).naturality u)

/-- Naturality of `sAssocApp` (inverse) in its second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_inv_nat₂ (C : A) {C' D' : A} (u : C' ⟶ D') (C'' : A) :
    (S.obj C).map ((S.map u).app C'') ≫
        (sAssocApp p n hM C D' C'').inv = (sAssocApp p n hM C C' C'').inv ≫
            (S.map ((S.obj C).map u)).app C'' :=
  inv_natural _ _ _ _ (sAssocApp_nat₂ ..)

/-- Naturality of `sAssocApp` in its third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_nat₃ (C C' : A) {C'' D'' : A} (u : C'' ⟶ D'') :
    (S.obj ((S.obj C).obj C')).map u ≫
        (sAssocApp p n hM C C' D'').hom = (sAssocApp p n hM C C' C'').hom ≫
            (S.obj C).map ((S.obj C').map u) :=
  ((hM.associator.hom.app C).app C').naturality u

/-- Naturality of `sAssocApp` (inverse) in its third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_inv_nat₃ (C C' : A) {C'' D'' : A} (u : C'' ⟶ D'') :
    (S.obj C).map ((S.obj C').map u) ≫
        (sAssocApp p n hM C C' D'').inv = (sAssocApp p n hM C C' C'').inv ≫
            (S.obj ((S.obj C).obj C')).map u :=
  inv_natural _ _ _ _ (sAssocApp_nat₃ ..)

/-- Naturality of `sBraidApp` in its first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sBraidApp_nat₁ {C D : A} (u : C ⟶ D) (C' : A) :
    (S.map u).app C' ≫ (sBraidApp p n hM D C').hom = (sBraidApp p n hM C C').hom ≫
        (S.obj C').map u :=
  congrArg (fun φ => φ.app C') (hM.braiding.hom.naturality u)

/-- Naturality of `sBraidApp` (inverse) in its first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sBraidApp_inv_nat₁ {C D : A} (u : C ⟶ D) (C' : A) :
    (S.obj C').map u ≫ (sBraidApp p n hM D C').inv = (sBraidApp p n hM C C').inv ≫
        (S.map u).app C' :=
  inv_natural _ _ _ _ (sBraidApp_nat₁ ..)

/-- Naturality of `sBraidApp` in its second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sBraidApp_nat₂ (C : A) {C' D' : A} (u : C' ⟶ D') :
    (S.obj C).map u ≫ (sBraidApp p n hM C D').hom = (sBraidApp p n hM C C').hom ≫ (S.map u).app C :=
  (hM.braiding.hom.app C).naturality u

/-- Naturality of `sBraidApp` (inverse) in its second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sBraidApp_inv_nat₂ (C : A) {C' D' : A} (u : C' ⟶ D') :
    (S.map u).app C ≫ (sBraidApp p n hM C D').inv = (sBraidApp p n hM C C').inv ≫ (S.obj C).map u :=
  inv_natural _ _ _ _ (sBraidApp_nat₂ ..)

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
/-- Naturality of `modBraidApp` in its first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem modBraidApp_nat₁ {M N : ModuleCat.{0} (ZMod (p ^ n))} (f : M ⟶ N)
    (M' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    ((τ).map (f ▷ M')).app C ≫ (modBraidApp p n N M' C).hom = (modBraidApp p n M M' C).hom ≫
        ((τ).map (M' ◁ f)).app C :=
  by simp only [modBraidApp, Functor.mapIso_hom, Iso.app_hom, ← NatTrans.comp_app,
    ← Functor.map_comp,
    BraidedCategory.braiding_naturality_left]

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
/-- Naturality of `modBraidApp` (inverse) in its first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem modBraidApp_inv_nat₁ {M N : ModuleCat.{0} (ZMod (p ^ n))} (f : M ⟶ N)
    (M' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    ((τ).map (M' ◁ f)).app C ≫ (modBraidApp p n N M' C).inv = (modBraidApp p n M M' C).inv ≫
        ((τ).map (f ▷ M')).app C :=
  inv_natural _ _ _ _ (modBraidApp_nat₁ ..)

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
/-- Naturality of `modBraidApp` in its second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem modBraidApp_nat₂ (M : ModuleCat.{0} (ZMod (p ^ n))) {M' N' : ModuleCat.{0} (ZMod (p ^ n))}
    (f : M' ⟶ N') (C : A) :
    ((τ).map (M ◁ f)).app C ≫ (modBraidApp p n M N' C).hom = (modBraidApp p n M M' C).hom ≫
        ((τ).map (f ▷ M)).app C :=
  by simp only [modBraidApp, Functor.mapIso_hom, Iso.app_hom, ← NatTrans.comp_app,
    ← Functor.map_comp,
    BraidedCategory.braiding_naturality_right]

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
/-- Naturality of `modBraidApp` (inverse) in its second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem modBraidApp_inv_nat₂ (M : ModuleCat.{0} (ZMod (p ^ n))) {M' N' : ModuleCat.{0} (ZMod (p ^
    n))} (f : M' ⟶ N') (C : A) :
    ((τ).map (f ▷ M)).app C ≫ (modBraidApp p n M N' C).inv = (modBraidApp p n M M' C).inv ≫
        ((τ).map (M ◁ f)).app C :=
  inv_natural _ _ _ _ (modBraidApp_nat₂ ..)

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
/-- Naturality of `modBraidApp` in its third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem modBraidApp_nat₃ (M M' : ModuleCat.{0} (ZMod (p ^ n))) {C D : A} (u : C ⟶ D) :
    ((τ).obj (MonoidalCategory.tensorObj M M')).map u ≫
        (modBraidApp p n M M' D).hom = (modBraidApp p n M M' C).hom ≫
            ((τ).obj (MonoidalCategory.tensorObj M' M)).map u :=
  ((τ).map (β_ M M').hom).naturality u

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
/-- Naturality of `modBraidApp` (inverse) in its third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem modBraidApp_inv_nat₃ (M M' : ModuleCat.{0} (ZMod (p ^ n))) {C D : A} (u : C ⟶ D) :
    ((τ).obj (MonoidalCategory.tensorObj M' M)).map u ≫
        (modBraidApp p n M M' D).inv = (modBraidApp p n M M' C).inv ≫
            ((τ).obj (MonoidalCategory.tensorObj M M')).map u :=
  inv_natural _ _ _ _ (modBraidApp_nat₃ ..)

omit [HasZeroObject A] in
/-- The `A`-part of `(u ⊗⁺ W)` for a map `u` in the first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem tensor_map_app_snd {U U' : Unitalization A p n} (u : U ⟶ U') (W : Unitalization A p n) :
    (((t).map u).app W).2 = coprod.map (coprod.map (((τ).map u.1).app W.2) (((τ).obj W.1).map u.2))
      ((S.map u.2).app W.2) := by
  dsimp [tensor, Functor.curryObj, Functor.uncurry, coprod.functor]
  simp only [Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id, coprod.map_map]

omit [HasZeroObject A] in
/-- The `A`-part of `(U ⊗⁺ g)` for a map `g` in the second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem tensor_obj_map_snd (U : Unitalization A p n) {W W' : Unitalization A p n} (g : W ⟶ W') :
    (((t).obj U).map g).2 = coprod.map (coprod.map (((τ).obj U.1).map g.2) (((τ).map g.1).app U.2))
      ((S.obj U.2).map g.2) := by
  dsimp [tensor, Functor.curryObj, Functor.uncurry, coprod.functor]
  simp only [Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id, coprod.map_map]

omit [HasZeroObject A] in
/-- The `Mod`-part of `(u ⊗⁺ W)` is `u.1 ▷ W.1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem tensor_map_app_fst {U U' : Unitalization A p n} (u : U ⟶ U') (W : Unitalization A p n) :
    (((t).map u).app W).1 = u.1 ▷ W.1 := by
  dsimp [tensor, Functor.curryObj, Functor.uncurry]
  simp only [MonoidalCategory.tensorHom_id]

omit [HasZeroObject A] in
/-- The `Mod`-part of `(U ⊗⁺ g)` is `U.1 ◁ g.1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem tensor_obj_map_fst (U : Unitalization A p n) {W W' : Unitalization A p n} (g : W ⟶ W') :
    (((t).obj U).map g).1 = U.1 ◁ g.1 := by
  dsimp [tensor, Functor.curryObj, Functor.uncurry]
  simp only [MonoidalCategory.id_tensorHom]

omit [Preadditive A] [HasZeroObject A] in
/-- `S(inl, E) ≫ S(a ⨿ b, E) = S(a, E) ≫ S(inl, E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sMap_inl_map {C D C' D' : A} (a : C ⟶ C') (b : D ⟶ D') (E : A) :
    (S.map coprod.inl).app E ≫ (S.map (coprod.map a b)).app E = (S.map a).app E ≫
      (S.map coprod.inl).app E := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← S.map_comp, ← S.map_comp, coprod.inl_map]

omit [Preadditive A] [HasZeroObject A] in
/-- `S(inr, E) ≫ S(a ⨿ b, E) = S(b, E) ≫ S(inr, E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sMap_inr_map {C D C' D' : A} (a : C ⟶ C') (b : D ⟶ D') (E : A) :
    (S.map coprod.inr).app E ≫ (S.map (coprod.map a b)).app E = (S.map b).app E ≫
      (S.map coprod.inr).app E := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← S.map_comp, ← S.map_comp, coprod.inr_map]
/-- Naturality of `sBraidApp` in its first variable, under `M ⊗ -`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sBraidApp_nat₁_map (M : ModuleCat.{0} (ZMod (p ^ n))) {C D : A} (u : C ⟶ D) (C' : A) :
    ((τ).obj M).map ((S.map u).app C') ≫ ((τ).obj M).map (sBraidApp p n hM D C').hom =
      ((τ).obj M).map (sBraidApp p n hM C C').hom ≫ ((τ).obj M).map ((S.obj C').map u) := by
  rw [← Functor.map_comp, ← Functor.map_comp, sBraidApp_nat₁]

/-- Naturality of `sBraidApp` in its second variable, under `M ⊗ -`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sBraidApp_nat₂_map (M : ModuleCat.{0} (ZMod (p ^ n))) (C : A) {C' D' : A} (u : C' ⟶ D') :
    ((τ).obj M).map ((S.obj C).map u) ≫ ((τ).obj M).map (sBraidApp p n hM C D').hom =
      ((τ).obj M).map (sBraidApp p n hM C C').hom ≫ ((τ).obj M).map ((S.map u).app C) := by
  rw [← Functor.map_comp, ← Functor.map_comp, sBraidApp_nat₂]

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
/-- Naturality of `S(u, -)`, read from left to right.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sMap_app_comp_map {P W : A} (u : P ⟶ W) {E E' : A} (h : E ⟶ E') :
    (S.map u).app E ≫ (S.obj W).map h = (S.obj P).map h ≫ (S.map u).app E' :=
  ((S.map u).naturality h).symm

/-- The summand-chase simp set.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
local macro "unitalization_chase" : tactic => `(tactic| simp only [associatorSnd, Iso.trans_hom,
    Iso.symm_hom,
  Iso.trans_inv, Iso.symm_inv, coprod.mapIso_hom, coprod.mapIso_inv, Iso.refl_hom, Iso.refl_inv,
  coprodShuffleIso, coprodSwapMidIso, coprod.associator_hom, coprod.associator_inv,
  coprod.braiding_hom, Category.assoc, coprod.inl_map_assoc, coprod.inr_map_assoc,
  coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
  coprod.inl_desc, coprod.inr_desc, Category.id_comp, Category.comp_id, Functor.map_comp,
  Functor.mapIso_hom, Functor.mapIso_inv, NatTrans.comp_app,
  inl_distT_inv, inl_distT_inv_assoc, map_inl_distT, map_inl_distT_assoc, inr_distT_inv,
  inr_distT_inv_assoc, map_inr_distT, map_inr_distT_assoc, inl_distSL_inv, inl_distSL_inv_assoc,
  map_inl_distSL, map_inl_distSL_assoc, inr_distSL_inv, inr_distSL_inv_assoc, map_inr_distSL,
  map_inr_distSL_assoc, inl_distSR_inv, inl_distSR_inv_assoc, map_inl_distSR,
  map_inl_distSR_assoc, inr_distSR_inv, inr_distSR_inv_assoc, map_inr_distSR, map_inr_distSR_assoc])

/-- `associatorSnd` on summand 1 of its source.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem assoc_s1 (X Y Z : Unitalization A p n) :
    coprod.inl ≫ (coprod.inl : _ ⟶ assocSrc p n T S X Y Z) ≫ (associatorSnd p n hM X Y Z).hom =
      (actionAssocApp p n hM X.1 Y.1 Z.2).hom ≫
        ((τ).obj X.1).map coprod.inl ≫ ((τ).obj X.1).map coprod.inl ≫ coprod.inl ≫ coprod.inl := by
  unitalization_chase

/-- `associatorSnd` on summand 2 of its source.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem assoc_s2 (X Y Z : Unitalization A p n) :
    ((τ).obj Z.1).map coprod.inl ≫ ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫
        (coprod.inl : _ ⟶ assocSrc p n T S X Y Z) ≫
      (associatorSnd p n hM X Y Z).hom =
      (actionAssocApp p n hM Z.1 X.1 Y.2).inv ≫ (modBraidApp p n Z.1 X.1 Y.2).hom ≫
          (actionAssocApp p n hM X.1 Z.1 Y.2).hom ≫
        ((τ).obj X.1).map coprod.inr ≫ ((τ).obj X.1).map coprod.inl ≫ coprod.inl ≫ coprod.inl := by
  unitalization_chase

/-- `associatorSnd` on summand 3 of its source.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem assoc_s3 (X Y Z : Unitalization A p n) :
    ((τ).obj Z.1).map coprod.inr ≫ ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫
        (coprod.inl : _ ⟶ assocSrc p n T S X Y Z) ≫
      (associatorSnd p n hM X Y Z).hom =
      (actionAssocApp p n hM Z.1 Y.1 X.2).inv ≫ (modBraidApp p n Z.1 Y.1 X.2).hom ≫
        coprod.inr ≫ coprod.inl := by
  unitalization_chase

/-- `associatorSnd` on summand 4 of its source.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem assoc_s4 (X Y Z : Unitalization A p n) :
    ((τ).obj Z.1).map coprod.inr ≫ coprod.inr ≫ (coprod.inl : _ ⟶ assocSrc p n T S X Y Z) ≫
      (associatorSnd p n hM X Y Z).hom =
      ((τ).obj Z.1).map (sBraidApp p n hM X.2 Y.2).hom ≫ (actionCompatApp p n hM Z.1 Y.2 X.2).inv ≫
        (sBraidApp p n hM (((τ).obj Z.1).obj Y.2) X.2).hom ≫
        (S.obj X.2).map coprod.inr ≫ (S.obj X.2).map coprod.inl ≫ coprod.inr := by
  unitalization_chase

/-- `associatorSnd` on summand 5 of its source.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem assoc_s5 (X Y Z : Unitalization A p n) :
    (S.map coprod.inl).app Z.2 ≫ (S.map coprod.inl).app Z.2 ≫
        (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫
      (associatorSnd p n hM X Y Z).hom =
      (actionCompatApp p n hM X.1 Y.2 Z.2).hom ≫
        ((τ).obj X.1).map coprod.inr ≫ coprod.inl ≫ coprod.inl := by
  unitalization_chase

/-- `associatorSnd` on summand 6 of its source.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem assoc_s6 (X Y Z : Unitalization A p n) :
    (S.map coprod.inr).app Z.2 ≫ (S.map coprod.inl).app Z.2 ≫
        (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫
      (associatorSnd p n hM X Y Z).hom =
      (actionCompatApp p n hM Y.1 X.2 Z.2).hom ≫ ((τ).obj Y.1).map (sBraidApp p n hM X.2 Z.2).hom ≫
        (actionCompatApp p n hM Y.1 Z.2 X.2).inv ≫
            (sBraidApp p n hM (((τ).obj Y.1).obj Z.2) X.2).hom ≫
        (S.obj X.2).map coprod.inl ≫ (S.obj X.2).map coprod.inl ≫ coprod.inr := by
  unitalization_chase

/-- `associatorSnd` on summand 7 of its source.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem assoc_s7 (X Y Z : Unitalization A p n) :
    (S.map coprod.inr).app Z.2 ≫ (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫
      (associatorSnd p n hM X Y Z).hom =
      (sAssocApp p n hM X.2 Y.2 Z.2).hom ≫
        (S.obj X.2).map coprod.inr ≫ coprod.inr := by
  unitalization_chase

include hS in
omit [HasZeroObject A] in
/-- Maps out of the source of `associatorSnd` agree if they agree on its seven summands.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem assocSrc_hom_ext (X Y Z : Unitalization A p n) {W : A} {a b : assocSrc p n T S X Y Z ⟶ W}
    (h1 : coprod.inl ≫ coprod.inl ≫ a = coprod.inl ≫ coprod.inl ≫ b)
    (h2 : ((τ).obj Z.1).map coprod.inl ≫ ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫
        a =
      ((τ).obj Z.1).map coprod.inl ≫ ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫ b)
    (h3 : ((τ).obj Z.1).map coprod.inr ≫ ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫
        a =
      ((τ).obj Z.1).map coprod.inr ≫ ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫ b)
    (h4 : ((τ).obj Z.1).map coprod.inr ≫ coprod.inr ≫ coprod.inl ≫ a =
      ((τ).obj Z.1).map coprod.inr ≫ coprod.inr ≫ coprod.inl ≫ b)
    (h5 : (S.map coprod.inl).app Z.2 ≫ (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ a =
      (S.map coprod.inl).app Z.2 ≫ (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ b)
    (h6 : (S.map coprod.inr).app Z.2 ≫ (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ a =
      (S.map coprod.inr).app Z.2 ≫ (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ b)
    (h7 : (S.map coprod.inr).app Z.2 ≫ coprod.inr ≫ a = (S.map coprod.inr).app Z.2 ≫ coprod.inr ≫
        b) :
    a = b := by
  refine coprod.hom_ext (coprod.hom_ext h1 ?_) ?_
  · refine map_coprod_hom_ext ((τ).obj Z.1) (T.preservesColimits_right _) ?_ h4
    exact map_coprod_hom_ext ((τ).obj Z.1) (T.preservesColimits_right _) h2 h3
  · refine map_coprod_hom_ext (S.flip.obj Z.2) (hS.preservesColimits_left _) ?_ h7
    exact map_coprod_hom_ext (S.flip.obj Z.2) (hS.preservesColimits_left _) h5 h6

omit [HasZeroObject A] in
/-- The `A`-part of `X ⊗⁺ Y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem tensor_obj_snd (X Y : Unitalization A p n) :
    (((t).obj X).obj Y).2 = ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj
        Y.2) :=
  rfl

omit [HasZeroObject A] in
/-- The `Mod`-part of `X ⊗⁺ Y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem tensor_obj_fst (X Y : Unitalization A p n) :
    (((t).obj X).obj Y).1 = MonoidalCategory.tensorObj X.1 Y.1 := rfl

/-- The `Mod`-part of `associatorIso` is the associator of `Mod_{ℤ/pⁿℤ}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorIso_hom_fst (X Y Z : Unitalization A p n) :
    (associatorIso p n hM X Y Z).hom.1 = (α_ X.1 Y.1 Z.1).hom := rfl

/-- The naturality chase.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
local macro "unitalization_nat_chase" : tactic => `(tactic| simp only [Category.assoc,
    coprod.inl_map_assoc,
  coprod.inr_map_assoc, coprod.inl_map, coprod.inr_map, Functor.map_comp, NatTrans.comp_app,
  map_inl_map_coprod_map_assoc, map_inr_map_coprod_map_assoc, map_inl_map_coprod_map,
  map_inr_map_coprod_map, sMap_inl_map_assoc, sMap_inr_map_assoc, sMap_inl_map, sMap_inr_map,
  NatTrans.naturality_assoc, NatTrans.naturality, assoc_s1_assoc, assoc_s2_assoc, assoc_s3_assoc,
  assoc_s4_assoc, assoc_s5_assoc, assoc_s6_assoc, assoc_s7_assoc, Functor.flip_obj_map,
  assoc_s1, assoc_s2, assoc_s3, assoc_s4, assoc_s5, assoc_s6, assoc_s7,
  MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Functor.map_id,
  NatTrans.id_app, Category.id_comp, Category.comp_id, sBraidApp_nat₁_map, sBraidApp_nat₁_map_assoc,
  sBraidApp_nat₂_map, sBraidApp_nat₂_map_assoc, actionAssocApp_nat₁_assoc,
  actionAssocApp_inv_nat₁_assoc, actionAssocApp_nat₁, actionAssocApp_inv_nat₁,
  actionAssocApp_nat₂_assoc, actionAssocApp_inv_nat₂_assoc, actionAssocApp_nat₂,
  actionAssocApp_inv_nat₂, actionAssocApp_nat₃_assoc, actionAssocApp_inv_nat₃_assoc,
  actionAssocApp_nat₃, actionAssocApp_inv_nat₃, actionCompatApp_nat₁_assoc,
  actionCompatApp_inv_nat₁_assoc, actionCompatApp_nat₁, actionCompatApp_inv_nat₁,
  actionCompatApp_nat₂_assoc, actionCompatApp_inv_nat₂_assoc, actionCompatApp_nat₂,
  actionCompatApp_inv_nat₂, actionCompatApp_nat₃_assoc, actionCompatApp_inv_nat₃_assoc,
  actionCompatApp_nat₃, actionCompatApp_inv_nat₃, sAssocApp_nat₁_assoc, sAssocApp_inv_nat₁_assoc,
  sAssocApp_nat₁, sAssocApp_inv_nat₁, sAssocApp_nat₂_assoc, sAssocApp_inv_nat₂_assoc,
  sAssocApp_nat₂, sAssocApp_inv_nat₂, sAssocApp_nat₃_assoc, sAssocApp_inv_nat₃_assoc,
  sAssocApp_nat₃, sAssocApp_inv_nat₃, sBraidApp_nat₁_assoc, sBraidApp_inv_nat₁_assoc,
  sBraidApp_nat₁, sBraidApp_inv_nat₁, sBraidApp_nat₂_assoc, sBraidApp_inv_nat₂_assoc,
  sBraidApp_nat₂, sBraidApp_inv_nat₂, modBraidApp_nat₁_assoc, modBraidApp_inv_nat₁_assoc,
  modBraidApp_nat₁, modBraidApp_inv_nat₁, modBraidApp_nat₂_assoc, modBraidApp_inv_nat₂_assoc,
  modBraidApp_nat₂, modBraidApp_inv_nat₂, modBraidApp_nat₃_assoc, modBraidApp_inv_nat₃_assoc,
  modBraidApp_nat₃, modBraidApp_inv_nat₃])

/-- Naturality of `associatorSnd` in the first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_natural_left {X X' : Unitalization A p n} (f : X ⟶ X')
    (Y Z : Unitalization A p n) :
    (coprod.map (coprod.map (((τ).map (f.1 ▷ Y.1)).app Z.2) (((τ).obj Z.1).map
        (coprod.map (coprod.map (((τ).map f.1).app Y.2) (((τ).obj Y.1).map f.2))
          ((S.map f.2).app Y.2))))
      ((S.map (coprod.map (coprod.map (((τ).map f.1).app Y.2) (((τ).obj Y.1).map f.2))
          ((S.map f.2).app Y.2))).app Z.2) : assocSrc p n T S X Y Z ⟶ assocSrc p n T S X' Y Z) ≫
      (associatorSnd p n hM X' Y Z).hom =
    (associatorSnd p n hM X Y Z).hom ≫
      (coprod.map (coprod.map (((τ).map f.1).app
          ((((τ).obj Y.1).obj Z.2 ⨿ ((τ).obj Z.1).obj Y.2) ⨿ (S.obj Y.2).obj Z.2))
          (((τ).obj (Y.1 ⊗ Z.1)).map f.2))
        ((S.map f.2).app ((((τ).obj Y.1).obj Z.2 ⨿ ((τ).obj Z.1).obj Y.2) ⨿ (S.obj Y.2).obj Z.2)) :
        assocTgt p n T S X Y Z ⟶ assocTgt p n T S X' Y Z) := by
  refine assocSrc_hom_ext p n (hS := hS) X Y Z ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> unitalization_nat_chase

/-- Naturality of `associatorSnd` in the second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_natural_middle (X : Unitalization A p n) {Y Y' : Unitalization A p n}
    (g : Y ⟶ Y') (Z : Unitalization A p n) :
    (coprod.map (coprod.map (((τ).map (X.1 ◁ g.1)).app Z.2) (((τ).obj Z.1).map
        (coprod.map (coprod.map (((τ).obj X.1).map g.2) (((τ).map g.1).app X.2))
          ((S.obj X.2).map g.2))))
      ((S.map (coprod.map (coprod.map (((τ).obj X.1).map g.2) (((τ).map g.1).app X.2))
          ((S.obj X.2).map g.2))).app Z.2) : assocSrc p n T S X Y Z ⟶ assocSrc p n T S X Y' Z) ≫
      (associatorSnd p n hM X Y' Z).hom =
    (associatorSnd p n hM X Y Z).hom ≫
      (coprod.map (coprod.map (((τ).obj X.1).map
          (coprod.map (coprod.map (((τ).map g.1).app Z.2) (((τ).obj Z.1).map g.2))
            ((S.map g.2).app Z.2)))
          (((τ).map (g.1 ▷ Z.1)).app X.2))
        ((S.obj X.2).map (coprod.map (coprod.map (((τ).map g.1).app Z.2) (((τ).obj Z.1).map g.2))
            ((S.map g.2).app Z.2))) :
        assocTgt p n T S X Y Z ⟶ assocTgt p n T S X Y' Z) := by
  refine assocSrc_hom_ext p n (hS := hS) X Y Z ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> unitalization_nat_chase
  all_goals rw [← NatTrans.naturality_assoc]; simp only [actionCompatApp_inv_nat₁_assoc,
      sBraidApp_nat₁_assoc]

/-- Naturality of `associatorSnd` in the third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_natural_right (X Y : Unitalization A p n) {Z Z' : Unitalization A p n}
    (h : Z ⟶ Z') :
    (coprod.map (coprod.map (((τ).obj (X.1 ⊗ Y.1)).map h.2) (((τ).map h.1).app
        ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)))
      ((S.obj ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)).map h.2) :
        assocSrc p n T S X Y Z ⟶ assocSrc p n T S X Y Z') ≫
      (associatorSnd p n hM X Y Z').hom =
    (associatorSnd p n hM X Y Z).hom ≫
      (coprod.map (coprod.map (((τ).obj X.1).map
          (coprod.map (coprod.map (((τ).obj Y.1).map h.2) (((τ).map h.1).app Y.2))
            ((S.obj Y.2).map h.2)))
          (((τ).map (Y.1 ◁ h.1)).app X.2))
        ((S.obj X.2).map (coprod.map (coprod.map (((τ).obj Y.1).map h.2) (((τ).map h.1).app Y.2))
            ((S.obj Y.2).map h.2))) :
        assocTgt p n T S X Y Z ⟶ assocTgt p n T S X Y Z') := by
  refine assocSrc_hom_ext p n (hS := hS) X Y Z ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> unitalization_nat_chase
  all_goals first
    | (rw [← NatTrans.naturality_assoc]; simp only [actionCompatApp_inv_nat₁_assoc,
        sBraidApp_nat₁_assoc])
    | (simp only [sMap_app_comp_map_assoc]; unitalization_nat_chase)

/-- `associatorIso` is natural in its first variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorIso_naturality_left {X X' : Unitalization A p n} (f : X ⟶ X')
    (Y Z : Unitalization A p n) :
    ((t).map (((t).map f).app Y)).app Z ≫ (associatorIso p n hM X' Y Z).hom =
      (associatorIso p n hM X Y Z).hom ≫ ((t).map f).app (((t).obj Y).obj Z) := by
  refine Prod.ext ?_ ?_
  · simp only [prod_comp_fst, associatorIso_hom_fst, tensor_map_app_fst]
    exact MonoidalCategory.associator_naturality_left f.1 Y.1 Z.1
  · simp only [prod_comp_snd, associatorIso_hom_snd, tensor_map_app_snd, tensor_map_app_fst]
    exact associatorSnd_natural_left p n hM f Y Z

/-- `associatorIso` is natural in its second variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorIso_naturality_middle (X : Unitalization A p n) {Y Y' : Unitalization A p n}
    (g : Y ⟶ Y') (Z : Unitalization A p n) :
    ((t).map (((t).obj X).map g)).app Z ≫ (associatorIso p n hM X Y' Z).hom =
      (associatorIso p n hM X Y Z).hom ≫ ((t).obj X).map (((t).map g).app Z) := by
  refine Prod.ext ?_ ?_
  · simp only [prod_comp_fst, associatorIso_hom_fst, tensor_map_app_fst, tensor_obj_map_fst]
    exact MonoidalCategory.associator_naturality_middle X.1 g.1 Z.1
  · simp only [prod_comp_snd, associatorIso_hom_snd, tensor_map_app_snd, tensor_map_app_fst,
      tensor_obj_map_snd, tensor_obj_map_fst]
    exact associatorSnd_natural_middle p n hM X g Z

/-- `associatorIso` is natural in its third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorIso_naturality_right (X Y : Unitalization A p n) {Z Z' : Unitalization A p n}
    (h : Z ⟶ Z') :
    ((t).obj (((t).obj X).obj Y)).map h ≫ (associatorIso p n hM X Y Z').hom =
      (associatorIso p n hM X Y Z).hom ≫ ((t).obj X).map (((t).obj Y).map h) := by
  refine Prod.ext ?_ ?_
  · simp only [prod_comp_fst, associatorIso_hom_fst, tensor_obj_map_fst]
    exact MonoidalCategory.associator_naturality_right X.1 Y.1 h.1
  · simp only [prod_comp_snd, associatorIso_hom_snd, tensor_obj_map_snd, tensor_obj_map_fst]
    exact associatorSnd_natural_right p n hM X Y h

/-- The associator of `⊗⁺` as a natural isomorphism `(X ⊗⁺ Y) ⊗⁺ Z ≅ X ⊗⁺ (Y ⊗⁺ Z)`, natural in
`X`, `Y` and `Z`, with components `associatorIso`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def associatorNatIso : bifunctorComp₁₂ (t) (t) ≅ bifunctorComp₂₃ (t) (t) :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => NatIso.ofComponents
    (fun Z => associatorIso p n hM X Y Z)
    fun h => associatorIso_naturality_right p n hM X Y h)
    fun g => NatTrans.ext (funext fun Z => associatorIso_naturality_middle p n hM X g Z))
    fun f => NatTrans.ext (funext fun Y => NatTrans.ext (funext fun Z =>
      associatorIso_naturality_left p n hM f Y Z))

local notation "𝕌" => ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))
local notation "ε" => zmodUnitIso p n T hS.isZModLinear

/-- The unit law of `actionCompat` on objects `M' ⊗ C`, from `compat_actionAssoc` and
`actionUnit_left`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem actionCompatApp_unit_tensorObj (M' : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A) :
    (actionCompatApp p n hM 𝕌 (((τ).obj M').obj C) C').hom ≫
        (ε).hom.app ((S.obj (((τ).obj M').obj C)).obj C') =
      (S.map ((ε).hom.app (((τ).obj M').obj C))).app C' := by
  have h0 : (S.map (actionAssocApp p n hM 𝕌 M' C).hom).app C' ≫
      (actionCompatApp p n hM 𝕌 (((τ).obj M').obj C) C').hom ≫
        ((τ).obj 𝕌).map (actionCompatApp p n hM M' C C').hom =
      (actionCompatApp p n hM (𝕌 ⊗ M') C C').hom ≫
        (actionAssocApp p n hM 𝕌 M' ((S.obj C).obj C')).hom :=
    hM.compat_actionAssoc 𝕌 M' C C'
  have h := h0 =≫ (ε).hom.app (((τ).obj M').obj ((S.obj C).obj C'))
  simp only [Category.assoc] at h
  have h1 : (actionAssocApp p n hM 𝕌 M' C).hom ≫ (ε).hom.app (((τ).obj M').obj C) =
      ((τ).map (λ_ M').hom).app C := hM.actionUnit_left M' C
  have h2 : (actionAssocApp p n hM 𝕌 M' ((S.obj C).obj C')).hom ≫
      (ε).hom.app (((τ).obj M').obj ((S.obj C).obj C')) =
      ((τ).map (λ_ M').hom).app ((S.obj C).obj C') := hM.actionUnit_left M' _
  have hn : (S.map (((τ).map (λ_ M').hom).app C)).app C' ≫ (actionCompatApp p n hM M' C C').hom =
      (actionCompatApp p n hM (𝕌 ⊗ M') C C').hom ≫ ((τ).map (λ_ M').hom).app ((S.obj C).obj C') :=
    actionCompatApp_nat₁ p n hM (λ_ M').hom C C'
  have he : ((τ).obj 𝕌).map (actionCompatApp p n hM M' C C').hom ≫
      (ε).hom.app (((τ).obj M').obj ((S.obj C).obj C')) =
      (ε).hom.app ((S.obj (((τ).obj M').obj C)).obj C') ≫
        (actionCompatApp p n hM M' C C').hom := (ε).hom.naturality _
  rw [h2, ← hn, ← h1, he, Functor.map_comp, NatTrans.comp_app, Category.assoc, cancel_epi] at h
  simpa only [← Category.assoc, cancel_mono] using h

/-- The derived unit law of `actionCompat`: `S(ℤ/pⁿ ⊗ C, C') ≅ ℤ/pⁿ ⊗ S(C, C') ≅ S(C, C')` is
`S(ℤ/pⁿ ⊗ C, C') ≅ S(C, C')`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem actionCompatApp_unit (C C' : A) :
    (actionCompatApp p n hM 𝕌 C C').hom ≫ (ε).hom.app ((S.obj C).obj C') =
      (S.map ((ε).hom.app C)).app C' := by
  have h := actionCompatApp_unit_tensorObj p n hM 𝕌 C C'
  have n1 : (S.map (((τ).obj 𝕌).map ((ε).inv.app C))).app C' ≫
      (actionCompatApp p n hM 𝕌 (((τ).obj 𝕌).obj C) C').hom =
      (actionCompatApp p n hM 𝕌 C C').hom ≫ ((τ).obj 𝕌).map ((S.map ((ε).inv.app C)).app C') :=
    actionCompatApp_nat₂ p n hM 𝕌 _ C'
  have n2 : ((τ).obj 𝕌).map ((S.map ((ε).inv.app C)).app C') ≫
      (ε).hom.app ((S.obj (((τ).obj 𝕌).obj C)).obj C') =
      (ε).hom.app ((S.obj C).obj C') ≫ (S.map ((ε).inv.app C)).app C' := (ε).hom.naturality _
  have n3 : ((τ).obj 𝕌).map ((ε).inv.app C) ≫ (ε).hom.app (((τ).obj 𝕌).obj C) =
      (ε).hom.app C ≫ (ε).inv.app C := (ε).hom.naturality _
  apply (cancel_mono ((S.map ((ε).inv.app C)).app C')).1
  rw [Category.assoc, ← n2, ← Category.assoc, ← n1, Category.assoc, h, ← NatTrans.comp_app,
    ← S.map_comp, n3, S.map_comp, NatTrans.comp_app]

/-- The `A`-part of the left unitor on the summand `ℤ/pⁿ ⊗ C` is the unit isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem leftUnitor_hom_app_snd_inl (Y : Unitalization A p n) :
    coprod.inl ≫ coprod.inl ≫ ((leftUnitor p n T hS).hom.app Y).2 = (ε).hom.app Y.2 := by
  change coprod.inl ≫ coprod.inl ≫ (coprod.desc (𝟙 _) _ ≫ coprod.desc (𝟙 _) _ ≫
    (ε).hom.app Y.2) = _
  erw [coprod.inl_desc_assoc, Category.id_comp, coprod.inl_desc_assoc, Category.id_comp]

/-- The `A`-part of the right unitor on the summand `ℤ/pⁿ ⊗ C` is the unit isomorphism.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem rightUnitor_hom_app_snd_inr (X : Unitalization A p n) :
    coprod.inr ≫ coprod.inl ≫ ((rightUnitor p n T hS).hom.app X).2 = (ε).hom.app X.2 := by
  change coprod.inr ≫ coprod.inl ≫ (coprod.desc (𝟙 _) _ ≫ coprod.desc _ (𝟙 _) ≫
    (ε).hom.app X.2) = _
  erw [coprod.inl_desc_assoc, Category.id_comp, coprod.inr_desc_assoc, Category.id_comp]

/-- At `ℤ/pⁿ`, `actionCompat` moved to the second variable through the braidings of `S` is
`S(C, ℤ/pⁿ ⊗ C') ≅ S(C, C')` after the unit law.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem actionCompatApp_braid_unit (C C' : A) :
    (actionCompatApp p n hM 𝕌 C C').hom ≫ ((τ).obj 𝕌).map (sBraidApp p n hM C C').hom ≫
        (actionCompatApp p n hM 𝕌 C' C).inv ≫ (sBraidApp p n hM (((τ).obj 𝕌).obj C') C).hom ≫
          (S.obj C).map ((ε).hom.app C') =
      (S.map ((ε).hom.app C)).app C' := by
  have d1 := actionCompatApp_unit p n hM C C'
  have d2 := actionCompatApp_unit p n hM C' C
  have he : ((τ).obj 𝕌).map (sBraidApp p n hM C C').hom ≫ (ε).hom.app ((S.obj C').obj C) =
      (ε).hom.app ((S.obj C).obj C') ≫ (sBraidApp p n hM C C').hom := (ε).hom.naturality _
  have hsym : (sBraidApp p n hM C C').hom ≫ (sBraidApp p n hM C' C).hom = 𝟙 _ :=
    hM.symmetry C C'
  rw [← sBraidApp_nat₁, ← d2, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% he, reassoc_of% d1]
  have := congrArg ((S.map ((ε).hom.app C)).app C' ≫ ·) hsym
  exact this.trans (Category.comp_id _)

variable (hS) in
/-- The `A`-part of the left unitor at `Y`, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
noncomputable def leftUnitorSnd (Y : Unitalization A p n) :
    (((τ).obj (unit A p n).1).obj Y.2 ⨿ ((τ).obj Y.1).obj (unit A p n).2) ⨿
      (S.obj (unit A p n).2).obj Y.2 ⟶ Y.2 :=
  ((leftUnitor p n T hS).hom.app Y).2

variable (hS) in
/-- The `A`-part of the right unitor at `X`, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
noncomputable def rightUnitorSnd (X : Unitalization A p n) :
    (((τ).obj X.1).obj (unit A p n).2 ⨿ ((τ).obj (unit A p n).1).obj X.2) ⨿
      (S.obj X.2).obj (unit A p n).2 ⟶ X.2 :=
  ((rightUnitor p n T hS).hom.app X).2

/-- The `Mod`-part of the left unitor at `Y`, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
abbrev leftUnitorFst (Y : Unitalization A p n) : (unit A p n).1 ⊗ Y.1 ⟶ Y.1 := (λ_ Y.1).hom

/-- The `Mod`-part of the right unitor at `X`, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
abbrev rightUnitorFst (X : Unitalization A p n) : X.1 ⊗ (unit A p n).1 ⟶ X.1 := (ρ_ X.1).hom

/-- `leftUnitorSnd` on the summand `ℤ/pⁿ ⊗ C`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem leftUnitorSnd_inl (Y : Unitalization A p n) :
    coprod.inl ≫ coprod.inl ≫ leftUnitorSnd p n hS Y = (ε).hom.app Y.2 :=
  leftUnitor_hom_app_snd_inl p n Y

/-- `rightUnitorSnd` on the summand `ℤ/pⁿ ⊗ C`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem rightUnitorSnd_inr (X : Unitalization A p n) :
    coprod.inr ≫ coprod.inl ≫ rightUnitorSnd p n hS X = (ε).hom.app X.2 :=
  rightUnitor_hom_app_snd_inr p n X

/-- The triangle identity of `⊗⁺` on `A`-parts, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_triangle (X Y : Unitalization A p n) :
    (associatorSnd p n hM X (unit A p n) Y).hom ≫
      (coprod.map (coprod.map (((τ).obj X.1).map (leftUnitorSnd p n hS Y))
          (((τ).map (leftUnitorFst p n Y)).app X.2))
          ((S.obj X.2).map (leftUnitorSnd p n hS Y)) : assocTgt p n T S X (unit A p n) Y ⟶
        (((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2) =
      (coprod.map (coprod.map (((τ).map (rightUnitorFst p n X)).app Y.2)
          (((τ).obj Y.1).map (rightUnitorSnd p n hS X)))
          ((S.map (rightUnitorSnd p n hS X)).app Y.2) : assocSrc p n T S X (unit A p n) Y ⟶
        (((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2) := by
  have hT : ∀ (M : ModuleCat.{0} (ZMod (p ^ n))) {I : A}, IsInitial I →
      IsInitial (((τ).obj M).obj I) := fun M I hI =>
    have := T.preservesColimits_right
      ((ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n)))).obj M)
    IsInitial.isInitialObj (T.tensor.obj
      ((ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n)))).obj M)) _ hI
  have hSl : ∀ {I : A}, IsInitial I → ∀ C : A, IsInitial ((S.obj I).obj C) := fun hI C =>
    have := hS.preservesColimits_left C
    IsInitial.isInitialObj (S.flip.obj C) _ hI
  refine assocSrc_hom_ext p n (hS := hS) X (unit A p n) Y ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hr : (actionAssocApp p n hM X.1 (unit A p n).1 Y.2).hom ≫
        ((τ).obj X.1).map ((ε).hom.app Y.2) = ((τ).map (rightUnitorFst p n X)).app Y.2 :=
      hM.actionUnit_right X.1 Y.2
    simp only [assoc_s1_assoc]
    simp only [coprod.inl_map_assoc, coprod.inl_map, ← Functor.map_comp_assoc,
      leftUnitorSnd_inl, reassoc_of% hr]
  · exact (hT Y.1 (zmodTensorZeroIsInitial p n T X.1)).hom_ext _ _
  · have k : (modBraidApp p n Y.1 (unit A p n).1 X.2).hom ≫ ((τ).map (λ_ Y.1).hom).app X.2 =
        ((τ).map (ρ_ Y.1).hom).app X.2 := by
      change ((τ).map (β_ Y.1 (𝟙_ _)).hom).app X.2 ≫ ((τ).map (λ_ Y.1).hom).app X.2 = _
      rw [← NatTrans.comp_app, ← Functor.map_comp, braiding_leftUnitor]
    have hr : (actionAssocApp p n hM Y.1 (unit A p n).1 X.2).hom ≫
        ((τ).obj Y.1).map ((ε).hom.app X.2) = ((τ).map (rightUnitorFst p n Y)).app X.2 :=
      hM.actionUnit_right Y.1 X.2
    simp only [assoc_s3_assoc]
    simp only [coprod.inr_map_assoc, coprod.inl_map, ← Functor.map_comp_assoc, rightUnitorSnd_inr,
      Iso.inv_comp_eq, reassoc_of% hr]
    rw [← Category.assoc]
    exact congrArg (· ≫ coprod.inr ≫ coprod.inl) k
  · exact (hT Y.1 (sZeroRightIsInitial p n hS X.2)).hom_ext _ _
  · exact (hSl (zmodTensorZeroIsInitial p n T X.1) Y.2).hom_ext _ _
  · simp only [assoc_s6_assoc]
    simp only [coprod.inr_map, ← Functor.map_comp_assoc, ← NatTrans.comp_app_assoc,
      rightUnitorSnd_inr, leftUnitorSnd_inl, ← Functor.map_comp]
    exact (reassoc_of% (actionCompatApp_braid_unit p n hM X.2 Y.2)) _
  · exact (hSl (sZeroRightIsInitial p n hS X.2) Y.2).hom_ext _ _

/-- The triangle identity of `⊗⁺`: `associatorIso` followed by `X ⊗⁺ λ` is `ρ ⊗⁺ Y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorIso_triangle (X Y : Unitalization A p n) :
    (associatorIso p n hM X (unit A p n) Y).hom ≫
        ((t).obj X).map ((leftUnitor p n T hS).hom.app Y) =
      ((t).map ((rightUnitor p n T hS).hom.app X)).app Y := by
  refine Prod.ext ?_ ?_
  · simp only [prod_comp_fst, associatorIso_hom_fst, tensor_obj_map_fst, tensor_map_app_fst]
    exact MonoidalCategory.triangle X.1 Y.1
  simp only [prod_comp_snd, associatorIso_hom_snd, tensor_obj_map_snd, tensor_map_app_snd]
  exact associatorSnd_triangle p n hM X Y

omit [Preadditive A] [HasZeroObject A] in
/-- `G(inl) ≫ G(desc f g) = G(f)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inl_desc {B : Type*} [Category B] (G : A ⥤ B) {X Y W : A} (f : X ⟶ W)
    (g : Y ⟶ W) : G.map coprod.inl ≫ G.map (coprod.desc f g) = G.map f := by
  rw [← G.map_comp, coprod.inl_desc]

omit [Preadditive A] [HasZeroObject A] in
/-- `G(inr) ≫ G(desc f g) = G(g)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem map_inr_desc {B : Type*} [Category B] (G : A ⥤ B) {X Y W : A} (f : X ⟶ W)
    (g : Y ⟶ W) : G.map coprod.inr ≫ G.map (coprod.desc f g) = G.map g := by
  rw [← G.map_comp, coprod.inr_desc]

omit [Preadditive A] [HasZeroObject A] in
/-- `S(inl, E) ≫ S(desc f g, E) = S(f, E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sMap_inl_desc {X Y W : A} (f : X ⟶ W) (g : Y ⟶ W) (E : A) :
    (S.map coprod.inl).app E ≫ (S.map (coprod.desc f g)).app E = (S.map f).app E := by
  rw [← NatTrans.comp_app, ← S.map_comp, coprod.inl_desc]

omit [Preadditive A] [HasZeroObject A] in
/-- `S(inr, E) ≫ S(desc f g, E) = S(g, E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sMap_inr_desc {X Y W : A} (f : X ⟶ W) (g : Y ⟶ W) (E : A) :
    (S.map coprod.inr).app E ≫ (S.map (coprod.desc f g)).app E = (S.map g).app E := by
  rw [← NatTrans.comp_app, ← S.map_comp, coprod.inr_desc]

/-- The braiding of `S` is an involution, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sBraidApp_symm (C C' : A) :
    (sBraidApp p n hM C C').hom ≫ (sBraidApp p n hM C' C).hom = 𝟙 _ := hM.symmetry C C'

/-- The braiding of `S` is an involution, under a functor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sBraidApp_symm_map {B : Type*} [Category B] (G : A ⥤ B) (C C' : A) :
    G.map (sBraidApp p n hM C C').hom ≫ G.map (sBraidApp p n hM C' C).hom = 𝟙 _ := by
  rw [← G.map_comp, sBraidApp_symm, G.map_id]

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
variable (T) in
/-- The braiding of `Mod_{ℤ/pⁿ}` acting on `C` is an involution.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem modBraidApp_symm (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    (modBraidApp (T := T) p n M M' C).hom ≫ (modBraidApp (T := T) p n M' M C).hom = 𝟙 _ := by
  rw [modBraidApp, modBraidApp, Iso.app_hom, Iso.app_hom, Functor.mapIso_hom,
    Functor.mapIso_hom, ← NatTrans.comp_app, ← Functor.map_comp, SymmetricCategory.symmetry,
    Functor.map_id, NatTrans.id_app]

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
variable (T) in
/-- `modBraidApp` followed by the braiding of `Mod_{ℤ/pⁿ}` back is the identity.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem modBraidApp_hom_braiding (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    (modBraidApp (T := T) p n M M' C).hom ≫ ((τ).map (β_ M' M).hom).app C = 𝟙 _ :=
  modBraidApp_symm p n T M M' C

/-- The hexagon of `S`, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_hexagon (C C' C'' : A) :
    (sAssocApp p n hM C C' C'').hom ≫ (sBraidApp p n hM C ((S.obj C').obj C'')).hom ≫
        (sAssocApp p n hM C' C'' C).hom =
      (S.map (sBraidApp p n hM C C').hom).app C'' ≫ (sAssocApp p n hM C' C C'').hom ≫
        (S.obj C').map (sBraidApp p n hM C C'').hom :=
  hM.hexagon C C' C''

variable (T S) in
/-- `X ⊗⁺ Y` as a clean object: `(M ⊗ M', (M ⊗ C' ⨿ M' ⊗ C) ⨿ S(C, C'))`, which is
`((tensor p n T S hS).obj X).obj Y` by definition.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
abbrev tensorObjClean (X Y : Unitalization A p n) : Unitalization A p n :=
  (X.1 ⊗ Y.1, (((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)

/-- The `A`-part of the braiding of `⊗⁺`, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def braidSnd (X Y : Unitalization A p n) :
    (tensorObjClean p n T S X Y).2 ⟶ (tensorObjClean p n T S Y X).2 :=
  coprod.map (coprod.braiding _ _).hom (sBraidApp p n hM X.2 Y.2).hom

/-- The `A`-part of `braidingIso` is `braidSnd`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem braidingIso_hom_snd (X Y : Unitalization A p n) :
    (braidingIso p n hM X Y).hom.2 = braidSnd p n hM X Y := rfl

/-- The `Mod`-part of `braidingIso` is the braiding of `Mod_{ℤ/pⁿℤ}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem braidingIso_hom_fst (X Y : Unitalization A p n) :
    (braidingIso p n hM X Y).hom.1 = (β_ X.1 Y.1).hom := rfl

/-- The coherence-chase simp set for the braiding.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
local macro "unitalization_braid_chase" : tactic => `(tactic| simp only [coprod.inl_desc_assoc,
  coprod.inr_desc_assoc, coprod.inl_desc, coprod.inr_desc, map_inl_desc_assoc, map_inr_desc_assoc,
  sMap_inl_desc_assoc, sMap_inr_desc_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
  sBraidApp_symm_assoc, sBraidApp_symm_map_assoc, modBraidApp_symm_assoc])

/-- The hexagon identity of `⊗⁺` on `A`-parts, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_hexagon (X Y Z : Unitalization A p n) :
    (associatorSnd p n hM X Y Z).hom ≫
      (coprod.map (coprod.braiding _ _).hom
          (sBraidApp p n hM X.2 (tensorObjClean p n T S Y Z).2).hom :
        assocTgt p n T S X Y Z ⟶ assocSrc p n T S Y Z X) ≫
      (associatorSnd p n hM Y Z X).hom =
    (coprod.map (coprod.map (((τ).map (β_ X.1 Y.1).hom).app Z.2)
        (((τ).obj Z.1).map (braidSnd p n hM X Y))) ((S.map (braidSnd p n hM X Y)).app Z.2) :
        assocSrc p n T S X Y Z ⟶ assocSrc p n T S Y X Z) ≫
      (associatorSnd p n hM Y X Z).hom ≫
      (coprod.map (coprod.map (((τ).obj Y.1).map (braidSnd p n hM X Z))
        (((τ).map (β_ X.1 Z.1).hom).app Y.2)) ((S.obj Y.2).map (braidSnd p n hM X Z)) :
        assocTgt p n T S Y X Z ⟶ assocTgt p n T S Y Z X) := by
  refine assocSrc_hom_ext p n (hS := hS) X Y Z ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp only [braidSnd, coprod.braiding_hom]
  all_goals try unitalization_nat_chase
  all_goals try unitalization_braid_chase
  all_goals try unitalization_nat_chase
  all_goals try unitalization_braid_chase
  all_goals first
    | rfl
    | simp only [modBraidApp_hom_braiding_assoc]
    | simp only [sAssocApp_hexagon_assoc]

/-- The hexagon identity of `⊗⁺`: `associatorIso`, then the braiding with `Y ⊗⁺ Z`, then
`associatorIso` is `(β ⊗⁺ Z)`, then `associatorIso`, then `(Y ⊗⁺ β)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorIso_hexagon (X Y Z : Unitalization A p n) :
    (associatorIso p n hM X Y Z).hom ≫ (braidingIso p n hM X (((t).obj Y).obj Z)).hom ≫
        (associatorIso p n hM Y Z X).hom =
      ((t).map (braidingIso p n hM X Y).hom).app Z ≫ (associatorIso p n hM Y X Z).hom ≫
        ((t).obj Y).map (braidingIso p n hM X Z).hom := by
  refine Prod.ext ?_ ?_
  · simp only [prod_comp_fst, associatorIso_hom_fst, braidingIso_hom_fst, tensor_map_app_fst,
      tensor_obj_map_fst]
    exact BraidedCategory.hexagon_forward X.1 Y.1 Z.1
  · simp only [prod_comp_snd, associatorIso_hom_snd, braidingIso_hom_snd, tensor_map_app_snd,
      tensor_obj_map_snd, braidingIso_hom_fst]
    exact associatorSnd_hexagon p n hM X Y Z

/-- The braiding of `⊗⁺` is symmetric: `X ⊗⁺ Y ≅ Y ⊗⁺ X ≅ X ⊗⁺ Y` is the identity (the
braidings of `Mod_{ℤ/pⁿℤ}`, of `⨿` and of `S` are involutions).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem braidingIso_symmetry (X Y : Unitalization A p n) :
    (braidingIso p n hM X Y).hom ≫ (braidingIso p n hM Y X).hom = 𝟙 _ := by
  refine Prod.ext (SymmetricCategory.symmetry X.1 Y.1) ?_
  change coprod.map (coprod.braiding _ _).hom ((hM.braiding.hom.app X.2).app Y.2) ≫
      coprod.map (coprod.braiding _ _).hom ((hM.braiding.hom.app Y.2).app X.2) = 𝟙 _
  rw [coprod.map_map, coprod.symmetry, hM.symmetry, coprod.map_id_id]

local notation "𝔞" => actionAssocApp p n hM
local notation "𝔠" => actionCompatApp p n hM
local notation "𝔰" => sAssocApp p n hM
local notation "𝔟" => sBraidApp p n hM
local notation "𝔪" => modBraidApp (T := T) p n

/-- The action pentagon of `actionAssoc`, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_pentagon (M M' M'' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    ((τ).map (α_ M M' M'').hom).app C ≫ (𝔞 M (M' ⊗ M'') C).hom ≫
        ((τ).obj M).map (𝔞 M' M'' C).hom =
      (𝔞 (M ⊗ M') M'' C).hom ≫ (𝔞 M M' (((τ).obj M'').obj C)).hom :=
  hM.actionPentagon M M' M'' C

/-- The action pentagon, solved for `M ⊗ actionAssoc`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_pentagon_solve₁ (M M' M'' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    (𝔞 M (M' ⊗ M'') C).hom ≫ ((τ).obj M).map (𝔞 M' M'' C).hom =
      ((τ).map (α_ M M' M'').inv).app C ≫ (𝔞 (M ⊗ M') M'' C).hom ≫
        (𝔞 M M' (((τ).obj M'').obj C)).hom := by
  rw [← actionAssocApp_pentagon, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    Iso.inv_hom_id, Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- The action pentagon, solved for `actionAssoc` at `M ⊗ M'` followed by `M ⊗ actionAssoc⁻¹`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_pentagon_solve₂ (M M' M'' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    (𝔞 (M ⊗ M') M'' C).hom ≫ (𝔞 M M' (((τ).obj M'').obj C)).hom ≫
        ((τ).obj M).map (𝔞 M' M'' C).inv =
      ((τ).map (α_ M M' M'').hom).app C ≫ (𝔞 M (M' ⊗ M'') C).hom := by
  rw [← actionAssocApp_pentagon_assoc, Iso.map_hom_inv_id, Category.comp_id]

/-- `compat_actionAssoc` on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_actionAssoc (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A) :
    (S.map (𝔞 M M' C).hom).app C' ≫ (𝔠 M (((τ).obj M').obj C) C').hom ≫
        ((τ).obj M).map (𝔠 M' C C').hom =
      (𝔠 (M ⊗ M') C C').hom ≫ (𝔞 M M' ((S.obj C).obj C')).hom :=
  hM.compat_actionAssoc M M' C C'

/-- `compat_associator` on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_sAssoc (M : ModuleCat.{0} (ZMod (p ^ n))) (C C' C'' : A) :
    (S.map (𝔠 M C C').hom).app C'' ≫ (𝔠 M ((S.obj C).obj C') C'').hom ≫
        ((τ).obj M).map (𝔰 C C' C'').hom =
      (𝔰 (((τ).obj M).obj C) C' C'').hom ≫ (𝔠 M C ((S.obj C').obj C'')).hom :=
  hM.compat_associator M C C' C''

/-- The pentagon of `S`, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_pentagon (C₁ C₂ C₃ C₄ : A) :
    (S.map (𝔰 C₁ C₂ C₃).hom).app C₄ ≫ (𝔰 C₁ ((S.obj C₂).obj C₃) C₄).hom ≫
        (S.obj C₁).map (𝔰 C₂ C₃ C₄).hom =
      (𝔰 ((S.obj C₁).obj C₂) C₃ C₄).hom ≫ (𝔰 C₁ C₂ ((S.obj C₃).obj C₄)).hom :=
  hM.pentagon C₁ C₂ C₃ C₄

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
/-- `S(e, E) ≫ S(e⁻¹, E)` is the identity.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sMap_hom_inv_app {C D : A} (e : C ≅ D) (E : A) :
    (S.map e.hom).app E ≫ (S.map e.inv).app E = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← S.map_comp, e.hom_inv_id, S.map_id, NatTrans.id_app]

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
/-- `S(e⁻¹, E) ≫ S(e, E)` is the identity.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sMap_inv_hom_app {C D : A} (e : C ≅ D) (E : A) :
    (S.map e.inv).app E ≫ (S.map e.hom).app E = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← S.map_comp, e.inv_hom_id, S.map_id, NatTrans.id_app]

/-- The braiding of `S` is an involution, in the first variable of `S`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sBraidApp_symm_sMap (C C' E : A) :
    (S.map (𝔟 C C').hom).app E ≫ (S.map (𝔟 C' C).hom).app E = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← S.map_comp, sBraidApp_symm, S.map_id, NatTrans.id_app]

/-- The braiding of `S` is an involution, under two functors.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sBraidApp_symm_map₂ {B B' : Type*} [Category B] [Category B'] (G : A ⥤ B) (H : B ⥤ B')
    (C C' : A) :
    H.map (G.map (𝔟 C C').hom) ≫ H.map (G.map (𝔟 C' C).hom) = 𝟙 _ := by
  rw [← H.map_comp, sBraidApp_symm_map, H.map_id]

/-- The hexagon of `S`, under a functor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_hexagon_map {B : Type*} [Category B] (G : A ⥤ B) (C C' C'' : A) :
    G.map (𝔰 C C' C'').hom ≫ G.map (𝔟 C ((S.obj C').obj C'')).hom ≫ G.map (𝔰 C' C'' C).hom =
      G.map ((S.map (𝔟 C C').hom).app C'') ≫ G.map (𝔰 C' C C'').hom ≫
        G.map ((S.obj C').map (𝔟 C C'').hom) := by
  simp only [← Functor.map_comp, sAssocApp_hexagon]

/-- `compat_actionAssoc`, solved for `actionCompat⁻¹` at `M ⊗ M'`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_inv_actionAssoc (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A) :
    (𝔠 (M ⊗ M') C C').inv ≫ (S.map (𝔞 M M' C).hom).app C' =
      (𝔞 M M' ((S.obj C).obj C')).hom ≫ ((τ).obj M).map (𝔠 M' C C').inv ≫
        (𝔠 M (((τ).obj M').obj C) C').inv := by
  rw [Iso.inv_comp_eq, ← actionCompatApp_actionAssoc_assoc, Iso.map_hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- `compat_actionAssoc`, solved for `S(actionAssoc⁻¹, C') ≫ actionCompat` at `M ⊗ M'`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_actionAssoc_inv (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A) :
    (S.map (𝔞 M M' C).inv).app C' ≫ (𝔠 (M ⊗ M') C C').hom =
      (𝔠 M (((τ).obj M').obj C) C').hom ≫ ((τ).obj M).map (𝔠 M' C C').hom ≫
        (𝔞 M M' ((S.obj C).obj C')).inv := by
  rw [← cancel_epi ((S.map (𝔞 M M' C).hom).app C'), sMap_hom_inv_app_assoc,
    actionCompatApp_actionAssoc_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `compat_associator`, solved for `actionCompat⁻¹` at `S(C, C')`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_inv_sAssoc (M : ModuleCat.{0} (ZMod (p ^ n))) (C C' C'' : A) :
    (𝔠 M ((S.obj C).obj C') C'').inv ≫ (S.map (𝔠 M C C').inv).app C'' =
      ((τ).obj M).map (𝔰 C C' C'').hom ≫ (𝔠 M C ((S.obj C').obj C'')).inv ≫
        (𝔰 (((τ).obj M).obj C) C' C'').inv := by
  rw [← cancel_epi ((S.map (𝔠 M C C').hom).app C'' ≫ (𝔠 M ((S.obj C).obj C') C'').hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, sMap_hom_inv_app, actionCompatApp_sAssoc_assoc,
    Iso.hom_inv_id]

/-- `actionCompat⁻¹` at `S(C, C')`, through `compat_associator`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem actionCompatApp_inv_eq (M : ModuleCat.{0} (ZMod (p ^ n))) (C C' C'' : A) :
    (𝔠 M ((S.obj C).obj C') C'').inv =
      ((τ).obj M).map (𝔰 C C' C'').hom ≫ (𝔠 M C ((S.obj C').obj C'')).inv ≫
        (𝔰 (((τ).obj M).obj C) C' C'').inv ≫ (S.map (𝔠 M C C').hom).app C'' := by
  rw [← actionCompatApp_inv_sAssoc_assoc, sMap_inv_hom_app, Category.comp_id]

/-- `compat_associator`, solved for `actionCompat` at `S(C, C')`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_sAssoc_solve (M : ModuleCat.{0} (ZMod (p ^ n))) (C C' C'' : A) :
    (𝔠 M ((S.obj C).obj C') C'').hom ≫ ((τ).obj M).map (𝔰 C C' C'').hom =
      (S.map (𝔠 M C C').inv).app C'' ≫ (𝔰 (((τ).obj M).obj C) C' C'').hom ≫
        (𝔠 M C ((S.obj C').obj C'')).hom := by
  rw [← cancel_epi ((S.map (𝔠 M C C').hom).app C''), actionCompatApp_sAssoc,
    sMap_hom_inv_app_assoc]

/-- The reverse hexagon of `S`: the braiding of `S(C₁, C₂)` with `C₃`, from the hexagon and the
symmetry of `S`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem sBraidApp_tensor_left (C₁ C₂ C₃ : A) :
    (𝔟 ((S.obj C₁).obj C₂) C₃).hom = (𝔰 C₁ C₂ C₃).hom ≫ (S.obj C₁).map (𝔟 C₂ C₃).hom ≫
      (𝔰 C₁ C₃ C₂).inv ≫ (S.map (𝔟 C₁ C₃).hom).app C₂ ≫ (𝔰 C₃ C₁ C₂).hom := by
  have hx := sAssocApp_hexagon p n hM C₃ C₁ C₂
  rw [← Iso.eq_inv_comp] at hx
  rw [← cancel_epi (𝔟 C₃ ((S.obj C₁).obj C₂)).hom, sBraidApp_symm, reassoc_of% hx]
  simp only [Category.assoc, sBraidApp_symm_map_assoc, Iso.hom_inv_id_assoc,
    sBraidApp_symm_sMap_assoc, Iso.inv_hom_id]

/-- Two ways of reversing `S(S(C₁, C₂), C₃)` agree (hexagon and reverse hexagon of `S`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_braid_block (C₁ C₂ C₃ : A) :
    (𝔰 C₁ C₂ C₃).hom ≫ (𝔟 C₁ ((S.obj C₂).obj C₃)).hom ≫ (S.map (𝔟 C₂ C₃).hom).app C₁ ≫
        (𝔰 C₃ C₂ C₁).hom =
      (𝔟 ((S.obj C₁).obj C₂) C₃).hom ≫ (S.obj C₃).map (𝔟 C₁ C₂).hom := by
  have hx := sAssocApp_hexagon p n hM C₁ C₃ C₂
  rw [← Iso.eq_inv_comp] at hx
  rw [← sBraidApp_nat₂_assoc, hx, sBraidApp_tensor_left]
  simp only [Category.assoc]

/-- `sAssocApp_braid_block` under a functor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_braid_block_map {B : Type*} [Category B] (G : A ⥤ B) (C₁ C₂ C₃ : A) :
    G.map (𝔰 C₁ C₂ C₃).hom ≫ G.map (𝔟 C₁ ((S.obj C₂).obj C₃)).hom ≫
        G.map ((S.map (𝔟 C₂ C₃).hom).app C₁) ≫ G.map (𝔰 C₃ C₂ C₁).hom =
      G.map (𝔟 ((S.obj C₁).obj C₂) C₃).hom ≫ G.map ((S.obj C₃).map (𝔟 C₁ C₂).hom) := by
  simp only [← Functor.map_comp, sAssocApp_braid_block]

/-- Two ways of moving `D` past `S(C₁, C₂)` agree (hexagon and reverse hexagon of `S`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem sAssocApp_braid_block₂ (D C₁ C₂ : A) :
    (S.obj D).map (𝔟 C₁ C₂).hom ≫ (𝔰 D C₂ C₁).inv ≫ (S.map (𝔟 D C₂).hom).app C₁ ≫
        (𝔟 ((S.obj C₂).obj D) C₁).hom =
      (𝔟 D ((S.obj C₁).obj C₂)).hom ≫ (𝔰 C₁ C₂ D).hom := by
  rw [sBraidApp_nat₁, sBraidApp_tensor_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, sBraidApp_symm_map_assoc]
  rw [← sAssocApp_hexagon, Iso.inv_hom_id_assoc]

/-- Two ways of moving `C₁` past `D` in `S(S(D, C₁), C₃)` agree (reverse hexagon of `S`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem sAssocApp_braid_block₃ (D C₁ C₃ : A) :
    (𝔰 D C₁ C₃).hom ≫ (S.obj D).map (𝔟 C₁ C₃).hom ≫ (𝔰 D C₃ C₁).inv ≫
        (𝔟 ((S.obj D).obj C₃) C₁).hom =
      (S.map (𝔟 D C₁).hom).app C₃ ≫ (𝔰 C₁ D C₃).hom := by
  rw [sBraidApp_tensor_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, sBraidApp_symm_map_assoc,
    Iso.hom_inv_id_assoc]

/-- The compatibility `M ⊗ S(C, C') ≅ S(C, M ⊗ C')` of the action with the second variable of `S`
(through the braiding of `S`) is natural in `M`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem rightCompat_nat₁ {M N : ModuleCat.{0} (ZMod (p ^ n))} (f : M ⟶ N) (C C' : A) :
    ((τ).map f).app ((S.obj C).obj C') ≫ ((τ).obj N).map (𝔟 C C').hom ≫ (𝔠 N C' C).inv ≫
        (𝔟 (((τ).obj N).obj C') C).hom =
      ((τ).obj M).map (𝔟 C C').hom ≫ (𝔠 M C' C).inv ≫ (𝔟 (((τ).obj M).obj C') C).hom ≫
        (S.obj C).map (((τ).map f).app C') := by
  rw [← sBraidApp_nat₁, ← actionCompatApp_inv_nat₁_assoc, NatTrans.naturality_assoc]

/-- `rightCompat_nat₁` at the braiding of `Mod_{ℤ/pⁿ}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem rightCompat_modBraid (N M : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A) :
    (𝔪 N M ((S.obj C).obj C')).hom ≫ ((τ).obj (M ⊗ N)).map (𝔟 C C').hom ≫
        (𝔠 (M ⊗ N) C' C).inv ≫ (𝔟 (((τ).obj (M ⊗ N)).obj C') C).hom =
      ((τ).obj (N ⊗ M)).map (𝔟 C C').hom ≫ (𝔠 (N ⊗ M) C' C).inv ≫
        (𝔟 (((τ).obj (N ⊗ M)).obj C') C).hom ≫ (S.obj C).map (𝔪 N M C').hom :=
  rightCompat_nat₁ p n hM (β_ N M).hom C C'

/-- The actions on the two variables of `S` commute up to the braiding of `Mod_{ℤ/pⁿ}`
(`compat_braiding`, rearranged).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_rightCompat (M N : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A) :
    ((τ).obj N).map (𝔠 M C C').hom ≫ (𝔞 N M ((S.obj C).obj C')).inv ≫
        (𝔪 N M ((S.obj C).obj C')).hom ≫ (𝔞 M N ((S.obj C).obj C')).hom ≫
        ((τ).obj M).map (((τ).obj N).map (𝔟 C C').hom) ≫ ((τ).obj M).map (𝔠 N C' C).inv ≫
        ((τ).obj M).map (𝔟 (((τ).obj N).obj C') C).hom =
      ((τ).obj N).map (𝔟 (((τ).obj M).obj C) C').hom ≫ (𝔠 N C' (((τ).obj M).obj C)).inv ≫
        (𝔟 (((τ).obj N).obj C') (((τ).obj M).obj C)).hom ≫
        (𝔠 M C (((τ).obj N).obj C')).hom := by
  have h : (𝔠 M C (((τ).obj N).obj C')).hom ≫ ((τ).obj M).map
        ((𝔟 C (((τ).obj N).obj C')).hom ≫ (𝔠 N C' C).hom ≫ ((τ).obj N).map (𝔟 C' C).hom) =
      (𝔟 (((τ).obj M).obj C) (((τ).obj N).obj C')).hom ≫
        (𝔠 N C' (((τ).obj M).obj C)).hom ≫
        ((τ).obj N).map ((𝔟 C' (((τ).obj M).obj C)).hom ≫ (𝔠 M C C').hom) ≫
        (𝔞 N M ((S.obj C).obj C')).inv ≫ (𝔪 N M ((S.obj C).obj C')).hom ≫
        (𝔞 M N ((S.obj C).obj C')).hom :=
    hM.compat_braiding M N C C'
  have h' := h =≫ (((τ).obj M).map (((τ).obj N).map (𝔟 C C').hom) ≫
    ((τ).obj M).map (𝔠 N C' C).inv ≫ ((τ).obj M).map (𝔟 (((τ).obj N).obj C') C).hom)
  simp only [Category.assoc, Functor.map_comp, sBraidApp_symm_map₂_assoc,
    Iso.map_hom_inv_id_assoc, sBraidApp_symm_map, Category.comp_id] at h'
  rw [h']
  simp only [Category.assoc, sBraidApp_symm_assoc, Iso.inv_hom_id_assoc,
    sBraidApp_symm_map_assoc]

/-- The compatibility of the action with the second variable of `S` is compatible with
`actionAssoc` (from `compat_actionAssoc`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem rightCompat_actionAssoc (M N : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A) :
    ((τ).obj (M ⊗ N)).map (𝔟 C C').hom ≫ (𝔠 (M ⊗ N) C' C).inv ≫
        (𝔟 (((τ).obj (M ⊗ N)).obj C') C).hom ≫ (S.obj C).map (𝔞 M N C').hom =
      (𝔞 M N ((S.obj C).obj C')).hom ≫ ((τ).obj M).map (((τ).obj N).map (𝔟 C C').hom) ≫
        ((τ).obj M).map (𝔠 N C' C).inv ≫ ((τ).obj M).map (𝔟 (((τ).obj N).obj C') C).hom ≫
        ((τ).obj M).map (𝔟 C (((τ).obj N).obj C')).hom ≫
        (𝔠 M (((τ).obj N).obj C') C).inv ≫
        (𝔟 (((τ).obj M).obj (((τ).obj N).obj C')) C).hom := by
  rw [← sBraidApp_nat₁, actionCompatApp_inv_actionAssoc_assoc, ← actionAssocApp_nat₃_assoc]
  simp only [sBraidApp_symm_map_assoc]

/-- A pentagon summand: `actionCompatApp_rightCompat` followed by `actionAssoc` in the second
variable of `S`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_rightCompat_actionAssoc (N M : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A) :
    ((τ).obj N).map (𝔠 M C C').hom ≫ (𝔞 N M ((S.obj C).obj C')).inv ≫
        ((τ).obj (N ⊗ M)).map (𝔟 C C').hom ≫ (𝔠 (N ⊗ M) C' C).inv ≫
        (𝔟 (((τ).obj (N ⊗ M)).obj C') C).hom ≫ (S.obj C).map (𝔪 N M C').hom ≫
        (S.obj C).map (𝔞 M N C').hom =
      ((τ).obj N).map (𝔟 (((τ).obj M).obj C) C').hom ≫ (𝔠 N C' (((τ).obj M).obj C)).inv ≫
        (𝔟 (((τ).obj N).obj C') (((τ).obj M).obj C)).hom ≫
        (𝔠 M C (((τ).obj N).obj C')).hom ≫ ((τ).obj M).map (𝔟 C (((τ).obj N).obj C')).hom ≫
        (𝔠 M (((τ).obj N).obj C') C).inv ≫
        (𝔟 (((τ).obj M).obj (((τ).obj N).obj C')) C).hom := by
  rw [← rightCompat_modBraid_assoc, rightCompat_actionAssoc, actionCompatApp_rightCompat_assoc]

/-- The compatibility of the action with the second variable of `S` is compatible with the
associator of `S` (from `compat_associator` and the hexagon and symmetry of `S`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem rightCompat_sAssoc (N : ModuleCat.{0} (ZMod (p ^ n))) (C₁ C₂ C₃ : A) :
    ((τ).obj N).map (𝔰 C₁ C₂ C₃).hom ≫ ((τ).obj N).map (𝔟 C₁ ((S.obj C₂).obj C₃)).hom ≫
        (𝔠 N ((S.obj C₂).obj C₃) C₁).inv ≫
        (𝔟 (((τ).obj N).obj ((S.obj C₂).obj C₃)) C₁).hom ≫
        (S.obj C₁).map (((τ).obj N).map (𝔟 C₂ C₃).hom) ≫ (S.obj C₁).map (𝔠 N C₃ C₂).inv ≫
        (S.obj C₁).map (𝔟 (((τ).obj N).obj C₃) C₂).hom =
      ((τ).obj N).map (𝔟 ((S.obj C₁).obj C₂) C₃).hom ≫ (𝔠 N C₃ ((S.obj C₁).obj C₂)).inv ≫
        (𝔟 (((τ).obj N).obj C₃) ((S.obj C₁).obj C₂)).hom ≫
        (𝔰 C₁ C₂ (((τ).obj N).obj C₃)).hom := by
  rw [← sBraidApp_nat₁_assoc, ← sBraidApp_nat₁_assoc, ← sBraidApp_nat₁,
    ← actionCompatApp_inv_nat₂_assoc, actionCompatApp_inv_sAssoc_assoc,
    sAssocApp_braid_block_map_assoc, actionCompatApp_inv_nat₃_assoc, sAssocApp_braid_block₂]

/-- The action on the middle variable of the associator of `S` (from `compat_associator` and the
hexagon and symmetry of `S`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem rightCompat_sAssoc_middle (M : ModuleCat.{0} (ZMod (p ^ n))) (C₁ C₂ C₃ : A) :
    (S.map (((τ).obj M).map (𝔟 C₁ C₂).hom)).app C₃ ≫ (S.map (𝔠 M C₂ C₁).inv).app C₃ ≫
        (S.map (𝔟 (((τ).obj M).obj C₂) C₁).hom).app C₃ ≫
        (𝔰 C₁ (((τ).obj M).obj C₂) C₃).hom ≫ (S.obj C₁).map (𝔠 M C₂ C₃).hom =
      (𝔠 M ((S.obj C₁).obj C₂) C₃).hom ≫ ((τ).obj M).map (𝔰 C₁ C₂ C₃).hom ≫
        ((τ).obj M).map (𝔟 C₁ ((S.obj C₂).obj C₃)).hom ≫
        (𝔠 M ((S.obj C₂).obj C₃) C₁).inv ≫
        (𝔟 (((τ).obj M).obj ((S.obj C₂).obj C₃)) C₁).hom := by
  rw [actionCompatApp_inv_eq]
  simp only [Category.assoc]
  rw [sAssocApp_hexagon_map_assoc, ← actionCompatApp_nat₂_assoc, actionCompatApp_sAssoc_solve_assoc,
    ← actionCompatApp_nat₃_assoc, Iso.hom_inv_id_assoc, sBraidApp_nat₁,
    sAssocApp_braid_block₃_assoc]

/-- Naturality of `actionCompat` at the braiding of `Mod_{ℤ/pⁿ}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_modBraid (M' M : ModuleCat.{0} (ZMod (p ^ n))) (C C'' : A) :
    (S.map (𝔪 M' M C).hom).app C'' ≫ (𝔠 (M ⊗ M') C C'').hom =
      (𝔠 (M' ⊗ M) C C'').hom ≫ (𝔪 M' M ((S.obj C).obj C'')).hom :=
  actionCompatApp_nat₁ p n hM (β_ M' M).hom C C''

/-- `actionCompat` commutes with the braided action `M' ⊗ (M ⊗ C) ≅ M ⊗ (M' ⊗ C)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_actionBraid (M' M : ModuleCat.{0} (ZMod (p ^ n))) (C C'' : A) :
    (S.map (𝔞 M' M C).inv).app C'' ≫ (S.map (𝔪 M' M C).hom).app C'' ≫
        (𝔠 (M ⊗ M') C C'').hom ≫ (𝔞 M M' ((S.obj C).obj C'')).hom ≫
        ((τ).obj M).map (((τ).obj M').map (𝔟 C C'').hom) ≫ ((τ).obj M).map (𝔠 M' C'' C).inv ≫
        ((τ).obj M).map (𝔟 (((τ).obj M').obj C'') C).hom =
      (𝔠 M' (((τ).obj M).obj C) C'').hom ≫ ((τ).obj M').map (𝔟 (((τ).obj M).obj C) C'').hom ≫
        (𝔠 M' C'' (((τ).obj M).obj C)).inv ≫
        (𝔟 (((τ).obj M').obj C'') (((τ).obj M).obj C)).hom ≫
        (𝔠 M C (((τ).obj M').obj C'')).hom := by
  rw [actionCompatApp_modBraid_assoc, actionCompatApp_actionAssoc_inv_assoc,
    actionCompatApp_rightCompat]

/-- A pentagon summand: `actionCompatApp_actionBraid` followed by `actionAssoc` in the second
variable of `S`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_actionBraid_actionAssoc (M' M : ModuleCat.{0} (ZMod (p ^ n)))
    (C C'' : A) :
    (S.map (𝔞 M' M C).inv).app C'' ≫ (S.map (𝔪 M' M C).hom).app C'' ≫
        (𝔠 (M ⊗ M') C C'').hom ≫ ((τ).obj (M ⊗ M')).map (𝔟 C C'').hom ≫
        (𝔠 (M ⊗ M') C'' C).inv ≫ (𝔟 (((τ).obj (M ⊗ M')).obj C'') C).hom ≫
        (S.obj C).map (𝔞 M M' C'').hom =
      (𝔠 M' (((τ).obj M).obj C) C'').hom ≫ ((τ).obj M').map (𝔟 (((τ).obj M).obj C) C'').hom ≫
        (𝔠 M' C'' (((τ).obj M).obj C)).inv ≫
        (𝔟 (((τ).obj M').obj C'') (((τ).obj M).obj C)).hom ≫
        (𝔠 M C (((τ).obj M').obj C'')).hom ≫
        ((τ).obj M).map (𝔟 C (((τ).obj M').obj C'')).hom ≫
        (𝔠 M (((τ).obj M').obj C'') C).inv ≫
        (𝔟 (((τ).obj M).obj (((τ).obj M').obj C'')) C).hom := by
  rw [rightCompat_actionAssoc, actionCompatApp_actionBraid_assoc]

/-- A pentagon summand: `rightCompat_sAssoc_middle` followed by `rightCompat_sAssoc`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem rightCompat_sAssoc_actionCompat (M : ModuleCat.{0} (ZMod (p ^ n))) (C₁ C₂ C₃ : A) :
    (S.map (((τ).obj M).map (𝔟 C₁ C₂).hom)).app C₃ ≫ (S.map (𝔠 M C₂ C₁).inv).app C₃ ≫
        (S.map (𝔟 (((τ).obj M).obj C₂) C₁).hom).app C₃ ≫
        (𝔰 C₁ (((τ).obj M).obj C₂) C₃).hom ≫ (S.obj C₁).map (𝔠 M C₂ C₃).hom ≫
        (S.obj C₁).map (((τ).obj M).map (𝔟 C₂ C₃).hom) ≫ (S.obj C₁).map (𝔠 M C₃ C₂).inv ≫
        (S.obj C₁).map (𝔟 (((τ).obj M).obj C₃) C₂).hom =
      (𝔠 M ((S.obj C₁).obj C₂) C₃).hom ≫ ((τ).obj M).map (𝔟 ((S.obj C₁).obj C₂) C₃).hom ≫
        (𝔠 M C₃ ((S.obj C₁).obj C₂)).inv ≫
        (𝔟 (((τ).obj M).obj C₃) ((S.obj C₁).obj C₂)).hom ≫
        (𝔰 C₁ C₂ (((τ).obj M).obj C₃)).hom := by
  rw [← rightCompat_sAssoc, ← rightCompat_sAssoc_middle_assoc]

/-- A pentagon summand: `compat_associator` followed by `rightCompat_sAssoc_middle`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_sAssoc_rightCompat (M : ModuleCat.{0} (ZMod (p ^ n))) (C₁ C₂ C₃ : A) :
    (S.map (𝔠 M C₁ C₂).hom).app C₃ ≫ (S.map (((τ).obj M).map (𝔟 C₁ C₂).hom)).app C₃ ≫
        (S.map (𝔠 M C₂ C₁).inv).app C₃ ≫ (S.map (𝔟 (((τ).obj M).obj C₂) C₁).hom).app C₃ ≫
        (𝔰 C₁ (((τ).obj M).obj C₂) C₃).hom ≫ (S.obj C₁).map (𝔠 M C₂ C₃).hom =
      (𝔰 (((τ).obj M).obj C₁) C₂ C₃).hom ≫ (𝔠 M C₁ ((S.obj C₂).obj C₃)).hom ≫
        ((τ).obj M).map (𝔟 C₁ ((S.obj C₂).obj C₃)).hom ≫
        (𝔠 M ((S.obj C₂).obj C₃) C₁).inv ≫
        (𝔟 (((τ).obj M).obj ((S.obj C₂).obj C₃)) C₁).hom := by
  rw [← actionCompatApp_sAssoc_assoc, ← rightCompat_sAssoc_middle]

/-- The braided action of `N` past `M₁ ⊗ M₂` (the action pentagon together with a coherence of
the braiding of `Mod_{ℤ/pⁿ}`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_braid_tensor_right (N M₁ M₂ : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    ((τ).obj N).map (𝔞 M₁ M₂ C).hom ≫ (𝔞 N M₁ (((τ).obj M₂).obj C)).inv ≫
        (𝔪 N M₁ (((τ).obj M₂).obj C)).hom ≫ (𝔞 M₁ N (((τ).obj M₂).obj C)).hom ≫
        ((τ).obj M₁).map (𝔞 N M₂ C).inv ≫ ((τ).obj M₁).map (𝔪 N M₂ C).hom ≫
        ((τ).obj M₁).map (𝔞 M₂ N C).hom =
      (𝔞 N (M₁ ⊗ M₂) C).inv ≫ (𝔪 N (M₁ ⊗ M₂) C).hom ≫ (𝔞 (M₁ ⊗ M₂) N C).hom ≫
        (𝔞 M₁ M₂ (((τ).obj N).obj C)).hom := by
  have key : (α_ N M₁ M₂).inv ≫ (β_ N M₁).hom ▷ M₂ ≫ (α_ M₁ N M₂).hom ≫
      M₁ ◁ (β_ N M₂).hom ≫ (α_ M₁ M₂ N).inv = (β_ N (M₁ ⊗ M₂)).hom :=
    ModuleCat.MonoidalCategory.tensor_ext₃ (fun _ _ _ => rfl)
  have key' := congrArg (fun f => ((τ).map f).app C) key
  simp only [Functor.map_comp, NatTrans.comp_app] at key'
  rw [← cancel_epi (𝔞 N (M₁ ⊗ M₂) C).hom, Iso.hom_inv_id_assoc,
    actionAssocApp_pentagon_solve₁_assoc, Iso.hom_inv_id_assoc]
  simp only [modBraidApp, Iso.app_hom, Functor.mapIso_hom]
  rw [← actionAssocApp_nat₁_assoc, actionAssocApp_pentagon_solve₂_assoc,
    ← actionAssocApp_nat₂_assoc, actionAssocApp_pentagon_solve₁, reassoc_of% key']

/-- The Yang–Baxter relation for the braided action (the action pentagon and the symmetry of
`Mod_{ℤ/pⁿ}`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_braid_yangBaxter (N M' M : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    ((τ).obj N).map (𝔞 M' M C).inv ≫ ((τ).obj N).map (𝔪 M' M C).hom ≫
        ((τ).obj N).map (𝔞 M M' C).hom ≫ (𝔞 N M (((τ).obj M').obj C)).inv ≫
        (𝔪 N M (((τ).obj M').obj C)).hom ≫ (𝔞 M N (((τ).obj M').obj C)).hom ≫
        ((τ).obj M).map (𝔞 N M' C).inv ≫ ((τ).obj M).map (𝔪 N M' C).hom =
      (𝔞 N M' (((τ).obj M).obj C)).inv ≫ (𝔪 N M' (((τ).obj M).obj C)).hom ≫
        (𝔞 (M' ⊗ N) M C).inv ≫ (𝔪 (M' ⊗ N) M C).hom ≫ (𝔞 M (M' ⊗ N) C).hom := by
  have key : (α_ N M' M).hom ≫ N ◁ (β_ M' M).hom ≫ (α_ N M M').inv ≫ (β_ N M).hom ▷ M' ≫
      (α_ M N M').hom ≫ M ◁ (β_ N M').hom = (β_ N M').hom ▷ M ≫ (β_ (M' ⊗ N) M).hom :=
    ModuleCat.MonoidalCategory.tensor_ext₃' (fun _ _ _ => rfl)
  have key' := congrArg (fun f => ((τ).map f).app C) key
  simp only [Functor.map_comp, NatTrans.comp_app] at key'
  rw [← cancel_epi ((𝔞 (N ⊗ M') M C).hom ≫ (𝔞 N M' (((τ).obj M).obj C)).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, modBraidApp, Iso.app_hom, Functor.mapIso_hom]
  rw [actionAssocApp_pentagon_solve₂_assoc, ← actionAssocApp_nat₂_assoc,
    actionAssocApp_pentagon_solve₁_assoc, Iso.hom_inv_id_assoc, ← actionAssocApp_nat₁_assoc,
    ← actionAssocApp_nat₁_assoc, actionAssocApp_pentagon_solve₂_assoc, ← actionAssocApp_nat₂,
    Iso.hom_inv_id_assoc, reassoc_of% key']

/-- The braided action against the associator of `Mod_{ℤ/pⁿ}` (the action pentagon and the symmetry
of `Mod_{ℤ/pⁿ}`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionAssocApp_braid_assoc (N M' M : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    ((τ).obj N).map (𝔞 M' M C).inv ≫ ((τ).obj N).map (𝔪 M' M C).hom ≫
        (𝔞 N (M ⊗ M') C).inv ≫ (𝔪 N (M ⊗ M') C).hom ≫ ((τ).map (α_ M M' N).hom).app C =
      (𝔞 N M' (((τ).obj M).obj C)).inv ≫ (𝔪 N M' (((τ).obj M).obj C)).hom ≫
        (𝔞 (M' ⊗ N) M C).inv ≫ (𝔪 (M' ⊗ N) M C).hom := by
  have key : (α_ N M' M).hom ≫ N ◁ (β_ M' M).hom ≫ (β_ N (M ⊗ M')).hom ≫ (α_ M M' N).hom =
      (β_ N M').hom ▷ M ≫ (β_ (M' ⊗ N) M).hom :=
    ModuleCat.MonoidalCategory.tensor_ext₃' (fun _ _ _ => rfl)
  have key' := congrArg (fun f => ((τ).map f).app C) key
  simp only [Functor.map_comp, NatTrans.comp_app] at key'
  rw [← cancel_epi ((𝔞 (N ⊗ M') M C).hom ≫ (𝔞 N M' (((τ).obj M).obj C)).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, modBraidApp, Iso.app_hom, Functor.mapIso_hom]
  rw [actionAssocApp_pentagon_solve₂_assoc, ← actionAssocApp_nat₂_assoc, Iso.hom_inv_id_assoc,
    ← actionAssocApp_nat₁_assoc, Iso.hom_inv_id_assoc, key']

/-- `compat_actionAssoc` for the inverses of `actionCompat`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc]
theorem actionCompatApp_map_inv_inv (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A) :
    ((τ).obj M).map (𝔠 M' C C').inv ≫ (𝔠 M (((τ).obj M').obj C) C').inv =
      (𝔞 M M' ((S.obj C).obj C')).inv ≫ (𝔠 (M ⊗ M') C C').inv ≫
        (S.map (𝔞 M M' C).hom).app C' := by
  rw [actionCompatApp_inv_actionAssoc, Iso.inv_hom_id_assoc]

omit [Preadditive A] [HasZeroObject A] in
/-- Maps out of `G((a ⨿ b) ⨿ c)`, `G` colimit-preserving, agree if they agree on the three
summands.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem coprod3_hom_ext (G : A ⥤ A) (hG : PreservesColimitsOfSize.{0, 0} G) {a b c W : A}
    {f g : G.obj ((a ⨿ b) ⨿ c) ⟶ W}
    (h1 : G.map coprod.inl ≫ G.map coprod.inl ≫ f = G.map coprod.inl ≫ G.map coprod.inl ≫ g)
    (h2 : G.map coprod.inr ≫ G.map coprod.inl ≫ f = G.map coprod.inr ≫ G.map coprod.inl ≫ g)
    (h3 : G.map coprod.inr ≫ f = G.map coprod.inr ≫ g) : f = g :=
  map_coprod_hom_ext G hG (map_coprod_hom_ext G hG h1 h2) h3

omit [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A] in
/-- A composite of small-colimit-preserving functors preserves small colimits.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem comp_preservesColimits (F G : A ⥤ A) (hF : PreservesColimitsOfSize.{0, 0} F)
    (hG : PreservesColimitsOfSize.{0, 0} G) : PreservesColimitsOfSize.{0, 0} (F ⋙ G) := by
  infer_instance

section MapVersions

variable {B : Type*} [Category B] (G : A ⥤ B) (X Y Z : Unitalization A p n)

/-- `assoc_s1` under a functor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s1_map :
    G.map coprod.inl ≫ G.map (coprod.inl : _ ⟶ assocSrc p n T S X Y Z) ≫
      G.map (associatorSnd p n hM X Y Z).hom =
    G.map (actionAssocApp p n hM X.1 Y.1 Z.2).hom ≫
      G.map (((τ).obj X.1).map coprod.inl) ≫ G.map (((τ).obj X.1).map coprod.inl) ≫
      G.map coprod.inl ≫ G.map coprod.inl := by
  simpa only [Functor.map_comp] using congrArg G.map (assoc_s1 p n hM X Y Z)

/-- `assoc_s2` under a functor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s2_map :
    G.map (((τ).obj Z.1).map coprod.inl) ≫ G.map (((τ).obj Z.1).map coprod.inl) ≫
      G.map coprod.inr ≫ G.map (coprod.inl : _ ⟶ assocSrc p n T S X Y Z) ≫
      G.map (associatorSnd p n hM X Y Z).hom =
    G.map (actionAssocApp p n hM Z.1 X.1 Y.2).inv ≫ G.map (modBraidApp p n Z.1 X.1 Y.2).hom ≫
      G.map (actionAssocApp p n hM X.1 Z.1 Y.2).hom ≫
      G.map (((τ).obj X.1).map coprod.inr) ≫ G.map (((τ).obj X.1).map coprod.inl) ≫
      G.map coprod.inl ≫ G.map coprod.inl := by
  simpa only [Functor.map_comp] using congrArg G.map (assoc_s2 p n hM X Y Z)

/-- `assoc_s3` under a functor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s3_map :
    G.map (((τ).obj Z.1).map coprod.inr) ≫ G.map (((τ).obj Z.1).map coprod.inl) ≫
      G.map coprod.inr ≫ G.map (coprod.inl : _ ⟶ assocSrc p n T S X Y Z) ≫
      G.map (associatorSnd p n hM X Y Z).hom =
    G.map (actionAssocApp p n hM Z.1 Y.1 X.2).inv ≫ G.map (modBraidApp p n Z.1 Y.1 X.2).hom ≫
      G.map coprod.inr ≫ G.map coprod.inl := by
  simpa only [Functor.map_comp] using congrArg G.map (assoc_s3 p n hM X Y Z)

/-- `assoc_s4` under a functor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s4_map :
    G.map (((τ).obj Z.1).map coprod.inr) ≫ G.map coprod.inr ≫
      G.map (coprod.inl : _ ⟶ assocSrc p n T S X Y Z) ≫
      G.map (associatorSnd p n hM X Y Z).hom =
    G.map (((τ).obj Z.1).map (sBraidApp p n hM X.2 Y.2).hom) ≫
      G.map (actionCompatApp p n hM Z.1 Y.2 X.2).inv ≫
      G.map (sBraidApp p n hM (((τ).obj Z.1).obj Y.2) X.2).hom ≫
      G.map ((S.obj X.2).map coprod.inr) ≫ G.map ((S.obj X.2).map coprod.inl) ≫
      G.map coprod.inr := by
  simpa only [Functor.map_comp] using congrArg G.map (assoc_s4 p n hM X Y Z)

/-- `assoc_s5` under a functor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s5_map :
    G.map ((S.map coprod.inl).app Z.2) ≫ G.map ((S.map coprod.inl).app Z.2) ≫
      G.map (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫
      G.map (associatorSnd p n hM X Y Z).hom =
    G.map (actionCompatApp p n hM X.1 Y.2 Z.2).hom ≫
      G.map (((τ).obj X.1).map coprod.inr) ≫ G.map coprod.inl ≫ G.map coprod.inl := by
  simpa only [Functor.map_comp] using congrArg G.map (assoc_s5 p n hM X Y Z)

/-- `assoc_s6` under a functor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s6_map :
    G.map ((S.map coprod.inr).app Z.2) ≫ G.map ((S.map coprod.inl).app Z.2) ≫
      G.map (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫
      G.map (associatorSnd p n hM X Y Z).hom =
    G.map (actionCompatApp p n hM Y.1 X.2 Z.2).hom ≫
      G.map (((τ).obj Y.1).map (sBraidApp p n hM X.2 Z.2).hom) ≫
      G.map (actionCompatApp p n hM Y.1 Z.2 X.2).inv ≫
      G.map (sBraidApp p n hM (((τ).obj Y.1).obj Z.2) X.2).hom ≫
      G.map ((S.obj X.2).map coprod.inl) ≫ G.map ((S.obj X.2).map coprod.inl) ≫
      G.map coprod.inr := by
  simpa only [Functor.map_comp] using congrArg G.map (assoc_s6 p n hM X Y Z)

/-- `assoc_s7` under a functor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s7_map :
    G.map ((S.map coprod.inr).app Z.2) ≫ G.map (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫
      G.map (associatorSnd p n hM X Y Z).hom =
    G.map (sAssocApp p n hM X.2 Y.2 Z.2).hom ≫
      G.map ((S.obj X.2).map coprod.inr) ≫ G.map coprod.inr := by
  simpa only [Functor.map_comp] using congrArg G.map (assoc_s7 p n hM X Y Z)

end MapVersions

section MapVersionsS

variable (E : A) (X Y Z : Unitalization A p n)

/-- `assoc_s1` under `S(-, E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s1_mapS :
    (S.map coprod.inl).app E ≫ (S.map (coprod.inl : _ ⟶ assocSrc p n T S X Y Z)).app E ≫
      (S.map (associatorSnd p n hM X Y Z).hom).app E =
    (S.map (actionAssocApp p n hM X.1 Y.1 Z.2).hom).app E ≫
      (S.map (((τ).obj X.1).map coprod.inl)).app E ≫ (S.map (((τ).obj X.1).map coprod.inl)).app E ≫
      (S.map coprod.inl).app E ≫ (S.map coprod.inl).app E := by
  simpa only [Functor.map_comp, NatTrans.comp_app]
    using congrArg (fun f => (S.map f).app E) (assoc_s1 p n hM X Y Z)

/-- `assoc_s2` under `S(-, E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s2_mapS :
    (S.map (((τ).obj Z.1).map coprod.inl)).app E ≫ (S.map (((τ).obj Z.1).map coprod.inl)).app E ≫
      (S.map coprod.inr).app E ≫ (S.map (coprod.inl : _ ⟶ assocSrc p n T S X Y Z)).app E ≫
      (S.map (associatorSnd p n hM X Y Z).hom).app E =
    (S.map (actionAssocApp p n hM Z.1 X.1 Y.2).inv).app E ≫
      (S.map (modBraidApp p n Z.1 X.1 Y.2).hom).app E ≫
      (S.map (actionAssocApp p n hM X.1 Z.1 Y.2).hom).app E ≫
      (S.map (((τ).obj X.1).map coprod.inr)).app E ≫ (S.map (((τ).obj X.1).map coprod.inl)).app E ≫
      (S.map coprod.inl).app E ≫ (S.map coprod.inl).app E := by
  simpa only [Functor.map_comp, NatTrans.comp_app]
    using congrArg (fun f => (S.map f).app E) (assoc_s2 p n hM X Y Z)

/-- `assoc_s3` under `S(-, E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s3_mapS :
    (S.map (((τ).obj Z.1).map coprod.inr)).app E ≫ (S.map (((τ).obj Z.1).map coprod.inl)).app E ≫
      (S.map coprod.inr).app E ≫ (S.map (coprod.inl : _ ⟶ assocSrc p n T S X Y Z)).app E ≫
      (S.map (associatorSnd p n hM X Y Z).hom).app E =
    (S.map (actionAssocApp p n hM Z.1 Y.1 X.2).inv).app E ≫
      (S.map (modBraidApp p n Z.1 Y.1 X.2).hom).app E ≫
      (S.map coprod.inr).app E ≫ (S.map coprod.inl).app E := by
  simpa only [Functor.map_comp, NatTrans.comp_app]
    using congrArg (fun f => (S.map f).app E) (assoc_s3 p n hM X Y Z)

/-- `assoc_s4` under `S(-, E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s4_mapS :
    (S.map (((τ).obj Z.1).map coprod.inr)).app E ≫ (S.map coprod.inr).app E ≫
      (S.map (coprod.inl : _ ⟶ assocSrc p n T S X Y Z)).app E ≫
      (S.map (associatorSnd p n hM X Y Z).hom).app E =
    (S.map (((τ).obj Z.1).map (sBraidApp p n hM X.2 Y.2).hom)).app E ≫
      (S.map (actionCompatApp p n hM Z.1 Y.2 X.2).inv).app E ≫
      (S.map (sBraidApp p n hM (((τ).obj Z.1).obj Y.2) X.2).hom).app E ≫
      (S.map ((S.obj X.2).map coprod.inr)).app E ≫ (S.map ((S.obj X.2).map coprod.inl)).app E ≫
      (S.map coprod.inr).app E := by
  simpa only [Functor.map_comp, NatTrans.comp_app]
    using congrArg (fun f => (S.map f).app E) (assoc_s4 p n hM X Y Z)

/-- `assoc_s5` under `S(-, E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s5_mapS :
    (S.map ((S.map coprod.inl).app Z.2)).app E ≫ (S.map ((S.map coprod.inl).app Z.2)).app E ≫
      (S.map (coprod.inr : _ ⟶ assocSrc p n T S X Y Z)).app E ≫
      (S.map (associatorSnd p n hM X Y Z).hom).app E =
    (S.map (actionCompatApp p n hM X.1 Y.2 Z.2).hom).app E ≫
      (S.map (((τ).obj X.1).map coprod.inr)).app E ≫ (S.map coprod.inl).app E ≫
        (S.map coprod.inl).app E := by
  simpa only [Functor.map_comp, NatTrans.comp_app]
    using congrArg (fun f => (S.map f).app E) (assoc_s5 p n hM X Y Z)

/-- `assoc_s6` under `S(-, E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s6_mapS :
    (S.map ((S.map coprod.inr).app Z.2)).app E ≫ (S.map ((S.map coprod.inl).app Z.2)).app E ≫
      (S.map (coprod.inr : _ ⟶ assocSrc p n T S X Y Z)).app E ≫
      (S.map (associatorSnd p n hM X Y Z).hom).app E =
    (S.map (actionCompatApp p n hM Y.1 X.2 Z.2).hom).app E ≫
      (S.map (((τ).obj Y.1).map (sBraidApp p n hM X.2 Z.2).hom)).app E ≫
      (S.map (actionCompatApp p n hM Y.1 Z.2 X.2).inv).app E ≫
      (S.map (sBraidApp p n hM (((τ).obj Y.1).obj Z.2) X.2).hom).app E ≫
      (S.map ((S.obj X.2).map coprod.inl)).app E ≫ (S.map ((S.obj X.2).map coprod.inl)).app E ≫
      (S.map coprod.inr).app E := by
  simpa only [Functor.map_comp, NatTrans.comp_app]
    using congrArg (fun f => (S.map f).app E) (assoc_s6 p n hM X Y Z)

/-- `assoc_s7` under `S(-, E)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s7_mapS :
    (S.map ((S.map coprod.inr).app Z.2)).app E ≫
      (S.map (coprod.inr : _ ⟶ assocSrc p n T S X Y Z)).app E ≫
      (S.map (associatorSnd p n hM X Y Z).hom).app E =
    (S.map (sAssocApp p n hM X.2 Y.2 Z.2).hom).app E ≫
      (S.map ((S.obj X.2).map coprod.inr)).app E ≫ (S.map coprod.inr).app E := by
  simpa only [Functor.map_comp, NatTrans.comp_app]
    using congrArg (fun f => (S.map f).app E) (assoc_s7 p n hM X Y Z)

end MapVersionsS

section GenVersions

variable (X Y Z : Unitalization A p n) {Q Q' : A}

/-- `assoc_s5` after a map in the third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s5_gen1 (g : Q ⟶ Z.2) :
    (S.map coprod.inl).app Q ≫ (S.map coprod.inl).app Q ≫
      (S.obj ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)).map g ≫
      (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫ (associatorSnd p n hM X Y Z).hom =
    (S.obj (((τ).obj X.1).obj Y.2)).map g ≫ (actionCompatApp p n hM X.1 Y.2 Z.2).hom ≫
        ((τ).obj X.1).map coprod.inr ≫ coprod.inl ≫ coprod.inl := by
  rw [← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc, assoc_s5]

/-- `assoc_s5` after two maps in the third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s5_gen2 (g₁ : Q ⟶ Q') (g₂ : Q' ⟶ Z.2) :
    (S.map coprod.inl).app Q ≫ (S.map coprod.inl).app Q ≫
      (S.obj ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)).map g₁ ≫
      (S.obj ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)).map g₂ ≫
      (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫ (associatorSnd p n hM X Y Z).hom =
    (S.obj (((τ).obj X.1).obj Y.2)).map g₁ ≫ (S.obj (((τ).obj X.1).obj Y.2)).map g₂ ≫
      (actionCompatApp p n hM X.1 Y.2 Z.2).hom ≫
        ((τ).obj X.1).map coprod.inr ≫ coprod.inl ≫ coprod.inl := by
  rw [← Functor.map_comp_assoc, assoc_s5_gen1, Functor.map_comp_assoc]

/-- `assoc_s6` after a map in the third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s6_gen1 (g : Q ⟶ Z.2) :
    (S.map coprod.inr).app Q ≫ (S.map coprod.inl).app Q ≫
      (S.obj ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)).map g ≫
      (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫ (associatorSnd p n hM X Y Z).hom =
    (S.obj (((τ).obj Y.1).obj X.2)).map g ≫ (actionCompatApp p n hM Y.1 X.2 Z.2).hom ≫
      ((τ).obj Y.1).map (sBraidApp p n hM X.2 Z.2).hom ≫
        (actionCompatApp p n hM Y.1 Z.2 X.2).inv ≫
            (sBraidApp p n hM (((τ).obj Y.1).obj Z.2) X.2).hom ≫
        (S.obj X.2).map coprod.inl ≫ (S.obj X.2).map coprod.inl ≫ coprod.inr := by
  rw [← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc, assoc_s6]

/-- `assoc_s6` after two maps in the third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s6_gen2 (g₁ : Q ⟶ Q') (g₂ : Q' ⟶ Z.2) :
    (S.map coprod.inr).app Q ≫ (S.map coprod.inl).app Q ≫
      (S.obj ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)).map g₁ ≫
      (S.obj ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)).map g₂ ≫
      (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫ (associatorSnd p n hM X Y Z).hom =
    (S.obj (((τ).obj Y.1).obj X.2)).map g₁ ≫ (S.obj (((τ).obj Y.1).obj X.2)).map g₂ ≫
      (actionCompatApp p n hM Y.1 X.2 Z.2).hom ≫
      ((τ).obj Y.1).map (sBraidApp p n hM X.2 Z.2).hom ≫
        (actionCompatApp p n hM Y.1 Z.2 X.2).inv ≫
            (sBraidApp p n hM (((τ).obj Y.1).obj Z.2) X.2).hom ≫
        (S.obj X.2).map coprod.inl ≫ (S.obj X.2).map coprod.inl ≫ coprod.inr := by
  rw [← Functor.map_comp_assoc, assoc_s6_gen1, Functor.map_comp_assoc]

/-- `assoc_s7` after a map in the third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s7_gen1 (g : Q ⟶ Z.2) :
    (S.map coprod.inr).app Q ≫
      (S.obj ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)).map g ≫
      (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫ (associatorSnd p n hM X Y Z).hom =
    (S.obj ((S.obj X.2).obj Y.2)).map g ≫ (sAssocApp p n hM X.2 Y.2 Z.2).hom ≫
        (S.obj X.2).map coprod.inr ≫ coprod.inr := by
  rw [← NatTrans.naturality_assoc, assoc_s7]

/-- `assoc_s7` after two maps in the third variable.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[reassoc] theorem assoc_s7_gen2 (g₁ : Q ⟶ Q') (g₂ : Q' ⟶ Z.2) :
    (S.map coprod.inr).app Q ≫
      (S.obj ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)).map g₁ ≫
      (S.obj ((((τ).obj X.1).obj Y.2 ⨿ ((τ).obj Y.1).obj X.2) ⨿ (S.obj X.2).obj Y.2)).map g₂ ≫
      (coprod.inr : _ ⟶ assocSrc p n T S X Y Z) ≫ (associatorSnd p n hM X Y Z).hom =
    (S.obj ((S.obj X.2).obj Y.2)).map g₁ ≫ (S.obj ((S.obj X.2).obj Y.2)).map g₂ ≫
      (sAssocApp p n hM X.2 Y.2 Z.2).hom ≫ (S.obj X.2).map coprod.inr ≫ coprod.inr := by
  rw [← Functor.map_comp_assoc, assoc_s7_gen1, Functor.map_comp_assoc]

end GenVersions

/-- The summand-chase simp set for the pentagon.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
local macro "unitalization_pent_chase" : tactic => `(tactic| simp only [Functor.comp_map,
  Functor.flip_obj_map,
  coprod.braiding_hom, coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_desc,
  coprod.inr_desc, map_inl_desc_assoc, map_inr_desc_assoc, sMap_inl_desc_assoc,
  sMap_inr_desc_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, sBraidApp_symm_assoc,
  sBraidApp_symm_map_assoc, modBraidApp_symm_assoc, modBraidApp_hom_braiding_assoc,
  Iso.map_hom_inv_id_assoc, Iso.map_inv_hom_id_assoc, sMap_hom_inv_app_assoc,
    sMap_inv_hom_app_assoc,
  actionCompatApp_map_inv_inv_assoc,
  assoc_s1_map, assoc_s1_map_assoc, assoc_s1_mapS, assoc_s1_mapS_assoc, assoc_s2_map,
  assoc_s2_map_assoc, assoc_s2_mapS, assoc_s2_mapS_assoc, assoc_s3_map, assoc_s3_map_assoc,
  assoc_s3_mapS, assoc_s3_mapS_assoc, assoc_s4_map, assoc_s4_map_assoc, assoc_s4_mapS,
  assoc_s4_mapS_assoc, assoc_s5_map, assoc_s5_map_assoc, assoc_s5_mapS, assoc_s5_mapS_assoc,
  assoc_s6_map, assoc_s6_map_assoc, assoc_s6_mapS, assoc_s6_mapS_assoc, assoc_s7_map,
  assoc_s7_map_assoc, assoc_s7_mapS, assoc_s7_mapS_assoc,
  Category.assoc,
    coprod.inl_map_assoc,
  coprod.inr_map_assoc, coprod.inl_map, coprod.inr_map, Functor.map_comp, NatTrans.comp_app,
  map_inl_map_coprod_map_assoc, map_inr_map_coprod_map_assoc, map_inl_map_coprod_map,
  map_inr_map_coprod_map, sMap_inl_map_assoc, sMap_inr_map_assoc, sMap_inl_map, sMap_inr_map,
  NatTrans.naturality_assoc, NatTrans.naturality, assoc_s1_assoc, assoc_s2_assoc, assoc_s3_assoc,
  assoc_s4_assoc, assoc_s5_assoc, assoc_s6_assoc, assoc_s7_assoc, Functor.flip_obj_map,
  assoc_s1, assoc_s2, assoc_s3, assoc_s4, assoc_s5, assoc_s6, assoc_s7,
  MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Functor.map_id,
  NatTrans.id_app, Category.id_comp, Category.comp_id, sBraidApp_nat₁_map, sBraidApp_nat₁_map_assoc,
  sBraidApp_nat₂_map, sBraidApp_nat₂_map_assoc, actionAssocApp_nat₁_assoc,
  actionAssocApp_inv_nat₁_assoc, actionAssocApp_nat₁, actionAssocApp_inv_nat₁,
  actionAssocApp_nat₂_assoc, actionAssocApp_inv_nat₂_assoc, actionAssocApp_nat₂,
  actionAssocApp_inv_nat₂, actionAssocApp_nat₃_assoc, actionAssocApp_inv_nat₃_assoc,
  actionAssocApp_nat₃, actionAssocApp_inv_nat₃, actionCompatApp_nat₁_assoc,
  actionCompatApp_inv_nat₁_assoc, actionCompatApp_nat₁, actionCompatApp_inv_nat₁,
  actionCompatApp_nat₂_assoc, actionCompatApp_inv_nat₂_assoc, actionCompatApp_nat₂,
  actionCompatApp_inv_nat₂, actionCompatApp_nat₃_assoc, actionCompatApp_inv_nat₃_assoc,
  actionCompatApp_nat₃, actionCompatApp_inv_nat₃, sAssocApp_nat₁_assoc, sAssocApp_inv_nat₁_assoc,
  sAssocApp_nat₁, sAssocApp_inv_nat₁, sAssocApp_nat₂_assoc, sAssocApp_inv_nat₂_assoc,
  sAssocApp_nat₂, sAssocApp_inv_nat₂, sAssocApp_nat₃_assoc, sAssocApp_inv_nat₃_assoc,
  sAssocApp_nat₃, sAssocApp_inv_nat₃, sBraidApp_nat₁_assoc, sBraidApp_inv_nat₁_assoc,
  sBraidApp_nat₁, sBraidApp_inv_nat₁, sBraidApp_nat₂_assoc, sBraidApp_inv_nat₂_assoc,
  sBraidApp_nat₂, sBraidApp_inv_nat₂, modBraidApp_nat₁_assoc, modBraidApp_inv_nat₁_assoc,
  modBraidApp_nat₁, modBraidApp_inv_nat₁, modBraidApp_nat₂_assoc, modBraidApp_inv_nat₂_assoc,
  modBraidApp_nat₂, modBraidApp_inv_nat₂, modBraidApp_nat₃_assoc, modBraidApp_inv_nat₃_assoc,
  modBraidApp_nat₃, modBraidApp_inv_nat₃])

set_option hygiene false in
/-- The summand restrictions of `associatorSnd` at the objects of the pentagon.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
local macro "unitalization_pent_inst" : tactic => `(tactic| simp only [
    assoc_s5_gen1_assoc p n hM W X (tensorObjClean p n T S Y Z), assoc_s5_gen1 p n hM W X
    (tensorObjClean p n T S Y Z), assoc_s5_gen2_assoc p n hM W X (tensorObjClean p n T S Y Z),
    assoc_s5_gen2 p n hM W X (tensorObjClean p n T S Y Z), assoc_s6_gen1_assoc p n hM W X
    (tensorObjClean p n T S Y Z), assoc_s6_gen1 p n hM W X (tensorObjClean p n T S Y Z),
    assoc_s6_gen2_assoc p n hM W X (tensorObjClean p n T S Y Z), assoc_s6_gen2 p n hM W X
    (tensorObjClean p n T S Y Z), assoc_s7_gen1_assoc p n hM W X (tensorObjClean p n T S Y Z),
    assoc_s7_gen1 p n hM W X (tensorObjClean p n T S Y Z), assoc_s7_gen2_assoc p n hM W X
    (tensorObjClean p n T S Y Z), assoc_s7_gen2 p n hM W X (tensorObjClean p n T S Y Z),
    assoc_s1_assoc p n hM (tensorObjClean p n T S W X) Y Z, assoc_s1 p n hM (tensorObjClean p n
    T S W X) Y Z, assoc_s2_assoc p n hM (tensorObjClean p n T S W X) Y Z, assoc_s2 p n hM
    (tensorObjClean p n T S W X) Y Z, assoc_s3_assoc p n hM (tensorObjClean p n T S W X) Y Z,
    assoc_s3 p n hM (tensorObjClean p n T S W X) Y Z, assoc_s4_assoc p n hM (tensorObjClean p n
    T S W X) Y Z, assoc_s4 p n hM (tensorObjClean p n T S W X) Y Z, assoc_s5_assoc p n hM
    (tensorObjClean p n T S W X) Y Z, assoc_s5 p n hM (tensorObjClean p n T S W X) Y Z,
    assoc_s6_assoc p n hM (tensorObjClean p n T S W X) Y Z, assoc_s6 p n hM (tensorObjClean p n
    T S W X) Y Z, assoc_s7_assoc p n hM (tensorObjClean p n T S W X) Y Z, assoc_s7 p n hM
    (tensorObjClean p n T S W X) Y Z, assoc_s1_assoc p n hM W (tensorObjClean p n T S X Y) Z,
    assoc_s1 p n hM W (tensorObjClean p n T S X Y) Z, assoc_s2_assoc p n hM W (tensorObjClean p
    n T S X Y) Z, assoc_s2 p n hM W (tensorObjClean p n T S X Y) Z, assoc_s3_assoc p n hM W
    (tensorObjClean p n T S X Y) Z, assoc_s3 p n hM W (tensorObjClean p n T S X Y) Z,
    assoc_s4_assoc p n hM W (tensorObjClean p n T S X Y) Z, assoc_s4 p n hM W (tensorObjClean p
    n T S X Y) Z, assoc_s5_assoc p n hM W (tensorObjClean p n T S X Y) Z, assoc_s5 p n hM W
    (tensorObjClean p n T S X Y) Z, assoc_s6_assoc p n hM W (tensorObjClean p n T S X Y) Z,
    assoc_s6 p n hM W (tensorObjClean p n T S X Y) Z, assoc_s7_assoc p n hM W (tensorObjClean p
    n T S X Y) Z, assoc_s7 p n hM W (tensorObjClean p n T S X Y) Z, assoc_s1_assoc p n hM W X
    (tensorObjClean p n T S Y Z), assoc_s1 p n hM W X (tensorObjClean p n T S Y Z),
    assoc_s2_assoc p n hM W X (tensorObjClean p n T S Y Z), assoc_s2 p n hM W X (tensorObjClean
    p n T S Y Z), assoc_s3_assoc p n hM W X (tensorObjClean p n T S Y Z), assoc_s3 p n hM W X
    (tensorObjClean p n T S Y Z), assoc_s4_assoc p n hM W X (tensorObjClean p n T S Y Z),
    assoc_s4 p n hM W X (tensorObjClean p n T S Y Z), assoc_s5_assoc p n hM W X (tensorObjClean
    p n T S Y Z), assoc_s5 p n hM W X (tensorObjClean p n T S Y Z), assoc_s6_assoc p n hM W X
    (tensorObjClean p n T S Y Z), assoc_s6 p n hM W X (tensorObjClean p n T S Y Z),
    assoc_s7_assoc p n hM W X (tensorObjClean p n T S Y Z), assoc_s7 p n hM W X (tensorObjClean
    p n T S Y Z)])

set_option hygiene false in
/-- The left side of the pentagon of `⊗⁺` on `A`-parts, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
local macro "pentL" W:term:max X:term:max Y:term:max Z:term:max : term => `(
  (coprod.map (coprod.map (((τ).map (α_ ($W).1 ($X).1 ($Y).1).hom).app ($Z).2)
      (((τ).obj ($Z).1).map (associatorSnd p n hM $W $X $Y).hom))
      ((S.map (associatorSnd p n hM $W $X $Y).hom).app ($Z).2) :
      assocSrc p n T S (tensorObjClean p n T S $W $X) $Y $Z ⟶
        assocSrc p n T S $W (tensorObjClean p n T S $X $Y) $Z) ≫
    (associatorSnd p n hM $W (tensorObjClean p n T S $X $Y) $Z).hom ≫
    (coprod.map (coprod.map (((τ).obj ($W).1).map (associatorSnd p n hM $X $Y $Z).hom)
      (((τ).map (α_ ($X).1 ($Y).1 ($Z).1).hom).app ($W).2))
      ((S.obj ($W).2).map (associatorSnd p n hM $X $Y $Z).hom) :
      assocTgt p n T S $W (tensorObjClean p n T S $X $Y) $Z ⟶
        assocTgt p n T S $W $X (tensorObjClean p n T S $Y $Z)))

set_option hygiene false in
/-- The right side of the pentagon of `⊗⁺` on `A`-parts, on clean objects.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
local macro "pentR" W:term:max X:term:max Y:term:max Z:term:max : term => `(
  (associatorSnd p n hM (tensorObjClean p n T S $W $X) $Y $Z).hom ≫
    (associatorSnd p n hM $W $X (tensorObjClean p n T S $Y $Z)).hom)

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `((W.1 ⊗ X.1) ⊗ Y.1) ⊗ Z.2` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s1 (W X Y Z : Unitalization A p n) :
    coprod.inl ≫ coprod.inl ≫ (pentL W X Y Z) =
      coprod.inl ≫ coprod.inl ≫ (pentR W X Y Z) := by
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  simp only [actionAssocApp_pentagon_assoc]

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `Z.1 ⊗ ((W.1 ⊗ X.1) ⊗ Y.2)` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s2 (W X Y Z : Unitalization A p n) :
    ((τ).obj Z.1).map coprod.inl ≫ ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫
      (pentL W X Y Z) =
      ((τ).obj Z.1).map coprod.inl ≫ ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫
        (pentR W X Y Z) := by
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  apply actionAssocApp_braid_tensor_right_assoc

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `Z.1 ⊗ (Y.1 ⊗ (W.1 ⊗ X.2))` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s3₁ (W X Y Z : Unitalization A p n) :
    ((τ).obj Z.1).map (((τ).obj Y.1).map coprod.inl) ≫
      ((τ).obj Z.1).map (((τ).obj Y.1).map coprod.inl) ≫ ((τ).obj Z.1).map coprod.inr ≫
      ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫ (pentL W X Y Z) =
      ((τ).obj Z.1).map (((τ).obj Y.1).map coprod.inl) ≫
        ((τ).obj Z.1).map (((τ).obj Y.1).map coprod.inl) ≫ ((τ).obj Z.1).map coprod.inr ≫
        ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫ (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  apply actionAssocApp_braid_yangBaxter_assoc

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `Z.1 ⊗ (Y.1 ⊗ (X.1 ⊗ W.2))` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s3₂ (W X Y Z : Unitalization A p n) :
    ((τ).obj Z.1).map (((τ).obj Y.1).map coprod.inr) ≫
      ((τ).obj Z.1).map (((τ).obj Y.1).map coprod.inl) ≫ ((τ).obj Z.1).map coprod.inr ≫
      ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫ (pentL W X Y Z) =
      ((τ).obj Z.1).map (((τ).obj Y.1).map coprod.inr) ≫
        ((τ).obj Z.1).map (((τ).obj Y.1).map coprod.inl) ≫ ((τ).obj Z.1).map coprod.inr ≫
        ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫ (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  apply actionAssocApp_braid_assoc_assoc

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `Z.1 ⊗ (Y.1 ⊗ (S(W.2, X.2)))` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s3₃ (W X Y Z : Unitalization A p n) :
    ((τ).obj Z.1).map (((τ).obj Y.1).map coprod.inr) ≫ ((τ).obj Z.1).map coprod.inr ≫
      ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫ (pentL W X Y Z) =
      ((τ).obj Z.1).map (((τ).obj Y.1).map coprod.inr) ≫ ((τ).obj Z.1).map coprod.inr ≫
        ((τ).obj Z.1).map coprod.inl ≫ coprod.inr ≫ coprod.inl ≫ (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  rw [rightCompat_modBraid_assoc]

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `Z.1 ⊗ S(W.1 ⊗ X.2, Y.2)` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s4₁ (W X Y Z : Unitalization A p n) :
    ((τ).obj Z.1).map ((S.map coprod.inl).app Y.2) ≫
      ((τ).obj Z.1).map ((S.map coprod.inl).app Y.2) ≫ ((τ).obj Z.1).map coprod.inr ≫ coprod.inr ≫
      coprod.inl ≫ (pentL W X Y Z) =
      ((τ).obj Z.1).map ((S.map coprod.inl).app Y.2) ≫
        ((τ).obj Z.1).map ((S.map coprod.inl).app Y.2) ≫ ((τ).obj Z.1).map coprod.inr ≫ coprod.inr ≫
        coprod.inl ≫ (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  apply actionCompatApp_rightCompat_assoc

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `Z.1 ⊗ S(X.1 ⊗ W.2, Y.2)` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s4₂ (W X Y Z : Unitalization A p n) :
    ((τ).obj Z.1).map ((S.map coprod.inr).app Y.2) ≫
      ((τ).obj Z.1).map ((S.map coprod.inl).app Y.2) ≫ ((τ).obj Z.1).map coprod.inr ≫ coprod.inr ≫
      coprod.inl ≫ (pentL W X Y Z) =
      ((τ).obj Z.1).map ((S.map coprod.inr).app Y.2) ≫
        ((τ).obj Z.1).map ((S.map coprod.inl).app Y.2) ≫ ((τ).obj Z.1).map coprod.inr ≫ coprod.inr ≫
        coprod.inl ≫ (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  apply actionCompatApp_rightCompat_actionAssoc_assoc

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `Z.1 ⊗ S(S(W.2, X.2), Y.2)` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s4₃ (W X Y Z : Unitalization A p n) :
    ((τ).obj Z.1).map ((S.map coprod.inr).app Y.2) ≫ ((τ).obj Z.1).map coprod.inr ≫ coprod.inr ≫
      coprod.inl ≫ (pentL W X Y Z) =
      ((τ).obj Z.1).map ((S.map coprod.inr).app Y.2) ≫ ((τ).obj Z.1).map coprod.inr ≫ coprod.inr ≫
        coprod.inl ≫ (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  apply rightCompat_sAssoc_assoc

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `S((W.1 ⊗ X.1) ⊗ Y.2, Z.2)` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s5 (W X Y Z : Unitalization A p n) :
    (S.map coprod.inl).app Z.2 ≫ (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ (pentL W X Y Z) =
      (S.map coprod.inl).app Z.2 ≫ (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ (pentR W X Y Z) := by
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  simp only [actionCompatApp_actionAssoc_assoc]

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `S(Y.1 ⊗ (W.1 ⊗ X.2), Z.2)` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s6₁ (W X Y Z : Unitalization A p n) :
    (S.map (((τ).obj Y.1).map coprod.inl)).app Z.2 ≫
      (S.map (((τ).obj Y.1).map coprod.inl)).app Z.2 ≫ (S.map coprod.inr).app Z.2 ≫
      (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ (pentL W X Y Z) =
      (S.map (((τ).obj Y.1).map coprod.inl)).app Z.2 ≫
        (S.map (((τ).obj Y.1).map coprod.inl)).app Z.2 ≫ (S.map coprod.inr).app Z.2 ≫
        (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  simp only [actionCompatApp_actionAssoc_assoc]
  apply actionCompatApp_actionBraid_assoc

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `S(Y.1 ⊗ (X.1 ⊗ W.2), Z.2)` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s6₂ (W X Y Z : Unitalization A p n) :
    (S.map (((τ).obj Y.1).map coprod.inr)).app Z.2 ≫
      (S.map (((τ).obj Y.1).map coprod.inl)).app Z.2 ≫ (S.map coprod.inr).app Z.2 ≫
      (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ (pentL W X Y Z) =
      (S.map (((τ).obj Y.1).map coprod.inr)).app Z.2 ≫
        (S.map (((τ).obj Y.1).map coprod.inl)).app Z.2 ≫ (S.map coprod.inr).app Z.2 ≫
        (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  apply actionCompatApp_actionBraid_actionAssoc_assoc

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `S(Y.1 ⊗ (S(W.2, X.2)), Z.2)` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s6₃ (W X Y Z : Unitalization A p n) :
    (S.map (((τ).obj Y.1).map coprod.inr)).app Z.2 ≫ (S.map coprod.inr).app Z.2 ≫
      (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ (pentL W X Y Z) =
      (S.map (((τ).obj Y.1).map coprod.inr)).app Z.2 ≫ (S.map coprod.inr).app Z.2 ≫
        (S.map coprod.inl).app Z.2 ≫ coprod.inr ≫ (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  apply rightCompat_sAssoc_actionCompat_assoc

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `S(S(W.1 ⊗ X.2, Y.2), Z.2)` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s7₁ (W X Y Z : Unitalization A p n) :
    (S.map ((S.map coprod.inl).app Y.2)).app Z.2 ≫ (S.map ((S.map coprod.inl).app Y.2)).app Z.2 ≫
      (S.map coprod.inr).app Z.2 ≫ coprod.inr ≫ (pentL W X Y Z) =
      (S.map ((S.map coprod.inl).app Y.2)).app Z.2 ≫ (S.map ((S.map coprod.inl).app Y.2)).app Z.2 ≫
        (S.map coprod.inr).app Z.2 ≫ coprod.inr ≫ (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  simp only [actionCompatApp_sAssoc_assoc]

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `S(S(X.1 ⊗ W.2, Y.2), Z.2)` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s7₂ (W X Y Z : Unitalization A p n) :
    (S.map ((S.map coprod.inr).app Y.2)).app Z.2 ≫ (S.map ((S.map coprod.inl).app Y.2)).app Z.2 ≫
      (S.map coprod.inr).app Z.2 ≫ coprod.inr ≫ (pentL W X Y Z) =
      (S.map ((S.map coprod.inr).app Y.2)).app Z.2 ≫ (S.map ((S.map coprod.inl).app Y.2)).app Z.2 ≫
        (S.map coprod.inr).app Z.2 ≫ coprod.inr ≫ (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  apply actionCompatApp_sAssoc_rightCompat_assoc

/-- The pentagon of `⊗⁺` on `A`-parts, restricted to the summand `S(S(S(W.2, X.2), Y.2), Z.2)` of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon_s7₃ (W X Y Z : Unitalization A p n) :
    (S.map ((S.map coprod.inr).app Y.2)).app Z.2 ≫ (S.map coprod.inr).app Z.2 ≫ coprod.inr ≫
      (pentL W X Y Z) =
      (S.map ((S.map coprod.inr).app Y.2)).app Z.2 ≫ (S.map coprod.inr).app Z.2 ≫ coprod.inr ≫
        (pentR W X Y Z) := by
  unitalization_pent_inst
  unitalization_pent_chase
  unitalization_pent_inst
  unitalization_pent_chase
  simp only [sAssocApp_pentagon_assoc]

/-- The pentagon identity of `⊗⁺` on `A`-parts, on clean objects: the fifteen summands of
`((W ⊗⁺ X) ⊗⁺ Y) ⊗⁺ Z`, each closed by its own lemma `associatorSnd_pentagon_s*` above.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorSnd_pentagon (W X Y Z : Unitalization A p n) :
    (coprod.map (coprod.map (((τ).map (α_ W.1 X.1 Y.1).hom).app Z.2)
        (((τ).obj Z.1).map (associatorSnd p n hM W X Y).hom))
        ((S.map (associatorSnd p n hM W X Y).hom).app Z.2) :
        assocSrc p n T S (tensorObjClean p n T S W X) Y Z ⟶
          assocSrc p n T S W (tensorObjClean p n T S X Y) Z) ≫
      (associatorSnd p n hM W (tensorObjClean p n T S X Y) Z).hom ≫
      (coprod.map (coprod.map (((τ).obj W.1).map (associatorSnd p n hM X Y Z).hom)
        (((τ).map (α_ X.1 Y.1 Z.1).hom).app W.2))
        ((S.obj W.2).map (associatorSnd p n hM X Y Z).hom) :
        assocTgt p n T S W (tensorObjClean p n T S X Y) Z ⟶
          assocTgt p n T S W X (tensorObjClean p n T S Y Z)) =
    (associatorSnd p n hM (tensorObjClean p n T S W X) Y Z).hom ≫
      (associatorSnd p n hM W X (tensorObjClean p n T S Y Z)).hom := by
  have hτ : ∀ M, PreservesColimitsOfSize.{0, 0} ((τ).obj M) := fun M =>
    T.preservesColimits_right _
  exact assocSrc_hom_ext p n (hS := hS) (tensorObjClean p n T S W X) Y Z
    (associatorSnd_pentagon_s1 p n hM W X Y Z) (associatorSnd_pentagon_s2 p n hM W X Y Z)
    (coprod3_hom_ext ((τ).obj Y.1 ⋙ (τ).obj Z.1)
      (comp_preservesColimits _ _ (hτ Y.1) (hτ Z.1))
      (associatorSnd_pentagon_s3₁ p n hM W X Y Z) (associatorSnd_pentagon_s3₂ p n hM W X Y Z)
      (associatorSnd_pentagon_s3₃ p n hM W X Y Z))
    (coprod3_hom_ext (S.flip.obj Y.2 ⋙ (τ).obj Z.1)
      (comp_preservesColimits _ _ (hS.preservesColimits_left Y.2) (hτ Z.1))
      (associatorSnd_pentagon_s4₁ p n hM W X Y Z) (associatorSnd_pentagon_s4₂ p n hM W X Y Z)
      (associatorSnd_pentagon_s4₃ p n hM W X Y Z))
    (associatorSnd_pentagon_s5 p n hM W X Y Z)
    (coprod3_hom_ext ((τ).obj Y.1 ⋙ S.flip.obj Z.2)
      (comp_preservesColimits _ _ (hτ Y.1) (hS.preservesColimits_left Z.2))
      (associatorSnd_pentagon_s6₁ p n hM W X Y Z) (associatorSnd_pentagon_s6₂ p n hM W X Y Z)
      (associatorSnd_pentagon_s6₃ p n hM W X Y Z))
    (coprod3_hom_ext (S.flip.obj Y.2 ⋙ S.flip.obj Z.2)
      (comp_preservesColimits _ _ (hS.preservesColimits_left Y.2)
        (hS.preservesColimits_left Z.2))
      (associatorSnd_pentagon_s7₁ p n hM W X Y Z) (associatorSnd_pentagon_s7₂ p n hM W X Y Z)
      (associatorSnd_pentagon_s7₃ p n hM W X Y Z))

/-- The pentagon identity of `⊗⁺`: `(α_{W,X,Y} ⊗⁺ Z) ≫ α_{W,X⊗⁺Y,Z} ≫ (W ⊗⁺ α_{X,Y,Z}) =
α_{W⊗⁺X,Y,Z} ≫ α_{W,X,Y⊗⁺Z}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorIso_pentagon (W X Y Z : Unitalization A p n) :
    ((t).map (associatorIso p n hM W X Y).hom).app Z ≫
        (associatorIso p n hM W (((t).obj X).obj Y) Z).hom ≫
        ((t).obj W).map (associatorIso p n hM X Y Z).hom =
      (associatorIso p n hM (((t).obj W).obj X) Y Z).hom ≫
        (associatorIso p n hM W X (((t).obj Y).obj Z)).hom := by
  refine Prod.ext ?_ ?_
  · simp only [prod_comp_fst, associatorIso_hom_fst, tensor_map_app_fst, tensor_obj_map_fst]
    exact MonoidalCategory.pentagon W.1 X.1 Y.1 Z.1
  · simp only [prod_comp_snd, associatorIso_hom_snd, tensor_map_app_snd, tensor_obj_map_snd,
      tensor_map_app_fst, tensor_obj_map_fst]
    exact associatorSnd_pentagon p n hM W X Y Z

end AssociatorNaturality

/-- Under the monoidal hypotheses, `⊗⁺` with unit `(ℤ/pⁿℤ, 0)` is a symmetric monoidal structure on
`A⁺`: associator `associatorNatIso`, braiding `braidingNatIso`, unitors `leftUnitor` and
`rightUnitor`, with the pentagon, hexagon, symmetry and triangle identities.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def unitalSymmetricMonoidal : UnitalSymmetricMonoidal (tensor p n T S hS) where
  associator := associatorNatIso p n hM
  braiding := braidingNatIso p n hM
  pentagon a b c d := associatorIso_pentagon p n hM a b c d
  hexagon a b c := associatorIso_hexagon p n hM a b c
  symmetry a b := braidingIso_symmetry p n hM a b
  unit := unit A p n
  leftUnitor := leftUnitor p n T hS
  rightUnitor := rightUnitor p n T hS
  triangle a b := associatorIso_triangle p n hM a b

/-- An extension `E` is symmetric monoidal: `E(X ⊗⁺ Y) ≅ E X ⊗_B E Y` is compatible with the
associators and braidings of `⊗⁺` and of `B`, and, through an isomorphism `E(ℤ/pⁿ, 0) ≅ 1_B`,
with their unitors.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Construction 1.4.2,
p. 28.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
structure TensorExtension.IsSymmetricMonoidal {B : Type*} [Category B] {tensorB : B ⥤ B ⥤ B}
    (σB : UnitalSymmetricMonoidal tensorB) {F : A ⥤ B} (E : TensorExtension p n T S hS tensorB F) :
    Prop where
  assoc : ∀ X Y Z : Unitalization A p n, E.functor.map (associatorIso p n hM X Y Z).hom ≫
      ((E.tensorIso.app X).app (((tensor p n T S hS).obj Y).obj Z)).hom ≫
      (tensorB.obj (E.functor.obj X)).map ((E.tensorIso.app Y).app Z).hom =
    ((E.tensorIso.app (((tensor p n T S hS).obj X).obj Y)).app Z).hom ≫
      (tensorB.map ((E.tensorIso.app X).app Y).hom).app (E.functor.obj Z) ≫
      ((σB.associator.hom.app (E.functor.obj X)).app (E.functor.obj Y)).app (E.functor.obj Z)
  braid : ∀ X Y : Unitalization A p n,
    E.functor.map (braidingIso p n hM X Y).hom ≫ ((E.tensorIso.app Y).app X).hom =
      ((E.tensorIso.app X).app Y).hom ≫
        (σB.braiding.hom.app (E.functor.obj X)).app (E.functor.obj Y)
  unit : ∃ ε : E.functor.obj (unit A p n) ≅ σB.unit,
    (∀ X, E.functor.map ((leftUnitor p n T hS).hom.app X) =
      ((E.tensorIso.app (unit A p n)).app X).hom ≫ (tensorB.map ε.hom).app (E.functor.obj X) ≫
        σB.leftUnitor.hom.app (E.functor.obj X)) ∧
    (∀ X, E.functor.map ((rightUnitor p n T hS).hom.app X) =
      ((E.tensorIso.app X).app (unit A p n)).hom ≫ (tensorB.obj (E.functor.obj X)).map ε.hom ≫
        σB.rightUnitor.hom.app (E.functor.obj X))

end Unitalization

end CategoryTheory

namespace Bialgebra

variable (R : Type u) (H : Type v) [CommRing R] [CommRing H] [Bialgebra R H]

/-- `H` is `N`-torsion (`N = pⁿ`): `N · id_H = 0` in `Hom_{Hopf}(H, H)`, i.e. `id_H^{*N} = η ∘ ε`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.4.4, p. 28.
Catalogue: ht-def-p-n-torsion-hopf-algebra. -/
def IsTorsionBy (N : ℕ) : Prop := toConv (AlgHom.id R H) ^ N = 1

/-- `H[N]`: the Hopf kernel `{x | (id ⊗ [N]) Δx = x ⊗ 1}` of `[N] = id_H^{*N}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 34, prose.
Catalogue: ht-def-p-nilpotent-hopf-algebra. -/
def torsionKernel (N : ℕ) : Submodule R H :=
  LinearMap.ker (_root_.TensorProduct.map LinearMap.id
    (toConv (AlgHom.id R H) ^ N).ofConv.toLinearMap ∘ₗ Coalgebra.comul -
      (TensorProduct.mk R H H).flip 1)

/-- `H` is `p`-nilpotent: it is the union of its subalgebras `H[pⁿ]`, `n ≥ 0`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 34, prose.
Catalogue: ht-def-p-nilpotent-hopf-algebra. -/
def IsPNilpotent (p : ℕ) : Prop := ∀ x : H, ∃ n : ℕ, x ∈ torsionKernel R H (p ^ n)

end Bialgebra

namespace CommCocommBialgCat

variable (κ : Type u) [Field κ] (p n : ℕ)

/-- `Hopf_{κ,n}`: the full subcategory of `Hopf_κ` on the `pⁿ`-torsion Hopf algebras.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.4.4, p. 28.
Catalogue: ht-def-p-n-torsion-hopf-algebra. -/
abbrev HopfTorsionCat : Type _ :=
  ObjectProperty.FullSubcategory fun H : HopfCat.{u, u} κ =>
    Bialgebra.IsTorsionBy κ H.obj.obj (p ^ n)

/-- `Hopf^c_{κ,n} = Hopf^c_κ ∩ Hopf_{κ,n}`: connected `pⁿ`-torsion Hopf algebras.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.4.4, p. 28.
Catalogue: ht-def-p-n-torsion-hopf-algebra. -/
abbrev ConnectedHopfTorsionCat : Type _ :=
  ObjectProperty.FullSubcategory fun H : ConnectedHopfCat.{u, u} κ =>
    Bialgebra.IsTorsionBy κ H.obj.obj.obj (p ^ n)

/-- The inclusion `Hopf^c_{κ,n} ↪ Hopf_{κ,n}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.4.4, p. 28.
Catalogue: ht-def-p-n-torsion-hopf-algebra. -/
def torsionInclusion : ConnectedHopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ObjectProperty.ι _) fun H => H.property

/-- `Hopf_κ^{p-nil}`: the full subcategory of `Hopf_κ` on the `p`-nilpotent Hopf algebras.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 34, prose.
Catalogue: ht-def-p-nilpotent-hopf-algebra. -/
abbrev PNilpotentHopfCat : Type _ :=
  ObjectProperty.FullSubcategory fun H : HopfCat.{u, u} κ => Bialgebra.IsPNilpotent κ H.obj.obj p

variable [Preadditive (ConnectedHopfTorsionCat κ p n)]
  [HasBinaryCoproducts (ConnectedHopfTorsionCat κ p n)]
  [HasZeroObject (ConnectedHopfTorsionCat κ p n)]

/-- The braiding of `S` is the swap on universal elements, `x ⊗ y ↦ y ⊗ x`, where `sHomEquiv`
identifies maps out of `S H H'` with the bilinear maps `H ⊗ H' → K` (`S` is `⊠`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 29, prose.
Catalogue: ht-con-monoidal-extension-of-the-inclusion-of-connected-torsion-hop. -/
def SBraidingIsSwap {T : AbTensoring (ConnectedHopfTorsionCat κ p n)}
    {S : ConnectedHopfTorsionCat κ p n ⥤ ConnectedHopfTorsionCat κ p n ⥤
      ConnectedHopfTorsionCat κ p n} {hS : Unitalization.TensorHypotheses p n S}
    (hM : Unitalization.MonoidalHypotheses p n T hS)
    (sHomEquiv : ∀ H H' K : ConnectedHopfTorsionCat κ p n, ((S.obj H).obj H' ⟶ K) ≃
      Bialgebra.BilinearHom κ H.obj.obj.obj.obj H'.obj.obj.obj.obj K.obj.obj.obj.obj) : Prop :=
  ∀ (H H' : ConnectedHopfTorsionCat κ p n) (x : H.obj.obj.obj.obj)
    (y : H'.obj.obj.obj.obj), ((hM.braiding.hom.app H).app H').hom.hom.hom.hom.hom
      ((sHomEquiv H H' _ (𝟙 _)).toCoalgHom (x ⊗ₜ[κ] y)) =
      (sHomEquiv H' H _ (𝟙 _)).toCoalgHom (y ⊗ₜ[κ] x)

/-- The associator of `S` is the reassociation on universal elements,
`(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`, where `sHomEquiv` identifies maps out of `S H H'` with the bilinear
maps `H ⊗ H' → K` (`S` is `⊠`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 29, prose.
Catalogue: ht-con-monoidal-extension-of-the-inclusion-of-connected-torsion-hop. -/
def SAssociatorIsAssoc {T : AbTensoring (ConnectedHopfTorsionCat κ p n)}
    {S : ConnectedHopfTorsionCat κ p n ⥤ ConnectedHopfTorsionCat κ p n ⥤
      ConnectedHopfTorsionCat κ p n} {hS : Unitalization.TensorHypotheses p n S}
    (hM : Unitalization.MonoidalHypotheses p n T hS)
    (sHomEquiv : ∀ H H' K : ConnectedHopfTorsionCat κ p n, ((S.obj H).obj H' ⟶ K) ≃
      Bialgebra.BilinearHom κ H.obj.obj.obj.obj H'.obj.obj.obj.obj K.obj.obj.obj.obj) : Prop :=
  ∀ (H H' H'' : ConnectedHopfTorsionCat κ p n) (x : H.obj.obj.obj.obj)
    (y : H'.obj.obj.obj.obj) (z : H''.obj.obj.obj.obj),
    (((hM.associator.hom.app H).app H').app H'').hom.hom.hom.hom.hom
      ((sHomEquiv ((S.obj H).obj H') H'' _ (𝟙 _)).toCoalgHom
        ((sHomEquiv H H' _ (𝟙 _)).toCoalgHom (x ⊗ₜ[κ] y) ⊗ₜ[κ] z)) =
      (sHomEquiv H ((S.obj H').obj H'') _ (𝟙 _)).toCoalgHom
        (x ⊗ₜ[κ] (sHomEquiv H' H'' _ (𝟙 _)).toCoalgHom (y ⊗ₜ[κ] z))

set_option genInjectivity false in
/-- `θ : (Hopf^c_{κ,n})⁺ → Hopf_{κ,n}`: the extension of the inclusion carrying `⊗⁺` to `⊠` and the
unit `(ℤ/pⁿ, 0)` to `κ[ℤ/pⁿℤ]`; maps out of `S H H'` and out of `box H H'` are the bilinear maps
`H ⊗ H' → K`, naturally in `H`, `H'`, `K` (the universal property of `⊠` on `Hopf^c_{κ,n}` and on
`Hopf_{κ,n}`). The associator and braiding of `S` are those of `⊠` (on `x ⊗ y ⊗ z` through the
universal bilinear maps), and `θ` is symmetric monoidal for the structure `boxM` of `⊠`, whose
left unitor is pinned at the generator only, `[1] ⊗ x ↦ x` (bilinearity then gives
`[k] ⊗ x ↦ id^{*k}(x)` for every `p`, including `p = 0`, where `ℤ/0ⁿ = ℤ` for `n ≥ 1`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 29, prose.
Catalogue: ht-con-monoidal-extension-of-the-inclusion-of-connected-torsion-hop. -/
structure TorsionInclusionExtension (T : AbTensoring (ConnectedHopfTorsionCat κ p n))
    (S : ConnectedHopfTorsionCat κ p n ⥤ ConnectedHopfTorsionCat κ p n ⥤
      ConnectedHopfTorsionCat κ p n) (hS : Unitalization.TensorHypotheses p n S)
    (hM : Unitalization.MonoidalHypotheses p n T hS)
    (box : HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n)
    (boxM : UnitalSymmetricMonoidal box) extends
    Unitalization.TensorExtension p n T S hS box (torsionInclusion κ p n) where
  sHomEquiv : ∀ H H' K : ConnectedHopfTorsionCat κ p n, ((S.obj H).obj H' ⟶ K) ≃
    Bialgebra.BilinearHom κ H.obj.obj.obj.obj H'.obj.obj.obj.obj K.obj.obj.obj.obj
  sHomEquiv_comp : ∀ {H H' K K' : ConnectedHopfTorsionCat κ p n} (φ : (S.obj H).obj H' ⟶ K)
    (ψ : K ⟶ K'), sHomEquiv H H' K' (φ ≫ ψ) =
      (sHomEquiv H H' K φ).postcomp ψ.hom.hom.hom.hom.hom
  sHomEquiv_precomp : ∀ {H₀ H₀' H H' K : ConnectedHopfTorsionCat κ p n} (f : H₀ ⟶ H)
    (g : H₀' ⟶ H') (φ : (S.obj H).obj H' ⟶ K), sHomEquiv H₀ H₀' K
      ((S.map f).app H₀' ≫ (S.obj H).map g ≫ φ) =
      (sHomEquiv H H' K φ).precomp f.hom.hom.hom.hom.hom g.hom.hom.hom.hom.hom
  boxHomEquiv : ∀ H H' K : HopfTorsionCat κ p n, ((box.obj H).obj H' ⟶ K) ≃
    Bialgebra.BilinearHom κ H.obj.obj.obj H'.obj.obj.obj K.obj.obj.obj
  boxHomEquiv_comp : ∀ {H H' K K' : HopfTorsionCat κ p n} (φ : (box.obj H).obj H' ⟶ K)
    (ψ : K ⟶ K'), boxHomEquiv H H' K' (φ ≫ ψ) = (boxHomEquiv H H' K φ).postcomp ψ.hom.hom.hom.hom
  boxHomEquiv_precomp : ∀ {H₀ H₀' H H' K : HopfTorsionCat κ p n} (f : H₀ ⟶ H) (g : H₀' ⟶ H')
    (φ : (box.obj H).obj H' ⟶ K), boxHomEquiv H₀ H₀' K
      ((box.map f).app H₀' ≫ (box.obj H).map g ≫ φ) =
      (boxHomEquiv H H' K φ).precomp f.hom.hom.hom.hom g.hom.hom.hom.hom
  sBraiding : SBraidingIsSwap κ p n hM sHomEquiv
  sAssociator : SAssociatorIsAssoc κ p n hM sHomEquiv
  unitEquiv : (functor.obj (Unitalization.unit _ p n)).obj.obj.obj ≃ₐc[κ]
    MonoidAlgebra κ (Multiplicative (ZMod (p ^ n)))
  boxBraiding : ∀ (H H' : HopfTorsionCat κ p n) (x : H.obj.obj.obj) (y : H'.obj.obj.obj),
    ((boxM.braiding.hom.app H).app H').hom.hom.hom.hom
      ((boxHomEquiv H H' _ (𝟙 _)).toCoalgHom (x ⊗ₜ[κ] y)) =
      (boxHomEquiv H' H _ (𝟙 _)).toCoalgHom (y ⊗ₜ[κ] x)
  boxAssociator : ∀ (H H' H'' : HopfTorsionCat κ p n) (x : H.obj.obj.obj)
    (y : H'.obj.obj.obj) (z : H''.obj.obj.obj),
    (((boxM.associator.hom.app H).app H').app H'').hom.hom.hom.hom
      ((boxHomEquiv ((box.obj H).obj H') H'' _ (𝟙 _)).toCoalgHom
        ((boxHomEquiv H H' _ (𝟙 _)).toCoalgHom (x ⊗ₜ[κ] y) ⊗ₜ[κ] z)) =
      (boxHomEquiv H ((box.obj H').obj H'') _ (𝟙 _)).toCoalgHom
        (x ⊗ₜ[κ] (boxHomEquiv H' H'' _ (𝟙 _)).toCoalgHom (y ⊗ₜ[κ] z))
  boxUnitEquiv : boxM.unit.obj.obj.obj ≃ₐc[κ] MonoidAlgebra κ (Multiplicative (ZMod (p ^ n)))
  boxLeftUnitor : ∀ (H : HopfTorsionCat κ p n) (x : H.obj.obj.obj),
    (boxM.leftUnitor.hom.app H).hom.hom.hom.hom ((boxHomEquiv boxM.unit H _ (𝟙 _)).toCoalgHom
      (boxUnitEquiv.symm (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) ⊗ₜ[κ] x)) = x
  boxRightUnitor : ∀ H : HopfTorsionCat κ p n, boxM.rightUnitor.hom.app H =
    (boxM.braiding.hom.app H).app boxM.unit ≫ boxM.leftUnitor.hom.app H
  isSymmetricMonoidal : Unitalization.TensorExtension.IsSymmetricMonoidal p n hM boxM
    (⟨functor, extendIso, tensorIso, preservesColimits⟩ :
      Unitalization.TensorExtension p n T S hS box (torsionInclusion κ p n))

end CommCocommBialgCat

namespace DieudonneRing

open CommCocommBialgCat

variable (p : ℕ) [Fact p.Prime]

section Extension

variable (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] (n : ℕ)

/-- The unit `W(κ)/pⁿ` of `LMod_{D_κ/pⁿ}` as an object.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 29, prose.
Catalogue: ht-con-monoidal-extension-of-the-dieudonn-module-functor-on-torsion. -/
def unitModP : LModModP p κ n :=
  ⟨ModuleCat.of _ (UnitModuleModP p κ n), fun x => Submodule.Quotient.induction_on _ x fun w => by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨w, rfl⟩⟩

/-- Symmetric monoidal data `tensorM` on `⊗~` is that of `LMod_{D_κ/pⁿ}` (its braiding is pinned
separately): the associator is `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)` on pure tensors, the unit is `W(κ)/pⁿ`
with left unitor `Tensor.lidModP`, and the right unitor is the braiding followed by the left
unitor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 29, prose.
Catalogue: ht-con-monoidal-extension-of-the-dieudonn-module-functor-on-torsion. -/
def TensorStructureIsStandard (tensorM : UnitalSymmetricMonoidal (tensorFunctorModP p κ n)) :
    Prop :=
  (∀ (M M' M'' : LModModP p κ n) (x : M.obj) (y : M'.obj) (z : M''.obj),
    (((tensorM.associator.hom.app M).app M').app M'').hom.hom
      ((tensorPairing p κ (Tensor p κ M.obj M'.obj) M''.obj).toFun
        ((tensorPairing p κ M.obj M'.obj).toFun x y) z) =
      (tensorPairing p κ M.obj (Tensor p κ M'.obj M''.obj)).toFun x
        ((tensorPairing p κ M'.obj M''.obj).toFun y z)) ∧
  ∃ h : tensorM.unit = unitModP p κ n,
    (∀ (M : LModModP p κ n) (t : Tensor p κ (UnitModuleModP p κ n) M.obj),
      (tensorM.leftUnitor.hom.app M).hom.hom
        ((((tensorFunctorModP p κ n).map (eqToHom h.symm)).app M).hom.hom t) =
        Tensor.lidModP p κ M.property t) ∧
    ∀ M : LModModP p κ n, tensorM.rightUnitor.hom.app M =
      (tensorM.braiding.hom.app M).app tensorM.unit ≫ tensorM.leftUnitor.hom.app M

variable [Preadditive (ConnectedHopfTorsionCat κ p n)]
  [HasBinaryCoproducts (ConnectedHopfTorsionCat κ p n)]
  [HasZeroObject (ConnectedHopfTorsionCat κ p n)]

set_option genInjectivity false in
/-- `θ' : (Hopf^c_{κ,n})⁺ → LMod_{D_κ/pⁿ}`: a functor `DM` identified with `H ↦ DM(H)` (with `F`,
`V`, `W(κ)`), and its extension along `A → A⁺` sending `(ℤ/pⁿ, 0)` to `W(κ)/pⁿ`; maps out of
`S H H'` are the bilinear maps `H ⊗ H' → K`, naturally in `H`, `H'`, `K` (`S` is `⊠`, with the
associator and braiding of `⊠`); the extension is symmetric monoidal for the structure `tensorM` of
`⊗~`, whose braiding is `braidingIsoModP`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 29, prose.
Catalogue: ht-con-monoidal-extension-of-the-dieudonn-module-functor-on-torsion. -/
structure DieudonneTorsionExtension (T : AbTensoring (ConnectedHopfTorsionCat κ p n))
    (S : ConnectedHopfTorsionCat κ p n ⥤ ConnectedHopfTorsionCat κ p n ⥤
      ConnectedHopfTorsionCat κ p n) (hS : Unitalization.TensorHypotheses p n S)
    (hM : Unitalization.MonoidalHypotheses p n T hS)
    (tensorM : UnitalSymmetricMonoidal (tensorFunctorModP p κ n)) where
  sHomEquiv : ∀ H H' K : ConnectedHopfTorsionCat κ p n, ((S.obj H).obj H' ⟶ K) ≃
    Bialgebra.BilinearHom κ H.obj.obj.obj.obj H'.obj.obj.obj.obj K.obj.obj.obj.obj
  sHomEquiv_comp : ∀ {H H' K K' : ConnectedHopfTorsionCat κ p n} (φ : (S.obj H).obj H' ⟶ K)
    (ψ : K ⟶ K'), sHomEquiv H H' K' (φ ≫ ψ) =
      (sHomEquiv H H' K φ).postcomp ψ.hom.hom.hom.hom.hom
  sHomEquiv_precomp : ∀ {H₀ H₀' H H' K : ConnectedHopfTorsionCat κ p n} (f : H₀ ⟶ H)
    (g : H₀' ⟶ H') (φ : (S.obj H).obj H' ⟶ K), sHomEquiv H₀ H₀' K
      ((S.map f).app H₀' ≫ (S.obj H).map g ≫ φ) =
      (sHomEquiv H H' K φ).precomp f.hom.hom.hom.hom.hom g.hom.hom.hom.hom.hom
  sBraiding : SBraidingIsSwap κ p n hM sHomEquiv
  sAssociator : SAssociatorIsAssoc κ p n hM sHomEquiv
  dm : ConnectedHopfTorsionCat κ p n ⥤ LModModP p κ n
  dmEquiv : ∀ H : ConnectedHopfTorsionCat κ p n,
    (dm.obj H).obj ≃+ HopfAlgebra.DieudonneModule p κ H.obj.obj.obj.obj
  dmEquiv_map : ∀ {H H' : ConnectedHopfTorsionCat κ p n} (f : H ⟶ H') x,
    dmEquiv H' ((dm.map f).hom.hom x) =
      HopfAlgebra.DieudonneModule.map p κ _ f.hom.hom.hom.hom.hom (dmEquiv H x)
  dmEquiv_V : ∀ H x,
    dmEquiv H (V p κ • x) = HopfAlgebra.DieudonneModule.verschiebung p κ _ (dmEquiv H x)
  dmEquiv_F : ∀ H x,
    dmEquiv H (F p κ • x) = HopfAlgebra.DieudonneModule.frobenius p κ _ (dmEquiv H x)
  dmEquiv_ι : ∀ H (c : WittVector p κ) x, dmEquiv H (ι c • x) = c • dmEquiv H x
  ext : Unitalization.TensorExtension p n T S hS (tensorFunctorModP p κ n) dm
  unitIso : ext.functor.obj (Unitalization.unit _ p n) ≅ unitModP p κ n
  tensorBraiding : tensorM.braiding = braidingIsoModP p κ n
  tensorStandard : TensorStructureIsStandard p κ n tensorM
  isSymmetricMonoidal : Unitalization.TensorExtension.IsSymmetricMonoidal p n hM tensorM ext

end Extension

section Galois

variable (κ L : Type u) [Field κ] [Field L] [Algebra κ L] [CharP L p]

/-- A `Gal(L/κ)`-action on a discrete `X` is continuous: each `x` is fixed by `Gal(L/E)` for a
finite subextension `E` (an open subgroup).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def IsContinuousGaloisAction {X : Type*} (ρ : (L ≃ₐ[κ] L) → X → X) : Prop :=
  ∀ x, ∃ E : IntermediateField κ L, FiniteDimensional κ E ∧ ∀ σ ∈ E.fixingSubgroup, ρ σ x = x

/-- An object of `(LMod_{D_L/pⁿ})^{Gal}`: a `D_L/pⁿ`-module with a semilinear `Gal(L/κ)`-action
(`σ(λx) = W(σ)(λ) σ(x)`, commuting with `F`, `V`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
structure GaloisModule (n : ℕ) where
  obj : LModModP p L n
  act : (L ≃ₐ[κ] L) → obj.obj →+ obj.obj
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ σ τ x, act (σ * τ) x = act σ (act τ x)
  act_ι : ∀ σ c x, act σ (ι c • x) = ι (WittVector.map (σ : L →+* L) c) • act σ x
  act_F : ∀ σ x, act σ (F p L • x) = F p L • act σ x
  act_V : ∀ σ x, act σ (V p L • x) = V p L • act σ x

/-- A morphism of `(LMod_{D_L/pⁿ})^{Gal}`: a `D_L`-linear map commuting with the actions.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
@[ext] structure GaloisModule.Hom {n : ℕ} (X Y : GaloisModule p κ L n) where
  hom : X.obj ⟶ Y.obj
  comm : ∀ σ x, hom.hom.hom (X.act σ x) = Y.act σ (hom.hom.hom x)

/-- The category `(LMod_{D_L/pⁿ})^{Gal}` of homotopy fixed points.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
instance (n : ℕ) : Category (GaloisModule p κ L n) where
  Hom := GaloisModule.Hom p κ L
  id _ := ⟨𝟙 _, fun _ _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun σ x => (congrArg g.hom.hom.hom (f.comm σ x)).trans (g.comm σ _)⟩
  id_comp f := GaloisModule.Hom.ext (Category.id_comp f.hom)
  comp_id f := GaloisModule.Hom.ext (Category.comp_id f.hom)
  assoc f g h := GaloisModule.Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The full subcategory of `(LMod_{D_L/pⁿ})^{Gal}` on which the Galois action is continuous.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
abbrev ContinuousGaloisModule (n : ℕ) : Type _ :=
  ObjectProperty.FullSubcategory fun N : GaloisModule p κ L n =>
    IsContinuousGaloisAction κ L fun σ => N.act σ

section BaseChange

section BaseChangePlumbing

/-- `W(f)` commutes with the Witt Frobenius, for `f` a ring map in characteristic `p`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem _root_.WittVector.map_frobenius {R R' : Type*} [CommRing R] [CommRing R'] [CharP R p]
    [CharP R' p] (f : R →+* R') (c : WittVector p R) :
    WittVector.map f (WittVector.frobenius c) = WittVector.frobenius (WittVector.map f c) := by
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.frobenius_eq_map_frobenius]
  ext k
  simp only [WittVector.map_coeff, frobenius_def, map_pow]

/-- The ring map `D_R → D_{R'}` induced by a ring map `f : R → R'` (`λ ↦ W(f)(λ)`, `F ↦ F`,
`V ↦ V`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def mapRingHom {R R' : Type*} [CommRing R] [CommRing R'] [CharP R p] [CharP R' p]
    (f : R →+* R') : DieudonneRing p R →+* DieudonneRing p R' :=
  lift (ι.comp (WittVector.map f)) (F p R') (V p R') F_mul_V V_mul_F
    (fun c => by rw [RingHom.comp_apply, RingHom.comp_apply, F_mul_ι, WittVector.map_frobenius])
    (fun c => by rw [RingHom.comp_apply, RingHom.comp_apply, ι_mul_V, WittVector.map_frobenius])

end BaseChangePlumbing

variable [CharP κ p]

/-- The Galois action `D_L → D_L` of `σ`, induced by `W(σ)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
abbrev galoisRingHom (σ : L ≃ₐ[κ] L) : DieudonneRing p L →+* DieudonneRing p L :=
  mapRingHom p (σ : L →+* L)

variable (M : Type u) [AddCommGroup M] [Module (DieudonneRing p κ) M]

/-- The balancing relations of `D_L ⊗_{D_κ} M` on the free `D_L`-module on `M`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
inductive BaseChangeRel : (M →₀ DieudonneRing p L) → Prop
  /-- `1 ⊗ (x + x') = 1 ⊗ x + 1 ⊗ x'`. -/
  | add (x x' : M) : BaseChangeRel (.single (x + x') 1 - (.single x 1 + .single x' 1))
  /-- `1 ⊗ dx = d ⊗ x` for `d ∈ D_κ`. -/
  | smul (d : DieudonneRing p κ) (x : M) :
      BaseChangeRel (.single (d • x) 1 - mapRingHom p (algebraMap κ L) d • .single x 1)

/-- `D_L ⊗_{D_κ} M`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
abbrev BaseChange : Type u :=
  (M →₀ DieudonneRing p L) ⧸ Submodule.span (DieudonneRing p L) {r | BaseChangeRel p κ L M r}

/-- `σ` on the free module: `W(σ)` on coefficients.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def galoisFinsupp (σ : L ≃ₐ[κ] L) : (M →₀ DieudonneRing p L) →ₛₗ[galoisRingHom p κ L σ]
    BaseChange p κ L M where
  toFun v := Submodule.Quotient.mk (Finsupp.mapRange.addMonoidHom
    (galoisRingHom p κ L σ).toAddMonoidHom v)
  map_add' v w := by rw [map_add, Submodule.Quotient.mk_add]
  map_smul' d v := by
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    ext x
    simp only [RingHom.toAddMonoidHom_eq_coe, Finsupp.mapRange.addMonoidHom_apply,
      AddMonoidHom.coe_coe, Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      map_mul]

/-- `σ` on `D_L ⊗_{D_κ} M`, `d ⊗ x ↦ W(σ)(d) ⊗ x` (well defined as `σ` fixes `D_κ ⊆ D_L`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def galoisAct (σ : L ≃ₐ[κ] L) : BaseChange p κ L M →ₛₗ[galoisRingHom p κ L σ]
    BaseChange p κ L M :=
  Submodule.liftQ _ (galoisFinsupp p κ L M σ) (by
    rw [Submodule.span_le]
    rintro r hr
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine Submodule.subset_span ?_
    cases hr with
    | add x x' =>
      simpa only [map_sub, map_add, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one, Set.mem_ofPred_eq] using
        BaseChangeRel.add (κ := κ) (L := L) x x'
    | smul d x =>
      have hι : ∀ {R R' : Type u} [CommRing R] [CommRing R'] [CharP R p] [CharP R' p]
          (f : R →+* R') (c : WittVector p R), mapRingHom p f (ι c) = ι (WittVector.map f c) ∧
            mapRingHom p f (F p R) = F p R' ∧ mapRingHom p f (V p R) = V p R' :=
        fun f c => ⟨lift_ι_apply _ _ _ _ _ _ _ c, lift_F_apply _ _ _ _ _ _ _,
          lift_V_apply _ _ _ _ _ _ _⟩
      have hext : ∀ {R : Type u} [CommRing R] [CharP R p]
          {φ ψ : DieudonneRing p R →+* DieudonneRing p L}, (∀ c, φ (ι c) = ψ (ι c)) →
            φ (F p R) = ψ (F p R) → φ (V p R) = ψ (V p R) → φ = ψ := by
        intro R _ _ φ ψ hc hF hV
        ext d
        obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ (Rel p R) d
        induction a using FreeAlgebra.induction with
        | grade0 r =>
          have hr : (RingQuot.mkAlgHom ℤ (Rel p R) (algebraMap ℤ _ r) : DieudonneRing p R) =
              (r : DieudonneRing p R) := by
            rw [AlgHom.commutes]
            exact eq_intCast (algebraMap ℤ (RingQuot (Rel p R))) r
          rw [hr, map_intCast, map_intCast]
        | grade1 g =>
          cases g with
          | coeff c => exact hc c
          | F => exact hF
          | V => exact hV
        | mul a b ha hb =>
          rw [map_mul]
          exact (map_mul φ _ _).trans ((congrArg₂ (· * ·) ha hb).trans (map_mul ψ _ _).symm)
        | add a b ha hb =>
          rw [map_add]
          exact (map_add φ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add ψ _ _).symm)
      have hc : (galoisRingHom p κ L σ).comp (mapRingHom p (algebraMap κ L)) =
          mapRingHom p (algebraMap κ L) :=
        hext (fun c => by
            rw [RingHom.comp_apply, (hι _ c).1, (hι _ _).1]
            congr 1
            ext k
            simp only [WittVector.map_coeff, RingHom.coe_coe, AlgEquiv.commutes])
          (by rw [RingHom.comp_apply, (hι _ 0).2.1, (hι _ 0).2.1])
          (by rw [RingHom.comp_apply, (hι _ 0).2.2, (hι _ 0).2.2])
      have h := congrArg (fun φ => φ d) hc
      simp only [RingHom.comp_apply] at h
      simpa only [map_sub, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one, Finsupp.smul_single,
        smul_eq_mul, mul_one, h, Set.mem_ofPred_eq] using BaseChangeRel.smul (κ := κ) (L := L) d x)

/-- The map `D_L ⊗ f : D_L ⊗_{D_κ} M → D_L ⊗_{D_κ} M'`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def baseChangeMap {M' : Type u} [AddCommGroup M'] [Module (DieudonneRing p κ) M']
    (f : M →ₗ[DieudonneRing p κ] M') : BaseChange p κ L M →ₗ[DieudonneRing p L]
    BaseChange p κ L M' :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain (DieudonneRing p L) (DieudonneRing p L) f) (by
    rw [Submodule.span_le]
    rintro r hr
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ?_
    cases hr with
    | add x x' =>
      have h := BaseChangeRel.add (κ := κ) (L := L) (f x) (f x')
      rw [← map_add] at h
      simpa only [map_sub, map_add, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        Set.mem_ofPred_eq] using h
    | smul d x =>
      have h := BaseChangeRel.smul (κ := κ) (L := L) d (f x)
      rw [← map_smul] at h
      simpa only [map_sub, LinearMap.map_smul, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Set.mem_ofPred_eq] using h)

variable (n : ℕ)

/-- `D_L ⊗_{D_κ} M` with its Galois action, an object of `(LMod_{D_L/pⁿ})^{Gal}` (`pⁿ` kills
`d ⊗ x = d · (1 ⊗ x)` as it kills `x`, and `W(1) = id`, `W(στ) = W(σ) W(τ)` on `D_L`).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def baseChangeObj (N : LModModP p κ n) : GaloisModule p κ L n :=
  have hι : ∀ {R R' : Type u} [CommRing R] [CommRing R'] [CharP R p] [CharP R' p]
      (f : R →+* R') (c : WittVector p R), mapRingHom p f (ι c) = ι (WittVector.map f c) ∧
        mapRingHom p f (F p R) = F p R' ∧ mapRingHom p f (V p R) = V p R' :=
    fun f c => ⟨lift_ι_apply _ _ _ _ _ _ _ c, lift_F_apply _ _ _ _ _ _ _,
      lift_V_apply _ _ _ _ _ _ _⟩
  have hext : ∀ {R : Type u} [CommRing R] [CharP R p]
      {φ ψ : DieudonneRing p R →+* DieudonneRing p L}, (∀ c, φ (ι c) = ψ (ι c)) →
        φ (F p R) = ψ (F p R) → φ (V p R) = ψ (V p R) → φ = ψ := by
    intro R _ _ φ ψ hc hF hV
    ext d
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ (Rel p R) d
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      have hr : (RingQuot.mkAlgHom ℤ (Rel p R) (algebraMap ℤ _ r) : DieudonneRing p R) =
          (r : DieudonneRing p R) := by
        rw [AlgHom.commutes]
        exact eq_intCast (algebraMap ℤ (RingQuot (Rel p R))) r
      rw [hr, map_intCast, map_intCast]
    | grade1 g =>
      cases g with
      | coeff c => exact hc c
      | F => exact hF
      | V => exact hV
    | mul a b ha hb =>
      rw [map_mul]
      exact (map_mul φ _ _).trans ((congrArg₂ (· * ·) ha hb).trans (map_mul ψ _ _).symm)
    | add a b ha hb =>
      rw [map_add]
      exact (map_add φ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add ψ _ _).symm)
  have hmk : ∀ {M : Type u} [AddCommGroup M] [Module (DieudonneRing p κ) M] (σ : L ≃ₐ[κ] L)
      (v : M →₀ DieudonneRing p L), galoisAct p κ L M σ (Submodule.Quotient.mk v) =
        Submodule.Quotient.mk
          (Finsupp.mapRange.addMonoidHom (galoisRingHom p κ L σ).toAddMonoidHom v) :=
    fun _ _ => rfl
  have hN : ∀ y : BaseChange p κ L N.obj, (p : DieudonneRing p L) ^ n • y = 0 := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H v =>
    induction v using Finsupp.induction_linear with
    | zero => rw [Submodule.Quotient.mk_zero, smul_zero]
    | add v w hv hw => rw [Submodule.Quotient.mk_add, smul_add, hv, hw, add_zero]
    | single x d =>
      have hsmul : ∀ e : DieudonneRing p κ,
          (Submodule.Quotient.mk (Finsupp.single (e • x) 1) : BaseChange p κ L N.obj) =
            mapRingHom p (algebraMap κ L) e • Submodule.Quotient.mk (Finsupp.single x 1) :=
        fun e => by
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          exact Submodule.subset_span (BaseChangeRel.smul e x)
      have hs : Finsupp.single x d = d • Finsupp.single x (1 : DieudonneRing p L) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have h0 := hsmul 0
      rw [zero_smul, map_zero, zero_smul] at h0
      have h1 := hsmul ((p : DieudonneRing p κ) ^ n)
      rw [N.property x, h0, map_pow, map_natCast] at h1
      rw [hs, Submodule.Quotient.mk_smul, ← mul_smul,
        ((Nat.cast_commute p d).pow_left n).eq, mul_smul, ← h1, smul_zero]
  { obj := ⟨ModuleCat.of _ (BaseChange p κ L N.obj), hN⟩
    act σ := (galoisAct p κ L N.obj σ).toAddMonoidHom
    act_one x := by
      have h1 : galoisRingHom p κ L 1 = RingHom.id _ :=
        hext (fun c => by
            rw [(hι _ c).1, RingHom.id_apply]
            congr 1)
          (by rw [(hι _ 0).2.1, RingHom.id_apply])
          (by rw [(hι _ 0).2.2, RingHom.id_apply])
      induction x using Submodule.Quotient.induction_on with
      | H v =>
      change galoisAct p κ L N.obj 1 (Submodule.Quotient.mk v) = _
      rw [hmk, h1]
      congr 1
      ext x
      simp only [RingHom.toAddMonoidHom_eq_coe, RingHom.coe_addMonoidHom_id,
        Finsupp.mapRange.addMonoidHom_id, AddMonoidHom.id_apply]
    act_mul σ τ x := by
      have hmul : galoisRingHom p κ L (σ * τ) =
          (galoisRingHom p κ L σ).comp (galoisRingHom p κ L τ) :=
        hext (fun c => by
            rw [RingHom.comp_apply, (hι _ c).1, (hι _ c).1,
              (hι _ _).1]
            congr 1)
          (by rw [RingHom.comp_apply, (hι _ 0).2.1, (hι _ 0).2.1,
            (hι _ 0).2.1])
          (by rw [RingHom.comp_apply, (hι _ 0).2.2, (hι _ 0).2.2,
            (hι _ 0).2.2])
      induction x using Submodule.Quotient.induction_on with
      | H v =>
      change galoisAct p κ L N.obj (σ * τ) (Submodule.Quotient.mk v) =
        galoisAct p κ L N.obj σ (galoisAct p κ L N.obj τ (Submodule.Quotient.mk v))
      rw [hmk, hmk, hmk, hmul]
      congr 1
      ext x
      simp only [RingHom.toAddMonoidHom_eq_coe, Finsupp.mapRange.addMonoidHom_apply,
        AddMonoidHom.coe_coe, RingHom.coe_comp, Finsupp.mapRange_apply, Function.comp_apply,
        Finsupp.mapRange_mapRange]
    act_ι σ c x := by
      change galoisAct p κ L N.obj σ (ι c • x) = _
      rw [LinearMap.map_smulₛₗ, (hι _ c).1]
      rfl
    act_F σ x := by
      change galoisAct p κ L N.obj σ (F p L • x) = _
      rw [LinearMap.map_smulₛₗ, (hι _ 0).2.1]
      rfl
    act_V σ x := by
      change galoisAct p κ L N.obj σ (V p L • x) = _
      rw [LinearMap.map_smulₛₗ, (hι _ 0).2.2]
      rfl }

/-- The base-change functor `LMod_{D_κ/pⁿ} → (LMod_{D_L/pⁿ})^{Gal}`, `M ↦ D_L ⊗_{D_κ} M`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def baseChange : LModModP p κ n ⥤ GaloisModule p κ L n where
  obj := baseChangeObj p κ L n
  map {N N'} f := ⟨ObjectProperty.homMk (ModuleCat.ofHom (baseChangeMap p κ L N.obj f.hom.hom)),
    fun σ x => by
      have hmk : ∀ {M : Type u} [AddCommGroup M] [Module (DieudonneRing p κ) M] (σ : L ≃ₐ[κ] L)
          (v : M →₀ DieudonneRing p L), galoisAct p κ L M σ (Submodule.Quotient.mk v) =
            Submodule.Quotient.mk
              (Finsupp.mapRange.addMonoidHom (galoisRingHom p κ L σ).toAddMonoidHom v) :=
        fun _ _ => rfl
      induction x using Submodule.Quotient.induction_on with
      | H v =>
      change baseChangeMap p κ L N.obj f.hom.hom (galoisAct p κ L N.obj σ
        (Submodule.Quotient.mk v)) = galoisAct p κ L N'.obj σ
          (baseChangeMap p κ L N.obj f.hom.hom (Submodule.Quotient.mk v))
      rw [hmk, baseChangeMap, Submodule.mapQ_apply, Submodule.mapQ_apply, hmk]
      congr 1
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapRange.addMonoidHom_apply]
      exact Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)⟩
  map_id N := GaloisModule.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun x d => by
      change Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.single x d)) =
        Submodule.Quotient.mk (Finsupp.single x d)
      rw [Finsupp.mapDomain_single]
      rfl))))
  map_comp f g := GaloisModule.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun x d => by
      change Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.single x d)) =
        Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single x d)))
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      rfl))))

end BaseChange

section HopfBaseChangePlumbing

/-- The antipode of `H ∈ Hopf_κ`: a coalgebra map `S` with `id_H * S = 1` in convolution.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def hopfAntipode {κ : Type u} [Field κ] (H : HopfCat.{u, u} κ) : H.obj.obj →ₗc[κ] H.obj.obj :=
  Classical.choose (H.property ((CommCocommBialgCat.forget₂CocommCoalgCat κ).obj H.obj)
    (CoalgHom.id κ H.obj.obj))

/-- Mathlib's `HopfAlgebra` structure on a commutative, cocommutative bialgebra `H` from a
convolution inverse `S` of `id_H` (`S * id_H = 1` by commutativity of convolution).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
@[reducible] def hopfAlgebraOfConvInv {κ : Type u} [Field κ] (H : Type u) [CommRing H]
    [Bialgebra κ H] [Coalgebra.IsCocomm κ H] (S : H →ₗc[κ] H)
    (hS : toConv (LinearMap.id : H →ₗ[κ] H) * toConv (S : H →ₗ[κ] H) = 1) : HopfAlgebra κ H :=
  { (inferInstance : Bialgebra κ H) with
    antipode := (S : H →ₗ[κ] H)
    mul_antipode_rTensor_comul := by
      have h := congrArg ofConv ((mul_comm _ _).trans hS)
      rwa [LinearMap.convMul_def, LinearMap.convOne_def] at h
    mul_antipode_lTensor_comul := by
      have h := congrArg ofConv hS
      rwa [LinearMap.convMul_def, LinearMap.convOne_def] at h }

variable {κ : Type u} (L : Type u) [Field κ] [Field L] [Algebra κ L]

/-- `f ⊗ f : H ⊗[L] H → H ⊗[L] H` for a `σ`-semilinear additive `f : H → H`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def semilinearTensorMap {H : Type u} [CommRing H] [Algebra L H] (σ : L →+* L) (f : H →+ H)
    (hf : ∀ (l : L) x, f (l • x) = σ l • f x) : H ⊗[L] H →+ H ⊗[L] H :=
  TensorProduct.liftAddHom
    { toFun := fun x => (TensorProduct.mk L H H (f x)).toAddMonoidHom.comp f
      map_zero' := by
        ext
        simp only [map_zero, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
          Function.comp_apply, LinearMap.zero_apply, AddMonoidHom.zero_apply]
      map_add' := fun x y => by
        ext
        simp only [map_add, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
          Function.comp_apply, LinearMap.add_apply, TensorProduct.mk_apply,
          AddMonoidHom.add_apply] }
    fun r m n => by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, hf, map_smul, AddMonoidHom.coe_comp,
        LinearMap.toAddMonoidHom_coe, LinearMap.coe_smul, Function.comp_apply, Pi.smul_apply,
        TensorProduct.mk_apply]

/-- `σ ⊗ id` on `L ⊗[κ] H` is `σ`-semilinear.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem baseChangeAct_smul (H : Type u) [CommRing H] [Bialgebra κ H] (σ : L ≃ₐ[κ] L) (l : L)
    (x : L ⊗[κ] H) : Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id κ H) (l • x) =
      σ l • Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id κ H) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul a b =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, Algebra.TensorProduct.map_tmul,
      AlgEquiv.coe_toAlgHom, map_mul, AlgHom.coe_id, id_eq]
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb, smul_add]

/-- `1 ⊗ id` is the identity of `L ⊗[κ] H`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem baseChangeAct_one (H : Type u) [CommRing H] [Bialgebra κ H] (x : L ⊗[κ] H) :
    Algebra.TensorProduct.map (1 : L ≃ₐ[κ] L).toAlgHom (AlgHom.id κ H) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | tmul a b => rfl
  | add a b ha hb => rw [map_add, ha, hb]

/-- `στ ⊗ id = (σ ⊗ id) ∘ (τ ⊗ id)` on `L ⊗[κ] H`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem baseChangeAct_mul (H : Type u) [CommRing H] [Bialgebra κ H] (σ τ : L ≃ₐ[κ] L)
    (x : L ⊗[κ] H) : Algebra.TensorProduct.map (σ * τ).toAlgHom (AlgHom.id κ H) x =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id κ H)
        (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id κ H) x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a b => rfl
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]

/-- `ε ∘ (σ ⊗ id) = σ ∘ ε` on `L ⊗[κ] H`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem baseChangeAct_counit (H : Type u) [CommRing H] [Bialgebra κ H] (σ : L ≃ₐ[κ] L)
    (x : L ⊗[κ] H) : Coalgebra.counit (R := L)
      (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id κ H) x) =
        σ (Coalgebra.counit (R := L) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgHom.coe_id, id_eq,
      TensorProduct.counit_tmul, CommSemiring.counit_apply, map_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- `Δ ∘ (σ ⊗ id) = ((σ ⊗ id) ⊗ (σ ⊗ id)) ∘ Δ` on `L ⊗[κ] H`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem baseChangeAct_comul (H : Type u) [CommRing H] [Bialgebra κ H] (σ : L ≃ₐ[κ] L)
    (x : L ⊗[κ] H) : Coalgebra.comul (R := L) (Algebra.TensorProduct.map σ.toAlgHom
      (AlgHom.id κ H) x) = semilinearTensorMap L (σ : L →+* L)
        (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id κ H)).toRingHom.toAddMonoidHom
        (baseChangeAct_smul L H σ) (Coalgebra.comul x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, TensorProduct.comul_tmul, TensorProduct.comul_tmul,
      AlgHom.id_apply]
    generalize Coalgebra.comul (R := κ) b = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | tmul c d =>
      simp only [AlgEquiv.coe_toAlgHom, CommSemiring.comul_apply,
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, semilinearTensorMap,
        AlgHom.toRingHom_eq_coe, RingHom.toAddMonoidHom_eq_coe, AlgHom.toRingHom_toAddMonoidHom,
        AddMonoidHom.coe_coe, TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Algebra.TensorProduct.map_tmul, map_one, AlgHom.coe_id, id_eq, AddMonoidHom.coe_comp,
        LinearMap.toAddMonoidHom_coe, Function.comp_apply, TensorProduct.mk_apply]
    | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, hc, hd]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- `id_L ⊗ g` commutes with `σ ⊗ id`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem baseChangeAct_map {H H' : Type u} [CommRing H] [Bialgebra κ H] [CommRing H']
    [Bialgebra κ H'] (g : H →ₐc[κ] H') (σ : L ≃ₐ[κ] L) (x : L ⊗[κ] H) :
    Bialgebra.TensorProduct.map (BialgHom.id L L) g
        (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id κ H) x) =
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id κ H')
        (Bialgebra.TensorProduct.map (BialgHom.id L L) g x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- `id_L ⊗ id_H = id`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem baseChangeMap_id (H : Type u) [CommRing H] [Bialgebra κ H] :
    Bialgebra.TensorProduct.map (BialgHom.id L L) (BialgHom.id κ H) = BialgHom.id L (L ⊗[κ] H) :=
  BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun _ _ => rfl)

/-- `id_L ⊗ (g' ∘ g) = (id_L ⊗ g') ∘ (id_L ⊗ g)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem baseChangeMap_comp {H H' H'' : Type u} [CommRing H] [Bialgebra κ H] [CommRing H']
    [Bialgebra κ H'] [CommRing H''] [Bialgebra κ H''] (g : H →ₐc[κ] H') (g' : H' →ₐc[κ] H'') :
    Bialgebra.TensorProduct.map (BialgHom.id L L) (g'.comp g) =
      (Bialgebra.TensorProduct.map (BialgHom.id L L) g').comp
        (Bialgebra.TensorProduct.map (BialgHom.id L L) g) :=
  BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext' fun _ _ => rfl)

end HopfBaseChangePlumbing

/-- An object of `Hopf^{Gal}_{L,n}`: `H ∈ Hopf_{L,n}` with a `Gal(L/κ)`-action by ring maps that
are `σ`-semilinear over `L` and compatible with `ε` and `Δ` (`σ`-semilinear bialgebra maps).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
structure GaloisHopf (n : ℕ) where
  obj : HopfTorsionCat L p n
  act : (L ≃ₐ[κ] L) → obj.obj.obj.obj →+* obj.obj.obj.obj
  act_smul : ∀ σ (l : L) x, act σ (l • x) = σ l • act σ x
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ σ τ x, act (σ * τ) x = act σ (act τ x)
  act_counit : ∀ σ x, Coalgebra.counit (R := L) (act σ x) = σ (Coalgebra.counit (R := L) x)
  act_comul : ∀ σ x, Coalgebra.comul (R := L) (act σ x) =
    semilinearTensorMap L (σ : L →+* L) (act σ).toAddMonoidHom (act_smul σ) (Coalgebra.comul x)

/-- A morphism of `Hopf^{Gal}_{L,n}`: a morphism of `Hopf_{L,n}` commuting with the actions.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
@[ext] structure GaloisHopf.Hom {n : ℕ} (X Y : GaloisHopf p κ L n) where
  hom : X.obj ⟶ Y.obj
  comm : ∀ σ x, hom.hom.hom.hom.hom (X.act σ x) = Y.act σ (hom.hom.hom.hom.hom x)

/-- The category `Hopf^{Gal}_{L,n}` of homotopy fixed points.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
instance (n : ℕ) : Category (GaloisHopf p κ L n) where
  Hom := GaloisHopf.Hom p κ L
  id _ := ⟨𝟙 _, fun _ _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun σ x =>
    (congrArg g.hom.hom.hom.hom.hom (f.comm σ x)).trans (g.comm σ _)⟩
  id_comp f := GaloisHopf.Hom.ext (Category.id_comp f.hom)
  comp_id f := GaloisHopf.Hom.ext (Category.comp_id f.hom)
  assoc f g h := GaloisHopf.Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- `L ⊗[κ] H ∈ Hopf_{L,n}` with `σ` acting by `σ ⊗ id`, for `H ∈ Hopf_{κ,n}`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def baseChangeHopfObj (n : ℕ) (H : HopfTorsionCat κ p n) : GaloisHopf p κ L n :=
  haveI := H.obj.obj.property
  have hS₀ : toConv (LinearMap.id : H.obj.obj.obj →ₗ[κ] H.obj.obj.obj) *
      toConv ((hopfAntipode H.obj : H.obj.obj.obj →ₗc[κ] H.obj.obj.obj) :
        H.obj.obj.obj →ₗ[κ] H.obj.obj.obj) = 1 :=
    Classical.choose_spec (H.obj.property
      ((CommCocommBialgCat.forget₂CocommCoalgCat κ).obj H.obj.obj) (CoalgHom.id κ H.obj.obj.obj))
  have hHopf : ∀ (H₀ : Type u) [CommRing H₀] [Bialgebra κ H₀] [Coalgebra.IsCocomm κ H₀]
      (S₀ : H₀ →ₗc[κ] H₀), toConv (LinearMap.id : H₀ →ₗ[κ] H₀) * toConv (S₀ : H₀ →ₗ[κ] H₀) = 1 →
        IsHopf (⟨CommBialgCat.of L (L ⊗[κ] H₀), inferInstance⟩ : CommCocommBialgCat.{u, u} L) := by
    intro H₀ _ _ _ S₀ hS₀
    let _ := hopfAlgebraOfConvInv H₀ S₀ hS₀
    intro C f
    let S : (L ⊗[κ] H₀) →ₗc[L] (L ⊗[κ] H₀) :=
      Coalgebra.TensorProduct.map (CoalgHom.id L L) S₀
    have hS : S.toLinearMap = HopfAlgebra.antipode L (A := L ⊗[κ] H₀) := rfl
    refine ⟨S.comp f, ?_⟩
    have h := LinearMap.convMul_comp_coalgHom_distrib (toConv LinearMap.id)
      (toConv S.toLinearMap) f
    rw [hS, LinearMap.id_mul_antipode] at h
    apply WithConv.ext
    refine h.symm.trans ?_
    ext c
    simp only [LinearMap.convOne_def, CoalgHom.toLinearMap_eq_coe, LinearMap.coe_comp,
      LinearMap.coe_coe, Function.comp_apply, CoalgHomClass.counit_comp_apply,
      Algebra.linearMap_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hTors : ∀ (H₀ : Type u) [CommRing H₀] [Bialgebra κ H₀], Bialgebra.IsTorsionBy κ H₀ (p ^ n) →
      Bialgebra.IsTorsionBy L (L ⊗[κ] H₀) (p ^ n) := by
    intro H₀ _ _ hH
    have key : ∀ φ ψ : WithConv (H₀ →ₗ[κ] H₀),
        toConv (TensorProduct.AlgebraTensorModule.map (LinearMap.id : L →ₗ[L] L) φ.ofConv) *
          toConv (TensorProduct.AlgebraTensorModule.map (LinearMap.id : L →ₗ[L] L) ψ.ofConv) =
        toConv (TensorProduct.AlgebraTensorModule.map (LinearMap.id : L →ₗ[L] L)
          (φ * ψ).ofConv) := by
      intro φ ψ
      apply WithConv.ext
      refine TensorProduct.AlgebraTensorModule.ext fun l x => ?_
      rw [LinearMap.convMul_apply, TensorProduct.comul_tmul]
      simp only [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        LinearMap.convMul_apply]
      generalize Coalgebra.comul (R := κ) x = t
      induction t using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | tmul a b =>
        change LinearMap.mul' L (L ⊗[κ] H₀) (TensorProduct.map _ _
          (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm κ L κ L L L H₀
            H₀ (((1 : L) ⊗ₜ[L] l) ⊗ₜ[κ] (a ⊗ₜ[κ] b)))) = _
        simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
          TensorProduct.map_tmul, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_coe,
          id_eq, LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    have hone : toConv (TensorProduct.AlgebraTensorModule.map (LinearMap.id : L →ₗ[L] L)
        (1 : WithConv (H₀ →ₗ[κ] H₀)).ofConv) = 1 := by
      apply WithConv.ext
      refine TensorProduct.AlgebraTensorModule.ext fun l x => ?_
      simp only [LinearMap.convOne_def, TensorProduct.AlgebraTensorModule.map_tmul,
        LinearMap.id_coe, id_eq, LinearMap.coe_comp, Function.comp_apply,
        Algebra.linearMap_apply, TensorProduct.counit_tmul, CommSemiring.counit_apply,
        LinearMap.map_smul_of_tower, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, TensorProduct.smul_tmul']
      rw [Algebra.algebraMap_eq_smul_one]
      exact (TensorProduct.smul_tmul _ _ _).symm
    have hpow : ∀ (φ : WithConv (H₀ →ₗ[κ] H₀)) (k : ℕ),
        toConv (TensorProduct.AlgebraTensorModule.map (LinearMap.id : L →ₗ[L] L) φ.ofConv) ^ k =
          toConv (TensorProduct.AlgebraTensorModule.map LinearMap.id (φ ^ k).ofConv) := by
      intro φ k
      induction k with
      | zero => rw [pow_zero, pow_zero, hone]
      | succ k ih => rw [pow_succ, pow_succ, ih, key]
    have hid : toConv (AlgHom.id L (L ⊗[κ] H₀)).toLinearMap = toConv
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : L →ₗ[L] L)
          (toConv (LinearMap.id : H₀ →ₗ[κ] H₀)).ofConv) := by
      apply WithConv.ext
      exact TensorProduct.AlgebraTensorModule.ext fun l x => rfl
    have main : ∀ k, toConv (AlgHom.id κ H₀) ^ k = 1 →
        toConv (AlgHom.id L (L ⊗[κ] H₀)) ^ k = 1 := fun k hk => by
      have h' : toConv (LinearMap.id : H₀ →ₗ[κ] H₀) ^ k = 1 := by
        have := congrArg (fun f => toConv (ofConv f).toLinearMap) hk
        simpa only [AlgHom.toLinearMap_convPow, AlgHom.toLinearMap_convOne,
          AlgHom.toLinearMap_id] using this
      apply WithConv.ofConv_injective
      apply AlgHom.toLinearMap_injective
      apply WithConv.toConv_injective
      rw [AlgHom.toLinearMap_convPow, AlgHom.toLinearMap_convOne, hid, hpow, h', hone]
    exact main _ hH
  { obj := ⟨⟨⟨CommBialgCat.of L (L ⊗[κ] H.obj.obj.obj), inferInstance⟩,
      hHopf _ (hopfAntipode H.obj) hS₀⟩, hTors _ H.property⟩
    act σ := (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id κ H.obj.obj.obj)).toRingHom
    act_smul σ l x := baseChangeAct_smul L _ σ l x
    act_one x := baseChangeAct_one L _ x
    act_mul σ τ x := baseChangeAct_mul L _ σ τ x
    act_counit σ x := baseChangeAct_counit L _ σ x
    act_comul σ x := baseChangeAct_comul L _ σ x }

/-- The functor `Hopf_{κ,n} → Hopf^{Gal}_{L,n}`, `H ↦ L ⊗[κ] H`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 1.4.13, p. 32.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
def baseChangeHopf (n : ℕ) : HopfTorsionCat κ p n ⥤ GaloisHopf p κ L n where
  obj := baseChangeHopfObj p κ L n
  map f := ⟨ObjectProperty.homMk (ObjectProperty.homMk (ObjectProperty.homMk
      (CommBialgCat.ofHom (Bialgebra.TensorProduct.map (BialgHom.id L L) f.hom.hom.hom.hom)))),
    fun σ x => baseChangeAct_map L f.hom.hom.hom.hom σ x⟩
  map_id _ := GaloisHopf.Hom.ext (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ (CommBialgCat.hom_ext (baseChangeMap_id L _)))))
  map_comp _ _ := GaloisHopf.Hom.ext (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ (CommBialgCat.hom_ext (baseChangeMap_comp L _ _)))))

end Galois

end DieudonneRing
