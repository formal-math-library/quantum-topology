import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Eigensheaf
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Dense

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory ShriekSheafFormalism

namespace AlgebraicGeometry.Laumon

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- FGKV's complex `S'_E := ν̃_!(F_E)` on `M'_n`, where `ν̃ : Q̃ ⟶ M'_n` sends
`(L, s, J, (J_i), (s_i))` to `(L, s ∘ s_{n-1})` and `F_E = α^*(L_E) ⊗ β^*(I_ψ)` is the sheaf on
Laumon's `Q̃` (`α : Q̃ ⟶ Coh_n`, `β = β_1 + ⋯ + β_{n-1} : Q̃ ⟶ 𝔾_a`, `I_ψ` the Artin–Schreier
sheaf).
See more: fgkv-geometric-whittaker, §3.5, unnumbered (p. 13).
Catalogue: rt-def-complex-s-e-m-n. -/
def laumonWhittakerPushforward {Qt Coh Mn A : C} [AddMonObj A] (ν : Qt ⟶ Mn) (α : Qt ⟶ Coh)
    (n : ℕ) (β : Fin (n - 1) → (Qt ⟶ A)) (LE : F.D Coh) (I : F.NontrivialCharacterSheaf A) :
    F.D Mn :=
  (F.pushShriek ν).obj (laumonWhittakerSheaf F α n β LE I)

end AlgebraicGeometry.Laumon

namespace CategoryTheory

open MonoidalCategory.MonoidalRightAction

variable {M QZ MZ V : Type*} [Category M] [Category QZ] [Category MZ] [Category V]
  [MonoidalCategory V] [MonoidalRightAction V M]

/-- The functor `Id_M ⊗ Γ_! : M ⊗ QCoh(Z) → M ⊗ Vect_e ≃ M`: a colimit-preserving functor
`MZ ⥤ M` (`MZ = M ⊗ QCoh(Z)`) with a natural isomorphism `(Id_M ⊗ Γ_!)(m ⊠ F) ≅ m ⊙ᵣ Γ_!(F)` on
pure tensors. Here `boxtimes : (m, F) ↦ m ⊠ F` is the external product, `Γ_! : QZ ⥤ V` and
`V = Vect_e` acts on `M` on the right.
See more: agkrrv-restricted-variation, §13.3.7, formula (13.15).
Catalogue: rt-con-functor-hecke-m-m-via. -/
structure IdTensorFunctor (boxtimes : M ⥤ QZ ⥤ MZ) (Γ : QZ ⥤ V) where
  /-- The functor `Id_M ⊗ Γ_! : M ⊗ QCoh(Z) ⥤ M`. -/
  functor : MZ ⥤ M
  /-- `Id_M ⊗ Γ_!` is continuous. -/
  [preservesColimits : Limits.PreservesColimits functor]
  /-- `(Id_M ⊗ Γ_!)(m ⊠ F) ≅ m ⊙ᵣ Γ_!(F)`, naturally in `m` and `F`. -/
  pureIso : boxtimes ⋙ (Functor.whiskeringRight QZ MZ M).obj functor ≅
    (curriedAction V M).flip ⋙ (Functor.whiskeringLeft QZ V M).obj Γ

attribute [instance] IdTensorFunctor.preservesColimits

/-- Auxiliary vocabulary for `IdTensorFunctor`: the pure tensors `m ⊠ F` (`boxtimes`) are dense
in `MZ = M ⊗ QCoh(Z)`. There are a type `S` in the universe of the morphisms of `M` (the one that
`PreservesColimits` reads for `Id_M ⊗ Γ_!`) and a family `p : S → M × QZ` such that
`(s ↦ (p s).1 ⊠ (p s).2)`, on the full subcategory of `M × QZ` that `p` induces, is a dense
functor: every object of `MZ` is the canonical colimit of the pure tensors over it. Ours: the
source prints no such hypothesis; whether it holds for `M ⊗ QCoh(Z)` is not checked.
See more: agkrrv-restricted-variation, §13.3.7, formula (13.15) (auxiliary; the printed notion is
`IdTensorFunctor`).
Catalogue: rt-con-functor-hecke-m-m-via. -/
def PureTensorsDense.{v₁, v₂, v₃, u₁, u₂, u₃} {M : Type u₁} {QZ : Type u₂} {MZ : Type u₃}
    [Category.{v₁} M] [Category.{v₂} QZ] [Category.{v₃} MZ] (boxtimes : M ⥤ QZ ⥤ MZ) : Prop :=
  ∃ (S : Type v₁) (p : S → M × QZ), (inducedFunctor p ⋙ Functor.uncurry.obj boxtimes).IsDense

/-- The functor (13.15) `Hecke(Z, M) → M` of AGKRRV (there `Z = LocSys^restr_G(X)`, `f = id`): the
forgetful functor `oblv_{Hecke,Z} : Hecke(Z, M) ⥤ M ⊗ QCoh(Z)` followed by
`Id_M ⊗ Γ_! : M ⊗ QCoh(Z) ⥤ M`.
See more: agkrrv-restricted-variation, §13.3.7, formula (13.15).
Catalogue: rt-con-functor-hecke-m-m-via. -/
def heckeGammaShriek {H : Type*} [Category H] {boxtimes : M ⥤ QZ ⥤ MZ} {Γ : QZ ⥤ V}
    (oblvZ : H ⥤ MZ) (E : IdTensorFunctor boxtimes Γ) : H ⥤ M :=
  oblvZ ⋙ E.functor

/-- The functor (13.15) on objects: `h ↦ (Id_M ⊗ Γ_!)(oblv_{Hecke,Z}(h))`.
See more: agkrrv-restricted-variation, §13.3.7, formula (13.15).
Catalogue: rt-con-functor-hecke-m-m-via. -/
@[simp]
lemma heckeGammaShriek_obj {H : Type*} [Category H] {boxtimes : M ⥤ QZ ⥤ MZ} {Γ : QZ ⥤ V}
    (oblvZ : H ⥤ MZ) (E : IdTensorFunctor boxtimes Γ) (h : H) :
    (heckeGammaShriek oblvZ E).obj h = E.functor.obj (oblvZ.obj h) := rfl

end CategoryTheory
