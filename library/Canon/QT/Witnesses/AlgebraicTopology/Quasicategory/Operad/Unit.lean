/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Internal/Types/Basic.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.Unit
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.GroupTheory.Submonoid.Center
import Mathlib.Data.Matrix.Mul
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Unit

universe u

attribute [local simp] types_tensorObj_def types_tensorUnit_def in
/-- A monoid `M` as a monoid object of `(Type u, ×)`. -/
abbrev monObjOfMonoid (M : Type u) [Monoid M] : MonObj M where
  one := ↾fun _ => 1
  mul := ↾fun p => p.1 * p.2
  one_mul := by cat_disch
  mul_one := by cat_disch
  mul_assoc := by ext ⟨⟨x, y⟩, z⟩; simp [_root_.mul_assoc]

/-- The inclusion of the centre `Z(A) ⊆ A` of a monoid in `(Type u, ×)` exhibits the
centre: it is a central monoid map through which every central monoid map factors uniquely. -/
theorem isCenter_center (A : Type u) [Monoid A] :
    @MonObj.IsCenter (Type u) _ _ _ (Submonoid.center A) A (monObjOfMonoid _) (monObjOfMonoid A)
      (↾(Subtype.val : Submonoid.center A → A)) := by
  let := monObjOfMonoid A
  let := monObjOfMonoid (Submonoid.center A)
  refine ⟨⟨by ext; rfl, by ext; rfl⟩, ?_, fun W _ φ hφ hc => ?_⟩
  · ext ⟨z, a⟩
    exact (Submonoid.mem_center_iff.1 z.2 a).symm
  · have hcomm (w : W) (g : A) : g * φ w = φ w * g :=
      (ConcreteCategory.congr_hom (CC := fun X ↦ X) hc (w, g)).symm
    refine ⟨↾fun w => ⟨φ w, Submonoid.mem_center_iff.2 (hcomm w)⟩, ⟨⟨?_, ?_⟩, rfl⟩, ?_⟩
    · ext u
      exact ConcreteCategory.congr_hom (CC := fun X ↦ X) hφ.one_hom u
    · ext p
      exact ConcreteCategory.congr_hom (CC := fun X ↦ X) hφ.mul_hom p
    · rintro ψ ⟨-, h⟩
      ext w
      exact ConcreteCategory.congr_hom (CC := fun X ↦ X) h w

/-- The centre of the matrix monoid `M₂(ℤ)` (the scalar matrices), with its inclusion, is the
centre of `M₂(ℤ)` as a monoid object of `(Type, ×)` (`k = 1`).
See more: Lurie, Higher Algebra, p. 758. -/
theorem matrix_isCenter :
    @MonObj.IsCenter Type _ _ _ (Submonoid.center (Matrix (Fin 2) (Fin 2) ℤ))
      (Matrix (Fin 2) (Fin 2) ℤ) (monObjOfMonoid _) (monObjOfMonoid _) (↾Subtype.val) :=
  isCenter_center _

section Nerve

variable {C : Type u} [SmallCategory C]

/-- The comparison `h(N C) ⥤ C` (the counit of `h ⊣ N`) is fully faithful. -/
def nerveHoFullyFaithful :
    (SSet.Truncated.HomotopyCategory.descOfTruncation
      (𝟙 ((SSet.truncation 2).obj (nerve C)))).FullyFaithful :=
  (Cat.equivOfIso (asIso (SSet.Truncated.nerve₂Adj.counit.app (Cat.of C)))).fullyFaithfulFunctor

/-- The comparison `h(N C) ⥤ C` sends the class of the edge of `f` back to `f`. -/
theorem nerve_homEquiv_map_id (x y : (nerve C) _⦋0⦌) (f : nerveEquiv x ⟶ nerveEquiv y) :
    nerve.homEquiv ((nerve.homEquiv.symm f).toTruncated.map
      (𝟙 ((SSet.truncation 2).obj (nerve C)))) = f := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨g, rfl⟩ := (nerve.homEquiv (x := nerveEquiv.symm x) (y := nerveEquiv.symm y)).surjective f
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
  rw [Equiv.symm_apply_apply]
  exact (nerve.homEquiv_edgeMk g).trans (nerve.homEquiv_edgeMk g).symm

/-- The comparison `h(N C) ⥤ C` sends the class of an edge `e` to `nerve.homEquiv e`. -/
theorem nerveHo_map_homMk {x y : (nerve C) _⦋0⦌} (e : SSet.Edge x y) :
    (SSet.Truncated.HomotopyCategory.descOfTruncation (𝟙 ((SSet.truncation 2).obj (nerve C)))).map
      (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) = nerve.homEquiv e := by
  obtain ⟨g, rfl⟩ := nerve.homEquiv.symm.surjective e
  exact (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
    ((nerve_homEquiv_map_id x y g).trans (nerve.homEquiv.apply_symm_apply g).symm)

/-- The comparison `h(N C) ⥤ C` sends the class of the edge of `g` back to `g`. -/
theorem nerveHo_map_homMk_symm {x y : (nerve C) _⦋0⦌} (g : nerveEquiv x ⟶ nerveEquiv y) :
    (SSet.Truncated.HomotopyCategory.descOfTruncation (𝟙 ((SSet.truncation 2).obj (nerve C)))).map
      (SSet.Truncated.HomotopyCategory.homMk (nerve.homEquiv.symm g).toTruncated) = g :=
  (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
    (nerve_homEquiv_map_id x y g)

/-- `nerve.homEquiv` carries the image of an edge under `N F` to `F` of its morphism. -/
theorem homEquiv_map_nerveMap (F : C ⥤ C) {x y : (nerve C) _⦋0⦌} (e : SSet.Edge x y) :
    nerve.homEquiv (e.map (nerveMap F)) = F.map (nerve.homEquiv e) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact nerve.homEquiv_edgeMk_map_nerveMap g F

/-- A reflection `η : 𝟭 ⟶ L` of `C` onto `P` is a truncation functor on `N C` onto `P`. -/
def truncationFunctorOfReflection (L : C ⥤ C) (η : 𝟭 C ⟶ L) (P : C → Prop)
    (hmem : ∀ c, P (L.obj c))
    (huniv : ∀ c y, P y → Function.Bijective fun g : L.obj c ⟶ y => η.app c ≫ g) :
    SSet.TruncationFunctor (nerve C) fun x => P (nerveEquiv x) where
  obj := nerveMap L
  unit x := nerve.homEquiv.symm (η.app (nerveEquiv x))
  unit_natural {x x'} f := by
    apply (nerveHoFullyFaithful (C := C)).map_injective
    rw [Functor.map_comp, Functor.map_comp]
    erw [nerveHo_map_homMk_symm, nerveHo_map_homMk_symm]
    rw [nerveHo_map_homMk, nerveHo_map_homMk, homEquiv_map_nerveMap]
    exact (η.naturality (nerve.homEquiv f)).symm
  mem x := hmem (nerveEquiv x)
  universal x y hy := by
    let e₁ := (nerveHoFullyFaithful (C := C)).homEquiv (X := SSet.hoObj ((nerveMap L).app _ x))
      (Y := SSet.hoObj y)
    let e₂ := (nerveHoFullyFaithful (C := C)).homEquiv (X := SSet.hoObj x) (Y := SSet.hoObj y)
    have key : (fun g : SSet.hoObj ((nerveMap L).app _ x) ⟶ SSet.hoObj y =>
        SSet.Truncated.HomotopyCategory.homMk
          (nerve.homEquiv.symm (η.app (nerveEquiv x))).toTruncated ≫ g) =
        e₂.symm ∘ (fun g : L.obj (nerveEquiv x) ⟶ nerveEquiv y => η.app (nerveEquiv x) ≫ g) ∘
          e₁ := by
      funext g
      apply e₂.injective
      refine ((SSet.Truncated.HomotopyCategory.descOfTruncation
        (𝟙 ((SSet.truncation 2).obj (nerve C)))).map_comp _ _).trans ?_
      refine Eq.trans ?_ (e₂.apply_symm_apply _).symm
      exact congrArg (fun f : nerveEquiv x ⟶ L.obj (nerveEquiv x) => f ≫ e₁ g)
        ((SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
          (nerve_homEquiv_map_id _ ((nerveMap L).app _ x) (η.app (nerveEquiv x))))
    rw [key]
    exact e₂.symm.bijective.comp ((huniv _ _ hy).comp e₁.bijective)

end Nerve

/-- The support `α ↦ τ≤-1 α = PLift (Nonempty α)` (the image of `α → pt`). -/
def supportFunctor : Type ⥤ Type where
  obj α := PLift (Nonempty α)
  map f := ↾fun p => ⟨p.down.map f⟩

/-- `τ≤-1` on `Set` (made small), `α ↦ PLift (Nonempty α)`. -/
def setSupport : AsSmall.{1} Type ⥤ AsSmall.{1} Type :=
  AsSmall.down ⋙ supportFunctor ⋙ AsSmall.up

/-- The unit `η_α : α → τ≤-1 α`, `a ↦ ⟨a⟩`. -/
def setSupportUnit : 𝟭 (AsSmall.{1} Type) ⟶ setSupport where
  app c := AsSmall.up.map (↾fun a => ⟨⟨a⟩⟩)
  naturality _ _ _ := ULift.ext _ _ (by ext; rfl)

/-- `η_α^* : [τ≤-1 α, β] → [α, β]` is bijective for every subsingleton `β`. -/
theorem setSupportUnit_bijective (c y : AsSmall.{1} Type) (hy : Subsingleton (AsSmall.down.obj y)) :
    Function.Bijective fun g : setSupport.obj c ⟶ y => setSupportUnit.app c ≫ g := by
  refine ⟨fun g g' _ => ULift.ext _ _ (by ext; exact hy.elim _ _),
    fun h => ⟨AsSmall.up.map (↾fun p => AsSmall.down.map h (Classical.choice p.down)), ?_⟩⟩
  exact ULift.ext _ _ (by ext; exact hy.elim _ _)

/-- The Postnikov truncation `τ≤-1` of the ∞-category `N(Set)`: the support
`α ↦ PLift (Nonempty α)` with unit `a ↦ ⟨a⟩`, onto the (`-1`)-truncated objects, the
subsingletons.
See more: Lurie, Higher Algebra, p. 1218. -/
def setTruncationFunctor :
    SSet.TruncationFunctor (nerve (AsSmall.{1} Type))
      fun x => Subsingleton (AsSmall.down.obj (nerveEquiv x)) :=
  truncationFunctorOfReflection setSupport setSupportUnit
    (fun c => Subsingleton (AsSmall.down.obj c))
    (fun _ => ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩) setSupportUnit_bijective

end QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Unit
