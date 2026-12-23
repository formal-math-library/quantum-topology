import Canon.RepresentationTheory.HarishChandraBimodule.Cell
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

universe v₁ v₂ v₃ v u₁ u₂ u₃ u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- A *horocycle correspondence* `G ←pr– G × B –f→ Y` on equivariant derived categories: `DP` is
`DPζ̂` (on `Y`), `DGB` is `D_G(G × B)`, `DG` is `D_G(G)`; the functors `f^* ⊣ f_*` and
`pr_* ⊣ pr^!` (`pr` is proper since `B` is, so `pr_* = pr_!`), and `dim B`.
See more: Bezrukavnikov–Finkelberg–Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.5, unnumbered (p. 7).
Catalogue: rt-con-functor-h-triangulated-category-character-d-modules. -/
structure HorocycleCorrespondence (DP : Type u₁) [Category.{v₁} DP] (DGB : Type u₂)
    [Category.{v₂} DGB] (DG : Type u₃) [Category.{v₃} DG] where
  /-- `f^* : DPζ̂ → D_G(G × B)`. -/
  pullF : DP ⥤ DGB
  /-- `f_* : D_G(G × B) → DPζ̂`. -/
  pushF : DGB ⥤ DP
  /-- `pr_* : D_G(G × B) → D_G(G)`. -/
  pushPr : DGB ⥤ DG
  /-- `pr^! : D_G(G) → D_G(G × B)`. -/
  shriekPr : DG ⥤ DGB
  /-- `f^* ⊣ f_*`. -/
  adjF : pullF ⊣ pushF
  /-- `pr_* = pr_! ⊣ pr^!`. -/
  adjPr : pushPr ⊣ shriekPr
  /-- `dim B`. -/
  dimB : ℕ

namespace HorocycleCorrespondence

variable {DP : Type u₁} [Category.{v₁} DP] {DGB : Type u₂} [Category.{v₂} DGB] {DG : Type u₃}
  [Category.{v₃} DG] [HasShift DG ℤ] (h : HorocycleCorrespondence DP DGB DG)

/-- The functor `ĈH := pr_* f^* [dim B] : DPζ̂ → D_G(G)`.
See more: Bezrukavnikov–Finkelberg–Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.5, unnumbered (p. 7).
Catalogue: rt-con-functor-h-triangulated-category-character-d-modules. -/
def chFunctor : DP ⥤ DG := h.pullF ⋙ h.pushPr ⋙ shiftFunctor DG (h.dimB : ℤ)

/-- The Harish-Chandra functor `ĤC := f_* pr^! [−dim B] : D_G(G) → DPζ̂`, right adjoint to `ĈH`.
See more: Bezrukavnikov–Finkelberg–Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.5, unnumbered (p. 7).
Catalogue: rt-con-harish-chandra-functor-c. -/
def hcFunctor : DG ⥤ DP := shiftFunctor DG (-(h.dimB : ℤ)) ⋙ h.shriekPr ⋙ h.pushF

variable [Preadditive DG] [Limits.HasZeroObject DG] [∀ n : ℤ, (shiftFunctor DG n).Additive]
  [Pretriangulated DG]

/-- `DCSζ̂(G)`: the smallest (isomorphism-closed) triangulated full subcategory of `D_G(G)`
containing every `ĈH(A)`, `A ∈ DPζ̂`. Reducible, so that the `IsTriangulated` and
`IsClosedUnderIsomorphisms` instances of `ObjectProperty.triangulatedClosure` apply to it.
See more: Bezrukavnikov–Finkelberg–Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.5, unnumbered (p. 7).
Catalogue: rt-con-functor-h-triangulated-category-character-d-modules. -/
abbrev derivedCharacterSheaves : ObjectProperty DG :=
  ObjectProperty.triangulatedClosure h.chFunctor.essImage

/-- `CSζ̂ = DCSζ̂(G) ∩ Perv(G)`, for `t` the perverse t-structure on `D_G(G)`.
See more: Bezrukavnikov–Finkelberg–Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §2.5, unnumbered (p. 7).
Catalogue: rt-con-functor-h-triangulated-category-character-d-modules. -/
def characterSheaves (t : Triangulated.TStructure DG) : ObjectProperty DG :=
  h.derivedCharacterSheaves ⊓ t.heart

end HorocycleCorrespondence

namespace MonoidalCategory

open scoped MonoidalLeftAction

open MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal
  Functor.OplaxMonoidal

/-- `res_f D`: a `B`-module category `D` (`B = QCoh(Y₁)`), regarded as an `A`-module category
(`A = QCoh(Y₂)`) through the monoidal functor `F = f^* : A → B`; a type synonym for `D`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §3.1.1, prose (p. 18).
Catalogue: rt-con-restriction-induction-functors-res-f-ind-f-module-categories. -/
@[nolint unusedArguments]
def RestrictAction {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] (_F : A ⥤ B)
    (D : Type u) : Type u := D

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal]

/-- `res_f D` has the morphisms of `D`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §3.1.1, prose (p. 18).
Catalogue: rt-con-restriction-induction-functors-res-f-ind-f-module-categories. -/
instance (D : Type u) [Category.{v} D] : Category.{v} (RestrictAction F D) :=
  inferInstanceAs (Category D)

/-- The action of `A` on `res_f D`: `a ⊙ d = f^*(a) ⊙ d`, the action
`A → B → (End D)ᵐᵒᵖ` composed with the monoidal functor `F`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §3.1.1, prose (p. 18).
Catalogue: rt-con-restriction-induction-functors-res-f-ind-f-module-categories. -/
instance RestrictAction.monoidalLeftAction (D : Type u) [Category.{v} D]
    [MonoidalLeftAction B D] : MonoidalLeftAction A (RestrictAction F D) :=
  letI : MonoidalLeftAction B (RestrictAction F D) := ‹MonoidalLeftAction B D›
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop B (RestrictAction F D))

/-- `res_f` on 1-morphisms: a `B`-linear functor `H : D → E` is `A`-linear as a functor
`res_f D → res_f E`, with lineator `μ_H(f^*a, d) : f^*a ⊙ H d → H(f^*a ⊙ d)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §3.1.1, prose (p. 18).
Catalogue: rt-con-restriction-induction-functors-res-f-ind-f-module-categories. -/
@[instance_reducible]
def restrictLeftLinear {D : Type u} [Category.{v} D] [MonoidalLeftAction B D]
    {E : Type u₃} [Category.{v₃} E] [MonoidalLeftAction B E] (H : D ⥤ E) [H.LeftLinear B] :
    (show RestrictAction F D ⥤ RestrictAction F E from H).LeftLinear A where
  μₗ a d := μₗ H (F.obj a) d
  δₗ a d := δₗ H (F.obj a) d
  μₗ_naturality_left f d := μₗ_naturality_left H (F.map f) d
  μₗ_naturality_right a _ _ f := μₗ_naturality_right H (F.obj a) f
  μₗ_associativity a a' (d : D) := by
    change μₗ H (F.obj (a ⊗ a')) d ≫ H.map ((δ F a a' ⊵ₗ d) ≫ (αₗ (F.obj a) (F.obj a') d).hom) =
      ((δ F a a' ⊵ₗ H.obj d) ≫ (αₗ (F.obj a) (F.obj a') (H.obj d)).hom) ≫
        F.obj a ⊴ₗ μₗ H (F.obj a') d ≫ μₗ H (F.obj a) (F.obj a' ⊙ₗ d)
    rw [H.map_comp, ← μₗ_naturality_left_assoc, μₗ_associativity, Category.assoc]
  μₗ_unitality (d : D) := by
    change (η F ⊵ₗ H.obj d) ≫ (λₗ (H.obj d)).hom =
      μₗ H (F.obj (𝟙_ A)) d ≫ H.map ((η F ⊵ₗ d) ≫ (λₗ d).hom)
    simp only [μₗ_unitality, μₗ_naturality_left_assoc, Functor.map_comp]
  δₗ_naturality_left f d := δₗ_naturality_left H (F.map f) d
  δₗ_naturality_right a _ _ f := δₗ_naturality_right H (F.obj a) f
  δₗ_associativity a a' (d : D) := by
    change δₗ H (F.obj (a ⊗ a')) d ≫ ((δ F a a' ⊵ₗ H.obj d) ≫
        (αₗ (F.obj a) (F.obj a') (H.obj d)).hom) =
      H.map ((δ F a a' ⊵ₗ d) ≫ (αₗ (F.obj a) (F.obj a') d).hom) ≫
        δₗ H (F.obj a) (F.obj a' ⊙ₗ d) ≫ F.obj a ⊴ₗ δₗ H (F.obj a') d
    rw [← δₗ_naturality_left_assoc, δₗ_associativity, H.map_comp, Category.assoc]
  δₗ_unitality_inv (d : D) := by
    change (λₗ (H.obj d)).inv ≫ (ε F ⊵ₗ H.obj d) =
      H.map ((λₗ d).inv ≫ (ε F ⊵ₗ d)) ≫ δₗ H (F.obj (𝟙_ A)) d
    simp only [δₗ_unitality_inv, Category.assoc, Functor.map_comp, δₗ_naturality_left]
  μₗ_comp_δₗ a d := Functor.LeftLinear.μₗ_comp_δₗ H (F.obj a) d
  δₗ_comp_μₗ a d := Functor.LeftLinear.δₗ_comp_μₗ H (F.obj a) d

variable (C₂ : Type u) [Category.{v} C₂] [MonoidalLeftAction A C₂]

/-- `ind_f C₂ = QCoh(Y₁) ⊗_{QCoh(Y₂)} C₂`, given by its universal property as the value at `C₂`
of the left adjoint of `res_f`: on a `B`-module category `obj`, an `A`-linear unit
`u : C₂ → res_f obj` such that every `A`-linear `G : C₂ → res_f E` (`E` a `B`-module category)
is `u ⋙ H` for a `B`-linear `H : obj → E`, up to an `A`-linear isomorphism, and `B`-linear
isomorphisms `H₁ ≅ H₂` correspond uniquely to `A`-linear ones `u ⋙ H₁ ≅ u ⋙ H₂`. The
`A`-lineator of `u ⋙ H` is `f^*a ⊙ H(u x) → H(f^*a ⊙ u x) → H(u(a ⊙ x))`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §3.1.1, prose (p. 18).
Catalogue: rt-con-restriction-induction-functors-res-f-ind-f-module-categories. -/
structure Induction (obj : Type u₃) [Category.{v₃} obj] [MonoidalLeftAction B obj] where
  /-- The unit `C₂ → res_f (ind_f C₂)`. -/
  unit : C₂ ⥤ RestrictAction F obj
  /-- The unit is `A`-linear. -/
  [linear : unit.LeftLinear A]
  /-- Every `A`-linear `G : C₂ → res_f E` is `unit ⋙ H`, `H` `B`-linear, `A`-linearly. -/
  exists_lift : ∀ (E : Type u₃) [Category.{v₃} E] [MonoidalLeftAction B E]
    (G : C₂ ⥤ RestrictAction F E) [G.LeftLinear A], ∃ (H : obj ⥤ E) (_ : H.LeftLinear B)
    (e : unit ⋙ H ≅ G), ∀ (a : A) (x : C₂),
      μₗ H (F.obj a) (unit.obj x) ≫ H.map (μₗ unit a x) ≫ e.hom.app (a ⊙ₗ x) =
        (F.obj a ⊴ₗ e.hom.app x) ≫ μₗ G a x
  /-- An `A`-linear `unit ⋙ H₁ ≅ unit ⋙ H₂` is the restriction of one `B`-linear `H₁ ≅ H₂`. -/
  unique_lift : ∀ (E : Type u₃) [Category.{v₃} E] [MonoidalLeftAction B E] (H₁ H₂ : obj ⥤ E)
    [H₁.LeftLinear B] [H₂.LeftLinear B] (θ : unit ⋙ H₁ ≅ unit ⋙ H₂),
    (∀ (a : A) (x : C₂), μₗ H₁ (F.obj a) (unit.obj x) ≫ H₁.map (μₗ unit a x) ≫
      θ.hom.app (a ⊙ₗ x) = (F.obj a ⊴ₗ θ.hom.app x) ≫ μₗ H₂ (F.obj a) (unit.obj x) ≫
        H₂.map (μₗ unit a x)) →
    ∃! θ' : H₁ ≅ H₂, (∀ (b : B) (y : obj),
      μₗ H₁ b y ≫ θ'.hom.app (b ⊙ₗ y) = (b ⊴ₗ θ'.hom.app y) ≫ μₗ H₂ b y) ∧
      Functor.isoWhiskerLeft unit θ' = θ

attribute [instance] Induction.linear

end MonoidalCategory

end CategoryTheory
