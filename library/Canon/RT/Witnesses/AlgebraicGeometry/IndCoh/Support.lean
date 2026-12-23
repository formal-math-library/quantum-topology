import Canon.AlgebraicGeometry.IndCoh.Support
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.Data.Rat.Defs

universe u v

open CategoryTheory Limits MonoidalCategory Opposite CartesianMonoidalCategory

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.Support

section Pairs

variable {A B C : Type u}

/-- `h ▷ C` on a pair. -/
theorem whiskerRight_pair (h : A ⟶ B) (p : A ⊗ C) : (h ▷ C) p = (h p.1, p.2) := rfl

/-- `C ◁ h` on a pair. -/
theorem whiskerLeft_pair (h : A ⟶ B) (p : C ⊗ A) : (C ◁ h) p = (p.1, h p.2) := rfl

/-- The associator on a pair. -/
theorem associator_pair (p : (A ⊗ B) ⊗ C) : (α_ A B C).hom p = (p.1.1, (p.1.2, p.2)) := rfl

/-- The left unitor on a pair. -/
theorem leftUnitor_pair (p : 𝟙_ (Type u) ⊗ A) : (λ_ A).hom p = p.2 := rfl

/-- The right unitor on a pair. -/
theorem rightUnitor_pair (p : A ⊗ 𝟙_ (Type u)) : (ρ_ A).hom p = p.1 := rfl

/-- The braiding on a pair. -/
theorem braiding_pair (p : A ⊗ B) : (β_ A B).hom p = (p.2, p.1) := rfl

end Pairs

section Functions

variable {𝒞 : Type v} [Category.{u} 𝒞] [CartesianMonoidalCategory 𝒞] [BraidedCategory 𝒞]
  (U : 𝒞 ⥤ Type u)

/-- `S ↦ (U S → ℚ)`: `ℚ`-valued functions on the underlying set of `S`, contravariant. -/
def funOn : 𝒞ᵒᵖ ⥤ Type u where
  obj S := U.obj S.unop → ℚ
  map h := TypeCat.ofHom fun f x => f (U.map h.unop x)

omit [CartesianMonoidalCategory 𝒞] [BraidedCategory 𝒞] in
@[simp]
theorem funOn_map_apply {S T : 𝒞ᵒᵖ} (h : S ⟶ T) (f : (funOn U).obj S) (x : U.obj T.unop) :
    (funOn U).map h f x = f (U.map h.unop x) :=
  rfl

/-- The external product `(f ⊠ g)(p) = f(p₁) * g(p₂)`, with unit the constant `1`. -/
instance funOn.laxBraided : (funOn U).LaxBraided where
  ε := TypeCat.ofHom fun _ _ => 1
  μ S T := TypeCat.ofHom fun p x =>
    p.1 (U.map (fst S.unop T.unop) x) * p.2 (U.map (snd S.unop T.unop) x)
  μ_natural_left h X' := by
    ext ⟨f, g⟩
    funext x
    simp [funOn, whiskerRight_pair, ← Functor.map_comp_apply, -Functor.map_comp]
  μ_natural_right X' h := by
    ext ⟨f, g⟩
    funext x
    simp [funOn, whiskerLeft_pair, ← Functor.map_comp_apply, -Functor.map_comp]
  associativity X Y Z := by
    ext ⟨⟨f, g⟩, e⟩
    funext x
    simp [funOn, whiskerRight_pair, whiskerLeft_pair, associator_pair, ← Functor.map_comp_apply,
      -Functor.map_comp, mul_assoc]
  left_unitality X := by
    ext ⟨u, f⟩
    funext x
    simp [funOn, whiskerRight_pair, leftUnitor_pair, ← Functor.map_comp_apply, -Functor.map_comp]
  right_unitality X := by
    ext ⟨f, u⟩
    funext x
    simp [funOn, whiskerLeft_pair, rightUnitor_pair, ← Functor.map_comp_apply, -Functor.map_comp]
  braided X Y := by
    ext ⟨f, g⟩
    funext x
    simp [funOn, braiding_pair, ← Functor.map_comp_apply, -Functor.map_comp, mul_comm]

end Functions

/-- The cartesian monoidal structure of finite sets (finite discrete schemes). -/
noncomputable instance fintypeCartesian : CartesianMonoidalCategory FintypeCat.{0} :=
  .ofHasFiniteProducts

/-- The symmetric braiding of finite sets. -/
noncomputable instance fintypeBraided : BraidedCategory FintypeCat.{0} :=
  .ofCartesianMonoidalCategory

/-- `ι : FintypeCat ⥤ Type`, finite discrete schemes inside discrete prestacks, preserves
products. -/
noncomputable instance inclMonoidal : FintypeCat.incl.{0}.Monoidal :=
  .ofChosenFiniteProducts _

/-- `F = IndCoh^!` on finite sets, decategorified: `S ↦ (S → ℚ)`. -/
abbrev finFun : FintypeCat.{0}ᵒᵖ ⥤ Type := funOn FintypeCat.incl

/-- Its extension to all sets, `X ↦ (X → ℚ)`. -/
abbrev setFun : (Type)ᵒᵖ ⥤ Type := funOn (𝟭 Type)

/-- `ι.op ⋙ (X ↦ (X → ℚ)) = (S ↦ (S → ℚ))`, with the identity restriction map. -/
def restriction : FintypeCat.incl.{0}.op ⋙ setFun ⟶ finFun where
  app _ := TypeCat.ofHom fun f => f

/-- The right extension `(X ↦ (X → ℚ), id)` of `finFun` along `ι.op`. -/
def setFunExtension : Functor.RightExtension FintypeCat.incl.{0}.op finFun :=
  Functor.RightExtension.mk setFun restriction

/-- The one-point finite set. -/
def pt : FintypeCat.{0} := FintypeCat.of PUnit

/-- The point `a : X`, as an object of the index category `(S → X)` of the limit. -/
def pointArrow (X : Type) (a : X) :
    StructuredArrow (op X) FintypeCat.incl.{0}.op :=
  StructuredArrow.mk (Y := op pt) (TypeCat.ofHom fun _ => a).op

/-- `(X → ℚ) = lim_{S → X, S finite} (S → ℚ)`: the extension is a pointwise right Kan extension.
A function on `X` is determined by its values at the points `pt → X`, and a compatible family
`(φ_{S → X})` is determined by the members at points. -/
def setFunExtension_isPointwise : setFunExtension.IsPointwiseRightKanExtension := fun X =>
  { lift c := TypeCat.ofHom fun y a => c.π.app (pointArrow X.unop a) y PUnit.unit
    fac c j := by
      ext y
      funext s
      exact congrArg (fun m => m y PUnit.unit) (c.π.naturality
        (StructuredArrow.homMk (f := j) (f' := pointArrow X.unop (j.hom.unop s))
          (FintypeCat.homMk (X := pt) fun _ => s).op rfl))
    uniq c m hm := by
      ext y
      funext a
      exact congrArg (fun m => m y PUnit.unit) (hm (pointArrow X.unop a)) }

/- `Functor.ShriekPrestackExtension` is about functors of ∞-categories `𝒮 ⟶ CAlg(𝒟)`.
Catalogue: rt-con-symmetric-monoidal-structure-indcoh-prestk-aft. -/

end RT.Witnesses.AlgebraicGeometry.IndCoh.Support
