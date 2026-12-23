/-
Trifunctors out of tricategories in Segal form.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.CategoryTheory.Tricategory.Algebraic
import Canon.CobordismLurie.LabelledSimplex.Category
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Trifunctors out of tricategories in Segal form

A tricategory can be given in Segal form, as a simplicial diagram of bicategories: the value at a
labelled simplex is the bicategory of the strings of arrows between its vertices, together with
their composites. By the Segal condition, a string is given by its arrows, up to equivalence. This
file defines the functors from such a tricategory to one in algebraic form.

* `StatementNotions.Trifunctor.IsSegal`: the Segal condition.
* `StatementNotions.Trifunctor`: the functors, with all of their data and axioms.
* `StatementNotions.Trifunctor.HTA1`, `StatementNotions.Trifunctor.HTA2`: the two axioms.

## See more

* [C. Schommer-Pries, *Dualizability in low-dimensional higher category theory*], Section 5.2
* [A. M. Cegarra, B. A. Heredia, *Comparing geometric realizations of tricategories*]
-/

universe w v u w' v' u' u₀ uO

noncomputable section

open CategoryTheory Opposite CobordismLurie AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

namespace Trifunctor

/-- The restriction of strings of arrows on a labelled simplex `s` to the simplex on the vertices
`θ 0`, …, `θ m`. -/
def restrict {O : Type uO} (D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}) (s : LabelledSimplex O)
    {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) :
    D.obj (op s) ⥤ᵖ D.obj (op ⟨m, s.vert ∘ θ⟩) :=
  D.map (Quiver.Hom.op ⟨SimplexCategory.mkHom θ, fun _ => rfl⟩)

/-- Pseudofunctors from a bicategory to several others are together an equivalence with the product:
they are so on the categories of morphisms, and every family of objects is equivalent to the values
of an object. -/
def IsProduct {ι : Type} {A : Bicat.{w, v, u}} {B : ι → Bicat.{w, v, u}} (F : ∀ i, A ⥤ᵖ B i) :
    Prop :=
  (∀ a b, (Functor.pi' fun i => (F i).mapFunctor a b).IsEquivalence) ∧
    ∀ b : ∀ i, B i, ∃ a, ∀ i, Equivalent _ ((F i).obj a) (b i)

/-- The *Segal condition* on a diagram `D` of bicategories over the simplices with vertices labelled
in `O`: on every simplex, the restrictions to the edges from each vertex to the next are together an
equivalence with the product. So the strings of arrows on the simplex are the families of arrows
from each vertex to the next, up to equivalence, and on a single vertex there is one string. With
this condition `D` is a Segal category enriched in bicategories, a *tricategory in Segal form* with
the objects `O`.

See more: schommer-pries-dualizability-low-dimensional p.17
Convention: enriched in bicategories and pseudofunctors, with the equivalences of bicategories as weak equivalences. The value at a single vertex is a point up to equivalence only, not on the nose. -/
def IsSegal {O : Type uO} (D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}) : Prop :=
  ∀ s : LabelledSimplex O, IsProduct fun i =>
    restrict D s (SimplexCategory.mkOfSucc i).toOrderHom

/-- The restriction along a pseudofunctor `R` of an adjoint equivalence of pseudofunctors, that is
of its two transformations, its unit and its counit. -/
def restrictEquivalence {A : Type*} [Bicategory A] {B : Type*} [Bicategory B] {C : Type*}
    [Bicategory C] (R : A ⥤ᵖ B) {F G : B ⥤ᵖ C} (e : Bicategory.Equivalence F G) :
    Bicategory.Equivalence (R.comp F) (R.comp G) where
  hom := e.hom.preWhisker R
  inv := e.inv.preWhisker R
  unit :=
    { hom := ⟨e.unit.hom.as.preWhisker R⟩
      inv := ⟨e.unit.inv.as.preWhisker R⟩
      hom_inv_id := Pseudofunctor.StrongTrans.homCategory.ext fun x =>
        congrArg (fun Γ => Γ.as.app (R.obj x)) e.unit.hom_inv_id
      inv_hom_id := Pseudofunctor.StrongTrans.homCategory.ext fun x =>
        congrArg (fun Γ => Γ.as.app (R.obj x)) e.unit.inv_hom_id }
  counit :=
    { hom := ⟨e.counit.hom.as.preWhisker R⟩
      inv := ⟨e.counit.inv.as.preWhisker R⟩
      hom_inv_id := Pseudofunctor.StrongTrans.homCategory.ext fun x =>
        congrArg (fun Γ => Γ.as.app (R.obj x)) e.counit.hom_inv_id
      inv_hom_id := Pseudofunctor.StrongTrans.homCategory.ext fun x =>
        congrArg (fun Γ => Γ.as.app (R.obj x)) e.counit.inv_hom_id }
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun x =>
    congrArg (fun Γ => Γ.hom.as.app (R.obj x)) e.left_triangle)

/-- The diagonal `A ⥤ᵖ A × A` of a bicategory. -/
def diag (A : Type u) [Bicategory.{w, v} A] : StrictPseudofunctor A (A × A) := .mk'
  { obj X := (X, X)
    map f := f ×ₘ f
    map₂ η := η ×ₘ η }

variable {𝒯 : AlgebraicTricategory.{w', v', u', u₀}} {a b c d e : 𝒯.Obj}

/-- The composite `X ↦ F X ⊗ G X` of two pseudofunctors to a tricategory. -/
def tensor {A : Type u} [Bicategory.{w, v} A] (F : A ⥤ᵖ 𝒯.Hom a b) (G : A ⥤ᵖ 𝒯.Hom b c) :
    A ⥤ᵖ 𝒯.Hom a c :=
  (diag A).toPseudofunctor.comp ((F.prod G).comp (𝒯.comp a b c))

/-- The constant pseudofunctor `X ↦ I_a` to a tricategory, through the terminal bicategory. -/
def identity (A : Type u) [Bicategory.{w, v} A] (a : 𝒯.Obj) : A ⥤ᵖ 𝒯.Hom a a :=
  ((Bicategory.Prod.sectL A pt).toPseudofunctor.comp (Bicategory.Prod.snd A _).toPseudofunctor).comp
    (𝒯.id a)

variable {f₀₁ : 𝒯.Hom a b} {f₁₂ : 𝒯.Hom b c} {f₂₃ : 𝒯.Hom c d} {f₀₂ : 𝒯.Hom a c}
  {f₁₃ : 𝒯.Hom b d} {f₀₃ : 𝒯.Hom a d}

/-- The cells `ω` that compare the two composites of `χ` at three composable arrows. -/
abbrev AssocCell (χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂) (χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃)
    (χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃) (χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃) :=
  assocApp 𝒯.associator f₀₁ f₁₂ f₂₃ ≫ compHom 𝒯.comp (𝟙 f₀₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    compHom 𝒯.comp χ₀₁₂ (𝟙 f₂₃) ≫ χ₀₂₃

/-- The cells `γ` that compare `ι` and `χ` with the left unitor. -/
abbrev LeftCell {i : 𝒯.Hom a a} (ι : idObj 𝒯.id a ⟶ i) (χ : compObj 𝒯.comp i f₀₁ ⟶ f₀₁) :=
  compHom 𝒯.comp ι (𝟙 f₀₁) ≫ χ ≅ lApp 𝒯.leftUnitor f₀₁

/-- The cells `δ` that compare `ι` and `χ` with the right unitor. -/
abbrev RightCell {i : 𝒯.Hom b b} (ι : idObj 𝒯.id b ⟶ i) (χ : compObj 𝒯.comp f₀₁ i ⟶ f₀₁) :=
  compHom 𝒯.comp (𝟙 f₀₁) ι ≫ χ ≅ rApp 𝒯.rightUnitor f₀₁

section Axioms

variable {f₃₄ : 𝒯.Hom d e} {f₂₄ : 𝒯.Hom c e} {f₁₄ : 𝒯.Hom b e} {f₀₄ : 𝒯.Hom a e}
  {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₁₄ : compObj 𝒯.comp f₀₁ f₁₄ ⟶ f₀₄} {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₀₂₄ : compObj 𝒯.comp f₀₂ f₂₄ ⟶ f₀₄} {χ₀₃₄ : compObj 𝒯.comp f₀₃ f₃₄ ⟶ f₀₄}
  {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃} {χ₁₂₄ : compObj 𝒯.comp f₁₂ f₂₄ ⟶ f₁₄}
  {χ₁₃₄ : compObj 𝒯.comp f₁₃ f₃₄ ⟶ f₁₄} {χ₂₃₄ : compObj 𝒯.comp f₂₃ f₃₄ ⟶ f₂₄}

/-- The pasting of the cells `ω` at three faces of a 4-simplex with the pentagonator of the target,
one side of the axiom (HTA1). -/
def hta1Left (ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃) (ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄)
    (ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄) :
    (assocApp 𝒯.associator (compObj 𝒯.comp f₀₁ f₁₂) f₂₃ f₃₄ ≫
          assocApp 𝒯.associator f₀₁ f₁₂ (compObj 𝒯.comp f₂₃ f₃₄)) ≫
        compHom 𝒯.comp (𝟙 f₀₁) (compHom 𝒯.comp (𝟙 f₁₂) χ₂₃₄) ≫
          compHom 𝒯.comp (𝟙 f₀₁) χ₁₂₄ ≫ χ₀₁₄ ⟶
      (compHom 𝒯.comp (compHom 𝒯.comp χ₀₁₂ (𝟙 f₂₃)) (𝟙 f₃₄) ≫ compHom 𝒯.comp χ₀₂₃ (𝟙 f₃₄)) ≫
        χ₀₃₄ :=
  (𝒯.pentagonator f₀₁ f₁₂ f₂₃ f₃₄).inv ▷
      (compHom 𝒯.comp (𝟙 f₀₁) (compHom 𝒯.comp (𝟙 f₁₂) χ₂₃₄) ≫
        compHom 𝒯.comp (𝟙 f₀₁) χ₁₂₄ ≫ χ₀₁₄) ⊗≫
    (compHom 𝒯.comp (assocApp 𝒯.associator f₀₁ f₁₂ f₂₃) (𝟙 f₃₄) ≫
        assocApp 𝒯.associator f₀₁ (compObj 𝒯.comp f₁₂ f₂₃) f₃₄) ◁
      (compIso3 𝒯.comp (whiskerLeftIso (𝟙 f₀₁) (λ_ (𝟙 f₀₁))) ω₁₂₃₄).hom ▷ χ₀₁₄ ⊗≫
    compHom 𝒯.comp (assocApp 𝒯.associator f₀₁ f₁₂ f₂₃) (𝟙 f₃₄) ◁
      (assocNat 𝒯.associator (𝟙 f₀₁) χ₁₂₃ (𝟙 f₃₄)).inv ▷ (compHom 𝒯.comp (𝟙 f₀₁) χ₁₃₄ ≫ χ₀₁₄) ⊗≫
    (compHom 𝒯.comp (assocApp 𝒯.associator f₀₁ f₁₂ f₂₃) (𝟙 f₃₄) ≫
        compHom 𝒯.comp (compHom 𝒯.comp (𝟙 f₀₁) χ₁₂₃) (𝟙 f₃₄)) ◁ ω₀₁₃₄.hom ⊗≫
    (compIso3 𝒯.comp ω₀₁₂₃ (whiskerLeftIso (𝟙 f₃₄) (λ_ (𝟙 f₃₄)))).hom ▷ χ₀₃₄

/-- The pasting of the cells `ω` at the other two faces with the image `π` of the pentagonator of
the source, the other side of the axiom (HTA1). -/
def hta1Right (ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄) (ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄)
    (π : 𝟙 f₀₄ ≅ 𝟙 f₀₄) :
    (assocApp 𝒯.associator (compObj 𝒯.comp f₀₁ f₁₂) f₂₃ f₃₄ ≫
          assocApp 𝒯.associator f₀₁ f₁₂ (compObj 𝒯.comp f₂₃ f₃₄)) ≫
        compHom 𝒯.comp (𝟙 f₀₁) (compHom 𝒯.comp (𝟙 f₁₂) χ₂₃₄) ≫
          compHom 𝒯.comp (𝟙 f₀₁) χ₁₂₄ ≫ χ₀₁₄ ⟶
      (compHom 𝒯.comp (compHom 𝒯.comp χ₀₁₂ (𝟙 f₂₃)) (𝟙 f₃₄) ≫ compHom 𝒯.comp χ₀₂₃ (𝟙 f₃₄)) ≫
        χ₀₃₄ :=
  𝟙 _ ⊗≫
    assocApp 𝒯.associator (compObj 𝒯.comp f₀₁ f₁₂) f₂₃ f₃₄ ◁
      ((assocNat 𝒯.associator (𝟙 f₀₁) (𝟙 f₁₂) χ₂₃₄).inv ≫
        (compHomIso 𝒯.comp (compIdIso 𝒯.comp f₀₁ f₁₂) (Iso.refl χ₂₃₄)).hom ▷
          assocApp 𝒯.associator f₀₁ f₁₂ f₂₄) ▷ (compHom 𝒯.comp (𝟙 f₀₁) χ₁₂₄ ≫ χ₀₁₄) ⊗≫
    (assocApp 𝒯.associator (compObj 𝒯.comp f₀₁ f₁₂) f₂₃ f₃₄ ≫
        compHom 𝒯.comp (𝟙 (compObj 𝒯.comp f₀₁ f₁₂)) χ₂₃₄) ◁ ω₀₁₂₄.hom ⊗≫
    assocApp 𝒯.associator (compObj 𝒯.comp f₀₁ f₁₂) f₂₃ f₃₄ ◁
      (compNat 𝒯.comp (idNat χ₀₁₂).symm (idNat χ₂₃₄)).hom ▷ χ₀₂₄ ⊗≫
    (assocApp 𝒯.associator (compObj 𝒯.comp f₀₁ f₁₂) f₂₃ f₃₄ ◁
        (compHomIso 𝒯.comp (Iso.refl χ₀₁₂) (compIdIso 𝒯.comp f₂₃ f₃₄).symm).hom ≫
      (assocNat 𝒯.associator χ₀₁₂ (𝟙 f₂₃) (𝟙 f₃₄)).inv) ▷ (compHom 𝒯.comp (𝟙 f₀₂) χ₂₃₄ ≫ χ₀₂₄) ⊗≫
    compHom 𝒯.comp (compHom 𝒯.comp χ₀₁₂ (𝟙 f₂₃)) (𝟙 f₃₄) ◁ ω₀₂₃₄.hom ⊗≫
    (compHom 𝒯.comp (compHom 𝒯.comp χ₀₁₂ (𝟙 f₂₃)) (𝟙 f₃₄) ≫ compHom 𝒯.comp χ₀₂₃ (𝟙 f₃₄) ≫ χ₀₃₄) ◁
      π.inv ⊗≫ 𝟙 _

section

variable {i : 𝒯.Hom b b} {ι : idObj 𝒯.id b ⟶ i} {χ₀₁₁ : compObj 𝒯.comp f₀₁ i ⟶ f₀₁}
  {χ₁₁₂ : compObj 𝒯.comp i f₁₂ ⟶ f₁₂}

variable (χ₀₁₂) in
/-- The pasting of `γ` with the middle unit cell of the target, one side of the axiom (HTA2). -/
def hta2Left (γ : LeftCell ι χ₁₁₂) :
    assocApp 𝒯.associator f₀₁ (idObj 𝒯.id b) f₁₂ ≫
        (compHom 𝒯.comp (𝟙 f₀₁) (compHom 𝒯.comp ι (𝟙 f₁₂)) ≫ compHom 𝒯.comp (𝟙 f₀₁) χ₁₁₂) ≫ χ₀₁₂ ⟶
      compHom 𝒯.comp (rApp 𝒯.rightUnitor f₀₁) (𝟙 f₁₂) ≫ χ₀₁₂ :=
  assocApp 𝒯.associator f₀₁ (idObj 𝒯.id b) f₁₂ ◁
      (compTensorator 𝒯.comp (𝟙 f₀₁) (𝟙 f₀₁) (compHom 𝒯.comp ι (𝟙 f₁₂)) χ₁₁₂ ≪≫
        compHomIso 𝒯.comp (λ_ (𝟙 f₀₁)) γ).hom ▷ χ₀₁₂ ⊗≫
    (𝒯.middleUnit f₀₁ f₁₂).hom ▷ χ₀₁₂

/-- The pasting of `ω` and `δ` with the image `μ` of the middle unit cell of the source, the other
side of the axiom (HTA2). -/
def hta2Right (ω : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂) (δ : RightCell ι χ₀₁₁) (μ : 𝟙 f₀₂ ≅ 𝟙 f₀₂) :
    assocApp 𝒯.associator f₀₁ (idObj 𝒯.id b) f₁₂ ≫
        (compHom 𝒯.comp (𝟙 f₀₁) (compHom 𝒯.comp ι (𝟙 f₁₂)) ≫ compHom 𝒯.comp (𝟙 f₀₁) χ₁₁₂) ≫ χ₀₁₂ ⟶
      compHom 𝒯.comp (rApp 𝒯.rightUnitor f₀₁) (𝟙 f₁₂) ≫ χ₀₁₂ :=
  𝟙 _ ⊗≫
    (assocNat 𝒯.associator (𝟙 f₀₁) ι (𝟙 f₁₂)).inv ▷ (compHom 𝒯.comp (𝟙 f₀₁) χ₁₁₂ ≫ χ₀₁₂) ⊗≫
    compHom 𝒯.comp (compHom 𝒯.comp (𝟙 f₀₁) ι) (𝟙 f₁₂) ◁ ω.hom ⊗≫
    (compTensorator 𝒯.comp (compHom 𝒯.comp (𝟙 f₀₁) ι) χ₀₁₁ (𝟙 f₁₂) (𝟙 f₁₂) ≪≫
      compHomIso 𝒯.comp δ (λ_ (𝟙 f₁₂))).hom ▷ χ₀₁₂ ⊗≫
    (compHom 𝒯.comp (rApp 𝒯.rightUnitor f₀₁) (𝟙 f₁₂) ≫ χ₀₁₂) ◁ μ.hom ⊗≫ 𝟙 _

end

end Axioms

/-- The image of an automorphism of an identity under a pseudofunctor, as one of an identity. -/
def mapAut {A : Type*} [Bicategory A] {B : Type*} [Bicategory B] (F : A ⥤ᵖ B) {x : A}
    (μ : 𝟙 x ≅ 𝟙 x) : 𝟙 (F.obj x) ≅ 𝟙 (F.obj x) :=
  (F.mapId x).symm ≪≫ F.map₂Iso μ ≪≫ F.mapId x

/-- The axiom (HTA1) of a trifunctor from a tricategory `D` in Segal form, on its data `hom`, `χ`
and `ω`: for all quadruples of composable arrows, those of a string `τ` from `i` to `j`, from `j` to
`k`, from `k` to `l` and from `l` to `m`, the pasting of three cells `ω` with the pentagonator of
the target is equal to the pasting of the other two with the image of the pentagonator of the
source.

With one object, it is the axiom of a monoidal homomorphism `K : C ⟶ C'` of monoidal bicategories,
in which `C` has a pentagonator of its own: for every trifunctor from `D` to `C` with all objects of
`C` as values, `K` satisfies that axiom if and only if the data that it gives on `D` satisfy this
one (`RefinedNotions.SegalForm.IsEssSurjAt.hta1_iff`). Every `C` has such a `D`, the words of its
objects (`RefinedNotions.SegalForm.freeTrifunctor`). Moreover, every `D` with one object is equivalent
to some `C` (`RefinedNotions.SegalForm.exists_monoidalBicategory`); that every `C` is equivalent to
some `D` is the coherence theorem of Gordon, Power and Street, which is cited here.

It agrees with the axiom for a source in algebraic form: by
`StatementNotions.GrayTrifunctorCells.hta1_iff` for a Gray category, and by
`StatementNotions.AlgebraicSource.hta1_iff`, at the strings of arrows, for a monoidal bicategory.  By
`StatementNotions.GrayMonoidSource.hta1_iff` it is the axiom of a monoidal homomorphism that is
strict on identities, if the source is a Gray monoid.

See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: standard textbooks
Convention: any number of objects. The source is in Segal form, which is equivalent to the algebraic one. There four arrows have one composite, whatever the brackets, so the pentagonator of the source at `τ` is the identity of the identity of `τ`. 
In full: a condition on given constraint cells. All bracketings of four arrows of the source have the same composite, so `π` is an automorphism of an identity. `Trifunctor` asks the axiom of all its cells, with `π` the identity, as its source is in Segal form. -/
def HTA1 {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} (_ : IsSegal D)
    {obj : O → 𝒯.Obj} (hom : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (_ : i ≤ j),
      D.obj (op s) ⥤ᵖ 𝒯.Hom (obj (s.vert i)) (obj (s.vert j)))
    (χ : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
      Bicategory.Equivalence (tensor (hom s ij) (hom s jk)) (hom s (ij.trans jk)))
    (ω : ∀ (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (kl : k ≤ l) (τ : D.obj (op s)), AssocCell ((χ s ij jk).hom.app τ)
        ((χ s (ij.trans jk) kl).hom.app τ) ((χ s jk kl).hom.app τ)
        ((χ s ij (jk.trans kl)).hom.app τ)) : Prop :=
  ∀ (s : LabelledSimplex O) {i j k l m : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (lm : l ≤ m) (τ : D.obj (op s)),
    hta1Left (ω s ij jk kl τ) (ω s ij (jk.trans kl) lm τ) (ω s jk kl lm τ) =
      hta1Right (ω s ij jk (kl.trans lm) τ) (ω s (ij.trans jk) kl lm τ)
        (mapAut (hom s (ij.trans (jk.trans (kl.trans lm)))) (Iso.refl (𝟙 τ)))

/-- The axiom (HTA2) of a trifunctor from a tricategory `D` in Segal form, on its data `hom`, `χ`,
`ι`, `ω`, `γ` and `δ`: for all pairs of composable arrows, those of a string `τ` from `i` to `j` and
from `j` to `k`, the pasting of `γ` with the middle unit cell of the target is equal to the pasting
of `ω` and `δ` with the image of the middle unit cell of the source.

With one object, it is the axiom of a monoidal homomorphism `K : C ⟶ C'` of monoidal bicategories,
in which `C` has middle unit cells of its own: for every trifunctor from `D` to `C` with all objects
of `C` as values, `K` satisfies that axiom if and only if the data that it gives on `D` satisfy this
one (`RefinedNotions.SegalForm.IsEssSurjAt.hta2_iff`). Every `C` has such a `D`, the words of its
objects (`RefinedNotions.SegalForm.freeTrifunctor`), and every `D` with one object is equivalent to
some `C` (`RefinedNotions.SegalForm.exists_monoidalBicategory`).

It agrees with the axiom for a source in algebraic form: by
`StatementNotions.GrayTrifunctorCells.hta2_iff` for a Gray category, and by
`StatementNotions.AlgebraicSource.hta2_iff`, at the strings of arrows, for a monoidal bicategory.

See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: standard textbooks
Convention: any number of objects. The source is in Segal form, which is equivalent to the algebraic one. There an arrow is its own composite with an identity, so the middle unit cell at `τ` is the identity of the identity of `τ`. `δ` is the mate, for right unitors `f ⊗ I ⟶ f`. 
In full: The source is in Segal form, where an arrow is its own composite with an identity, so its middle unit cell at `τ` is the identity of the identity of `τ`. `δ` is taken as the mate, for right unitors `f ⊗ I ⟶ f`. -/
def HTA2 {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} (_ : IsSegal D)
    {obj : O → 𝒯.Obj} (hom : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (_ : i ≤ j),
      D.obj (op s) ⥤ᵖ 𝒯.Hom (obj (s.vert i)) (obj (s.vert j)))
    (χ : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
      Bicategory.Equivalence (tensor (hom s ij) (hom s jk)) (hom s (ij.trans jk)))
    (ι : ∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)),
      Bicategory.Equivalence (identity _ (obj (s.vert i))) (hom s (le_refl i)))
    (ω : ∀ (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (kl : k ≤ l) (τ : D.obj (op s)), AssocCell ((χ s ij jk).hom.app τ)
        ((χ s (ij.trans jk) kl).hom.app τ) ((χ s jk kl).hom.app τ)
        ((χ s ij (jk.trans kl)).hom.app τ))
    (γ : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
      LeftCell ((ι s i).hom.app τ) ((χ s (le_refl i) ij).hom.app τ))
    (δ : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
      RightCell ((ι s j).hom.app τ) ((χ s ij (le_refl j)).hom.app τ)) : Prop :=
  ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (τ : D.obj (op s)),
    hta2Left ((χ s ij jk).hom.app τ) (γ s jk τ) =
      hta2Right (ω s ij (le_refl j) jk τ) (δ s ij τ)
        (mapAut (hom s (ij.trans jk)) (Iso.refl (𝟙 τ)))

end Trifunctor

open Trifunctor

/-- A *trifunctor* from a tricategory `D` in Segal form to a tricategory `𝒯`. In Segal form, a
tricategory with the objects `O` is a simplicial diagram of bicategories with the Segal condition:
`D s` is the bicategory of the strings of arrows between the vertices of the simplex `s`, together
with their composites. This is Tamsamani's form of a weak 3-category, over bicategories; an
algebraic tricategory has it as its Segal nerve. The trifunctor has a value for each object;
pseudofunctors `hom` on the arrows; adjoint equivalences `χ`, from the composite of the values of
two arrows to the value of their composite, and `ι`, from the identity of a value to the value of an
identity; and invertible modifications `ω`, `γ` and `δ` that satisfy the two axioms of Gordon, Power
and Street. All of this is written for the vertices `i ≤ j ≤ k ≤ l` of any simplex `s` and agrees
with its restriction to faces and degeneracies, so it is given by its values on the simplices with
these vertices alone. With one object, a trifunctor is a monoidal homomorphism.

See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.7
See more: standard textbooks
See more: schommer-pries-thesis-2d-extended-tqft p.118
Convention: any number of objects. The source is in Tamsamani's form, equivalent to the algebraic one by the nerve: a Segal category enriched in bicategories. Strings have one composite, so the images of associator, unitors, `π` and `μ` are identities. Data restrict to faces. `δ` is the mate, for `f ⊗ I ⟶ f`. 
In full: The source is a tricategory in Tamsamani's form, not the algebraic one. Strings of arrows have one composite, so the images of associator, unitors, pentagonator and middle unit cell are identities. -/
structure Trifunctor {O : Type uO} (D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u})
    (𝒯 : AlgebraicTricategory.{w', v', u', u₀}) where
  /-- The Segal condition, which makes `D` a tricategory. -/
  segal : IsSegal D
  /-- The values of the objects. -/
  obj : O → 𝒯.Obj
  /-- The values of the edge from `i` to `j` of a simplex. -/
  hom (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
    D.obj (op s) ⥤ᵖ 𝒯.Hom (obj (s.vert i)) (obj (s.vert j))
  /-- The edges of a face are edges of the simplex. -/
  hom_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) :
    (restrict D s θ).comp (hom ⟨m, s.vert ∘ θ⟩ ij) = hom s (θ.monotone ij)
  /-- The comparison `χ` of composites, an adjoint equivalence. -/
  χ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    Bicategory.Equivalence (tensor (hom s ij) (hom s jk)) (hom s (ij.trans jk))
  χ_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    restrictEquivalence (restrict D s θ) (χ ⟨m, s.vert ∘ θ⟩ ij jk) ≍
      χ s (θ.monotone ij) (θ.monotone jk)
  /-- The comparison `ι` of identities, an adjoint equivalence. -/
  ι (s : LabelledSimplex O) (i : Fin (s.len + 1)) :
    Bicategory.Equivalence (identity _ (obj (s.vert i))) (hom s (le_refl i))
  ι_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    (i : Fin (m + 1)) :
    restrictEquivalence (restrict D s θ) (ι ⟨m, s.vert ∘ θ⟩ i) ≍ ι s (θ i)
  /-- The invertible modification `ω`. -/
  ω (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (τ : D.obj (op s)) :
    AssocCell ((χ s ij jk).hom.app τ) ((χ s (ij.trans jk) kl).hom.app τ) ((χ s jk kl).hom.app τ)
      ((χ s ij (jk.trans kl)).hom.app τ)
  ω_naturality (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    (kl : k ≤ l) {τ τ' : D.obj (op s)} (g : τ ⟶ τ') :
    compHom 𝒯.comp (compHom 𝒯.comp ((hom s ij).map g) ((hom s jk).map g)) ((hom s kl).map g) ◁
          (ω s ij jk kl τ').hom ≫
        (pasteNat (compNat 𝒯.comp ((χ s ij jk).hom.naturality g) (idNat ((hom s kl).map g)))
          ((χ s (ij.trans jk) kl).hom.naturality g)).hom =
      (pasteNat (assocNat 𝒯.associator ((hom s ij).map g) ((hom s jk).map g) ((hom s kl).map g))
        (pasteNat (compNat 𝒯.comp (idNat ((hom s ij).map g)) ((χ s jk kl).hom.naturality g))
          ((χ s ij (jk.trans kl)).hom.naturality g))).hom ≫ (ω s ij jk kl τ).hom ▷ (hom s _).map g
  ω_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j k l : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (τ : D.obj (op s)) :
    ω ⟨m, s.vert ∘ θ⟩ ij jk kl ((restrict D s θ).obj τ) ≍
      ω s (θ.monotone ij) (θ.monotone jk) (θ.monotone kl) τ
  /-- The invertible modification `γ`. -/
  γ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    LeftCell ((ι s i).hom.app τ) ((χ s (le_refl i) ij).hom.app τ)
  γ_naturality (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) {τ τ' : D.obj (op s)}
    (g : τ ⟶ τ') :
    compHom 𝒯.comp (idHom 𝒯.id _) ((hom s ij).map g) ◁ (γ s ij τ').hom ≫
        ((𝒯.leftUnitor _ _).hom.naturality ((hom s ij).map g)).hom =
      (pasteNat (compNat 𝒯.comp ((ι s i).hom.naturality g) (idNat ((hom s ij).map g)))
        ((χ s (le_refl i) ij).hom.naturality g)).hom ≫ (γ s ij τ).hom ▷ (hom s ij).map g
  γ_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    γ ⟨m, s.vert ∘ θ⟩ ij ((restrict D s θ).obj τ) ≍ γ s (θ.monotone ij) τ
  /-- The invertible modification `δ`. -/
  δ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    RightCell ((ι s j).hom.app τ) ((χ s ij (le_refl j)).hom.app τ)
  δ_naturality (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) {τ τ' : D.obj (op s)}
    (g : τ ⟶ τ') :
    compHom 𝒯.comp ((hom s ij).map g) (idHom 𝒯.id _) ◁ (δ s ij τ').hom ≫
        ((𝒯.rightUnitor _ _).hom.naturality ((hom s ij).map g)).hom =
      (pasteNat (compNat 𝒯.comp (idNat ((hom s ij).map g)) ((ι s j).hom.naturality g))
        ((χ s ij (le_refl j)).hom.naturality g)).hom ≫ (δ s ij τ).hom ▷ (hom s ij).map g
  δ_restrict (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) (τ : D.obj (op s)) :
    δ ⟨m, s.vert ∘ θ⟩ ij ((restrict D s θ).obj τ) ≍ δ s (θ.monotone ij) τ
  hta1 : HTA1 segal hom χ ω
  hta2 : HTA2 segal hom χ ι ω γ δ

end StatementNotions
