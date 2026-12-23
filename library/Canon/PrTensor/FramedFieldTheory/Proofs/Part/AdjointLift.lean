/-
Adjunctions lifted along locally faithful maps.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.FirstCells
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect

/-!
# Adjunctions lifted along locally faithful maps

A pseudofunctor faithful on 2-morphisms reflects an adjunction once the unit and the counit are
images: the triangle identities hold as they hold for the images. No fullness and no
completeness is needed, so adjoints of cells in a space of marked cells come from adjunctions
under it whose units and counits carry marks.

## Main results

* `BraidedDualizability.FramedPart.nonempty_adjunction_of_map₂`: reflection of adjunctions.
* `BraidedDualizability.FramedPart.LiftsAdjunction`: an adjunction whose unit and counit are images.
* `BraidedDualizability.FramedPart.hasAdjointCells_of_liftsAdjunction`: adjoints up to paths.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace BraidedDualizability.FramedPart

open Bicategory

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- A pseudofunctor faithful on 2-morphisms reflects an adjunction whose unit and counit are
images. -/
theorem nonempty_adjunction_of_map₂ [(F.mapFunctor a b).Faithful] [(F.mapFunctor b a).Faithful]
    (adj : F.map f ⊣ F.map g) (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (hη : (F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom = adj.unit)
    (hε : (F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom = adj.counit) :
    Nonempty (f ⊣ g) := by
  refine ⟨⟨η, ε, (F.mapFunctor a b).map_injective ?_, (F.mapFunctor b a).map_injective ?_⟩⟩
  · change F.map₂ (leftZigzag η ε) = F.map₂ _
    have h := CobordismGeneral.Values.map₂_leftZigzag F η ε
    rw [hη, hε, adj.left_triangle] at h
    rw [← cancel_epi ((F.mapId a).inv ▷ F.map f ≫ (F.mapComp (𝟙 a) f).inv),
      ← cancel_mono ((F.mapComp f (𝟙 b)).hom ≫ F.map f ◁ (F.mapId b).hom)]
    simp only [bicategoricalComp, Category.assoc] at h ⊢
    simpa [F.map₂_iso_inv] using h.symm
  · change F.map₂ (rightZigzag η ε) = F.map₂ _
    have h := CobordismGeneral.Values.map₂_rightZigzag F η ε
    rw [hη, hε, adj.right_triangle] at h
    rw [← cancel_epi (F.map g ◁ (F.mapId a).inv ≫ (F.mapComp g (𝟙 a)).inv),
      ← cancel_mono ((F.mapComp (𝟙 b) g).hom ≫ (F.mapId b).hom ▷ F.map g)]
    simp only [bicategoricalComp, Category.assoc] at h ⊢
    simpa [F.map₂_iso_inv] using h.symm

end

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C) {a b : B}

/-- The images of `f` and `g` have an adjunction whose unit and counit are images. -/
def LiftsAdjunction (f : a ⟶ b) (g : b ⟶ a) : Prop :=
  ∃ (adj : F.map f ⊣ F.map g) (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b),
    (F.mapId a).inv ≫ F.map₂ η ≫ (F.mapComp f g).hom = adj.unit ∧
      (F.mapComp g f).inv ≫ F.map₂ ε ≫ (F.mapId b).hom = adj.counit

/-- A lifted adjunction is one. -/
theorem LiftsAdjunction.nonempty_adjunction [(F.mapFunctor a b).Faithful]
    [(F.mapFunctor b a).Faithful] {f : a ⟶ b} {g : b ⟶ a} (h : LiftsAdjunction F f g) :
    Nonempty (f ⊣ g) := by
  obtain ⟨adj, η, ε, hη, hε⟩ := h
  exact nonempty_adjunction_of_map₂ F adj η ε hη hε

end

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y' ⟶ Y)
  (hr' : ∀ a, IsSegalSpace (Y'.obj a))
  (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
  (hr : ∀ a, IsSegalSpace (Y.obj a))
  (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  [∀ a b, ((pinnedMarkMap φ hr' hc' hr hc).pseudofunctor.mapFunctor a b).Faithful]

/-- **Adjoints from adjunctions under a space.** A 1-morphism has adjoints up to paths when its
image has a left and a right adjoint, both adjunctions with unit and counit images of cells. -/
theorem hasAdjointCells_of_liftsAdjunction {a b : MarkedBicat (isMarked_pinned hr' hc')}
    {f : a ⟶ b} {c : levelPoint Y' 1}
    (e : SSet.π₀.mk (mapPoint (pinnedι Y') f.edge) = SSet.π₀.mk c)
    (hrt : ∃ g, LiftsAdjunction (pinnedMarkMap φ hr' hc' hr hc).pseudofunctor f g)
    (hlt : ∃ g, LiftsAdjunction (pinnedMarkMap φ hr' hc' hr hc).pseudofunctor g f) :
    HasAdjointCells Y' c :=
  hasAdjointCells_pinnedι_of_adjunctions (hrows := hr') (hcols := hc') (f := f) e
    (hrt.imp fun _ h => h.nonempty_adjunction _) (hlt.imp fun _ h => h.nonempty_adjunction _)

end BraidedDualizability.FramedPart
