/-
Markings given by one pointing for every 1-morphism, up to good identities.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.LiftAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.CompositePointings

/-!
# Markings up to good identities

When every 1-morphism of a bicategory over one read by a comparison has one valid pointing of its
image, compatible with identities and composites up to good identities, the pointings related to
these by good identities are markings in the sense of `MarkingLaws`.

* `BraidedDualizability.RigidField.AlikePointings`: pointings related by good identities.
* `BraidedDualizability.RigidField.markingLaws_of_pointings`: the markings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u w w' u' w₂ w₂' u₂

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {R : SubBrTens k}

section

variable {x y z : B} {p : labelObj P C₀ (vectObj P C₀) ⟶ x}
  {q : labelObj P C₀ (vectObj P C₀) ⟶ y} {r : labelObj P C₀ (vectObj P C₀) ⟶ z}
  {f : x ⟶ y} {g : y ⟶ z} {π π' π'' : q ⟶ p ≫ f}

variable (P C₀ R) in
/-- The identity is good between two pointings both ways. -/
def AlikePointings (π π' : q ⟶ p ≫ f) : Prop :=
  IsGood P C₀ R π π' (p ◁ 𝟙 f) ∧ IsGood P C₀ R π' π (p ◁ 𝟙 f)

/-- A valid pointing is alike to itself. -/
theorem IsValid.alikePointings (h : IsValid P C₀ R π) : AlikePointings P C₀ R π π := by
  have := h.isGood_id
  rw [← whiskerLeft_id] at this
  exact ⟨this, this⟩

/-- Alike pointings are alike the other way. -/
theorem AlikePointings.symm (h : AlikePointings P C₀ R π π') : AlikePointings P C₀ R π' π :=
  ⟨h.2, h.1⟩

variable (hC : RigidField.Closed P C₀ R)

include hC

/-- Being alike is transitive. -/
theorem AlikePointings.trans (h : AlikePointings P C₀ R π π')
    (h' : AlikePointings P C₀ R π' π'') : AlikePointings P C₀ R π π'' :=
  ⟨by simpa using hC.isGood_comp h.1 h'.1, by simpa using hC.isGood_comp h'.2 h.2⟩

/-- Composites of alike pointings are alike. -/
theorem AlikePointings.composite {σ σ' : r ⟶ q ≫ g} (h : AlikePointings P C₀ R π π')
    (h' : AlikePointings P C₀ R σ σ') {f₁ : x ⟶ z} (c : f ≫ g ≅ f₁) :
    AlikePointings P C₀ R (σ ≫ π ▷ g ≫ (α_ p f g).hom ≫ p ◁ c.hom)
      (σ' ≫ π' ▷ g ≫ (α_ p f g).hom ≫ p ◁ c.hom) :=
  ⟨hC.isGood_composite h.1 h'.1 c c (ν := 𝟙 f₁) (by simp),
    hC.isGood_composite h.2 h'.2 c c (ν := 𝟙 f₁) (by simp)⟩

end

variable {M : Type u₂} [Bicategory.{w₂, w₂'} M] {G : Pseudofunctor M B}
  {pt : ∀ a : M, labelObj P C₀ (vectObj P C₀) ⟶ G.obj a}

/-- **Pointings up to good identities are markings.** -/
theorem markingLaws_of_pointings (hC : RigidField.Closed P C₀ R)
    (u : ∀ {a b : M} (f : a ⟶ b), pt b ⟶ pt a ≫ G.map f)
    (hpt : ∀ a, IsPoint P C₀ R (pt a))
    (hid : ∀ a : M, AlikePointings P C₀ R (u (𝟙 a))
      ((ρ_ (pt a)).inv ≫ pt a ◁ (G.mapId a).inv))
    (hcomp : ∀ {a b c : M} (f : a ⟶ b) (g : b ⟶ c), AlikePointings P C₀ R (u (f ≫ g))
      (u g ≫ u f ▷ G.map g ≫ (α_ (pt a) (G.map f) (G.map g)).hom ≫
        pt a ◁ (G.mapComp f g).inv))
    (hlift : ∀ {a b : M} (g : G.obj a ⟶ G.obj b) {σ : pt b ⟶ pt a ≫ g},
      IsValid P C₀ R σ → ∃ (g' : a ⟶ b) (i : G.map g' ≅ g),
        AlikePointings P C₀ R (u g') (σ ≫ pt a ◁ i.inv))
    (hfull : ∀ {a b : M} {f g : a ⟶ b} {θ : G.map f ⟶ G.map g},
      IsGood P C₀ R (u f) (u g) (pt a ◁ θ) → ∃ η : f ⟶ g, G.map₂ η = θ) :
    MarkingLaws P C₀ R G pt fun {_ _} f π => AlikePointings P C₀ R (u f) π where
  isPoint := hpt
  valid h := h.1.target
  marked_id := hid
  marked_comp {_ _ _ f g _ _} hπ hσ :=
    (hcomp f g).trans hC (hπ.composite hC hσ (G.mapComp f g).symm)
  lift g _ h := hlift g h
  full {_ _ _ _ _ _ θ} hπ hσ hθ := hfull (by
    simpa using hC.isGood_comp (hC.isGood_comp hπ.1 hθ) hσ.2)

end BraidedDualizability.RigidField

end
