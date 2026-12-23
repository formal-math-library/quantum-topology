/-
Centred structures on a module category over pairs.
-/
import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.Category.Center.Dual
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.PairBimodule

/-!
# Centred structures on module categories over pairs

Let `K` act on `M` from the right and let pairs in `C × D` act through a monoidal functor to `K`,
so that `M` is a bimodule category over `G` and `D` for a monoidal `u : G ⥤ Cᴹᵒᵖ`. If central
functors `F` to `G` and `Fc` to `C` agree along `u`, reversing the half-braidings, and the images
of `Fc` and of a central functor `F'` to `D` agree in `K`, crossing pairs by the half-braidings,
then `F` and `F'` have a centred structure on `M`.

* `BraidedDualizability.AdjointOne.conj`: the image of a map of products of pairs.
* `BraidedDualizability.AdjointOne.pairCentred`: the centred structure.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

section Conjugation

variable {W : Type*} [Category W] [MonoidalCategory W] {K : Type*} [Category K]
  [MonoidalCategory K] (J : W ⥤ K) [J.Monoidal]

/-- The image of a map between two products, as a map between the products of the images. -/
def conj {P Q P' Q' : W} (f : P ⊗ Q ⟶ P' ⊗ Q') : J.obj P ⊗ J.obj Q ⟶ J.obj P' ⊗ J.obj Q' :=
  μ J P Q ≫ J.map f ≫ δ J P' Q'

/-- Taking images of maps between products respects composition. -/
@[reassoc]
theorem conj_comp {P Q P' Q' P'' Q'' : W} (f : P ⊗ Q ⟶ P' ⊗ Q') (g : P' ⊗ Q' ⟶ P'' ⊗ Q'') :
    conj J f ≫ conj J g = conj J (f ≫ g) := by
  simp [conj]

/-- The image of an identity of a product is the identity. -/
theorem conj_id (P Q : W) : conj J (𝟙 (P ⊗ Q)) = 𝟙 _ := by simp [conj]

/-- The image of a whiskered map is whiskered. -/
theorem conj_whiskerRight {P P' : W} (f : P ⟶ P') (Q : W) :
    conj J (f ▷ Q) = J.map f ▷ J.obj Q := by
  rw [conj, ← μ_natural_left_assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- The image of a whiskered map is whiskered. -/
theorem conj_whiskerLeft (P : W) {Q Q' : W} (f : Q ⟶ Q') :
    conj J (P ◁ f) = J.obj P ◁ J.map f := by
  rw [conj, ← μ_natural_right_assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- A chain of maps of products, each the image of a map of pairs up to one comparison. -/
theorem conj_chain {S P Q P₁ Q₁ P₂ Q₂ T : W} {R : W} {Y : K} {U V L : K}
    (a₁ : S ⟶ R) (a₂ : R ⟶ P ⊗ Q) (g₁ : P ⊗ Q ⟶ P₁ ⊗ Q₁) (g₂ : P₁ ⊗ Q₁ ⟶ P₂ ⊗ Q₂)
    (z : P₂ ⊗ Q₂ ⟶ T) {x₁ : J.obj P ⊗ J.obj Q ⟶ U} {x₂ : U ⟶ V} {x₃ : V ⟶ L}
    {r : L ⟶ Y} {l : J.obj P₁ ⊗ J.obj Q₁ ⟶ V} {Φ : J.obj P₂ ⊗ J.obj Q₂ ⟶ L} {φ : J.obj T ⟶ Y}
    (h₁ : x₁ ≫ x₂ = conj J g₁ ≫ l) (h₂ : l ≫ x₃ = conj J g₂ ≫ Φ)
    (h₃ : Φ ≫ r = μ J P₂ Q₂ ≫ J.map z ≫ φ) {w : S ⟶ T} (hw : a₁ ≫ a₂ ≫ g₁ ≫ g₂ ≫ z = w) :
    J.map w ≫ φ = J.map a₁ ≫ (J.map a₂ ≫ δ J P Q) ≫ (x₁ ≫ x₂ ≫ x₃) ≫ r := by
  subst hw
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp [conj]

variable {M : Type*} [Category M] [MonoidalRightAction K M]

/-- A map between products acting through a monoidal functor acts by its image. -/
theorem restrict_conj (m : M) {P Q P' Q' : W} (f : P ⊗ Q ⟶ P' ⊗ Q') :
    letI := restrictRightAction J M
    (αᵣ m P Q).inv ≫ m ⊴ᵣ f ≫ (αᵣ m P' Q').hom =
      (αᵣ m (J.obj P) (J.obj Q)).inv ≫ m ⊴ᵣ conj J f ≫ (αᵣ m (J.obj P') (J.obj Q')).hom := by
  change ((αᵣ m (J.obj P) (J.obj Q)).inv ≫ m ⊴ᵣ μ J P Q) ≫ m ⊴ᵣ J.map f ≫
    m ⊴ᵣ δ J P' Q' ≫ (αᵣ m (J.obj P') (J.obj Q')).hom = _
  simp [conj, MonoidalRightAction.actionHomRight_comp]

/-- The action of a chain of maps of products, split up into the actions of pairs. -/
theorem act_chain (m : M) {S R T U : W} {P Q Q₁ P₁ Q₂ P₂ : W} (a₁ : S ⟶ R) (a₂ : R ⟶ P ⊗ Q)
    (x : J.obj P ⟶ J.obj P₁) (c : P₁ ⊗ Q ⟶ Q₁ ⊗ Q₂) (y : J.obj Q₁ ⟶ J.obj P₂) (z : P₂ ⊗ Q₂ ⟶ T)
    (z' : T ⟶ U) :
    letI := restrictRightAction J M
    m ⊴ᵣ (J.map a₁ ≫ (J.map a₂ ≫ δ J P Q) ≫ (x ▷ J.obj Q ≫ conj J c ≫ y ▷ J.obj Q₂) ≫
        μ J P₂ Q₂ ≫ J.map (z ≫ z')) =
      m ⊴ᵣ a₁ ≫ (m ⊴ᵣ a₂ ≫ (αᵣ m P Q).hom) ≫ (m ⊴ᵣ x) ⊵ᵣ J.obj Q ≫
        ((αᵣ m P₁ Q).inv ≫ m ⊴ᵣ c ≫ (αᵣ m Q₁ Q₂).hom) ≫ (m ⊴ᵣ y) ⊵ᵣ J.obj Q₂ ≫
          ((αᵣ m P₂ Q₂).inv ≫ m ⊴ᵣ z) ≫ m ⊴ᵣ z' := by
  change _ = m ⊴ᵣ J.map a₁ ≫
    (m ⊴ᵣ J.map a₂ ≫ m ⊴ᵣ δ J P Q ≫ (αᵣ m (J.obj P) (J.obj Q)).hom) ≫
      (m ⊴ᵣ x) ⊵ᵣ J.obj Q ≫
        (((αᵣ m (J.obj P₁) (J.obj Q)).inv ≫ m ⊴ᵣ μ J P₁ Q) ≫ m ⊴ᵣ J.map c ≫
          m ⊴ᵣ δ J Q₁ Q₂ ≫ (αᵣ m (J.obj Q₁) (J.obj Q₂)).hom) ≫
        (m ⊴ᵣ y) ⊵ᵣ J.obj Q₂ ≫
          (((αᵣ m (J.obj P₂) (J.obj Q₂)).inv ≫ m ⊴ᵣ μ J P₂ Q₂) ≫ m ⊴ᵣ J.map z) ≫
            m ⊴ᵣ J.map z'
  simp [conj, MonoidalRightAction.actionHomRight_comp]

/-- A square of maps of acting objects gives a square of their actions. -/
theorem act_square (m : M) {P X Y : K} (ψ : X ⟶ Y)
    {a : P ⊗ X ⟶ X ⊗ P} {b : Y ⊗ P ⟶ P ⊗ Y} (h : a ≫ ψ ▷ P ≫ b = P ◁ ψ) :
    ((αᵣ m P X).inv ≫ m ⊴ᵣ a ≫ (αᵣ m X P).hom) ≫ (m ⊴ᵣ ψ) ⊵ᵣ P ≫
      (αᵣ m Y P).inv ≫ m ⊴ᵣ b ≫ (αᵣ m P Y).hom = (m ⊙ᵣ P) ⊴ᵣ ψ := by
  rw [MonoidalRightAction.action_actionHomRight, ← h]
  simp

/-- The action of a composite of three maps, followed by more, split up. -/
theorem act_split (m : M) {X₀ X₁ X₂ X₃ : K} {L R Z : M}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (p : L ⟶ m ⊙ᵣ X₀) (q : m ⊙ᵣ X₃ ⟶ R)
    (r : R ⟶ Z) :
    (p ≫ m ⊴ᵣ (a ≫ b ≫ c) ≫ q) ≫ r = (p ≫ m ⊴ᵣ a) ≫ m ⊴ᵣ b ≫ (m ⊴ᵣ c ≫ q) ≫ r := by
  simp

/-- The action of a composite of three maps, split up. -/
theorem act_split' (m : M) {X₀ X₁ X₂ X₃ : K} {L R : M}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (p : L ⟶ m ⊙ᵣ X₀) (q : m ⊙ᵣ X₃ ⟶ R) :
    p ≫ m ⊴ᵣ (a ≫ b ≫ c) ≫ q = (p ≫ m ⊴ᵣ a) ≫ m ⊴ᵣ b ≫ (m ⊴ᵣ c ≫ q) := by
  simp

end Conjugation

section Crossing

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] {K : Type*} [Category K] [MonoidalCategory K] (J : C × D ⥤ K) [J.Monoidal]
  {Z : DrinfeldCenter C} {Y : DrinfeldCenter D}

/-- A comparison of central objects that crosses pairs by the half-braidings, precomposed with a
map from the first factor, exchanged with a pair with unit second component. -/
theorem crossing_swap {x : C} (θ : x ⟶ Z.1)
    (φ : J.obj (Z.1, 𝟙_ D) ⟶ J.obj (𝟙_ C, Y.1))
    (h : ∀ p, pairCrossing J Z (𝟙_ _) p ≫ J.obj p ◁ φ =
      φ ▷ J.obj p ≫ pairCrossing J (𝟙_ _) Y p) (c : C) :
    letI P : C × D := (c, 𝟙_ D)
    (J.map ((θ ×ₘ 𝟙 (𝟙_ D)) : (x, 𝟙_ D) ⟶ (Z.1, 𝟙_ D)) ≫ φ) ▷ J.obj P ≫
        conj J (pairSwap c Y.1).hom =
      conj J (((θ ▷ c ≫ (Z.2.β c).hom) ×ₘ 𝟙 (𝟙_ D ⊗ 𝟙_ D)) :
        ((x, 𝟙_ D) : C × D) ⊗ P ⟶ P ⊗ (Z.1, 𝟙_ D)) ≫ J.obj P ◁ φ := by
  have e : ((((𝟙_ (DrinfeldCenter C)).2.β c).hom ×ₘ (Y.2.β (𝟙_ D)).hom) :
      ((𝟙_ C, Y.1) : C × D) ⊗ (c, 𝟙_ D) ⟶ (c, 𝟙_ D) ⊗ (𝟙_ C, Y.1)) =
        (pairSwap c Y.1).hom :=
    Prod.ext rfl (DrinfeldCenter.halfBraiding_unit Y.2)
  have hc : conj J (((Z.2.β c).hom ×ₘ ((𝟙_ (DrinfeldCenter D)).2.β (𝟙_ D)).hom) :
      ((Z.1, 𝟙_ D) : C × D) ⊗ (c, 𝟙_ D) ⟶ (c, 𝟙_ D) ⊗ (Z.1, 𝟙_ D)) ≫
      J.obj (c, 𝟙_ D) ◁ φ = φ ▷ J.obj (c, 𝟙_ D) ≫ conj J (pairSwap c Y.1).hom := by
    rw [← e]
    exact h (c, 𝟙_ D)
  rw [comp_whiskerRight, Category.assoc, ← conj_whiskerRight, ← hc, conj_comp_assoc]
  congr 2
  refine Prod.ext rfl ?_
  change 𝟙 (𝟙_ D) ▷ 𝟙_ D ≫ ((λ_ (𝟙_ D)).hom ≫ (ρ_ (𝟙_ D)).inv) = 𝟙 _
  simp [unitors_equal]

/-- A comparison of central objects that crosses pairs by the half-braidings, precomposed with a
map from the first factor, crosses a pair with unit second component by the exchange. -/
theorem crossing_fst {x : C} (θ : x ⟶ Z.1)
    (φ : J.obj (Z.1, 𝟙_ D) ⟶ J.obj (𝟙_ C, Y.1))
    (h : ∀ p, pairCrossing J Z (𝟙_ _) p ≫ J.obj p ◁ φ =
      φ ▷ J.obj p ≫ pairCrossing J (𝟙_ _) Y p) {c : C}
    (f : ((c, 𝟙_ D) : C × D) ⊗ (x, 𝟙_ D) ⟶ (x, 𝟙_ D) ⊗ (c, 𝟙_ D))
    (hf : f.1 ≫ θ ▷ c ≫ (Z.2.β c).hom = c ◁ θ) (hf' : f.2 = 𝟙 _) :
    letI P : C × D := (c, 𝟙_ D)
    letI ψ : J.obj (x, 𝟙_ D) ⟶ J.obj (𝟙_ C, Y.1) :=
      J.map ((θ ×ₘ 𝟙 (𝟙_ D)) : (x, 𝟙_ D) ⟶ (Z.1, 𝟙_ D)) ≫ φ
    conj J f ≫ ψ ▷ J.obj P ≫ conj J (pairSwap c Y.1).hom = J.obj P ◁ ψ := by
  rw [crossing_swap J θ φ h c, conj_comp_assoc, whiskerLeft_comp, ← conj_whiskerLeft]
  congr 2
  refine Prod.ext hf ?_
  change f.2 ≫ 𝟙 (𝟙_ D ⊗ 𝟙_ D) = 𝟙_ D ◁ 𝟙 (𝟙_ D)
  simp [hf']

/-- A comparison of central objects that crosses pairs by the half-braidings, precomposed with a
map from the first factor, crosses a pair with unit first component by the half-braiding. -/
theorem crossing_snd {x : C} (θ : x ⟶ Z.1)
    (φ : J.obj (Z.1, 𝟙_ D) ⟶ J.obj (𝟙_ C, Y.1))
    (h : ∀ p, pairCrossing J Z (𝟙_ _) p ≫ J.obj p ◁ φ =
      φ ▷ J.obj p ≫ pairCrossing J (𝟙_ _) Y p) {d : D}
    (g : ((𝟙_ C, Y.1) : C × D) ⊗ (𝟙_ C, d) ⟶ (𝟙_ C, d) ⊗ (𝟙_ C, Y.1))
    (hg : g.1 = 𝟙 _) (hg' : g.2 = (Y.2.β d).hom) :
    letI Q : C × D := (𝟙_ C, d)
    letI ψ : J.obj (x, 𝟙_ D) ⟶ J.obj (𝟙_ C, Y.1) :=
      J.map ((θ ×ₘ 𝟙 (𝟙_ D)) : (x, 𝟙_ D) ⟶ (Z.1, 𝟙_ D)) ≫ φ
    conj J (pairSwap x d).hom ≫ ψ ▷ J.obj Q ≫ conj J g = J.obj Q ◁ ψ := by
  have e : g = (((𝟙_ (DrinfeldCenter C)).2.β (𝟙_ C)).hom ×ₘ (Y.2.β d).hom) :=
    Prod.ext (hg.trans (by
      change 𝟙 _ = (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv
      simp [unitors_equal])) hg'
  have hc' : conj J (((Z.2.β (𝟙_ C)).hom ×ₘ ((𝟙_ (DrinfeldCenter D)).2.β d).hom) :
      ((Z.1, 𝟙_ D) : C × D) ⊗ (𝟙_ C, d) ⟶ (𝟙_ C, d) ⊗ (Z.1, 𝟙_ D)) ≫
      J.obj (𝟙_ C, d) ◁ φ = φ ▷ J.obj (𝟙_ C, d) ≫ conj J g := by
    rw [e]
    exact h (𝟙_ C, d)
  rw [comp_whiskerRight, Category.assoc, ← conj_whiskerRight, ← hc', conj_comp_assoc,
    conj_comp_assoc, whiskerLeft_comp, ← conj_whiskerLeft]
  congr 2
  refine Prod.ext ?_ ?_
  · change (((λ_ x).hom ≫ (ρ_ x).inv) ≫ θ ▷ 𝟙_ C) ≫ (Z.2.β (𝟙_ C)).hom = 𝟙_ C ◁ θ
    simp [DrinfeldCenter.halfBraiding_unit]
  · change (((ρ_ d).hom ≫ (λ_ d).inv) ≫ 𝟙 (𝟙_ D) ▷ d) ≫ ((λ_ d).hom ≫ (ρ_ d).inv) =
      d ◁ 𝟙 (𝟙_ D)
    simp

end Crossing

section Structure

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C]
  {D : Type*} [Category D] [MonoidalCategory D] [Preadditive D]
  {G : Type*} [Category G] [MonoidalCategory G] [Preadditive G]
  {k : Type w} [CommRing k] [Linear k C] [Linear k D] [Linear k G]
  (u : G ⥤ Cᴹᵒᵖ) [u.Monoidal] {K : Type*} [Category K] [MonoidalCategory K]
  (J : C × D ⥤ K) [J.Monoidal] {M : Type*} [Category M] [Preadditive M] [Linear k M]
  [MonoidalRightAction K M]
  (F : A ⥤ DrinfeldCenter G) [F.Monoidal] (F' : A ⥤ DrinfeldCenter D) [F'.Monoidal]
  (Fc : A ⥤ DrinfeldCenter C) [Fc.Monoidal]

omit [Preadditive C] [Preadditive D] [Preadditive G] [Linear k C] [Linear k D] [Linear k G] in
/-- The comparison at a product is built from those at the factors. -/
theorem tensor_eq
    (θ : (F ⋙ DrinfeldCenter.forget G) ⋙ u ⋙ unmopFunctor C ≅ Fc ⋙ DrinfeldCenter.forget C)
    (φ : (Fc ⋙ DrinfeldCenter.forget C) ⋙ inclLeft C D ⋙ J ≅
      (F' ⋙ DrinfeldCenter.forget D) ⋙ inclRight C D ⋙ J)
    (hθt : ∀ a b, (u.map (δ F a b).f).unmop ≫
      (δ u (F.obj a).1 (F.obj b).1).unmop ≫ (θ.hom.app b ⊗ₘ θ.hom.app a) ≫
        ((Fc.obj b).2.β (Fc.obj a).1).hom = θ.hom.app (a ⊗ b) ≫ (δ Fc a b).f)
    (hφc : ∀ a p, pairCrossing J (Fc.obj a) (𝟙_ _) p ≫ J.obj p ◁ φ.hom.app a =
      φ.hom.app a ▷ J.obj p ≫ pairCrossing J (𝟙_ _) (F'.obj a) p)
    (hφ : NatTrans.IsMonoidal φ.hom) (a b : A) :
    (letI ψ := fun a ↦ J.map ((θ.hom.app a ×ₘ 𝟙 (𝟙_ D)) :
        ((u.obj (F.obj a).1).unmop, 𝟙_ D) ⟶ ((Fc.obj a).1, 𝟙_ D)) ≫ φ.hom.app a
    ψ (a ⊗ b) =
      J.map ((inclLeft C D).map (u.map (δ F a b).f).unmop) ≫
        (J.map (δ (u ⋙ mopMap (inclLeft C D)) (F.obj a).1 (F.obj b).1).unmop ≫ δ J _ _) ≫
          (ψ b ▷ J.obj ((u.obj (F.obj a).1).unmop, 𝟙_ D) ≫
            conj J (pairSwap (u.obj (F.obj a).1).unmop (F'.obj b).1).hom ≫
              ψ a ▷ J.obj (𝟙_ C, (F'.obj b).1)) ≫
            μ J _ _ ≫ J.map (μ (inclRight C D) (F'.obj a).1 (F'.obj b).1 ≫
              (inclRight C D).map (μ F' a b).f)) := by
  let X : C × D := ((u.obj (F.obj a).1).unmop, 𝟙_ D)
  let Za : C × D := ((Fc.obj a).1, 𝟙_ D)
  let Zb : C × D := ((Fc.obj b).1, 𝟙_ D)
  let q : X ⟶ Za := θ.hom.app a ×ₘ 𝟙 (𝟙_ D)
  have h₁ : J.obj X ◁ φ.hom.app b ≫
      (J.map q ≫ φ.hom.app a) ▷ J.obj (𝟙_ C, (F'.obj b).1) =
    conj J (q ▷ Zb) ≫ (φ.hom.app a ⊗ₘ φ.hom.app b) := by
    have key : ∀ {R R' S T T' : K} (q : R ⟶ R') (f : R' ⟶ S) (g : T ⟶ T'),
        R ◁ g ≫ (q ≫ f) ▷ T' = q ▷ T ≫ (f ⊗ₘ g) := fun q f g ↦ by
      rw [tensorHom_def', comp_whiskerRight, whisker_exchange_assoc]
    exact (key _ _ _).trans (congrArg (· ≫ _) (conj_whiskerRight J q Zb).symm)
  have hφt : (φ.hom.app a ⊗ₘ φ.hom.app b) ≫ μ J _ _ ≫
      J.map (μ (inclRight C D) (F'.obj a).1 (F'.obj b).1 ≫ (inclRight C D).map (μ F' a b).f) =
    μ J Za Zb ≫ J.map (μ (inclLeft C D) (Fc.obj a).1 (Fc.obj b).1 ≫
      (inclLeft C D).map (μ Fc a b).f) ≫ φ.hom.app (a ⊗ b) := by
    have eR : μ ((F' ⋙ DrinfeldCenter.forget D) ⋙ inclRight C D ⋙ J) a b = μ J _ _ ≫
        J.map (μ (inclRight C D) (F'.obj a).1 (F'.obj b).1 ≫
          (inclRight C D).map (μ F' a b).f) := by
      rw [← show μ (F' ⋙ DrinfeldCenter.forget D) a b = (μ F' a b).f from Category.id_comp _]
      simp only [comp_μ, Functor.comp_map, Category.assoc, J.map_comp]
      rfl
    have eL : μ ((Fc ⋙ DrinfeldCenter.forget C) ⋙ inclLeft C D ⋙ J) a b = μ J _ _ ≫
        J.map (μ (inclLeft C D) (Fc.obj a).1 (Fc.obj b).1 ≫
          (inclLeft C D).map (μ Fc a b).f) := by
      rw [← show μ (Fc ⋙ DrinfeldCenter.forget C) a b = (μ Fc a b).f from Category.id_comp _]
      simp only [comp_μ, Functor.comp_map, Category.assoc, J.map_comp]
      rfl
    exact (congrArg (_ ≫ ·) eR.symm).trans <| (hφ.tensor a b).symm.trans
      ((congrArg (· ≫ _) eL).trans (Category.assoc _ _ _))
  refine conj_chain J ((inclLeft C D).map (u.map (δ F a b).f).unmop)
    (δ (u ⋙ mopMap (inclLeft C D)) (F.obj a).1 (F.obj b).1).unmop _ (q ▷ Zb)
    (μ (inclLeft C D) (Fc.obj a).1 (Fc.obj b).1 ≫ (inclLeft C D).map (μ Fc a b).f)
    (crossing_swap J (θ.hom.app b) (φ.hom.app b) (hφc b) (u.obj (F.obj a).1).unmop) h₁ hφt ?_
  have eδ : (δ (u ⋙ mopMap (inclLeft C D)) (F.obj a).1 (F.obj b).1).unmop =
      (inclLeft C D).map (δ u (F.obj a).1 (F.obj b).1).unmop ≫
        δ (inclLeft C D) (u.obj (F.obj b).1).unmop (u.obj (F.obj a).1).unmop := rfl
  rw [(incl_δ (C := C) (D := D) _ _ (𝟙_ D) (𝟙_ D)).1] at eδ
  rw [eδ, (incl_μ (C := C) (D := D) _ _ (𝟙_ D) (𝟙_ D)).1]
  refine Prod.ext ?_ ?_
  · change (u.map (δ F a b).f).unmop ≫ ((δ u (F.obj a).1 (F.obj b).1).unmop ≫ 𝟙 _) ≫
      (θ.hom.app b ▷ (u.obj (F.obj a).1).unmop ≫
          ((Fc.obj b).2.β (u.obj (F.obj a).1).unmop).hom) ≫
        θ.hom.app a ▷ (Fc.obj b).1 ≫ 𝟙 _ ≫ (μ Fc a b).f = θ.hom.app (a ⊗ b)
    have key : ∀ {A₀ A₁ A₂ A₃ A₄ A₅ T : C} {p : A₀ ⟶ A₁} {q : A₁ ⟶ A₂} {c : A₂ ⟶ A₃}
        {n : A₃ ⟶ A₄} {d' : A₄ ⟶ A₅} {X : C} {d : A₃ ⟶ X} {e : X ⟶ A₅} {t : A₀ ⟶ T}
        {δ' : T ⟶ A₅} {f : A₅ ⟶ T}, n ≫ d' = d ≫ e → p ≫ q ≫ (c ≫ n) ≫ d' = t ≫ δ' →
          δ' ≫ f = 𝟙 T → p ≫ (q ≫ 𝟙 _) ≫ (c ≫ d) ≫ e ≫ 𝟙 _ ≫ f = t := by
      intro A₀ A₁ A₂ A₃ A₄ A₅ T p q c n d' X d e t δ' f hn hh hi
      simp [← reassoc_of% hn, reassoc_of% hh, hi]
    exact key ((Fc.obj b).2.naturality (θ.hom.app a))
      ((congrArg (fun e ↦ _ ≫ _ ≫ e ≫ _) (tensorHom_def _ _).symm).trans (hθt a b))
      (congrArg Center.Hom.f (Functor.Monoidal.δ_μ Fc a b))
  · change 𝟙 (𝟙_ D) ≫ (𝟙 _ ≫ (λ_ (𝟙_ D)).inv) ≫ 𝟙 _ ≫ 𝟙 (𝟙_ D) ▷ 𝟙_ D ≫
      (λ_ (𝟙_ D)).hom ≫ 𝟙 _ = 𝟙 _
    simp

/-- The centred structure on a module category over pairs. -/
noncomputable def pairCentred
    (θ : (F ⋙ DrinfeldCenter.forget G) ⋙ u ⋙ unmopFunctor C ≅ Fc ⋙ DrinfeldCenter.forget C)
    (φ : (Fc ⋙ DrinfeldCenter.forget C) ⋙ inclLeft C D ⋙ J ≅
      (F' ⋙ DrinfeldCenter.forget D) ⋙ inclRight C D ⋙ J)
    (hM : ∀ w : C × D,
      letI := restrictRightAction J M
      IsRightExactLinear k (MonoidalRightAction.actionRight M w))
    (h₁ : ∀ m : M, letI := restrictRightAction J M
      IsRightExactLinear k
        (u ⋙ unmopFunctor C ⋙ inclLeft C D ⋙ MonoidalRightAction.actionLeft (C × D) m))
    (h₂ : ∀ m : M, letI := restrictRightAction J M
      IsRightExactLinear k (inclRight C D ⋙ MonoidalRightAction.actionLeft (C × D) m))
    (hθc : ∀ a g, (μ u (F.obj a).1 g).unmop ≫ (u.map ((F.obj a).2.β g).hom).unmop ≫
      (δ u g (F.obj a).1).unmop ≫ θ.hom.app a ▷ (u.obj g).unmop ≫
        ((Fc.obj a).2.β (u.obj g).unmop).hom = (u.obj g).unmop ◁ θ.hom.app a)
    (hθt : ∀ a b, (u.map (δ F a b).f).unmop ≫
      (δ u (F.obj a).1 (F.obj b).1).unmop ≫ (θ.hom.app b ⊗ₘ θ.hom.app a) ≫
        ((Fc.obj b).2.β (Fc.obj a).1).hom = θ.hom.app (a ⊗ b) ≫ (δ Fc a b).f)
    (hφc : ∀ a p, pairCrossing J (Fc.obj a) (𝟙_ _) p ≫ J.obj p ◁ φ.hom.app a =
      φ.hom.app a ▷ J.obj p ≫ pairCrossing J (𝟙_ _) (F'.obj a) p)
    (hφ : NatTrans.IsMonoidal φ.hom) :
    letI := restrictRightAction J M
    letI := pairLeftAction (D := D) u M
    letI := pairRightAction (C := C) (D := D) M
    letI := pairBimodule u k hM h₁ h₂
    CenteredStructure k F F' M :=
  letI := restrictRightAction J M
  letI := pairLeftAction (D := D) u M
  letI := pairRightAction (C := C) (D := D) M
  letI := pairBimodule u k hM h₁ h₂
  { iso := fun a m ↦ (MonoidalRightAction.actionLeft K m).mapIso
      (J.mapIso ((θ.app a).prod (Iso.refl (𝟙_ D))) ≪≫ φ.app a)
    naturality_left := fun {a a'} f m ↦ by
      refine (MonoidalRightAction.actionHomRight_comp (C := K) m _ _).symm.trans
        (Eq.trans (congrArg (fun e ↦ m ⊴ᵣ e) ?_)
          (MonoidalRightAction.actionHomRight_comp (C := K) m _ _))
      change J.map ((inclLeft C D).map (u.map (F.map f).f).unmop) ≫
          J.map ((θ.hom.app a' ×ₘ 𝟙 (𝟙_ D)) : _ ⟶ ((Fc.obj a').1, 𝟙_ D)) ≫ φ.hom.app a' =
        (J.map ((θ.hom.app a ×ₘ 𝟙 (𝟙_ D)) : _ ⟶ ((Fc.obj a).1, 𝟙_ D)) ≫ φ.hom.app a) ≫
          J.map ((inclRight C D).map (F'.map f).f)
      have e₁ := φ.hom.naturality f
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) e₁).trans (Category.assoc _ _ _).symm)
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine congrArg (· ≫ _) ((J.map_comp _ _).symm.trans (Eq.trans ?_ (J.map_comp _ _)))
      refine congrArg J.map (Prod.ext (θ.hom.naturality f) ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    naturality_right := fun a {m m'} g ↦ (MonoidalRightAction.action_exchange (C := K) g
      (J.mapIso ((θ.app a).prod (Iso.refl (𝟙_ D))) ≪≫ φ.app a).hom).symm
    iso_left_action := fun a g m ↦ by
      let f : (((u.obj g).unmop, 𝟙_ D) : C × D) ⊗ ((u.obj (F.obj a).1).unmop, 𝟙_ D) ⟶
          (((u.obj (F.obj a).1).unmop, 𝟙_ D) : C × D) ⊗ ((u.obj g).unmop, 𝟙_ D) :=
        (μ (u ⋙ mopMap (inclLeft C D)) (F.obj a).1 g).unmop ≫
          (inclLeft C D).map (u.map ((F.obj a).2.β g).hom).unmop ≫
            (δ (u ⋙ mopMap (inclLeft C D)) g (F.obj a).1).unmop
      have eμ : (μ (u ⋙ mopMap (inclLeft C D)) (F.obj a).1 g).unmop =
          μ (inclLeft C D) (u.obj g).unmop (u.obj (F.obj a).1).unmop ≫
            (inclLeft C D).map (μ u (F.obj a).1 g).unmop := rfl
      have eδ : (δ (u ⋙ mopMap (inclLeft C D)) g (F.obj a).1).unmop =
          (inclLeft C D).map (δ u g (F.obj a).1).unmop ≫
            δ (inclLeft C D) (u.obj (F.obj a).1).unmop (u.obj g).unmop := rfl
      rw [(incl_μ (C := C) (D := D) _ _ (𝟙_ D) (𝟙_ D)).1] at eμ
      rw [(incl_δ (C := C) (D := D) _ _ (𝟙_ D) (𝟙_ D)).1] at eδ
      have hf : f.1 = (μ u (F.obj a).1 g).unmop ≫ (u.map ((F.obj a).2.β g).hom).unmop ≫
          (δ u g (F.obj a).1).unmop := by
        simp only [f, eμ, eδ]
        exact (congrArg₂ (· ≫ ·) (Category.id_comp _)
          (congrArg (_ ≫ ·) (Category.comp_id _)))
      have hf' : f.2 = 𝟙 _ := by
        simp only [f, eμ, eδ]
        change ((λ_ (𝟙_ D)).hom ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ (λ_ (𝟙_ D)).inv = 𝟙 _
        simp
      have key := act_square (M := M) m _ (crossing_fst J (θ.hom.app a) (φ.hom.app a) (hφc a) f
        ((congrArg (· ≫ _) hf).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (hθc a g)))) hf')
      erw [← restrict_conj J m f, ← restrict_conj J m (pairSwap _ _).hom] at key
      refine key.symm.trans ?_
      exact act_split (K := C × D) m _ _ _ _ _ _
    iso_right_action := fun a m d ↦ by
      let g : ((𝟙_ C, (F'.obj a).1) : C × D) ⊗ (𝟙_ C, d) ⟶ (𝟙_ C, d) ⊗ (𝟙_ C, (F'.obj a).1) :=
        μ (inclRight C D) (F'.obj a).1 d ≫ (inclRight C D).map ((F'.obj a).2.β d).hom ≫
          δ (inclRight C D) d (F'.obj a).1
      have eμ := (incl_μ (C := C) (D := D) (𝟙_ C) (𝟙_ C) (F'.obj a).1 d).2
      have eδ := (incl_δ (C := C) (D := D) (𝟙_ C) (𝟙_ C) d (F'.obj a).1).2
      have hg : g.1 = 𝟙 _ := by
        simp only [g, eμ, eδ]
        change (λ_ (𝟙_ C)).hom ≫ 𝟙 _ ≫ (λ_ (𝟙_ C)).inv = 𝟙 _
        simp
      have hg' : g.2 = ((F'.obj a).2.β d).hom := by
        simp only [g, eμ, eδ]
        exact (Category.id_comp _).trans (Category.comp_id _)
      have key := act_square (M := M) m _
        (crossing_snd J (θ.hom.app a) (φ.hom.app a) (hφc a) g hg hg')
      erw [← restrict_conj J m g, ← restrict_conj J m (pairSwap _ _).hom] at key
      refine key.symm.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
      exact act_split' (K := C × D) m _ _ _ _ _
    iso_tensor := fun a b m ↦ by
      exact (congrArg (fun e ↦ m ⊴ᵣ e) (tensor_eq u J F F' Fc θ φ hθt hφc hφ a b)).trans
        (act_chain J m _ _ _ _ _ _ _) }

end Structure

end BraidedDualizability.AdjointOne
