import Canon.Bridge.Proofs.HigherCat.Cells.NaturalComposite
import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.Lemmas.HigherCat.Contractible
import Canon.TensorCat.TC.Presentation

/-!
# Natural composites from strict cells

An arrow is compared with another together with its two ends, as an element of the sum of the
spaces of arrows over their ends. A map of spaces moves such arrows (`arrowImage`), and a strict
morphism gives one (`strictArrowImage`), compatibly with commuting squares of maps. When the
images of witnesses and of arrows between witnesses are the given objects and arrows, the
identifications being equalities, composition is natural in the sense of
`TensorCat.TCPresentation.IsNaturalComposite` (`isNaturalComposite_of_arrowImage`).
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open Canon.MultiSimplicialSpace (mapHom mapCell₁ sliceMap)
open TensorCat.TCPresentation (IsNaturalComposite IsNaturalCompositeAt)

namespace BraidedDualizability.BrTensModel.Universe

open Canon HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- A cell in the first direction lies between two objects as soon as its image under a map
that is injective in every degree lies between their images. -/
theorem mem_homSubcomplex_of_injective {A B : NUpleSimplicialSpace.{u} (n + 1)} (ι : A ⟶ B)
    (hι : ∀ k l, Function.Injective ((ι.app k).app l)) {s t : A.Obj}
    {k : Fin n → SimplexCategory} {l : SimplexCategoryᵒᵖ}
    (e : (((Canon.MultiSimplicialSpace.slice A).obj (op ⦋1⦌)).obj (op k)).obj l)
    (h : ((sliceMap ι (op ⦋1⦌)).app (op k)).app l e ∈
      (Canon.MultiSimplicialSpace.homSubcomplex (objMap ι s) (objMap ι t) k).obj l) :
    e ∈ (Canon.MultiSimplicialSpace.homSubcomplex s t k).obj l := by
  have key : ∀ (i : Fin 2) (z : A.Obj),
      (((Canon.MultiSimplicialSpace.slice B).map (SimplexCategory.δ i).op).app (op k)).app l
          (((sliceMap ι (op ⦋1⦌)).app (op k)).app l e) ∈
        (SSet.Subcomplex.ofSimplex
          (Canon.MultiSimplicialSpace.objectSimplex (objMap ι z) k)).obj l →
      (((Canon.MultiSimplicialSpace.slice A).map (SimplexCategory.δ i).op).app (op k)).app l e ∈
        (SSet.Subcomplex.ofSimplex (Canon.MultiSimplicialSpace.objectSimplex z k)).obj l := by
    intro i z hz
    obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, hι _ _ ?_⟩
    refine Eq.trans ?_ ((hf.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι.naturality _) _) e).symm))
    exact (NatTrans.naturality_apply _ _ _).trans
      (congrArg _ (Canon.MultiSimplicialSpace.map_degenerate ι z _))
  exact ⟨key 1 s h.1, key 0 t h.2⟩

/-- A strict morphism between two images under a map that is injective in every degree is the
image of a morphism as soon as its cell is. -/
theorem exists_hom_of_injective {A B : NUpleSimplicialSpace.{u} (n + 1)} (ι : A ⟶ B)
    (hι : ∀ k l, Function.Injective ((ι.app k).app l)) {s t : A.Obj}
    (ω : (Canon.MultiSimplicialSpace.Hom (objMap ι s) (objMap ι t)).Object)
    (e : Canon.MultiSimplicialSpace.Simplices A 1) (he : mapCell₁ ι e = ω.1) :
    ∃ ω' : (Canon.MultiSimplicialSpace.Hom s t).Object, objMap (mapHom ι s t) ω' = ω :=
  ⟨⟨e, mem_homSubcomplex_of_injective ι hι e ((congrArg (· ∈ _) he).mpr ω.2)⟩, Subtype.ext he⟩

/-- The arrow of the target given by a strict morphism, with its ends. -/
noncomputable def strictArrowImage {A V : NUpleSimplicialSpace.{u} (n + 1)} (φ : A ⟶ V)
    (p : Σ a b : A.Obj, (Canon.MultiSimplicialSpace.Hom a b).Object) :
    Σ P Q : V.Obj, (V.homSpace P Q).Obj :=
  ⟨objMap φ p.1, objMap φ p.2.1, objMap (homToMap φ p.1 p.2.1) p.2.2⟩

/-- The image of a strict morphism under a map, with its ends. -/
def strictHomImage {A B : NUpleSimplicialSpace.{u} (n + 1)} (ψ : A ⟶ B)
    (p : Σ a b : A.Obj, (Canon.MultiSimplicialSpace.Hom a b).Object) :
    Σ a b : B.Obj, (Canon.MultiSimplicialSpace.Hom a b).Object :=
  ⟨objMap ψ p.1, objMap ψ p.2.1, objMap (mapHom ψ p.1 p.2.1) p.2.2⟩

/-- The image of an arrow under a map, with its ends. -/
noncomputable def arrowImage {V V' : NUpleSimplicialSpace.{u} (n + 1)} (π : V ⟶ V')
    (p : Σ P Q : V.Obj, (V.homSpace P Q).Obj) : Σ P Q : V'.Obj, (V'.homSpace P Q).Obj :=
  ⟨objMap π p.1, objMap π p.2.1, objMap (homSpaceMap π p.1 p.2.1) p.2.2⟩

/-- Strict morphisms with the same cell and the same ends are equal, with their ends. -/
theorem strictHom_sigma_ext {A : NUpleSimplicialSpace.{u} (n + 1)} {a b a' b' : A.Obj}
    (v : (Canon.MultiSimplicialSpace.Hom a b).Object)
    (v' : (Canon.MultiSimplicialSpace.Hom a' b').Object) (ha : a = a') (hb : b = b')
    (hv : v.1 = v'.1) :
    (⟨a, b, v⟩ : Σ a b : A.Obj, (Canon.MultiSimplicialSpace.Hom a b).Object) = ⟨a', b', v'⟩ := by
  subst ha hb
  rw [Subtype.ext hv]

/-- Images of arrows compose. -/
theorem arrowImage_strictArrowImage {A V V' : NUpleSimplicialSpace.{u} (n + 1)} (φ : A ⟶ V)
    (π : V ⟶ V') (p : Σ a b : A.Obj, (Canon.MultiSimplicialSpace.Hom a b).Object) :
    arrowImage π (strictArrowImage φ p) = strictArrowImage (φ ≫ π) p := by
  obtain ⟨a, b, v⟩ := p
  have h : homToMap (φ ≫ π) a b = homToMap φ a b ≫ homSpaceMap π (objMap φ a) (objMap φ b) := by
    refine (congrArg (homTo A a b ≫ ·) (homSpaceMap_comp φ π a b)).trans ?_
    exact (Category.assoc _ _ _).symm
  exact congrArg (fun v' => (⟨objMap (φ ≫ π) a, objMap (φ ≫ π) b, v'⟩ :
    Σ P Q : V'.Obj, (V'.homSpace P Q).Obj)) (congrArg (fun χ => objMap χ v) h).symm

/-- The arrow of a morphism along a composite is the arrow of its image along the second map. -/
theorem strictArrowImage_comp {T A V : NUpleSimplicialSpace.{u} (n + 1)} (ψ : T ⟶ A) (φ : A ⟶ V)
    (p : Σ a b : T.Obj, (Canon.MultiSimplicialSpace.Hom a b).Object) :
    strictArrowImage (ψ ≫ φ) p = strictArrowImage φ (strictHomImage ψ p) := by
  obtain ⟨a, b, v⟩ := p
  have h : homToMap (ψ ≫ φ) a b = mapHom ψ a b ≫ homToMap φ (objMap ψ a) (objMap ψ b) := by
    refine (congrArg (homTo T a b ≫ ·) (homSpaceMap_comp ψ φ a b)).trans ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (mapHom_comp_homTo ψ a b).symm)).trans (Category.assoc _ _ _)
  exact congrArg (fun v' => (⟨objMap (ψ ≫ φ) a, objMap (ψ ≫ φ) b, v'⟩ :
    Σ P Q : V.Obj, (V.homSpace P Q).Obj)) (congrArg (fun χ => objMap χ v) h)

/-- Along a commuting square of maps a strict morphism gives the arrow of its image. -/
theorem arrowImage_strictArrowImage_of_comm {T A W V : NUpleSimplicialSpace.{u} (n + 1)}
    (θ : T ⟶ W) (π : W ⟶ V) (ψ : T ⟶ A) (φ : A ⟶ V) (h : θ ≫ π = ψ ≫ φ)
    (p : Σ a b : T.Obj, (Canon.MultiSimplicialSpace.Hom a b).Object)
    {q : Σ a b : A.Obj, (Canon.MultiSimplicialSpace.Hom a b).Object}
    (hq : strictHomImage ψ p = q) :
    arrowImage π (strictArrowImage θ p) = strictArrowImage φ q := by
  rw [arrowImage_strictArrowImage, h, strictArrowImage_comp, hq]

/-- An arrow with its ends equal to another one is that arrow, moved along the equalities of
the ends. -/
theorem eq_cast_of_sigma_eq {V : NUpleSimplicialSpace.{u} (n + 1)} {p q P Q : V.Obj}
    {a : (V.homSpace p q).Obj} {F : (V.homSpace P Q).Obj}
    (h : (⟨p, q, a⟩ : Σ P Q : V.Obj, (V.homSpace P Q).Obj) = ⟨P, Q, F⟩) (hp : p = P)
    (hq : q = Q) : (hp ▸ hq ▸ a) = F := by
  cases h
  rfl

/-- Witnesses with the given objects as images, and arrows between them with images equivalent
to the given arrows, make composition natural. -/
theorem isNaturalCompositeAt_of_arrowImage {W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)}
    (φ₁ : W ⟶ V₁) (φ₂ : W ⟶ V₂) (φ₃ : W ⟶ V₃) (hV₁ : IsCompleteNFoldSegal V₁)
    (hV₂ : IsCompleteNFoldSegal V₂) (hV₃ : IsCompleteNFoldSegal V₃) {T : Type*}
    {S : T → T → Type*} (F : T → V₁.Obj) (G : T → V₂.Obj) (K : T → V₃.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj)
    (t : T → W.Obj) (h₁ : ∀ τ, objMap φ₁ (t τ) = F τ) (h₂ : ∀ τ, objMap φ₂ (t τ) = G τ)
    (h₃ : ∀ τ, objMap φ₃ (t τ) = K τ)
    (hu : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (W.homSpace (t τ) (t τ')).Obj,
      (∃ v, arrowImage φ₁ ⟨t τ, t τ', u⟩ = ⟨F τ, F τ', v⟩ ∧
          IsEquivalentObj (V₁.homSpace (F τ) (F τ')) v (Fm s)) ∧
        (∃ v, arrowImage φ₂ ⟨t τ, t τ', u⟩ = ⟨G τ, G τ', v⟩ ∧
          IsEquivalentObj (V₂.homSpace (G τ) (G τ')) v (Gm s)) ∧
        (∃ v, arrowImage φ₃ ⟨t τ, t τ', u⟩ = ⟨K τ, K τ', v⟩ ∧
          IsEquivalentObj (V₃.homSpace (K τ) (K τ')) v (Km s))) :
    IsNaturalCompositeAt φ₁ φ₂ φ₃ F G K (fun s => Fm s) (fun s => Gm s) (fun s => Km s) t := by
  refine Bridge.isNaturalCompositeAt_of_images φ₁ φ₂ φ₃ hV₁ hV₂ hV₃ t h₁ h₂ h₃ fun {τ τ'} s => ?_
  obtain ⟨u, ⟨v₁, e₁, k₁⟩, ⟨v₂, e₂, k₂⟩, ⟨v₃, e₃, k₃⟩⟩ := hu s
  exact ⟨u, (eq_cast_of_sigma_eq e₁ (h₁ τ) (h₁ τ')).symm ▸ k₁,
    (eq_cast_of_sigma_eq e₂ (h₂ τ) (h₂ τ')).symm ▸ k₂,
    (eq_cast_of_sigma_eq e₃ (h₃ τ) (h₃ τ')).symm ▸ k₃⟩

/-- Witnesses with the given objects as images, and arrows between them with images equivalent
to the given arrows, make composition natural. -/
theorem isNaturalComposite_of_arrowImage {W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)}
    (φ₁ : W ⟶ V₁) (φ₂ : W ⟶ V₂) (φ₃ : W ⟶ V₃) (hV₁ : IsCompleteNFoldSegal V₁)
    (hV₂ : IsCompleteNFoldSegal V₂) (hV₃ : IsCompleteNFoldSegal V₃) {T : Type*}
    {S : T → T → Type*} (F : T → V₁.Obj) (G : T → V₂.Obj) (K : T → V₃.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj)
    (t : T → W.Obj) (h₁ : ∀ τ, objMap φ₁ (t τ) = F τ) (h₂ : ∀ τ, objMap φ₂ (t τ) = G τ)
    (h₃ : ∀ τ, objMap φ₃ (t τ) = K τ)
    (hu : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (W.homSpace (t τ) (t τ')).Obj,
      (∃ v, arrowImage φ₁ ⟨t τ, t τ', u⟩ = ⟨F τ, F τ', v⟩ ∧
          IsEquivalentObj (V₁.homSpace (F τ) (F τ')) v (Fm s)) ∧
        (∃ v, arrowImage φ₂ ⟨t τ, t τ', u⟩ = ⟨G τ, G τ', v⟩ ∧
          IsEquivalentObj (V₂.homSpace (G τ) (G τ')) v (Gm s)) ∧
        (∃ v, arrowImage φ₃ ⟨t τ, t τ', u⟩ = ⟨K τ, K τ', v⟩ ∧
          IsEquivalentObj (V₃.homSpace (K τ) (K τ')) v (Km s))) :
    IsNaturalComposite φ₁ φ₂ φ₃ F G K (fun s => Fm s) (fun s => Gm s) (fun s => Km s) :=
  ⟨t, isNaturalCompositeAt_of_arrowImage φ₁ φ₂ φ₃ hV₁ hV₂ hV₃ F G K Fm Gm Km t h₁ h₂ h₃ hu⟩

/-- The space of arrows at `⦋a⦌` in the first direction of a complete fold Segal space is
complete. -/
theorem isCompleteNFoldSegal_curry_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) (a : SimplexCategory) :
    IsCompleteNFoldSegal (X.curry.obj (op a)) :=
  ⟨h.1.curry_obj a, fun _ => h.2.1 _, fun i => (h.2.2 i.succ).curry_obj a⟩

end BraidedDualizability.BrTensModel.Universe
