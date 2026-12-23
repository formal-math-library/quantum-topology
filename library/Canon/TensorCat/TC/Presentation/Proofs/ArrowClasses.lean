/-
Arrows of complete fold Segal spaces through their classes in homotopy categories.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.NaturalFamily
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.TensorCat.TC.Presentation

/-!
# Arrows through their classes

In a complete fold Segal space the relations in which `TensorCat.TCPresentation` is stated
(composites, invertible arrows, commuting squares, natural composites, symmetric products) are
equations in the homotopy category, so families of labels may be moved along isomorphisms there.

* `FusionFieldTheory.isCompositeArrow_iff_homMk`, `isInvertibleArrow_of_isIso_homMk`,
  `isCommutingSquare_of_homMk`: arrows through their classes;
* `FusionFieldTheory.isNaturalCompositeAt_change`, `isSymmetricProduct_change`: moving labels.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat (IsCompositeArrow)
open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare IsNaturalCompositeAt
  IsSymmetricProduct)

namespace FusionFieldTheory

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- In a complete space two arrows with the same class are equivalent. -/
theorem isEquivalentObj_of_homMk_eq (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {a b : (X.homSpace x y).Obj} (h : hoCat.homMk a = hoCat.homMk b) :
    IsEquivalentObj (X.homSpace x y) a b :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX x y) a b).2
    (π₀_mk_eq_of_homMk_eq hX h)

/-- In a complete space an arrow is a composite of two exactly when its class is the composite
of theirs. -/
theorem isCompositeArrow_iff_homMk (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
    {f : (X.homSpace x y).Obj} {g : (X.homSpace y z).Obj} {h : (X.homSpace x z).Obj} :
    IsCompositeArrow X f g h ↔ hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk h := by
  refine ⟨hoCat_homMk_comp_of_isCompositeArrow, fun e => ?_⟩
  obtain ⟨w, ⟨t, h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique
    (isCompleteSegalSpace_zeroSlice hX).1 (x := X.objZero x) (y := X.objZero y)
    (z := X.objZero z) (SSet.π₀.mk f) (SSet.π₀.mk g)
  have e₁ := (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hX x y) (objMap (X.compFirst x y z) t) f).2 h₁
  have e₂ := (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hX y z) (objMap (X.compSecond x y z) t) g).2 h₂
  refine ⟨t, e₁, e₂, isEquivalentObj_of_homMk_eq hX ?_⟩
  have c := hoCat.homMk_comp (X := X) (x := x) (y := y) (z := z) t
  have c₁ := hoCat.homMk_eq_of_isEquivalentObj e₁
  have c₂ := hoCat.homMk_eq_of_isEquivalentObj e₂
  exact c.symm.trans ((congrArg (· ≫ _) c₁).trans ((congrArg (_ ≫ ·) c₂).trans e))

/-- In a complete space an arrow with invertible class is invertible. -/
theorem isInvertibleArrow_of_isIso_homMk (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {f : (X.homSpace x y).Obj} [IsIso (hoCat.homMk f)] : IsInvertibleArrow X f := by
  obtain ⟨g, hg⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 (inv (hoCat.homMk f))
  refine ⟨g, (isCompositeArrow_iff_homMk hX).2 ?_, (isCompositeArrow_iff_homMk hX).2 ?_⟩ <;>
    simp [hg, hoCat.homMk_idHom]

/-- In a complete space a square of arrows whose classes commute commutes. -/
theorem isCommutingSquare_of_homMk (hX : IsCompleteNFoldSegal X) {a b c d : X.Obj}
    {f : (X.homSpace a b).Obj} {g : (X.homSpace b d).Obj} {f' : (X.homSpace a c).Obj}
    {g' : (X.homSpace c d).Obj}
    (e : hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk f' ≫ hoCat.homMk g') :
    IsCommutingSquare X f g f' g' := by
  obtain ⟨h, hh⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 (hoCat.homMk f ≫ hoCat.homMk g)
  exact ⟨h, (isCompositeArrow_iff_homMk hX).2 hh.symm,
    (isCompositeArrow_iff_homMk hX).2 (e.symm.trans hh.symm)⟩

/-- Natural composition is kept when the labelled objects and arrows are moved along
isomorphisms of the homotopy categories of complete spaces. -/
theorem isNaturalCompositeAt_change {W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)}
    {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃} (h₁ : IsCompleteNFoldSegal V₁)
    (h₂ : IsCompleteNFoldSegal V₂) (h₃ : IsCompleteNFoldSegal V₃)
    {T : Type*} {S : T → T → Type*} {F F' : T → V₁.Obj} {G G' : T → V₂.Obj} {K K' : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Fm' : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F' τ) (F' τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Gm' : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G' τ) (G' τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj}
    {Km' : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K' τ) (K' τ')).Obj} {t : T → W.Obj}
    (H : IsNaturalCompositeAt φ₁ φ₂ φ₃ F G K Fm Gm Km t)
    (i₁ : ∀ τ, hoCat.mk (F τ) ≅ hoCat.mk (F' τ)) (i₂ : ∀ τ, hoCat.mk (G τ) ≅ hoCat.mk (G' τ))
    (i₃ : ∀ τ, hoCat.mk (K τ) ≅ hoCat.mk (K' τ))
    (e₁ : ∀ {τ τ' : T} (s : S τ τ'),
      hoCat.homMk (Fm s) ≫ (i₁ τ').hom = (i₁ τ).hom ≫ hoCat.homMk (Fm' s))
    (e₂ : ∀ {τ τ' : T} (s : S τ τ'),
      hoCat.homMk (Gm s) ≫ (i₂ τ').hom = (i₂ τ).hom ≫ hoCat.homMk (Gm' s))
    (e₃ : ∀ {τ τ' : T} (s : S τ τ'),
      hoCat.homMk (Km s) ≫ (i₃ τ').hom = (i₃ τ).hom ≫ hoCat.homMk (Km' s)) :
    IsNaturalCompositeAt φ₁ φ₂ φ₃ F' G' K' Fm' Gm' Km' t := by
  obtain ⟨a, b, c, hinv, hnat⟩ := H
  choose a' ha using fun τ => hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice h₁).1 (hoCat.homMk (a τ) ≫ (i₁ τ).hom)
  choose b' hb using fun τ => hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice h₂).1 (hoCat.homMk (b τ) ≫ (i₂ τ).hom)
  choose c' hc using fun τ => hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice h₃).1 (hoCat.homMk (c τ) ≫ (i₃ τ).hom)
  refine ⟨a', b', c', fun τ => ?_, fun {τ τ'} s => ?_⟩
  · have := isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).1
    have := isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).2.1
    have := isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).2.2
    have : IsIso (hoCat.homMk (a' τ)) := by rw [ha]; infer_instance
    have : IsIso (hoCat.homMk (b' τ)) := by rw [hb]; infer_instance
    have : IsIso (hoCat.homMk (c' τ)) := by rw [hc]; infer_instance
    exact ⟨isInvertibleArrow_of_isIso_homMk h₁, isInvertibleArrow_of_isIso_homMk h₂,
      isInvertibleArrow_of_isIso_homMk h₃⟩
  · obtain ⟨u, s₁, s₂, s₃⟩ := hnat s
    refine ⟨u, isCommutingSquare_of_homMk h₁ ?_, isCommutingSquare_of_homMk h₂ ?_,
      isCommutingSquare_of_homMk h₃ ?_⟩
    · rw [ha, ha, reassoc_of% hoCat_homMk_comp_eq_of_isCommutingSquare s₁, e₁, Category.assoc]
    · rw [hb, hb, reassoc_of% hoCat_homMk_comp_eq_of_isCommutingSquare s₂, e₂, Category.assoc]
    · rw [hc, hc, reassoc_of% hoCat_homMk_comp_eq_of_isCommutingSquare s₃, e₃, Category.assoc]

section Product

variable {W V V₃ : Type*} [Category W] [Category V] [Category V₃] {Φ₁ Φ₂ : W ⥤ V} {Φ₃ : W ⥤ V₃}
  {σ : W ⥤ W} {h₁ : ∀ p : W, Φ₁.obj (σ.obj p) = Φ₂.obj p}
  {h₂ : ∀ p : W, Φ₂.obj (σ.obj p) = Φ₁.obj p} {h₃ : ∀ p : W, Φ₃.obj (σ.obj p) = Φ₃.obj p}
  {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T}

/-- A family of symmetric products is kept when its labels are moved along isomorphisms, with
no exchanges prescribed. -/
theorem isSymmetricProduct_change [IsEmpty B] {F G : T → V} {K : T → V₃}
    {F' G' : T → V} {K' : T → V₃}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (F τ ⟶ F τ')} {Gm : ∀ {τ τ' : T}, S τ τ' → (G τ ⟶ G τ')}
    {Km : ∀ {τ τ' : T}, S τ τ' → (K τ ⟶ K τ')}
    {Fm' : ∀ {τ τ' : T}, S τ τ' → (F' τ ⟶ F' τ')} {Gm' : ∀ {τ τ' : T}, S τ τ' → (G' τ ⟶ G' τ')}
    {Km' : ∀ {τ τ' : T}, S τ τ' → (K' τ ⟶ K' τ')}
    {Fb : ∀ β : B, G (l β) ⟶ F (r β)} {Gb : ∀ β : B, F (l β) ⟶ G (r β)}
    {Kb : ∀ β : B, K (l β) ⟶ K (r β)}
    {Fb' : ∀ β : B, G' (l β) ⟶ F' (r β)} {Gb' : ∀ β : B, F' (l β) ⟶ G' (r β)}
    {Kb' : ∀ β : B, K' (l β) ⟶ K' (r β)}
    (H : IsSymmetricProduct Φ₁ Φ₂ Φ₃ σ h₁ h₂ h₃ l r F G K Fm Gm Km Fb Gb Kb)
    (i₁ : ∀ τ, F τ ≅ F' τ) (i₂ : ∀ τ, G τ ≅ G' τ) (i₃ : ∀ τ, K τ ≅ K' τ)
    (e₁ : ∀ {τ τ' : T} (s : S τ τ'), Fm s ≫ (i₁ τ').hom = (i₁ τ).hom ≫ Fm' s)
    (e₂ : ∀ {τ τ' : T} (s : S τ τ'), Gm s ≫ (i₂ τ').hom = (i₂ τ).hom ≫ Gm' s)
    (e₃ : ∀ {τ τ' : T} (s : S τ τ'), Km s ≫ (i₃ τ').hom = (i₃ τ).hom ≫ Km' s) :
    IsSymmetricProduct Φ₁ Φ₂ Φ₃ σ h₁ h₂ h₃ l r F' G' K' Fm' Gm' Km' Fb' Gb' Kb' := by
  obtain ⟨t, a, b, c, hu, -⟩ := H
  refine ⟨t, fun τ => a τ ≪≫ i₁ τ, fun τ => b τ ≪≫ i₂ τ, fun τ => c τ ≪≫ i₃ τ,
    fun {τ τ'} s => ?_, fun β => isEmptyElim β⟩
  obtain ⟨u, q₁, q₂, q₃⟩ := hu s
  exact ⟨u, by simp [reassoc_of% q₁, e₁], by simp [reassoc_of% q₂, e₂],
    by simp [reassoc_of% q₃, e₃]⟩

end Product

end FusionFieldTheory

end
