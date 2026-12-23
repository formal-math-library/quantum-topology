/-
Products of valid pointings and of good 2-morphisms.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Closure

/-!
# Products of pointed cells

Let a category of pairs of 1-morphisms out of the unit have a third leg `f`, the product, such
that with one factor fixed `f` is composition of the other factor with a 1-morphism; in a
symmetric monoidal bicategory this is the product with an identity. A pair of 2-morphisms is the
first followed by the second, so its product is two whiskerings. Hence products of valid pointings
are valid and products of good 2-morphisms are good, once products of points are points and
valid pointings and good 2-morphisms compose.

* `BraidedDualizability.RigidField.IsComposedLeg`: the product with one factor fixed.
* `BraidedDualizability.RigidField.isValid_product`: products of valid pointings.
* `BraidedDualizability.RigidField.isGood_product`: products of good 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u' a b

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open scoped CategoryTheory.Prod

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {B : Type u'} [Bicategory.{w, w'} B]
  (C₀ : Comparison P.complete B) {x₁ x₂ x : B} {W : Type a} [Category.{b} W]
  (p₁ : W ⥤ (labelObj P C₀ (vectObj P C₀) ⟶ x₁)) (p₂ : W ⥤ (labelObj P C₀ (vectObj P C₀) ⟶ x₂))
  (f : W ⥤ (labelObj P C₀ (vectObj P C₀) ⟶ x))

/-- While the second image stays fixed, the third one is the first composed with a
1-morphism. -/
def IsComposedLeg : Prop :=
  ∀ t₂, ∃ (ι : x₁ ⟶ x) (θ : ∀ w, (p₂.obj w ≅ t₂) → (f.obj w ≅ p₁.obj w ≫ ι)),
    ∀ (w w' : W) (i : p₂.obj w ≅ t₂) (i' : p₂.obj w' ≅ t₂) (μ : w ⟶ w'),
      p₂.map μ ≫ i'.hom = i.hom → f.map μ ≫ (θ w' i').hom = (θ w i).hom ≫ p₁.map μ ▷ ι

variable {P C₀ p₁ p₂ f}

/-- A section over a fixed second image with a composition as third image gives a composed
leg. -/
theorem isComposedLeg_of_sections [(p₁.prod' p₂).IsEquivalence]
    (h : ∀ t₂, ∃ (ι : x₁ ⟶ x) (G : (labelObj P C₀ (vectObj P C₀) ⟶ x₁) ⥤ W),
      Nonempty (G ⋙ p₁ ≅ 𝟭 _) ∧ Nonempty (G ⋙ p₂ ≅ (Functor.const _).obj t₂) ∧
        Nonempty (G ⋙ f ≅ (postcomposing _ x₁ x).obj ι)) :
    IsComposedLeg P C₀ p₁ p₂ f := fun t₂ => by
  obtain ⟨ι, G, ⟨α⟩, ⟨β⟩, ⟨γ⟩⟩ := h t₂
  let lift : ∀ w, (p₂.obj w ≅ t₂) → (w ≅ G.obj (p₁.obj w)) := fun w i =>
    (p₁.prod' p₂).preimageIso ((α.app (p₁.obj w)).symm.prod (i ≪≫ (β.app (p₁.obj w)).symm))
  have hlift : ∀ w i, p₁.map (lift w i).hom = α.inv.app (p₁.obj w) ∧
      p₂.map (lift w i).hom = i.hom ≫ β.inv.app (p₁.obj w) := fun w i =>
    Prod.ext_iff.1 ((p₁.prod' p₂).map_preimage _)
  refine ⟨ι, fun w i => f.mapIso (lift w i) ≪≫ γ.app (p₁.obj w), fun w w' i i' μ hμ => ?_⟩
  have hn := γ.hom.naturality (p₁.map μ)
  have hl : μ ≫ (lift w' i').hom = (lift w i).hom ≫ G.map (p₁.map μ) := by
    refine (p₁.prod' p₂).map_injective (Prod.ext ?_ ?_)
    · change p₁.map (μ ≫ _) = p₁.map (_ ≫ _)
      rw [p₁.map_comp, p₁.map_comp, (hlift w' i').1, (hlift w i).1]
      exact α.inv.naturality (p₁.map μ)
    · change p₂.map (μ ≫ _) = p₂.map (_ ≫ _)
      rw [p₂.map_comp, p₂.map_comp, (hlift w' i').2, (hlift w i).2, reassoc_of% hμ, Category.assoc]
      exact congrArg (i.hom ≫ ·)
        ((Category.id_comp _).symm.trans (β.inv.naturality (p₁.map μ)))
  change f.map μ ≫ f.map (lift w' i').hom ≫ γ.hom.app (p₁.obj w') =
    (f.map (lift w i).hom ≫ γ.hom.app (p₁.obj w)) ≫ _
  rw [← f.map_comp_assoc, hl, f.map_comp_assoc]
  exact (congrArg (f.map (lift w i).hom ≫ ·) hn).trans (Category.assoc _ _ _).symm

/-- Pairs of 2-morphisms lift. -/
theorem exists_pairLift [(p₁.prod' p₂).Full] {w w' : W} (α : p₁.obj w ⟶ p₁.obj w')
    (β : p₂.obj w ⟶ p₂.obj w') : ∃ μ : w ⟶ w', p₁.map μ = α ∧ p₂.map μ = β := by
  obtain ⟨μ, hμ⟩ := (p₁.prod' p₂).map_surjective (Prod.mkHom α β)
  exact ⟨μ, Prod.ext_iff.1 hμ⟩

/-- Pairs of 1-morphisms lift up to isomorphism. -/
theorem exists_pairObj [(p₁.prod' p₂).EssSurj] (t₁ : labelObj P C₀ (vectObj P C₀) ⟶ x₁)
    (t₂ : labelObj P C₀ (vectObj P C₀) ⟶ x₂) :
    ∃ w, Nonempty (p₁.obj w ≅ t₁) ∧ Nonempty (p₂.obj w ≅ t₂) :=
  let i := (p₁.prod' p₂).objObjPreimageIso (t₁, t₂)
  ⟨_, ⟨(CategoryTheory.Prod.fst _ _).mapIso i⟩, ⟨(CategoryTheory.Prod.snd _ _).mapIso i⟩⟩

/-- 2-morphisms with equal images are equal. -/
theorem pairMap_ext [(p₁.prod' p₂).Faithful] {w w' : W} {μ ν : w ⟶ w'}
    (h₁ : p₁.map μ = p₁.map ν) (h₂ : p₂.map μ = p₂.map ν) : μ = ν :=
  (p₁.prod' p₂).map_injective (Prod.ext h₁ h₂)

variable {R : SubBrTens k} [(p₁.prod' p₂).IsEquivalence] (hl : IsComposedLeg P C₀ p₁ p₂ f)
  (hr : IsComposedLeg P C₀ p₂ p₁ f) (hC : Closed P C₀ R)

include hl hr hC in
/-- **Products of valid pointings are valid.** -/
theorem isValid_product {q t : W} {π : q ⟶ t} (hq : IsPoint P C₀ R (f.obj q))
    (h₁ : IsValid P C₀ R (p₁.map π)) (h₂ : IsValid P C₀ R (p₂.map π)) :
    IsValid P C₀ R (f.map π) := by
  obtain ⟨m, ⟨a⟩, ⟨b⟩⟩ := exists_pairObj (p₁ := p₁) (p₂ := p₂) (p₁.obj t) (p₂.obj q)
  obtain ⟨π', hπ'₁, hπ'₂⟩ := exists_pairLift (p₁ := p₁) (p₂ := p₂) (p₁.map π ≫ a.inv) b.inv
  obtain ⟨π'', hπ''₁, hπ''₂⟩ := exists_pairLift (p₁ := p₁) (p₂ := p₂) a.hom (b.hom ≫ p₂.map π)
  obtain rfl : π' ≫ π'' = π := pairMap_ext (p₁ := p₁) (p₂ := p₂)
    (by rw [p₁.map_comp, hπ'₁, hπ''₁, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by rw [p₂.map_comp, hπ'₂, hπ''₂, Iso.inv_hom_id_assoc])
  obtain ⟨ι₁, θ₁, n₁⟩ := hl (p₂.obj q)
  obtain ⟨ι₂, θ₂, n₂⟩ := hr (p₁.obj t)
  have e₁ := n₁ q m (Iso.refl _) b π' (by rw [hπ'₂, Iso.inv_hom_id, Iso.refl_hom])
  have e₂ := n₂ m t a (Iso.refl _) π'' (by rw [hπ''₁, Iso.refl_hom, Category.comp_id])
  have hπ' : IsValid P C₀ R (f.map π') := by
    have hσ := (hq.isValid_id fun i hi => hC.point i hi).comp_iso (θ₁ q (Iso.refl _))
    rw [Category.id_comp] at hσ
    have h := (hC.isValid_comp hσ
      (hπ'₁ ▸ h₁.comp_iso a.symm : IsValid P C₀ R (p₁.map π'))).comp_iso (θ₁ m b).symm
    rwa [← e₁, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at h
  have h := (hC.isValid_comp (hπ'.comp_iso (θ₂ m a ≪≫ whiskerRightIso b ι₂)) h₂).comp_iso
    (θ₂ t (Iso.refl _)).symm
  convert h using 1
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc, Iso.symm_hom]
  rw [← comp_whiskerRight_assoc, ← hπ''₂, ← reassoc_of% e₂, Iso.hom_inv_id, Category.comp_id,
    f.map_comp]

include hl hr hC in
/-- A pair with an invertible second member and a good first one has a good product. -/
theorem isGood_product_of_isIso {q t t' : W} {π : q ⟶ t} {π' : q ⟶ t'} {μ : t ⟶ t'}
    (hq : IsPoint P C₀ R (f.obj q)) (hq₁ : IsPoint P C₀ R (p₁.obj q))
    (h₁ : IsGood P C₀ R (p₁.map π) (p₁.map π') (p₁.map μ)) (h₂ : IsValid P C₀ R (p₂.map π))
    [IsIso (p₂.map μ)] (h : p₂.map π ≫ p₂.map μ = p₂.map π') :
    IsGood P C₀ R (f.map π) (f.map π') (f.map μ) := by
  obtain ⟨w, ⟨c⟩, ⟨d⟩⟩ := exists_pairObj (p₁ := p₁) (p₂ := p₂) (p₁.obj q) (p₂.obj t)
  obtain ⟨χ, hχ₁, hχ₂⟩ := exists_pairLift (p₁ := p₁) (p₂ := p₂) c.inv (p₂.map π ≫ d.inv)
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_pairLift (p₁ := p₁) (p₂ := p₂) (c.hom ≫ p₁.map π) d.hom
  obtain ⟨ψ', hψ'₁, hψ'₂⟩ :=
    exists_pairLift (p₁ := p₁) (p₂ := p₂) (c.hom ≫ p₁.map π') (d.hom ≫ p₂.map μ)
  obtain rfl : χ ≫ ψ = π := pairMap_ext (p₁ := p₁) (p₂ := p₂)
    (by rw [p₁.map_comp, hχ₁, hψ₁, Iso.inv_hom_id_assoc])
    (by rw [p₂.map_comp, hχ₂, hψ₂, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  obtain rfl : χ ≫ ψ' = π' := pairMap_ext (p₁ := p₁) (p₂ := p₂)
    (by rw [p₁.map_comp, hχ₁, hψ'₁, Iso.inv_hom_id_assoc])
    (by rw [p₂.map_comp, hχ₂, hψ'₂, Category.assoc, Iso.inv_hom_id_assoc, h])
  obtain ⟨ι, θ, n⟩ := hl (p₂.obj t)
  have e₁ := n w t d (Iso.refl _) ψ (by rw [hψ₂, Iso.refl_hom, Category.comp_id])
  have e₂ := n w t' d (asIso (p₂.map μ)).symm ψ'
    (by rw [hψ'₂, Category.assoc, Iso.symm_hom, asIso_inv, IsIso.hom_inv_id, Category.comp_id])
  have e₃ := n t t' (Iso.refl _) (asIso (p₂.map μ)).symm μ
    (by rw [Iso.symm_hom, asIso_inv, IsIso.hom_inv_id, Iso.refl_hom])
  have hχ := isValid_product hl hr hC (π := χ) hq
    (by
      have := (hq₁.isValid_id fun i hi => hC.point i hi).comp_iso c.symm
      rw [Category.id_comp] at this
      rw [hχ₁]
      exact this)
    (by rw [hχ₂]; exact h₂.comp_iso d.symm)
  have hg := ((hC.isGood_whiskerRight h₁ (hχ.comp_iso (θ w d ≪≫ whiskerRightIso c ι))).iso_comp
    (θ t (Iso.refl _))).comp_iso (θ t' (asIso (p₂.map μ)).symm).symm
  convert hg using 1
  · simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    rw [← comp_whiskerRight_assoc, ← hψ₁, ← reassoc_of% e₁, Iso.hom_inv_id, Category.comp_id,
      f.map_comp]
  · simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
    rw [← comp_whiskerRight_assoc, ← hψ'₁, ← reassoc_of% e₂, Iso.hom_inv_id, Category.comp_id,
      f.map_comp]
  · rw [← e₃, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]

include hl hr hC in
/-- **Products of good 2-morphisms are good.** -/
theorem isGood_product {q t t' : W} {π : q ⟶ t} {π' : q ⟶ t'} {μ : t ⟶ t'}
    (hq : IsPoint P C₀ R (f.obj q)) (hq₁ : IsPoint P C₀ R (p₁.obj q))
    (hq₂ : IsPoint P C₀ R (p₂.obj q))
    (h₁ : IsGood P C₀ R (p₁.map π) (p₁.map π') (p₁.map μ))
    (h₂ : IsGood P C₀ R (p₂.map π) (p₂.map π') (p₂.map μ)) :
    IsGood P C₀ R (f.map π) (f.map π') (f.map μ) := by
  obtain ⟨m, ⟨a⟩, ⟨b⟩⟩ := exists_pairObj (p₁ := p₁) (p₂ := p₂) (p₁.obj t') (p₂.obj t)
  obtain ⟨τ, hτ₁, hτ₂⟩ :=
    exists_pairLift (p₁ := p₁) (p₂ := p₂) (p₁.map π' ≫ a.inv) (p₂.map π ≫ b.inv)
  obtain ⟨μ', hμ'₁, hμ'₂⟩ := exists_pairLift (p₁ := p₁) (p₂ := p₂) (p₁.map μ ≫ a.inv) b.inv
  obtain ⟨μ'', hμ''₁, hμ''₂⟩ := exists_pairLift (p₁ := p₁) (p₂ := p₂) a.hom (b.hom ≫ p₂.map μ)
  obtain rfl : μ' ≫ μ'' = μ := pairMap_ext (p₁ := p₁) (p₂ := p₂)
    (by rw [p₁.map_comp, hμ'₁, hμ''₁, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by rw [p₂.map_comp, hμ'₂, hμ''₂, Iso.inv_hom_id_assoc])
  have : IsIso (p₂.map μ') := hμ'₂ ▸ inferInstance
  have : IsIso (p₁.map μ'') := hμ''₁ ▸ inferInstance
  have : (p₂.prod' p₁).IsEquivalence :=
    inferInstanceAs ((p₁.prod' p₂) ⋙ (CategoryTheory.Prod.braiding _ _).functor).IsEquivalence
  rw [f.map_comp]
  refine hC.isGood_comp (π' := f.map τ) ?_ ?_
  · exact isGood_product_of_isIso hl hr hC hq hq₁
      (by rw [hτ₁, hμ'₁]; exact h₁.comp_iso a.symm) h₂.source (by rw [hτ₂, hμ'₂])
  · exact isGood_product_of_isIso hr hl hC hq hq₂
      (by rw [hτ₂, hμ''₂]; exact h₂.iso_comp b)
      (hτ₁ ▸ h₁.target.comp_iso a.symm)
      (by rw [hτ₁, hμ''₁, Category.assoc, Iso.inv_hom_id, Category.comp_id])

end BraidedDualizability.RigidField

end
