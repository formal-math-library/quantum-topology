/-
The comparison of central functors that centres pairs read backwards.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralAlgebraOpposite
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.PairBack

/-!
# Central comparisons on pairs read backwards

Let central functors `F` to `D` and `R` to `G` agree in `K` through a monoidal functor out of
`G × D`, crossing pairs by the half-braidings, and let `R` agree with a central functor `F'` to `C`
through `w : Cᴹᵒᵖ ⥤ G`, reversing the half-braidings and the products. Then the opposite of `F`
and `F'` agree in the opposite of `K` on pairs read backwards, crossing them by the half-braidings.

* `BraidedDualizability.AdjointOne.backIso`: the comparison.
* `BraidedDualizability.AdjointOne.backIso_crossing`: it crosses by the half-braidings.
* `BraidedDualizability.AdjointOne.backIso_isMonoidal`: it is monoidal.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D] {G : Type u} [Category.{v} G] [MonoidalCategory G]
  {K : Type u} [Category.{v} K] [MonoidalCategory K]

section Squares

variable {W : Type*} [Category W] [MonoidalCategory W] (P : W ⥤ K) [P.Monoidal]

/-- A square of maps of products is carried to a square of their images. -/
theorem conj_square {q X X' : W} (a : X ⟶ X') (g : q ⊗ X ⟶ X ⊗ q) (g' : q ⊗ X' ⟶ X' ⊗ q)
    (h : g ≫ a ▷ q = q ◁ a ≫ g') :
    conj P g ≫ P.map a ▷ P.obj q = P.obj q ◁ P.map a ≫ conj P g' := by
  rw [← conj_whiskerRight, ← conj_whiskerLeft, conj_comp, conj_comp, h]

/-- An isomorphism of products gives one of the products of the images. -/
@[simps]
def conjIso {p q p' q' : W} (e : p ⊗ q ≅ p' ⊗ q') :
    P.obj p ⊗ P.obj q ≅ P.obj p' ⊗ P.obj q' where
  hom := conj P e.hom
  inv := conj P e.inv
  hom_inv_id := by rw [conj_comp, e.hom_inv_id, conj_id]
  inv_hom_id := by rw [conj_comp, e.inv_hom_id, conj_id]

/-- A crossing square is reversed by inverses. -/
theorem crossing_inv {X Y q : K} (m : X ≅ Y) (c : X ⊗ q ≅ q ⊗ X) (c' : Y ⊗ q ≅ q ⊗ Y)
    (h : c.hom ≫ q ◁ m.hom = m.hom ▷ q ≫ c'.hom) :
    c'.inv ≫ m.inv ▷ q = q ◁ m.inv ≫ c.inv := by
  rw [← cancel_epi (q ◁ m.hom), whiskerLeft_hom_inv_assoc, ← cancel_epi c.hom,
    Iso.hom_inv_id, reassoc_of% h, Iso.hom_inv_id_assoc, hom_inv_whiskerRight]

omit [MonoidalCategory K] in
/-- Three squares side by side. -/
theorem squares_chain {Z : Type*} [Category Z] {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : Z} {x₁ : X₁ ⟶ Y₁}
    {x₂ : X₂ ⟶ Y₂} {x₃ : X₃ ⟶ Y₃} {x₄ : X₄ ⟶ Y₄} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃} {c : X₃ ⟶ X₄}
    {a' : Y₁ ⟶ Y₂} {b' : Y₂ ⟶ Y₃} {c' : Y₃ ⟶ Y₄} (ha : x₁ ≫ a' = a ≫ x₂)
    (hb : x₂ ≫ b' = b ≫ x₃) (hc : x₃ ≫ c' = c ≫ x₄) :
    x₁ ≫ a' ≫ b' ≫ c' = (a ≫ b ≫ c) ≫ x₄ := by
  rw [reassoc_of% ha, reassoc_of% hb, hc, Category.assoc, Category.assoc]

/-- Three crossing squares, one after the other. -/
theorem crossing_chain {X₁ X₂ X₃ X₄ Y : K} {a : X₁ ⟶ X₂} {m : X₂ ⟶ X₃} {b : X₃ ⟶ X₄}
    {c₁ : Y ⊗ X₁ ⟶ X₁ ⊗ Y} {c₂ : Y ⊗ X₂ ⟶ X₂ ⊗ Y} {c₃ : Y ⊗ X₃ ⟶ X₃ ⊗ Y}
    {c₄ : Y ⊗ X₄ ⟶ X₄ ⊗ Y} (ha : c₁ ≫ a ▷ Y = Y ◁ a ≫ c₂) (hm : c₂ ≫ m ▷ Y = Y ◁ m ≫ c₃)
    (hb : c₃ ≫ b ▷ Y = Y ◁ b ≫ c₄) :
    c₁ ≫ (a ≫ m ≫ b) ▷ Y = Y ◁ (a ≫ m ≫ b) ≫ c₄ := by
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% ha, reassoc_of% hm, hb]

/-- A crossing square is one for the inverse crossings. -/
theorem crossing_reverse {Z : Type*} [Category Z] [MonoidalCategory Z] {X Y q : Z} {m : X ⟶ Y}
    (c : X ⊗ q ≅ q ⊗ X) (c' : Y ⊗ q ≅ q ⊗ Y) (h : c.hom ≫ q ◁ m = m ▷ q ≫ c'.hom) :
    c.inv ≫ m ▷ q = q ◁ m ≫ c'.inv := by
  rw [← cancel_epi c.hom, Iso.hom_inv_id_assoc, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

omit [MonoidalCategory W] [MonoidalCategory K] [P.Monoidal] in
/-- Chains of images with one step through `m`, from the chains in the source. -/
theorem image_chain {Z : K} {o X₁ X₂ X₃ X₄ Y₁ U₁ U₂ B R₁ R₂ : W} (x : Z ⟶ P.obj o)
    {s₁ : o ⟶ X₁} {s₂ : X₁ ⟶ X₂} {s₃ : X₂ ⟶ X₃} {a : X₃ ⟶ X₄} {t₁ : o ⟶ Y₁} {t₂ : Y₁ ⟶ X₄}
    {m : P.obj X₄ ⟶ P.obj U₂} {u₁ : o ⟶ U₁} {u₂ : U₁ ⟶ U₂} {b : U₂ ⟶ B}
    {r₁ : o ⟶ R₁} {r₂ : R₁ ⟶ R₂} {r₃ : R₂ ⟶ B}
    (hs : s₁ ≫ s₂ ≫ s₃ ≫ a = t₁ ≫ t₂)
    (e : ((x ≫ P.map t₁) ≫ P.map t₂) ≫ m = (x ≫ P.map u₁) ≫ P.map u₂)
    (hu : u₁ ≫ u₂ ≫ b = r₁ ≫ r₂ ≫ r₃) :
    (((x ≫ P.map s₁) ≫ P.map s₂) ≫ P.map s₃) ≫ P.map a ≫ m ≫ P.map b =
      ((x ≫ P.map r₁) ≫ P.map r₂) ≫ P.map r₃ := by
  simp only [Category.assoc, ← P.map_comp, ← P.map_comp_assoc] at e ⊢
  rw [hs, reassoc_of% e, ← P.map_comp, Category.assoc, hu]

/-- Chains of images of products with one step through `m`, from the chains in the source. -/
theorem image_tensor_chain {x y x' y' z t z' t' S₁ S₂ S₃ X T₁ T₂ U₁ U₂ V B R₁ R₂ : W}
    {s₁ : x ⊗ y ⟶ S₁} {s₂ : S₁ ⟶ S₂} {s₃ : S₂ ⟶ S₃} {a₀ : S₃ ⟶ X} {a : x ⟶ x'}
    {a' : y ⟶ y'} {t₁ : x' ⊗ y' ⟶ T₁} {t₂ : T₁ ⟶ T₂} {c : T₂ ⟶ X}
    {m₀ : P.obj X ⟶ P.obj V} {m₁ : P.obj T₂ ⟶ P.obj U₂} {c' : U₂ ⟶ V}
    {m : P.obj x' ⟶ P.obj z} {m' : P.obj y' ⟶ P.obj t} {u₁ : z ⊗ t ⟶ U₁} {u₂ : U₁ ⟶ U₂}
    {b₀ : V ⟶ B} {b : z ⟶ z'} {b' : t ⟶ t'} {r₁ : z' ⊗ t' ⟶ R₁} {r₂ : R₁ ⟶ R₂} {r₃ : R₂ ⟶ B}
    (hs : s₁ ≫ s₂ ≫ s₃ ≫ a₀ = (a ⊗ₘ a') ≫ t₁ ≫ t₂ ≫ c) (hm : P.map c ≫ m₀ = m₁ ≫ P.map c')
    (e : ((μ P x' y' ≫ P.map t₁) ≫ P.map t₂) ≫ m₁ =
      (m ⊗ₘ m') ≫ (μ P z t ≫ P.map u₁) ≫ P.map u₂)
    (hu : u₁ ≫ u₂ ≫ c' ≫ b₀ = (b ⊗ₘ b') ≫ r₁ ≫ r₂ ≫ r₃) :
    (((μ P x y ≫ P.map s₁) ≫ P.map s₂) ≫ P.map s₃) ≫ P.map a₀ ≫ m₀ ≫ P.map b₀ =
      ((P.map a ≫ m ≫ P.map b) ⊗ₘ (P.map a' ≫ m' ≫ P.map b')) ≫
        ((μ P z' t' ≫ P.map r₁) ≫ P.map r₂) ≫ P.map r₃ := by
  simp only [Category.assoc] at e ⊢
  rw [← P.map_comp_assoc, ← P.map_comp_assoc, ← P.map_comp_assoc, Category.assoc, Category.assoc,
    hs, P.map_comp_assoc, P.map_comp_assoc, P.map_comp_assoc, reassoc_of% hm,
    ← μ_natural_assoc, reassoc_of% e, ← P.map_comp, ← P.map_comp, ← P.map_comp, hu, P.map_comp,
    P.map_comp, P.map_comp, ← μ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

end Squares

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  (w : Cᴹᵒᵖ ⥤ G) [w.Monoidal] (P : G × D ⥤ K) [P.Monoidal]
  {F : E ⥤ DrinfeldCenter D} [F.Monoidal] {R : E ⥤ DrinfeldCenter G} [R.Monoidal]
  {F' : E ⥤ DrinfeldCenter C} [F'.Monoidal]
  (mid : (R ⋙ DrinfeldCenter.forget G) ⋙ inclLeft G D ⋙ P ≅
    (F ⋙ DrinfeldCenter.forget D) ⋙ inclRight G D ⋙ P)
  (ψ : R ⋙ DrinfeldCenter.forget G ≅ (F' ⋙ DrinfeldCenter.forget C) ⋙ mopFunctor C ⋙ w)

/-- The comparison of the opposite of `F` with `F'` on pairs read backwards. -/
def backIso :
    ((F ⋙ DrinfeldCenter.mopFunctor) ⋙ DrinfeldCenter.forget Dᴹᵒᵖ) ⋙
        inclLeft Dᴹᵒᵖ C ⋙ backProj w P ≅
      (F' ⋙ DrinfeldCenter.forget C) ⋙ inclRight Dᴹᵒᵖ C ⋙ backProj w P :=
  NatIso.ofComponents
    (fun a ↦ (P.mapIso (Iso.prod (Functor.Monoidal.εIso w).symm (Iso.refl (F.obj a).1)) ≪≫
      (mid.app a).symm ≪≫ P.mapIso (Iso.prod (ψ.app a) (Iso.refl (𝟙_ D)))).mop)
    fun {a b} f ↦ Quiver.Hom.unmop_inj <| by
      have e₁ := mid.inv.naturality f
      have e₂ := ψ.hom.naturality f
      dsimp at e₁ e₂
      change P.map (w.map (𝟙 (𝟙_ Cᴹᵒᵖ)) ×ₘ (F.map f).f) ≫
          P.map (η w ×ₘ 𝟙 (F.obj b).1) ≫ mid.inv.app b ≫ P.map (ψ.hom.app b ×ₘ 𝟙 (𝟙_ D)) =
        (P.map (η w ×ₘ 𝟙 (F.obj a).1) ≫ mid.inv.app a ≫ P.map (ψ.hom.app a ×ₘ 𝟙 (𝟙_ D))) ≫
          P.map (w.map (F'.map f).f.mop ×ₘ 𝟙 (𝟙_ D))
      refine squares_chain (x₂ := P.map (𝟙 (𝟙_ G) ×ₘ (F.map f).f))
        (x₃ := P.map ((R.map f).f ×ₘ 𝟙 (𝟙_ D))) ?_ e₁ ?_
      · refine (P.map_comp _ _).symm.trans
          ((congrArg P.map (Prod.ext ?_ ?_)).trans (P.map_comp _ _))
        · exact (congrArg (· ≫ η w) (w.map_id _)).trans
            ((Category.id_comp _).trans (Category.comp_id _).symm)
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · refine (P.map_comp _ _).symm.trans (Eq.trans ?_ (P.map_comp _ _))
        exact congrArg P.map (Prod.ext e₂ rfl)

omit [MonoidalCategory K] [MonoidalCategory E] [BraidedCategory E] [P.Monoidal] [F.Monoidal]
  [R.Monoidal] [F'.Monoidal] in
/-- The comparison, read in `K`. -/
theorem backIso_hom_app_unmop (a : E) : ((backIso w P mid ψ).hom.app a).unmop =
    P.map (η w ×ₘ 𝟙 (F.obj a).1) ≫ mid.inv.app a ≫ P.map (ψ.hom.app a ×ₘ 𝟙 (𝟙_ D)) := rfl

variable {mid ψ}

omit [MonoidalCategory E] [BraidedCategory E] [F.Monoidal] [R.Monoidal] [F'.Monoidal] in
/-- The comparison crosses pairs by the half-braidings. -/
theorem backIso_crossing
    (hmid : ∀ a q, pairCrossing P (R.obj a) (𝟙_ _) q ≫ P.obj q ◁ mid.hom.app a =
      mid.hom.app a ▷ P.obj q ≫ pairCrossing P (𝟙_ _) (F.obj a) q)
    (hψ : ∀ a c, ((R.obj a).2.β (w.obj (mop c))).hom ≫ w.obj (mop c) ◁ ψ.hom.app a =
      ψ.hom.app a ▷ w.obj (mop c) ≫
        conj w ((DrinfeldCenter.mopObj (F'.obj a)).2.β (mop c)).hom)
    (a : E) (p : Dᴹᵒᵖ × C) :
    pairCrossing (backProj w P) ((F ⋙ DrinfeldCenter.mopFunctor).obj a) (𝟙_ _) p ≫
        (backProj w P).obj p ◁ (backIso w P mid ψ).hom.app a =
      (backIso w P mid ψ).hom.app a ▷ (backProj w P).obj p ≫
        pairCrossing (backProj w P) (𝟙_ _) (F'.obj a) p := by
  let q : G × D := (w.obj (mop p.2), p.1.unmop)
  let cR : ((R.obj a).1, 𝟙_ D) ⊗ q ≅ q ⊗ ((R.obj a).1, 𝟙_ D) :=
    Iso.prod ((R.obj a).2.β q.1) ((𝟙_ (DrinfeldCenter D)).2.β q.2)
  let cF : (𝟙_ G, (F.obj a).1) ⊗ q ≅ q ⊗ (𝟙_ G, (F.obj a).1) :=
    Iso.prod ((𝟙_ (DrinfeldCenter G)).2.β q.1) ((F.obj a).2.β q.2)
  apply Quiver.Hom.unmop_inj
  change (conj (backProj w P) _).unmop ≫ ((backIso w P mid ψ).hom.app a).unmop ▷ P.obj q =
    P.obj q ◁ ((backIso w P mid ψ).hom.app a).unmop ≫ (conj (backProj w P) _).unmop
  refine ((congrArg (· ≫ _) (conj_backProj_unmop w P _)).trans ?_).trans
    (congrArg (_ ≫ ·) (conj_backProj_unmop w P _)).symm
  refine crossing_chain (conj_square P _ _ cF.inv ?_)
    (crossing_inv (mid.app a) (conjIso P cR) (conjIso P cF) (hmid a q)) (conj_square P _ _ _ ?_)
  rotate_left
  · refine Prod.ext ?_ ?_
    · change ((R.obj a).2.β q.1).inv ≫ ψ.hom.app a ▷ q.1 =
        q.1 ◁ ψ.hom.app a ≫
          conj w ((DrinfeldCenter.mopObj (F'.obj a)).2.β (mop p.2)).inv
      exact crossing_reverse ((R.obj a).2.β q.1)
        (conjIso w ((DrinfeldCenter.mopObj (F'.obj a)).2.β (mop p.2))) (hψ a p.2)
    · change ((𝟙_ (DrinfeldCenter D)).2.β p.1.unmop).inv ≫ 𝟙 (𝟙_ D) ▷ p.1.unmop =
        p.1.unmop ◁ 𝟙 (𝟙_ D) ≫ ((ρ_ p.1.unmop).hom ≫ (λ_ p.1.unmop).inv)
      simp
  · refine Prod.ext ?_ ?_
    · change conj w ((λ_ p.2).hom ≫ (ρ_ p.2).inv).mop ≫ η w ▷ q.1 =
        q.1 ◁ η w ≫ ((𝟙_ (DrinfeldCenter G)).2.β q.1).inv
      change (μ w (mop p.2) (𝟙_ _) ≫ w.map ((ρ_ (mop p.2)).hom ≫ (λ_ (mop p.2)).inv) ≫
        δ w (𝟙_ _) (mop p.2)) ≫ η w ▷ q.1 = q.1 ◁ η w ≫ ((ρ_ q.1).hom ≫ (λ_ q.1).inv)
      simp [q]
    · change ((F.obj a).2.β p.1.unmop).inv ≫ 𝟙 _ ▷ p.1.unmop =
        p.1.unmop ◁ 𝟙 _ ≫ ((F.obj a).2.β p.1.unmop).inv
      simp

/-- The comparison is monoidal. -/
theorem backIso_isMonoidal [NatTrans.IsMonoidal mid.hom]
    (hF : ∀ a b, ((F.obj b).2.β (F.obj a).1).hom ≫ (μ F a b).f =
      (μ F b a).f ≫ (F.map (β_ b a).hom).f)
    (hψ₁ : (ε R).f ≫ ψ.hom.app (𝟙_ E) = ε w ≫ w.map (ε F').f.mop)
    (hψ₂ : ∀ a b, (μ R b a).f ≫ (R.map (β_ b a).hom).f ≫ ψ.hom.app (a ⊗ b) =
      (ψ.hom.app b ⊗ₘ ψ.hom.app a) ≫ μ w (mop (F'.obj b).1) (mop (F'.obj a).1) ≫
        w.map (μ F' a b).f.mop) :
    NatTrans.IsMonoidal (backIso w P mid ψ).hom where
  unit := Quiver.Hom.unmop_inj <| by
    have e := NatTrans.IsMonoidal.unit (τ := mid.inv)
    simp only [comp_ε, Functor.comp_map] at e
    simp only [comp_ε, Functor.comp_map, unmop_comp, backIso_hom_app_unmop]
    refine image_chain P (ε P) ?_ e ?_
    · rw [(incl_ε (C := G) (D := D)).2, (incl_ε (C := Dᴹᵒᵖ) (D := C)).1]
      refine Prod.ext ?_ ?_
      · change ε w ≫ w.map (𝟙 (𝟙_ Cᴹᵒᵖ)) ≫ w.map (𝟙 (𝟙_ Cᴹᵒᵖ)) ≫ η w = 𝟙 (𝟙_ G) ≫ 𝟙 (𝟙_ G)
        simp
      · change 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) ≫ (𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) ≫ (ε F).f) ≫ 𝟙 _ =
          𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) ≫ (ε F).f
        simp
    · rw [(incl_ε (C := G) (D := D)).1, (incl_ε (C := Dᴹᵒᵖ) (D := C)).2]
      refine Prod.ext ?_ ?_
      · change 𝟙 (𝟙_ G) ≫ (𝟙 (𝟙_ G) ≫ (ε R).f) ≫ ψ.hom.app (𝟙_ E) =
          ε w ≫ w.map (𝟙 (𝟙_ Cᴹᵒᵖ)) ≫ w.map (𝟙 (𝟙_ C) ≫ (ε F').f).mop
        rw [Category.id_comp, w.map_id, Category.id_comp]
        exact (congrArg (· ≫ _) (Category.id_comp _)).trans (hψ₁.trans
          (congrArg (fun t : 𝟙_ C ⟶ (F'.obj (𝟙_ E)).1 ↦ ε w ≫ w.map t.mop)
            (Category.id_comp _).symm))
      · change 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) = 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D)
        rfl
  tensor a b := Quiver.Hom.unmop_inj <| by
    have e := NatTrans.IsMonoidal.tensor (τ := mid.inv) b a
    simp only [comp_μ, Functor.comp_map] at e
    simp only [comp_μ, Functor.comp_map, unmop_comp, unmop_tensorHom, backIso_hom_app_unmop]
    refine image_tensor_chain P ?_ (mid.inv.naturality (β_ b a).hom) e ?_
    · rw [(incl_μ (C := G) (D := D) (𝟙_ G) (𝟙_ G) _ _).2,
        (incl_μ (C := Dᴹᵒᵖ) (D := C) _ _ (𝟙_ C) (𝟙_ C)).1]
      refine Prod.ext ?_ ?_
      · change μ w (𝟙_ Cᴹᵒᵖ) (𝟙_ Cᴹᵒᵖ) ≫ w.map (λ_ (𝟙_ C)).hom.mop ≫ w.map (𝟙 (𝟙_ Cᴹᵒᵖ)) ≫
          η w = (η w ⊗ₘ η w) ≫ (λ_ (𝟙_ G)).hom ≫ 𝟙 (𝟙_ G) ≫ 𝟙 (𝟙_ G)
        simp [unitors_equal]
        rw [Functor.Monoidal.map_rightUnitor]
        simp [tensorHom_def']
      · change 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ ((F.obj b).2.β (F.obj a).1).hom ≫ (μ F a b).f) ≫ 𝟙 _ =
          (𝟙 (F.obj b).1 ⊗ₘ 𝟙 (F.obj a).1) ≫ 𝟙 _ ≫ (𝟙 _ ≫ (μ F b a).f) ≫ (F.map (β_ b a).hom).f
        simp [hF]
        exact (congrArg (· ≫ _) (Category.id_comp _)).symm
    · rw [(incl_μ (C := G) (D := D) _ _ (𝟙_ D) (𝟙_ D)).1,
        (incl_μ (C := Dᴹᵒᵖ) (D := C) (𝟙_ Dᴹᵒᵖ) (𝟙_ Dᴹᵒᵖ) _ _).2]
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ (𝟙 _ ≫ (μ R b a).f) ≫ (R.map (β_ b a).hom).f ≫ ψ.hom.app (a ⊗ b) =
          (ψ.hom.app b ⊗ₘ ψ.hom.app a) ≫ μ w (mop (F'.obj b).1) (mop (F'.obj a).1) ≫
            w.map (𝟙 ((F'.obj a).1 ⊗ (F'.obj b).1)).mop ≫ w.map (𝟙 _ ≫ (μ F' a b).f).mop
        refine (Category.id_comp _).trans ((congrArg (· ≫ _) (Category.id_comp _)).trans
          ((hψ₂ a b).trans (congrArg (fun t ↦ _ ≫ μ w _ _ ≫ t) ?_)))
        exact ((congrArg (· ≫ _) (w.map_id _)).trans ((Category.id_comp _).trans
          (congrArg (fun t ↦ w.map t.mop) (Category.id_comp _)))).symm
      · change (λ_ (𝟙_ D)).hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
          (𝟙 (𝟙_ D) ⊗ₘ 𝟙 (𝟙_ D)) ≫ 𝟙 _ ≫ (ρ_ (𝟙_ D)).hom ≫ 𝟙 _
        simp [unitors_equal]

end BraidedDualizability.AdjointOne
