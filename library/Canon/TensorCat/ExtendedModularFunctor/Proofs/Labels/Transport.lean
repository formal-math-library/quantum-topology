/-
Modular functors on simple labels along equivalences.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.WordFunctor
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Core

/-!
# Modular functors on simple labels along equivalences

A linear braided equivalence `H : C ⥤ D` which preserves the twists carries modular functors on
simple labels in `D` back to `C`: the labels are moved by the bijection of simple classes, the
pairings of glued labels and the morphisms on the spheres by `H` and by chosen isomorphisms of
representatives.

## Main results

* `BordismPresentation.ModularFunctor.nonempty_labelCore_of_equivalence`: modular functors on
  simple labels go back along an equivalence.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal
open BordismB BordismB.ParametrizedSurface
open scoped TensorProduct DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor

section Labels

variable {β γ : Type*} (φ : β → γ)

/-- Maps of labels commute with disjoint unions. -/
theorem map_unionLab {S T X : ParametrizedSurface} (P : Union S T X) (a : S.index → β)
    (b : T.index → β) : φ ∘ unionLab P a b = unionLab P (φ ∘ a) (φ ∘ b) :=
  funext fun i => by
    simp only [unionLab, Function.comp_apply]
    cases P.indexEquiv i <;> rfl

open Classical in
/-- Maps of labels commute with gluings. -/
theorem map_glueLab {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (x y : β)
    (lab : T.index → β) : φ ∘ glueLab G x y lab = glueLab G (φ x) (φ y) (φ ∘ lab) :=
  funext fun i => by
    simp only [glueLab, Function.comp_apply]
    split_ifs <;> rfl

/-- The inverse of an identification. -/
theorem congrLab_symm (M : β → FGModuleCat.{0} ℂ) {a b : β} (h : a = b) :
    (congrLab M h).symm = congrLab M h.symm := by
  subst h
  rfl

/-- An identification in a family taken along a map of the indices. -/
theorem congrLab_comp (M : γ → FGModuleCat.{0} ℂ) {a b : β} (h : a = b) (x : M (φ a)) :
    congrLab (fun i => M (φ i)) h x = congrLab M (congrArg φ h) x := by
  subst h
  rfl

end Labels

section Reindex

open Classical in
/-- A map from a direct sum is bijective when it is a bijective one after a bijection of the
indices and isomorphisms of the summands. -/
theorem bijective_toModule_of_reindex {ι κ : Type*} {M : ι → Type*} {N : κ → Type*} {V : Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ k, AddCommGroup (N k)]
    [∀ k, Module ℂ (N k)] [AddCommGroup V] [Module ℂ V] (φ : ι ≃ κ)
    (e : ∀ i, M i ≃ₗ[ℂ] N (φ i)) (F : ∀ k, N k →ₗ[ℂ] V) (F' : ∀ i, M i →ₗ[ℂ] V)
    (h : ∀ i x, F' i x = F (φ i) (e i x))
    (hF : Function.Bijective (DirectSum.toModule ℂ κ V F)) :
    Function.Bijective (DirectSum.toModule ℂ ι V F') := by
  let E : (⨁ i, M i) →ₗ[ℂ] ⨁ k, N k :=
    DirectSum.toModule ℂ ι _ fun i => (DirectSum.lof ℂ κ N (φ i)).comp (e i).toLinearMap
  have hE : DirectSum.toModule ℂ ι V F' = (DirectSum.toModule ℂ κ V F).comp E := by
    refine DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun x => ?_
    simp [E, h]
  have hc : ∀ i z, DirectSum.component ℂ κ N (φ i) (E z) = e i (DirectSum.component ℂ ι M i z) := by
    intro i z
    refine LinearMap.congr_fun (f := (DirectSum.component ℂ κ N (φ i)).comp E)
      (g := (e i).toLinearMap.comp (DirectSum.component ℂ ι M i))
      (DirectSum.linearMap_ext ℂ fun j => LinearMap.ext fun x => ?_) z
    simp only [E, LinearMap.comp_apply, DirectSum.toModule_lof, LinearEquiv.coe_coe]
    by_cases hj : j = i
    · subst hj
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    · rw [DirectSum.component.of, DirectSum.component.of, dif_neg fun h' => hj (φ.injective h'),
        dif_neg hj, map_zero]
  rw [hE, LinearMap.coe_comp]
  refine hF.comp ⟨fun x y hxy => DirectSum.ext_component ℂ fun i => (e i).injective ?_,
    fun z => ?_⟩
  · rw [← hc, ← hc, hxy]
  · induction z using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add _ _ _⟩
    | of k w =>
      obtain ⟨i, rfl⟩ := φ.surjective k
      refine ⟨DirectSum.lof ℂ ι M i ((e i).symm w), ?_⟩
      simp only [E, DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      rfl

end Reindex

section Core

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  (H : C ⥤ D) [H.IsEquivalence]

/-- A chosen isomorphism between the representative of an image class and the image of the
representative. -/
def classIso (p : SimpleClass C) : (SimpleClass.map H p).out ≅ H.obj p.out :=
  (SimpleClass.nonempty_out_map_iso H p).some

/-- The representative of the image of a class. -/
abbrev imageOut (p : SimpleClass C) : D := (SimpleClass.map H p).out

variable [H.Monoidal]

/-- The image of a pairing of the representatives. -/
abbrev classPairing {p q : SimpleClass C} (c : q.out ⊗ p.out ⟶ 𝟙_ C) :
    imageOut H q ⊗ imageOut H p ⟶ 𝟙_ D :=
  pairImage H (f := SimpleClass.out) (g := imageOut H) (classIso H) c

variable [H.Additive] [H.Linear ℂ]

omit [Linear ℂ C] [Linear ℂ D] [H.Linear ℂ] in
/-- The image of a non-zero pairing is non-zero. -/
theorem classPairing_ne_zero {p q : SimpleClass C} {c : q.out ⊗ p.out ⟶ 𝟙_ C} (hc : c ≠ 0) :
    classPairing H c ≠ 0 := fun h => hc <| H.map_injective <| by
  rw [H.map_zero, ← cancel_epi (μ H q.out p.out), ← cancel_mono (η H),
    ← cancel_epi ((classIso H q).hom ⊗ₘ (classIso H p).hom)]
  simpa [pairImage] using h

omit [H.Additive] in
/-- The image of a multiple of a pairing. -/
theorem classPairing_smul {p q : SimpleClass C} (z : ℂ) (c : q.out ⊗ p.out ⟶ 𝟙_ C) :
    classPairing H (z • c) = z • classPairing H c := by
  simp [pairImage, Functor.map_smul]

/-- Morphisms from the unit to a word in `C` as those to the image word in `D`. -/
def wordEquiv (L : List (SimpleClass C)) :
    (𝟙_ C ⟶ tensorWord (L.map SimpleClass.out)) ≃ₗ[ℂ] (𝟙_ D ⟶ tensorWord (L.map (imageOut H))) :=
  (LinearEquiv.ofBijective (H.mapLinearMap ℂ) ⟨H.map_injective, H.map_surjective⟩).trans
    (Linear.homCongr ℂ (Functor.Monoidal.εIso H).symm
      (letterWordIso H (f := SimpleClass.out) (g := imageOut H) (classIso H) L))

/-- The image of a morphism to a word. -/
theorem wordEquiv_apply (L : List (SimpleClass C))
    (u : 𝟙_ C ⟶ tensorWord (L.map SimpleClass.out)) :
    wordEquiv H L u = ε H ≫ H.map u ≫ (letterWordIso H (classIso H) L).hom := by
  simp [wordEquiv, Linear.homCongr_apply]
  rfl

/-- Images of composites with morphisms of words. -/
theorem wordEquiv_comp {L L' : List (SimpleClass C)}
    (u : 𝟙_ C ⟶ tensorWord (L.map SimpleClass.out))
    {k : tensorWord (L.map SimpleClass.out) ⟶ tensorWord (L'.map SimpleClass.out)}
    {k' : tensorWord (L.map (imageOut H)) ⟶ tensorWord (L'.map (imageOut H))}
    (hk : H.map k ≫ (letterWordIso H (classIso H) L').hom =
      (letterWordIso H (classIso H) L).hom ≫ k') :
    wordEquiv H L' (u ≫ k) = wordEquiv H L u ≫ k' := by
  simp only [wordEquiv_apply, H.map_comp, Category.assoc, hk]

omit [Linear ℂ C] [Linear ℂ D] [H.Additive] [H.Linear ℂ] in
/-- The comparisons of products of equal words. -/
theorem letterWordIso_eqToHom {L L' : List (SimpleClass C)} (h : L = L') :
    H.map (eqToHom (congrArg tensorWord (congrArg (List.map SimpleClass.out) h))) ≫
        (letterWordIso H (g := imageOut H) (classIso H) L').hom =
      (letterWordIso H (classIso H) L).hom ≫
        eqToHom (congrArg tensorWord (congrArg (List.map (imageOut H)) h)) := by
  subst h
  simp

/-- Morphisms to a numbered word of representatives as those to the image word. -/
def ofFnEquiv {n : ℕ} (w : Fin n → SimpleClass C) :
    (𝟙_ C ⟶ tensorWord (List.ofFn fun k => (w k).out)) ≃ₗ[ℂ]
      (𝟙_ D ⟶ tensorWord (List.ofFn fun k => imageOut H (w k))) :=
  (Linear.homCongr ℂ (Iso.refl (𝟙_ C))
    (eqToIso (congrArg tensorWord
      (List.map_ofFn (f := w) (g := SimpleClass.out)).symm))).trans <|
    (wordEquiv H (List.ofFn w)).trans <| Linear.homCongr ℂ (Iso.refl (𝟙_ D))
      (eqToIso (congrArg tensorWord (List.map_ofFn (f := w) (g := imageOut H))))

/-- The map of numbered words is that of lists. -/
theorem ofFnEquiv_apply {n : ℕ} (w : Fin n → SimpleClass C) {L : List (SimpleClass C)}
    (hL : List.ofFn w = L)
    (h : L.map SimpleClass.out = List.ofFn fun k => (w k).out)
    (h' : L.map (imageOut H) = List.ofFn fun k => imageOut H (w k))
    (u : 𝟙_ C ⟶ tensorWord (L.map SimpleClass.out)) :
    ofFnEquiv H w (u ≫ eqToHom (congrArg tensorWord h)) =
      wordEquiv H L u ≫ eqToHom (congrArg tensorWord h') := by
  subst hL
  simp [ofFnEquiv, Linear.homCongr_apply]

/-- Images of composites with morphisms of numbered words. -/
theorem ofFnEquiv_comp {n m : ℕ} (w : Fin n → SimpleClass C) (w' : Fin m → SimpleClass C)
    {L L' : List (SimpleClass C)} (hL : List.ofFn w = L) (hL' : List.ofFn w' = L')
    (h₁ : (List.ofFn fun k => (w k).out) = L.map SimpleClass.out)
    (h₂ : L'.map SimpleClass.out = List.ofFn fun k => (w' k).out)
    (k₁ : (List.ofFn fun k => imageOut H (w k)) = L.map (imageOut H))
    (k₂ : L'.map (imageOut H) = List.ofFn fun k => imageOut H (w' k))
    {k : tensorWord (L.map SimpleClass.out) ⟶ tensorWord (L'.map SimpleClass.out)}
    {k' : tensorWord (L.map (imageOut H)) ⟶ tensorWord (L'.map (imageOut H))}
    (hk : H.map k ≫ (letterWordIso H (classIso H) L').hom =
      (letterWordIso H (classIso H) L).hom ≫ k')
    (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => (w k).out)) :
    ofFnEquiv H w' (u ≫ eqToHom (congrArg tensorWord h₁) ≫ k ≫ eqToHom (congrArg tensorWord h₂)) =
      ofFnEquiv H w u ≫ eqToHom (congrArg tensorWord k₁) ≫ k' ≫
        eqToHom (congrArg tensorWord k₂) := by
  subst hL hL'
  rw [← Category.assoc u, ← Category.assoc (u ≫ _), ofFnEquiv_apply H w' rfl h₂ k₂,
    wordEquiv_comp H _ hk]
  simp [ofFnEquiv, Linear.homCongr_apply]

omit [Linear ℂ C] [MonoidalCategory C] in
/-- Classes are their representatives in lists. -/
theorem out_injective : Function.Injective (SimpleClass.out : SimpleClass C → C) :=
  fun p q h => by rw [← SimpleClass.mk_out p, ← SimpleClass.mk_out q]; congr 1

/-- The image of two morphisms contracted along a pairing. -/
theorem wordEquiv_contract (A : List (SimpleClass C)) {p q : SimpleClass C}
    (c : q.out ⊗ p.out ⟶ 𝟙_ C) (B : List (SimpleClass C))
    (u : 𝟙_ C ⟶ tensorWord ((A ++ [q]).map SimpleClass.out))
    (v : 𝟙_ C ⟶ tensorWord ((p :: B).map SimpleClass.out)) :
    wordEquiv H (A ++ B) ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractLetters SimpleClass.out A c B) =
      (λ_ (𝟙_ D)).inv ≫ (wordEquiv H (A ++ [q]) u ⊗ₘ wordEquiv H (p :: B) v) ≫
        contractLetters (imageOut H) A (classPairing H c) B := by
  simp only [wordEquiv_apply, H.map_comp, Category.assoc]
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc, ← map_contractLetters,
    μ_natural_assoc, ← Functor.LaxMonoidal.left_unitality_inv]
  simp only [Category.assoc, MonoidalCategory.tensorHom_def', leftUnitor_inv_naturality_assoc]

/-- The contraction of letters is the contraction by a pairing. -/
theorem contractLetters_eq {α : Type*} {E : Type*} [Category E] [MonoidalCategory E] (f : α → E)
    (A : List α) {p q : α} (c : f q ⊗ f p ⟶ 𝟙_ E) (B : List α) :
    contractLetters f A c B =
      (eqToHom (congrArg tensorWord (List.map_append (f := f) (l₁ := A) (l₂ := [q]))) ⊗ₘ
        𝟙 (tensorWord (f p :: B.map f))) ≫ contractPair (A.map f) c (B.map f) ≫
          eqToHom (tensorWord_map_append f A B).symm := by
  induction A with
  | nil =>
    erw [Category.comp_id, id_tensorHom_id, Category.id_comp]
    rfl
  | cons x A ih =>
    show _ ≫ f x ◁ contractLetters f A c B = _
    rw [ih, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_eqToHom]
    simp only [tensorHom_id]
    erw [← associator_naturality_middle_assoc]
    simp only [whiskerLeft_eqToHom]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

end Core

section Laws

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D} {r : ℂ} (K : LabelCore θ' r)

/-- Actions of morphisms respect equalities of labels. -/
theorem LabelCore.map_congrLab {S T : ParametrizedSurface} (f : Morphism S T)
    {l l' : T.index → SimpleClass D} (h : l = l') (x : K.space S fun i => l (f.perm i)) :
    congrLab (K.space T) h (K.map f l x) =
      K.map f l' (congrLab (K.space S) (congrArg (fun l i => l (f.perm i)) h) x) := by
  subst h
  rfl

/-- Gluing maps respect equalities of labels. -/
theorem LabelCore.glue_congrLab {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    {l l' : T.index → SimpleClass D} (h : l = l') (p q : SimpleClass D)
    (c : q.out ⊗ p.out ⟶ 𝟙_ D) (x : K.space S (glueLab G p q l)) :
    congrLab (K.space T) h (K.glue G l p q c x) =
      K.glue G l' p q c (congrLab (K.space S) (congrArg (glueLab G p q) h) x) := by
  subst h
  rfl

/-- Disjoint unions respect equalities of the labels of the first part. -/
theorem LabelCore.unionIso_congrLab_left {S T X : ParametrizedSurface} (P : Union S T X)
    {l l' : S.index → SimpleClass D} (h : l = l') (m : T.index → SimpleClass D)
    (x : K.space X (unionLab P l m)) :
    TensorProduct.map (congrLab (K.space S) h).toLinearMap LinearMap.id (K.unionIso P l m x) =
      K.unionIso P l' m (congrLab (K.space X) (congrArg (unionLab P · m) h) x) := by
  subst h
  simp

/-- Disjoint unions respect equalities of the labels of the second part. -/
theorem LabelCore.unionIso_congrLab_right {S T X : ParametrizedSurface} (P : Union S T X)
    (l : S.index → SimpleClass D) {m m' : T.index → SimpleClass D} (h : m = m')
    (x : K.space X (unionLab P l m)) :
    TensorProduct.map LinearMap.id (congrLab (K.space T) h).toLinearMap (K.unionIso P l m x) =
      K.unionIso P l m' (congrLab (K.space X) (congrArg (unionLab P l) h) x) := by
  subst h
  simp

end Laws

section Braided

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {H : C ⥤ D} [H.IsEquivalence] [H.Braided] [H.Additive] [H.Linear ℂ]

omit [H.Additive] [H.Linear ℂ] [RightRigidCategory C] [RightRigidCategory D] [Linear ℂ C]
  [Linear ℂ D] in
/-- The image of two paired letters under a further letter. -/
theorem map_pairWord (x p q p' q' : SimpleClass C) (k : p.out ⊗ q.out ⟶ p'.out ⊗ q'.out)
    (k' : imageOut H p ⊗ imageOut H q ⟶ imageOut H p' ⊗ imageOut H q')
    (hk : ((classIso H p).hom ⊗ₘ (classIso H q).hom) ≫ μ H p.out q.out ≫ H.map k =
      k' ≫ ((classIso H p').hom ⊗ₘ (classIso H q').hom) ≫ μ H p'.out q'.out) :
    H.map (x.out ◁ (p.out ◁ (ρ_ q.out).hom ≫ k ≫ p'.out ◁ (ρ_ q'.out).inv)) ≫
        (letterWordIso H (f := SimpleClass.out) (classIso H) [x, p', q']).hom =
      (letterWordIso H (f := SimpleClass.out) (classIso H) [x, p, q]).hom ≫
        imageOut H x ◁ (imageOut H p ◁ (ρ_ (imageOut H q)).hom ≫ k' ≫
          imageOut H p' ◁ (ρ_ (imageOut H q')).inv) := by
  refine map_whiskerLeft_letter H (f := SimpleClass.out) (classIso H) x (L := [p, q])
    (L' := [p', q']) _ _ ?_
  have j : ∀ p q : SimpleClass C,
      δ H p.out (q.out ⊗ 𝟙_ C) ≫ ((classIso H p).inv ⊗ₘ
          (δ H q.out (𝟙_ C) ≫ ((classIso H q).inv ⊗ₘ η H))) =
        H.map (p.out ◁ (ρ_ q.out).hom) ≫ δ H p.out q.out ≫
          ((classIso H p).inv ⊗ₘ (classIso H q).inv) ≫
            imageOut H p ◁ (ρ_ (imageOut H q)).inv := by
    intro p q
    erw [← δ_natural_right_assoc, tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom]
    rw [Functor.Monoidal.map_rightUnitor]
    simp only [MonoidalCategory.tensorHom_def', Category.assoc]
    simp
  have hk' : H.map k ≫ δ H p'.out q'.out ≫ ((classIso H p').inv ⊗ₘ (classIso H q').inv) =
      δ H p.out q.out ≫ ((classIso H p).inv ⊗ₘ (classIso H q).inv) ≫ k' := by
    rw [← cancel_epi (μ H p.out q.out),
      ← cancel_epi ((classIso H p).hom ⊗ₘ (classIso H q).hom), reassoc_of% hk]
    simp
  show H.map (p.out ◁ (ρ_ q.out).hom ≫ k ≫ p'.out ◁ (ρ_ q'.out).inv) ≫
      δ H p'.out (q'.out ⊗ 𝟙_ C) ≫ ((classIso H p').inv ⊗ₘ
        (δ H q'.out (𝟙_ C) ≫ ((classIso H q').inv ⊗ₘ η H))) =
    (δ H p.out (q.out ⊗ 𝟙_ C) ≫ ((classIso H p).inv ⊗ₘ
        (δ H q.out (𝟙_ C) ≫ ((classIso H q).inv ⊗ₘ η H)))) ≫
      imageOut H p ◁ (ρ_ (imageOut H q)).hom ≫ k' ≫ imageOut H p' ◁ (ρ_ (imageOut H q')).inv
  rw [j, j]
  simp only [H.map_comp, Category.assoc]
  rw [← H.map_comp_assoc (p'.out ◁ (ρ_ q'.out).inv), ← MonoidalCategory.whiskerLeft_comp,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, H.map_id, Category.id_comp, reassoc_of% hk',
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

omit [Preadditive C] [Linear ℂ C] in
/-- The morphism of the S-move between words as one between pairs. -/
theorem sMoveWord_eq (θ : 𝟭 C ≅ 𝟭 C) (V P P' Q Q' : C) (d : (Pᘁ : C) ≅ P') (e : (Qᘁ : C) ≅ Q') :
    V ◁ P ◁ (d.inv ▷ 𝟙_ C) ≫ loopWord θ V P Q ≫ V ◁ Q ◁ (e.hom ▷ 𝟙_ C) =
      V ◁ (P ◁ (ρ_ P').hom ≫ (P ◁ d.inv ≫ loopMap θ P Q ≫ Q ◁ e.hom) ≫ Q ◁ (ρ_ Q').inv) := by
  show V ◁ P ◁ (d.inv ▷ 𝟙_ C) ≫ V ◁ (P ◁ (ρ_ Pᘁ).hom ≫ loopMap θ P Q ≫ Q ◁ (ρ_ Qᘁ).inv) ≫
    V ◁ Q ◁ (e.hom ▷ 𝟙_ C) = _
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
  congr 1
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, rightUnitor_naturality,
    MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp Q _ (_ ▷ _),
    ← rightUnitor_inv_naturality, MonoidalCategory.whiskerLeft_comp]

omit [Preadditive C] [Linear ℂ C] in
/-- Composites with the morphism of the S-move between words. -/
theorem sMoveWord_comp (θ : 𝟭 C ≅ 𝟭 C) {V P P' Q Q' X Z : C} (d : (Pᘁ : C) ≅ P')
    (e : (Qᘁ : C) ≅ Q') (u : X ⟶ V ⊗ P ⊗ P' ⊗ 𝟙_ C) (m : V ⊗ Q ⊗ Q' ⊗ 𝟙_ C ⟶ Z) :
    u ≫ V ◁ P ◁ (d.inv ▷ 𝟙_ C) ≫ loopWord θ V P Q ≫ V ◁ Q ◁ (e.hom ▷ 𝟙_ C) ≫ m =
      (u ≫ V ◁ (P ◁ (ρ_ P').hom ≫ (P ◁ d.inv ≫ loopMap θ P Q ≫ Q ◁ e.hom) ≫ Q ◁ (ρ_ Q').inv)) ≫
        m := by
  rw [← sMoveWord_eq θ V P P' Q Q' d e, Category.assoc]
  exact congrArg (u ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm)

/-- The morphism of the S-move between words with renamed last letters. -/
theorem sMoveWord_congr {E : Type*} [Category E] [MonoidalCategory E] [BraidedCategory E]
    [RightRigidCategory E] (θ : 𝟭 E ≅ 𝟭 E) {V P P' P'' Q Q' Q'' : E}
    {X Z : E} (hP : P' = P'') (hQ : Q' = Q'') (d : (Pᘁ : E) ≅ P') (e : (Qᘁ : E) ≅ Q')
    (d' : (Pᘁ : E) ≅ P'') (e' : (Qᘁ : E) ≅ Q'') (hd : d' = d ≪≫ eqToIso hP)
    (he : e' = e ≪≫ eqToIso hQ) (w : X ⟶ V ⊗ P ⊗ P' ⊗ 𝟙_ E)
    (m : V ⊗ Q ⊗ Q'' ⊗ 𝟙_ E ⟶ Z) :
    (w ≫ V ◁ P ◁ (eqToHom hP ▷ 𝟙_ E)) ≫ V ◁ P ◁ (d'.inv ▷ 𝟙_ E) ≫ loopWord θ V P Q ≫
        V ◁ Q ◁ (e'.hom ▷ 𝟙_ E) ≫ m =
      (w ≫ V ◁ (P ◁ (ρ_ P').hom ≫ (P ◁ d.inv ≫ loopMap θ P Q ≫ Q ◁ e.hom) ≫
        Q ◁ (ρ_ Q').inv)) ≫ V ◁ Q ◁ (eqToHom hQ ▷ 𝟙_ E) ≫ m := by
  subst hP hQ hd he
  show (w ≫ V ◁ P ◁ (𝟙 P' ▷ 𝟙_ E)) ≫ _ = _ ≫ V ◁ Q ◁ (𝟙 Q' ▷ 𝟙_ E) ≫ m
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp,
    eqToIso_refl, Iso.trans_refl]
  rw [← sMoveWord_eq, Category.assoc]
  exact congrArg (w ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm)

section Twist

variable {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

omit [Linear ℂ C] [RightRigidCategory C] [Linear ℂ D] [RightRigidCategory D] [H.Additive]
  [H.Linear ℂ] in
/-- The image of a pairing turned round. -/
theorem classPairing_turn (h : PreservesTwist H θ θ') {p q : SimpleClass C}
    (c : p.out ⊗ q.out ⟶ 𝟙_ C) :
    classPairing H (θ.hom.app q.out ▷ p.out ≫ (β_ q.out p.out).hom ≫ c) =
      θ'.hom.app (imageOut H q) ▷ imageOut H p ≫
        (β_ (imageOut H q) (imageOut H p)).hom ≫ classPairing H c := by
  simp only [classPairing, pairImage, H.map_comp, Category.assoc]
  rw [← μ_natural_left_assoc, h]
  erw [Functor.LaxBraided.braided_assoc, tensorHom_comp_whiskerRight_assoc,
    θ'.hom.naturality (classIso H q).hom]
  erw [← whiskerRight_comp_tensorHom_assoc, BraidedCategory.braiding_naturality_assoc]
  rfl

end Twist

open Classical in
/-- **Modular functors on simple labels go back along an equivalence.**  A linear braided
equivalence that preserves the twists carries a modular functor on simple labels of the target to
one of the source. -/
theorem nonempty_labelCore_of_equivalence {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (hH : PreservesTwist H θ θ') {r : ℂ} (K : LabelCore θ' r) : Nonempty (LabelCore θ r) := by
  let φ := SimpleClass.map H
  let φe : SimpleClass C ≃ SimpleClass D := Equiv.ofBijective φ (SimpleClass.map_bijective H)
  have split : ∀ {n : ℕ} {w : Fin n → SimpleClass C} {A B : List C} {V : C},
      (List.ofFn fun k => (w k).out) = A ++ V :: B →
        ∃ A₀ V₀ B₀, List.ofFn w = A₀ ++ V₀ :: B₀ ∧ A₀.map SimpleClass.out = A ∧
          SimpleClass.out V₀ = V ∧ B₀.map SimpleClass.out = B := by
    intro n w A B V h
    obtain ⟨A₀, R, hR, hA, hR'⟩ := List.map_eq_append_iff.1
      ((List.map_ofFn (f := w) (g := SimpleClass.out)).trans h)
    obtain ⟨V₀, B₀, rfl, hV, hB⟩ := List.map_eq_cons_iff.1 hR'
    exact ⟨A₀, V₀, B₀, hR, hA, hV, hB⟩
  have same : ∀ {n : ℕ} {w : Fin n → SimpleClass C} {L : List (SimpleClass C)},
      (List.ofFn fun k => (w k).out) = L.map SimpleClass.out → List.ofFn w = L := fun h =>
    List.map_injective_iff.2 out_injective
      ((List.map_ofFn (g := SimpleClass.out)).trans h)
  have img : ∀ {n : ℕ} {w : Fin n → SimpleClass C} {L : List (SimpleClass C)}, List.ofFn w = L →
      (List.ofFn fun k => imageOut H (w k)) = L.map (imageOut H) := fun h =>
    h ▸ (List.map_ofFn (g := imageOut H)).symm
  refine ⟨{
    space := fun S l => K.space S (φ ∘ l)
    map := fun f l => K.map f (φ ∘ l)
    map_id := fun S l x => K.map_id S (φ ∘ l) x
    map_comp := fun g f l x => K.map_comp g f (φ ∘ l) x
    map_addWeight := fun f l x =>
      gaussSum_map ℂ H hH (-1) ▸ K.map_addWeight f (φ ∘ l) x
    emptyIso := fun E _ l => K.emptyIso E (φ ∘ l)
    emptyIso_map := fun f hf l x => K.emptyIso_map f hf (φ ∘ l) x
    unionIso := fun {S T X} P l m =>
      (congrLab (K.space X) (map_unionLab φ P l m)).trans (K.unionIso P (φ ∘ l) (φ ∘ m))
    unionIso_map := ?_, unionIso_assoc := ?_, unionIso_comm := ?_, unionIso_empty := ?_
    glue := fun {S T a b} G l p q c =>
      (K.glue G (φ ∘ l) (φ p) (φ q) (classPairing H c)).comp
        (congrLab (K.space S) (map_glueLab φ G p q l)).toLinearMap
    glue_smul := ?_, glue_bijective := ?_, glue_map := ?_, glue_swap := ?_, glue_comm := ?_
    glue_union := ?_
    sphereIso := fun P l =>
      (K.sphereIso P (φ ∘ l)).trans (ofFnEquiv H fun k => l (P.order k)).symm
    sphereIso_map := ?_, twist := ?_, braiding := ?_, fusion := ?_, sMove := ?_ }⟩
  · intro S T X S' T' X' P P' f g k hf hg hk h1 h2 h3 h4 h5 h6 l m hl x
    simp only [LinearEquiv.trans_apply, congrLab_comp]
    rw [K.map_congrLab, congrLab_trans]
    exact (congrArg (fun y => K.unionIso P' _ _ (K.map k _ y))
      (congrLab_trans _ _ _ x).symm).trans
      (K.unionIso_map P P' f g k hf hg hk h1 h2 h3 h4 h5 h6 (φ ∘ l) (φ ∘ m)
        ((map_unionLab φ P _ _).symm.trans ((congrArg (φ ∘ ·) hl).trans
          (funext fun i => congrFun (map_unionLab φ P' l m) (k.perm i)))) _)
  · intro A B E X Y Z PX PXD PY PAY h1 h2 l m n hl x
    have hd : ∀ {V V' W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
        [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] (e : V ≃ₗ[ℂ] V')
        (e' : V' ≃ₗ[ℂ] W') (z : V ⊗[ℂ] W),
        TensorProduct.map (e.trans e').toLinearMap LinearMap.id z =
          TensorProduct.map e'.toLinearMap LinearMap.id
            (TensorProduct.map e.toLinearMap LinearMap.id z) := by
      intro V V' W W' _ _ _ _ _ _ _ _ e e' z
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      rfl
    have hd' : ∀ {V V' W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
        [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] (e : V ≃ₗ[ℂ] V')
        (e' : V' ≃ₗ[ℂ] W') (z : W ⊗[ℂ] V),
        TensorProduct.map LinearMap.id (e.trans e').toLinearMap z =
          TensorProduct.map LinearMap.id e'.toLinearMap
            (TensorProduct.map LinearMap.id e.toLinearMap z) := by
      intro V V' W W' _ _ _ _ _ _ _ _ e e' z
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      rfl
    simp only [LinearEquiv.trans_apply, congrLab_comp]
    rw [hd, hd', K.unionIso_congrLab_left, K.unionIso_congrLab_right, congrLab_trans,
      congrLab_trans, congrLab_trans]
    refine (K.unionIso_assoc PX PXD PY PAY h1 h2 (φ ∘ l) (φ ∘ m) (φ ∘ n)
      (by rw [← map_unionLab, ← map_unionLab, ← map_unionLab, ← map_unionLab]
          exact congrArg (φ ∘ ·) hl) _).trans ?_
    rw [congrLab_trans]
  · intro S T X P P' h1 h2 l m hl x
    simp only [LinearEquiv.trans_apply, congrLab_comp, congrLab_trans]
    rw [← K.unionIso_comm P P' h1 h2 (φ ∘ l) (φ ∘ m)
      (by rw [← map_unionLab, ← map_unionLab]; exact congrArg (φ ∘ ·) hl), congrLab_trans]
  · intro S E _ P h1 h2 l m hl x
    simp only [LinearEquiv.trans_apply, congrLab_comp, congrLab_trans]
    exact K.unionIso_empty P h1 h2 (φ ∘ l) (φ ∘ m) _ x
  · intro S T a b G l p q z c
    rw [classPairing_smul, K.glue_smul]
    rfl
  · intro S T a b G l σ c hc
    let σ' : SimpleClass D → SimpleClass D := fun p => φ (σ (φe.symm p))
    have e : ∀ p, φ (φe.symm p) = p := φe.apply_symm_apply
    let c' : ∀ p, (σ' p).out ⊗ p.out ⟶ 𝟙_ D := fun p =>
      (σ' p).out ◁ eqToHom (congrArg SimpleClass.out (e p).symm) ≫ classPairing H (c (φe.symm p))
    have hσ : ∀ i, σ' (φ i) = φ (σ i) := fun i =>
      congrArg (fun j => φ (σ j)) (φe.symm_apply_apply i)
    have hc' : ∀ i, c' (φ i) = eqToHom (congrArg SimpleClass.out (hσ i)) ▷ (φ i).out ≫
        classPairing H (c i) := by
      intro i
      have key : ∀ j (hj : j = i), (φ (σ j)).out ◁
          eqToHom (congrArg (fun j => (φ j).out) hj.symm) ≫ classPairing H (c j) =
            eqToHom (congrArg (fun j => (φ (σ j)).out) hj) ▷ (φ i).out ≫
              classPairing H (c i) := by
        rintro j rfl
        simp
      exact key _ (φe.symm_apply_apply i)
    have congr' : ∀ (i : SimpleClass C) (q' : SimpleClass D) (hq : q' = φ (σ i))
        (x : K.space S (φ ∘ glueLab G i (σ i) l)),
        K.glue G (φ ∘ l) (φ i) (φ (σ i)) (classPairing H (c i))
            (congrLab (K.space S) (map_glueLab φ G i (σ i) l) x) =
          K.glue G (φ ∘ l) (φ i) q'
            (eqToHom (congrArg SimpleClass.out hq) ▷ (φ i).out ≫ classPairing H (c i))
            (congrLab (K.space S)
              ((map_glueLab φ G i (σ i) l).trans (congrArg (glueLab G (φ i) · (φ ∘ l)) hq.symm))
              x) := by
      rintro i q' rfl x
      simp
    refine bijective_toModule_of_reindex φe
      (fun i => congrLab (K.space S) ((map_glueLab φ G i (σ i) l).trans
        (congrArg (glueLab G (φ i) · (φ ∘ l)) (hσ i).symm)))
      (fun p => K.glue G (φ ∘ l) p (σ' p) (c' p)) _ (fun i x => ?_)
      (K.glue_bijective G (φ ∘ l) σ' c' fun p => ?_)
    · show _ = K.glue G (φ ∘ l) (φ i) (σ' (φ i)) (c' (φ i)) _
      rw [hc']
      exact congr' i _ (hσ i) x
    · intro h
      apply classPairing_ne_zero H (hc (φe.symm p))
      have := congrArg ((σ' p).out ◁ eqToHom (congrArg SimpleClass.out (e p)) ≫ ·) h
      simpa [c'] using this
  · intro S T S' T' a b a' b' G G' f g hf hg h1 h2 h3 h4 h5 h6 h7 l p q c hl x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, congrLab_comp]
    rw [K.map_congrLab, congrLab_trans]
    refine (K.glue_map G G' f g hf hg h1 h2 h3 h4 h5 h6 h7 (φ ∘ l) (φ p) (φ q) _
      ((map_glueLab φ G p q _).symm.trans ((congrArg (φ ∘ ·) hl).trans
        (funext fun i => congrFun (map_glueLab φ G' p q l) (f.perm i)))) _).trans ?_
    rw [congrLab_trans]
  · intro S T a b G G' h1 h2 l p q c hl x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, congrLab_comp, congrLab_trans]
    rw [classPairing_turn hH, ← K.glue_swap G G' h1 h2 (φ ∘ l) (φ p) (φ q) _
      ((map_glueLab φ G p q l).symm.trans ((congrArg (φ ∘ ·) hl).trans
        (map_glueLab φ G' q p l))), congrLab_trans]
  · intro S S₁ S₂ T a b c d c₁ d₁ a₂ b₂ G₁ G₁₂ G₂ G₂₁ h1 h2 h3 h4 h5 h6 l p q p' q' e e' hl x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, congrLab_comp]
    rw [K.glue_congrLab, K.glue_congrLab, congrLab_trans, congrLab_trans, congrLab_trans]
    refine (K.glue_comm G₁ G₁₂ G₂ G₂₁ h1 h2 h3 h4 h5 h6 (φ ∘ l) _ _ _ _ _ _
      (by rw [← map_glueLab, ← map_glueLab, ← map_glueLab, ← map_glueLab]
          exact congrArg (φ ∘ ·) hl) _).trans ?_
    rw [congrLab_trans]
  · intro S S' T X X' a b G P P' G' h1 h2 l m p q c hl x
    have hd : ∀ {V V' W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
        [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] (e : V →ₗ[ℂ] V')
        (e' : V' →ₗ[ℂ] W') (z : V ⊗[ℂ] W),
        TensorProduct.map (e'.comp e) LinearMap.id z =
          TensorProduct.map e' LinearMap.id (TensorProduct.map e LinearMap.id z) := by
      intro V V' W W' _ _ _ _ _ _ _ _ e e' z
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, congrLab_comp]
    rw [hd, K.unionIso_congrLab_left, K.glue_congrLab, congrLab_trans, congrLab_trans,
      congrLab_trans]
    refine (K.glue_union G P P' G' h1 h2 (φ ∘ l) (φ ∘ m) (φ p) (φ q) _
      (by rw [← map_unionLab, ← map_glueLab, ← map_glueLab, ← map_unionLab]
          exact congrArg (φ ∘ ·) hl) _).trans ?_
    rw [congrLab_trans]
  · intro S S' n P P' f h h1 h2 h3 h4 l hl x
    apply (ofFnEquiv H fun k => l (P'.order k)).injective
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply]
    have hL : (List.ofFn fun k => l (f.perm (P.order k))) = List.ofFn fun k => l (P'.order k) := by
      simp only [h4]
    refine (K.sphereIso_map P P' f h h1 h2 h3 h4 (φ ∘ l)
      (congrArg List.ofFn (funext fun k => by rw [Function.comp_apply, h4 k]; rfl)) x).trans ?_
    conv_rhs =>
      rw [show eqToHom (congrArg tensorWord hl) =
          eqToHom (congrArg tensorWord (List.map_ofFn (g := SimpleClass.out)
            (f := fun k => l (f.perm (P.order k)))).symm) ≫
          eqToHom (congrArg tensorWord (congrArg (List.map SimpleClass.out) hL)) ≫
          eqToHom (congrArg tensorWord (List.map_ofFn (g := SimpleClass.out))) by simp]
    rw [ofFnEquiv_comp H (fun k => l (f.perm (P.order k))) _ rfl rfl
      (List.map_ofFn (g := SimpleClass.out)).symm (List.map_ofFn (g := SimpleClass.out))
      (img rfl) (img rfl).symm
      (k' := eqToHom (congrArg tensorWord (congrArg (List.map (imageOut H)) hL)))
      (letterWordIso_eqToHom H hL), LinearEquiv.apply_symm_apply]
    simp
    rfl
  · intro S n P A V B f h h1 h2 h3 l hs ht x
    obtain ⟨A₀, V₀, B₀, hL, rfl, rfl, rfl⟩ := split hs
    have hL' : List.ofFn (fun k => l (P.order k)) = A₀ ++ V₀ :: B₀ :=
      same (ht.symm.trans
        (List.map_append (f := SimpleClass.out) (l₁ := A₀) (l₂ := V₀ :: B₀)).symm)
    apply (ofFnEquiv H fun k => l (P.order k)).injective
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply]
    refine (K.twist P (A₀.map (imageOut H)) (imageOut H V₀) (B₀.map (imageOut H)) f h h1 h2
      (by simpa using h3) (φ ∘ l) ((img hL).trans List.map_append)
      ((List.map_append).symm.trans (img hL').symm) x).trans ?_
    conv_rhs =>
      rw [show eqToHom (congrArg tensorWord hs) ≫
            twistAt θ (A₀.map SimpleClass.out) V₀.out (B₀.map SimpleClass.out) ≫
              eqToHom (congrArg tensorWord ht) =
          eqToHom (congrArg tensorWord (hs.trans
              (List.map_append (f := SimpleClass.out) (l₁ := A₀) (l₂ := V₀ :: B₀)).symm)) ≫
            twistLetters SimpleClass.out θ A₀ V₀ B₀ ≫
              eqToHom (congrArg tensorWord (List.map_append.trans ht)) by simp [twistLetters_eq]]
    rw [ofFnEquiv_comp H _ _ hL hL'
      (hs.trans (List.map_append (f := SimpleClass.out) (l₁ := A₀) (l₂ := V₀ :: B₀)).symm)
      (List.map_append.trans ht) (img hL) (img hL').symm
      (map_twistLetters H (classIso H) hH A₀ V₀ B₀), LinearEquiv.apply_symm_apply]
    simp [twistLetters_eq]
    rfl
  · intro S T n P Q A V W B f h h1 h2 h3 l hs ht x
    obtain ⟨A₀, V₀, R, hL, rfl, rfl, hR⟩ := split hs
    obtain ⟨W₀, B₀, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hR
    have hL' : List.ofFn (fun k => l (Q.order k)) = A₀ ++ W₀ :: V₀ :: B₀ :=
      same (ht.symm.trans
        (List.map_append (f := SimpleClass.out) (l₁ := A₀) (l₂ := W₀ :: V₀ :: B₀)).symm)
    apply (ofFnEquiv H fun k => l (Q.order k)).injective
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply]
    refine (K.braiding P Q (A₀.map (imageOut H)) (imageOut H V₀) (imageOut H W₀)
      (B₀.map (imageOut H)) f h h1 h2 (by simpa using h3) (φ ∘ l) ((img hL).trans List.map_append)
      ((List.map_append).symm.trans (img hL').symm) x).trans ?_
    conv_rhs =>
      rw [show eqToHom (congrArg tensorWord hs) ≫
            braidAt (A₀.map SimpleClass.out) V₀.out W₀.out (B₀.map SimpleClass.out) ≫
              eqToHom (congrArg tensorWord ht) =
          eqToHom (congrArg tensorWord (hs.trans
              (List.map_append (f := SimpleClass.out) (l₁ := A₀) (l₂ := V₀ :: W₀ :: B₀)).symm)) ≫
            braidLetters SimpleClass.out A₀ V₀ W₀ B₀ ≫
              eqToHom (congrArg tensorWord (List.map_append.trans ht)) by simp [braidLetters_eq]]
    rw [ofFnEquiv_comp H _ _ hL hL'
      (hs.trans (List.map_append (f := SimpleClass.out) (l₁ := A₀) (l₂ := V₀ :: W₀ :: B₀)).symm)
      (List.map_append.trans ht) (img hL) (img hL').symm
      (map_braidLetters H (classIso H) A₀ V₀ W₀ B₀), LinearEquiv.apply_symm_apply]
    simp [braidLetters_eq]
    rfl
  · intro S S' X T n m P P' U G Q h1 h2 h3 h4 l lS lS' p q c A B hl hS hS' hT u v
    obtain ⟨A₀, q', B', hA, rfl, hq, hB'⟩ := split (hS.symm : (List.ofFn fun k =>
      (lS (P.order k)).out) = A ++ q.out :: [])
    obtain rfl := out_injective hq
    obtain rfl := List.map_eq_nil_iff.1 hB'
    obtain ⟨p', B₀, hB, hp, rfl⟩ : ∃ p' B₀, List.ofFn (fun k => lS' (P'.order k)) = p' :: B₀ ∧
        SimpleClass.out p' = p.out ∧ B₀.map SimpleClass.out = B :=
      List.map_eq_cons_iff.1
        ((List.map_ofFn (g := SimpleClass.out) (f := fun k => lS' (P'.order k))).trans hS'.symm)
    obtain rfl := out_injective hp
    have eA : (A₀ ++ [q']).map SimpleClass.out = A₀.map SimpleClass.out ++ [q'.out] :=
      List.map_append
    have eT : List.ofFn (fun k => l (Q.order k)) = A₀ ++ B₀ :=
      same (hT.symm.trans (List.map_append (f := SimpleClass.out)).symm)
    let u' : 𝟙_ C ⟶ tensorWord ((A₀ ++ [q']).map SimpleClass.out) :=
      u ≫ eqToHom (congrArg tensorWord eA.symm)
    let v' : 𝟙_ C ⟶ tensorWord ((p' :: B₀).map SimpleClass.out) := v
    let ug : 𝟙_ D ⟶ tensorWord (A₀.map (imageOut H) ++ [imageOut H q']) :=
      wordEquiv H (A₀ ++ [q']) u' ≫ eqToHom (congrArg tensorWord List.map_append)
    have hu : ofFnEquiv H (fun k => lS (P.order k)) (u ≫ eqToHom (congrArg tensorWord hS)) =
        ug ≫ eqToHom (congrArg tensorWord (List.map_append.symm.trans (img hA).symm)) := by
      rw [show u ≫ eqToHom (congrArg tensorWord hS) =
        u' ≫ eqToHom (congrArg tensorWord (eA.trans hS)) by simp [u'],
        ofFnEquiv_apply H _ hA (eA.trans hS) (img hA).symm u']
      simp [ug]
    have hv : ofFnEquiv H (fun k => lS' (P'.order k)) (v ≫ eqToHom (congrArg tensorWord hS')) =
        wordEquiv H (p' :: B₀) v' ≫ eqToHom (congrArg tensorWord (img hB).symm) :=
      ofFnEquiv_apply H _ hB hS' (img hB).symm v'
    apply (ofFnEquiv H fun k => l (Q.order k)).injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, congrLab_comp, congrLab_trans, LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_symm, congrLab_symm]
    rw [hu, hv]
    refine (K.fusion P P' U G Q h1 h2 h3 h4 (φ ∘ l) (φ ∘ lS) (φ ∘ lS') (φ p') (φ q')
      (classPairing H c) (A₀.map (imageOut H)) (B₀.map (imageOut H))
      (by rw [← map_unionLab, ← map_glueLab]; exact congrArg (φ ∘ ·) hl)
      (List.map_append.symm.trans (img hA).symm) (img hB).symm
      (List.map_append.symm.trans (img eT).symm) ug (wordEquiv H (p' :: B₀) v')).trans ?_
    have hc : (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫
        contractPair (A₀.map SimpleClass.out) c (B₀.map SimpleClass.out) =
          ((λ_ (𝟙_ C)).inv ≫ (u' ⊗ₘ v') ≫ contractLetters SimpleClass.out A₀ c B₀) ≫
            eqToHom (congrArg tensorWord List.map_append) := by
      rw [contractLetters_eq]
      simp only [u', v', Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      erw [tensorHom_comp_tensorHom_assoc]
      simp
      erw [Category.comp_id]
    rw [reassoc_of% hc]
    simp only [eqToHom_trans]
    rw [← Category.assoc (u' ⊗ₘ v'), ← Category.assoc (λ_ (𝟙_ C)).inv,
      ofFnEquiv_apply H _ eT (List.map_append.trans hT) (img eT).symm, wordEquiv_contract,
      contractLetters_eq]
    simp only [ug, Category.assoc, eqToHom_trans]
    erw [tensorHom_comp_tensorHom_assoc]
    simp
    erw [Category.comp_id]
  · intro S T P G ta tb h1 h2 f h3 h4 σ d _ l V p hs ht u
    let _ : Fintype (SimpleClass D) := Fintype.ofEquiv _ φe
    choose b hbε hbη using fun i => exists_dual_iso H (classIso H i)
    let σ' : SimpleClass D → SimpleClass D := fun p => φ (σ (φe.symm p))
    let dD : ∀ i, ((imageOut H i)ᘁ : D) ≅ imageOut H (σ i) := fun i =>
      b i ≪≫ H.mapIso (d i) ≪≫ (classIso H (σ i)).symm
    let d' : ∀ p : SimpleClass D, (p.out)ᘁ ≅ (σ' p).out := fun p =>
      eqToIso (congrArg (fun x : SimpleClass D => ((x.out)ᘁ : D)) (φe.apply_symm_apply p).symm) ≪≫
        dD (φe.symm p)
    have hσ : ∀ i, σ' (φ i) = φ (σ i) := fun i =>
      congrArg (fun j => φ (σ j)) (φe.symm_apply_apply i)
    have hd : ∀ i, d' (φ i) = dD i ≪≫ eqToIso (congrArg SimpleClass.out (hσ i).symm) := by
      intro i
      have key : ∀ j (hj : j = i),
          eqToIso (congrArg (fun j => (((φ j).out)ᘁ : D)) hj.symm) ≪≫ dD j =
            dD i ≪≫ eqToIso (congrArg (fun j => (φ (σ j)).out) hj.symm) := by
        rintro j rfl
        simp
      exact key _ (φe.symm_apply_apply i)
    have hpair : ∀ i, classPairing H ((d i).inv ▷ i.out ≫ ε_ i.out (i.out)ᘁ) =
        (dD i).inv ▷ imageOut H i ≫ ε_ (imageOut H i) (imageOut H i)ᘁ := by
      intro i
      rw [← hbε i]
      simp only [dD, pairImage, H.map_comp, Category.assoc, Iso.trans_inv, Iso.symm_inv,
        Functor.mapIso_inv]
      rw [← μ_natural_left_assoc, tensorHom_comp_whiskerRight_assoc,
        whiskerRight_comp_tensorHom_assoc]
      simp
    have term : ∀ (L : T.index → SimpleClass C) (i : SimpleClass C) (q' : SimpleClass D)
        (hq : q' = φ (σ i)) (e : q'.out ⊗ (φ i).out ⟶ 𝟙_ D)
        (_ : e = eqToHom (congrArg SimpleClass.out hq) ▷ (φ i).out ≫
          classPairing H ((d i).inv ▷ i.out ≫ ε_ i.out (i.out)ᘁ))
        (hw : [V.out, i.out, (σ i).out] =
          List.ofFn fun k => (glueLab G i (σ i) L (P.order k)).out)
        (hw' : [(φ V).out, (φ i).out, q'.out] =
          List.ofFn fun k => (glueLab G (φ i) q' (φ ∘ L) (P.order k)).out)
        (z : 𝟙_ C ⟶ tensorWord [V.out, i.out, (σ i).out]),
        K.glue G (φ ∘ L) (φ i) (φ (σ i))
            (classPairing H ((d i).inv ▷ i.out ≫ ε_ i.out (i.out)ᘁ))
            (congrLab (K.space S) (map_glueLab φ G i (σ i) L)
              (((K.sphereIso P _).trans (ofFnEquiv H fun k =>
                glueLab G i (σ i) L (P.order k)).symm).symm
                (z ≫ eqToHom (congrArg tensorWord hw)))) =
          K.glue G (φ ∘ L) (φ i) q' e ((K.sphereIso P _).symm
            (wordEquiv H [V, i, σ i] z ≫ (φ V).out ◁ (φ i).out ◁
              (eqToHom (congrArg SimpleClass.out hq.symm) ▷ 𝟙_ D) ≫
                eqToHom (congrArg tensorWord hw'))) := by
      rintro L i q' rfl e rfl hw hw' z
      have hg : ∀ {a a' : S.index → SimpleClass D} (h : a = a')
          (y : 𝟙_ D ⟶ tensorWord (List.ofFn fun k => (a (P.order k)).out)),
          congrLab (K.space S) h ((K.sphereIso P a).symm y) = (K.sphereIso P a').symm
            (y ≫ eqToHom (congrArg tensorWord (congrArg (fun a : S.index → SimpleClass D =>
              List.ofFn fun k => (a (P.order k)).out) h))) := by
        rintro a a' rfl y
        simp
      rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
        ofFnEquiv_apply H (L := [V, i, σ i]) _ (same (L := [V, i, σ i]) hw.symm) hw
          (img (same (L := [V, i, σ i]) hw.symm)).symm z, hg]
      simp
      erw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rfl
    have ht' : ∀ q : SimpleClass D, [(φ V).out, q.out, (σ' q).out] =
        List.ofFn fun k => (glueLab G q (σ' q) (φ ∘ l) (P.order k)).out := by
      intro q
      obtain ⟨i, rfl⟩ := φe.surjective q
      show [(φ V).out, (φ i).out, (σ' (φ i)).out] =
        List.ofFn fun k => (glueLab G (φ i) (σ' (φ i)) (φ ∘ l) (P.order k)).out
      rw [hσ, ← map_glueLab]
      exact (img (same (L := [V, i, σ i]) (ht i).symm)).symm
    have hs' : [(φ V).out, (φ p).out, (σ' (φ p)).out] = List.ofFn fun k =>
        (glueLab G (φ p) (σ' (φ p)) (fun c => (φ ∘ l) (f.perm c)) (P.order k)).out := by
      rw [hσ, ← show φ ∘ glueLab G p (σ p) (fun c => l (f.perm c)) =
        glueLab G (φ p) (φ (σ p)) (fun c => (φ ∘ l) (f.perm c)) from map_glueLab φ G p (σ p) _]
      exact (img (same (L := [V, p, σ p]) hs.symm)).symm
    have he : ∀ i, (d' (φ i)).inv ▷ (φ i).out ≫ ε_ (φ i).out ((φ i).out)ᘁ =
        eqToHom (congrArg SimpleClass.out (hσ i)) ▷ (φ i).out ≫
          classPairing H ((d i).inv ▷ i.out ≫ ε_ i.out (i.out)ᘁ) := fun i => by
      rw [hpair, hd]
      simp
      rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [term (fun c => l (f.perm c)) p _ (hσ p) _ (he p) hs hs' u]
    refine (congrArg (fun z => K.map f (φ ∘ l) (K.glue G _ (φ p) (σ' (φ p)) _
      ((K.sphereIso P _).symm z))) (Category.assoc _ _ _).symm).trans ?_
    refine (K.sMove P G ta tb h1 h2 f h3 h4 σ' d' (φ ∘ l) (φ V) (φ p) hs' ht'
      (wordEquiv H [V, p, σ p] u ≫ (φ V).out ◁ (φ p).out ◁
        (eqToHom (congrArg SimpleClass.out (hσ p).symm) ▷ 𝟙_ D))).trans ?_
    refine (Fintype.sum_equiv φe _ _ fun i => ?_).symm
    let k : tensorWord ([V, p, σ p].map SimpleClass.out) ⟶
        tensorWord ([V, i, σ i].map SimpleClass.out) :=
      V.out ◁ (p.out ◁ (ρ_ (σ p).out).hom ≫
        (p.out ◁ (d p).inv ≫ loopMap θ p.out i.out ≫ i.out ◁ (d i).hom) ≫
          i.out ◁ (ρ_ (σ i).out).inv)
    rw [show (ribbonScalarDim ℂ θ i.out / r) • (u ≫ V.out ◁ p.out ◁ ((d p).inv ▷ 𝟙_ C) ≫
          loopWord θ V.out p.out i.out ≫ V.out ◁ i.out ◁ ((d i).hom ▷ 𝟙_ C) ≫
            eqToHom (congrArg tensorWord (ht i))) =
        ((ribbonScalarDim ℂ θ i.out / r) • (u ≫ k)) ≫ eqToHom (congrArg tensorWord (ht i)) by
      rw [Linear.smul_comp]
      exact congrArg ((ribbonScalarDim ℂ θ i.out / r) • ·) (sMoveWord_comp θ (d p) (d i) u _)]
    rw [term l i _ (hσ i) _ (he i) (ht i) (ht' (φ i))]
    have hk : ((classIso H p).hom ⊗ₘ (classIso H (σ p)).hom) ≫ μ H p.out (σ p).out ≫
        H.map (p.out ◁ (d p).inv ≫ loopMap θ p.out i.out ≫ i.out ◁ (d i).hom) =
        (imageOut H p ◁ (dD p).inv ≫ loopMap θ' (imageOut H p) (imageOut H i) ≫
          imageOut H i ◁ (dD i).hom) ≫
        ((classIso H i).hom ⊗ₘ (classIso H (σ i)).hom) ≫ μ H i.out (σ i).out := by
      have hl : ((classIso H p).hom ⊗ₘ (b p).hom) ≫ μ H p.out (p.out)ᘁ ≫
          H.map (loopMap θ p.out i.out) = loopMap θ' (imageOut H p) (imageOut H i) ≫
            ((classIso H i).hom ⊗ₘ (b i).hom) ≫ μ H i.out (i.out)ᘁ :=
        map_loopMap H hH _ _ _ _ (hbε p) (hbη i)
      simp only [H.map_comp, Category.assoc]
      rw [← μ_natural_right_assoc, tensorHom_comp_whiskerLeft_assoc,
        show (classIso H (σ p)).hom ≫ H.map (d p).inv = (dD p).inv ≫ (b p).hom by simp [dD],
        ← whiskerLeft_comp_tensorHom_assoc, reassoc_of% hl, whiskerLeft_comp_tensorHom_assoc,
        show (dD i).hom ≫ (classIso H (σ i)).hom = (b i).hom ≫ H.map (d i).hom by simp [dD],
        ← tensorHom_comp_whiskerLeft_assoc, μ_natural_right]
    let k' : tensorWord ([V, p, σ p].map (imageOut H)) ⟶
        tensorWord ([V, i, σ i].map (imageOut H)) :=
      imageOut H V ◁ (imageOut H p ◁ (ρ_ (imageOut H (σ p))).hom ≫
        (imageOut H p ◁ (dD p).inv ≫ loopMap θ' (imageOut H p) (imageOut H i) ≫
          imageOut H i ◁ (dD i).hom) ≫ imageOut H i ◁ (ρ_ (imageOut H (σ i))).inv)
    have hw : wordEquiv H [V, i, σ i] (u ≫ k) = wordEquiv H [V, p, σ p] u ≫ k' :=
      wordEquiv_comp H (L := [V, p, σ p]) (L' := [V, i, σ i]) u
        (map_pairWord V p (σ p) i (σ i) _ _ hk)
    rw [map_smul, hw]
    refine congrArg (fun z => K.glue G (φ ∘ l) (φ i) (σ' (φ i)) _ ((K.sphereIso P _).symm z)) ?_
    show _ = (ribbonScalarDim ℂ θ' (φ i).out / r) • _
    rw [ribbonScalarDim_out_map ℂ H hH i]
    refine (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (_ • ·) ?_)
    exact (sMoveWord_congr θ' (congrArg SimpleClass.out (hσ p).symm)
      (congrArg SimpleClass.out (hσ i).symm) (dD p) (dD i) (d' (φ p)) (d' (φ i))
      (hd p) (hd i) (wordEquiv H [V, p, σ p] u) _).symm

end Braided

end BordismPresentation.ModularFunctor

end
