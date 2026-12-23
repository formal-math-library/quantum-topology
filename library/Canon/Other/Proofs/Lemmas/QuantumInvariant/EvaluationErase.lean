import Canon.Other.Proofs.Lemmas.Category.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso

/-!
# Erasing a colour that stands for the unit

Where a colour stands for an object isomorphic to the unit, the morphism of a diagram is that of
the diagram with the strands of this colour erased, read through the isomorphisms that drop the
unit factors from the lines of ends.

## Main definitions

* `Canon.SlicedTangle.Erasure`: a line of ends and what is left of it without a colour.
* `Canon.SlicedTangle.eraseSlice`: a slice without a colour, unless that colour takes part in
  its elementary tangle.

## Main results

* `Canon.SlicedTangle.evalPath_erase`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace SlicedTangle

open RibbonCategory

variable {κ : Type w} (δ : κ)

/-- A line of ends and the line left of it when the ends of a colour are dropped. -/
inductive Erasure : List (TangleEnd κ) → List (TangleEnd κ) → Type w
  /-- Nothing is left of nothing. -/
  | nil : Erasure [] []
  /-- An end of the colour is dropped. -/
  | drop {a : TangleEnd κ} {s s' : List (TangleEnd κ)} (h : a.1 = δ) (e : Erasure s s') :
      Erasure (a :: s) s'
  /-- An end of another colour stays. -/
  | keep {a : TangleEnd κ} {s s' : List (TangleEnd κ)} (h : a.1 ≠ δ) (e : Erasure s s') :
      Erasure (a :: s) (a :: s')

open scoped Classical in
/-- The line without the ends of the colour. -/
def eraseEnds (s : List (TangleEnd κ)) : List (TangleEnd κ) :=
  s.filter fun a => a.1 ≠ δ

namespace Erasure

variable {δ}

/-- Every line has an erasure. -/
def canonical : ∀ s : List (TangleEnd κ), Erasure δ s (eraseEnds δ s)
  | [] => .nil
  | a :: s => by
    classical
    exact if h : a.1 = δ then cast (by simp [eraseEnds, h]) (Erasure.drop h (canonical s))
      else cast (by simp [eraseEnds, h]) (Erasure.keep h (canonical s))

/-- What is left does not depend on the erasure. -/
lemma eq_eraseEnds : ∀ {s s' : List (TangleEnd κ)}, Erasure δ s s' → s' = eraseEnds δ s
  | _, _, .nil => rfl
  | _, _, .drop h e => by simpa [eraseEnds, h] using e.eq_eraseEnds
  | _, _, .keep h e => by simpa [eraseEnds, h] using e.eq_eraseEnds

instance : ∀ s s' : List (TangleEnd κ), Subsingleton (Erasure δ s s')
  | [], _ => ⟨fun x y => by cases x; cases y; rfl⟩
  | a :: s, s' => ⟨fun x y => by
    cases x with
    | drop h e =>
      cases y with
      | drop h' e' => rw [(instSubsingleton s s').elim e e']
      | keep h' e' => exact absurd h h'
    | keep h e =>
      cases y with
      | drop h' e' => exact absurd h' h
      | keep h' e' => rw [(instSubsingleton s _).elim e e']⟩

/-- Erasures of two lines give one of both. -/
def append : ∀ {s s' t t' : List (TangleEnd κ)}, Erasure δ s s' → Erasure δ t t' →
    Erasure δ (s ++ t) (s' ++ t')
  | _, _, _, _, .nil, f => f
  | _, _, _, _, .drop h e, f => .drop h (e.append f)
  | _, _, _, _, .keep h e, f => .keep h (e.append f)

variable {F : κ → C} (e₀ : F δ ≅ 𝟙_ C)

/-- An end of the colour stands for the unit. -/
def endIso : ∀ a : TangleEnd κ, a.1 = δ → (endObject F a ≅ 𝟙_ C)
  | (_, true), h => eqToIso (congrArg F h) ≪≫ e₀
  | (_, false), h => rightDualMapIso (eqToIso (congrArg F h) ≪≫ e₀).symm

/-- A line stands for what is left of it. -/
def iso : ∀ {s s' : List (TangleEnd κ)}, Erasure δ s s' → (endsObject F s ≅ endsObject F s')
  | _, _, .nil => Iso.refl _
  | _, _, .drop (a := a) h e => tensorIso (endIso e₀ a h) e.iso ≪≫ λ_ _
  | _, _, .keep (a := a) _ e => whiskerLeftIso (endObject F a) e.iso

lemma iso_keep {a : TangleEnd κ} {s s' : List (TangleEnd κ)} (h : a.1 ≠ δ) (e : Erasure δ s s') :
    ((Erasure.keep h e).iso e₀).hom = endObject F a ◁ (e.iso e₀).hom :=
  rfl

/-- The isomorphism of two lines is that of their parts. -/
lemma iso_append : ∀ {s s' t t' : List (TangleEnd κ)} (e : Erasure δ s s') (f : Erasure δ t t'),
    ((e.append f).iso e₀).hom ≫ (tensorListAppendIso _ s' t').hom =
      (tensorListAppendIso _ s t).hom ≫ ((e.iso e₀).hom ⊗ₘ (f.iso e₀).hom)
  | _, _, _, _, .nil, f =>
    (leftUnitor_inv_naturality _).trans (congrArg (_ ≫ ·) (id_tensorHom _ _).symm)
  | _, _, t, t', .drop (a := a) (s := s) (s' := s') h e, f => by
    show (((endIso e₀ a h).hom ⊗ₘ ((e.append f).iso e₀).hom) ≫ (λ_ _).hom) ≫
      (tensorListAppendIso _ s' t').hom =
      ((whiskerLeftIso _ (tensorListAppendIso _ s t) ≪≫ (α_ _ _ _).symm).hom) ≫
        ((((endIso e₀ a h).hom ⊗ₘ (e.iso e₀).hom) ≫ (λ_ _).hom) ⊗ₘ (f.iso e₀).hom)
    rw [Category.assoc, ← leftUnitor_naturality, tensorHom_def_assoc, ← whiskerLeft_comp_assoc,
      iso_append e f]
    simp [tensorHom_def]
    erw [← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
      leftUnitor_naturality_assoc]
  | _, _, t, t', .keep (a := a) (s := s) (s' := s') h e, f => by
    show endObject F a ◁ ((e.append f).iso e₀).hom ≫
        (whiskerLeftIso _ (tensorListAppendIso _ s' t') ≪≫ (α_ _ _ _).symm).hom =
      ((whiskerLeftIso _ (tensorListAppendIso _ s t) ≪≫ (α_ _ _ _).symm).hom) ≫
        ((endObject F a ◁ (e.iso e₀).hom) ⊗ₘ (f.iso e₀).hom)
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, ← whiskerLeft_comp_assoc,
      iso_append e f]
    simp [tensorHom_def]

end Erasure

variable [BraidedCategory C] [RibbonCategory C] {F : κ → C} (e₀ : F δ ≅ 𝟙_ C)

lemma twist_eq_refl {X : C} (i : X ≅ 𝟙_ C) : (twist X).hom = 𝟙 X := by
  have h := twist_naturality i.hom
  rw [twist_tensorUnit, Iso.refl_hom, Category.comp_id] at h
  rw [← cancel_mono i.hom, ← h, Category.id_comp]

lemma cupMap_erase {a : TangleEnd κ} (h : a.1 = δ) (h' : a.flip.1 = δ) :
    cupMap F a ≫ ((Erasure.endIso e₀ a h).hom ⊗ₘ (Erasure.endIso e₀ a.flip h').hom) =
      (ρ_ (𝟙_ C)).inv := by
  obtain ⟨c, b⟩ := a
  obtain rfl : c = δ := h
  let i : F c ≅ 𝟙_ C := eqToIso rfl ≪≫ e₀
  cases b
  · show leftCoevaluation (F c) ≫ ((rightDualMapIso i.symm).hom ⊗ₘ i.hom) = _
    rw [leftCoevaluation, twist_eq_refl i, whiskerLeft_id, Category.comp_id, Category.assoc,
      ← BraidedCategory.braiding_naturality, coevaluation_rightDualMapIso_assoc]
    show (ρ_ (𝟙_ C)).inv ≫ (β_ (𝟙_ C) (𝟙_ C)).hom = _
    simp [unitors_inv_equal]
  · exact coevaluation_rightDualMapIso i

lemma capMap_erase {a : TangleEnd κ} (h : a.1 = δ) (h' : a.flip.1 = δ) :
    ((Erasure.endIso e₀ a h).hom ⊗ₘ (Erasure.endIso e₀ a.flip h').hom) ≫ (ρ_ (𝟙_ C)).hom =
      capMap F a := by
  obtain ⟨c, b⟩ := a
  obtain rfl : c = δ := h
  let i : F c ≅ 𝟙_ C := eqToIso rfl ≪≫ e₀
  cases b
  · exact rightDualMapIso_evaluation i
  · show (i.hom ⊗ₘ (rightDualMapIso i.symm).hom) ≫ (ρ_ (𝟙_ C)).hom = leftEvaluation (F c)
    rw [leftEvaluation, twist_eq_refl i, id_whiskerRight, Category.id_comp,
      ← rightDualMapIso_evaluation i, ← BraidedCategory.braiding_naturality_assoc]
    show _ = _ ≫ (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom
    simp [unitors_inv_equal]

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma eraseEnds_append (s t : List (TangleEnd κ)) :
    eraseEnds δ (s ++ t) = eraseEnds δ s ++ eraseEnds δ t := by
  classical
  exact List.filter_append ..

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma eraseEnds_eq_self {s : List (TangleEnd κ)} (h : ∀ a ∈ s, a.1 ≠ δ) : eraseEnds δ s = s := by
  classical
  exact List.filter_eq_self.2 fun a ha => by simpa using h a ha

namespace Erasure

omit [BraidedCategory C] [RibbonCategory C] in
/-- Where no end has the colour, nothing is dropped. -/
lemma iso_eq_eqToHom : ∀ {s s' : List (TangleEnd κ)} (e : Erasure δ s s')
    (_ : ∀ a ∈ s, a.1 ≠ δ) (hs : s = s'), (e.iso e₀).hom = eqToHom (congrArg (endsObject F) hs)
  | _, _, .nil, _, _ => rfl
  | _, _, .drop h _, hne, _ => absurd h (hne _ List.mem_cons_self)
  | _, _, .keep h e, hne, hs => by
    obtain rfl := (List.cons.inj hs).2
    rw [iso_keep, iso_eq_eqToHom e (fun b hb => hne b (List.mem_cons_of_mem _ hb)) rfl]
    exact whiskerLeft_id _ _

omit [BraidedCategory C] [RibbonCategory C] in
lemma padEnds_iso {l l' r r' s s' t t' : List (TangleEnd κ)} (el : Erasure δ l l')
    (er : Erasure δ r r') (es : Erasure δ s s') (et : Erasure δ t t')
    {f : endsObject F s ⟶ endsObject F t} {f' : endsObject F s' ⟶ endsObject F t'}
    (h : f ≫ (et.iso e₀).hom = (es.iso e₀).hom ≫ f') :
    padEnds F l r f ≫ ((el.append (et.append er)).iso e₀).hom =
      ((el.append (es.append er)).iso e₀).hom ≫ padEnds F l' r' f' :=
  conjugate_whiskerLeft (iso_append e₀ el (es.append er)) (iso_append e₀ el (et.append er))
    (conjugate_whiskerRight (iso_append e₀ es er) (iso_append e₀ et er) h)

omit [RightRigidCategory C] [RibbonCategory C] in
lemma braiding_to_unit {A B : C} (i : A ≅ 𝟙_ C) :
    (β_ A B).hom ≫ B ◁ i.hom ≫ (ρ_ B).hom = i.hom ▷ B ≫ (λ_ B).hom := by
  rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_rightUnitor]

omit [RightRigidCategory C] [RibbonCategory C] in
lemma braiding_to_unit' {A B : C} (i : A ≅ 𝟙_ C) :
    (β_ B A).hom ≫ i.hom ▷ B ≫ (λ_ B).hom = B ◁ i.hom ≫ (ρ_ B).hom := by
  rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor]

omit [RightRigidCategory C] [RibbonCategory C] in
lemma crossing_to_unit {A B : C} (i : A ≅ 𝟙_ C) :
    ∀ c, c = (β_ A B).hom ∨ c = (β_ B A).inv →
      c ≫ B ◁ i.hom ≫ (ρ_ B).hom = i.hom ▷ B ≫ (λ_ B).hom := by
  rintro c (rfl | rfl)
  · exact braiding_to_unit i
  · rw [Iso.inv_comp_eq, braiding_to_unit' i]

omit [RightRigidCategory C] [RibbonCategory C] in
lemma crossing_to_unit' {A B : C} (j : B ≅ 𝟙_ C) :
    ∀ c, c = (β_ A B).hom ∨ c = (β_ B A).inv →
      c ≫ j.hom ▷ A ≫ (λ_ A).hom = A ◁ j.hom ≫ (ρ_ A).hom := by
  rintro c (rfl | rfl)
  · exact braiding_to_unit' j
  · rw [Iso.inv_comp_eq, braiding_to_unit j]

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma tensorHom_unit_leftUnitor {Y : C} (j : Y ⟶ 𝟙_ C) :
    (j ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = (ρ_ Y).hom ≫ j := by
  rw [tensorHom_id, unitors_equal, rightUnitor_naturality]

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma cup_unit {X Y : C} {f : 𝟙_ C ⟶ X ⊗ Y} {i : X ⟶ 𝟙_ C} {j : Y ⟶ 𝟙_ C}
    (h : f ≫ (i ⊗ₘ j) = (ρ_ (𝟙_ C)).inv) :
    (f ≫ X ◁ (ρ_ Y).inv) ≫ (i ⊗ₘ ((j ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom =
      𝟙 _ := by
  rw [tensorHom_unit_leftUnitor, Category.assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id_assoc, reassoc_of% h,
    unitors_equal, Iso.inv_hom_id]

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma cap_unit {X Y : C} {f : X ⊗ Y ⟶ 𝟙_ C} {i : X ⟶ 𝟙_ C} {j : Y ⟶ 𝟙_ C}
    (h : (i ⊗ₘ j) ≫ (ρ_ (𝟙_ C)).hom = f) :
    X ◁ (ρ_ Y).hom ≫ f =
      (i ⊗ₘ ((j ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom := by
  rw [tensorHom_unit_leftUnitor, ← h, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, unitors_equal]

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma crossing_unit_left {X Y : C} {c : X ⊗ Y ⟶ Y ⊗ X} {i : X ⟶ 𝟙_ C}
    (h : c ≫ Y ◁ i ≫ (ρ_ Y).hom = i ▷ Y ≫ (λ_ Y).hom) :
    (X ◁ (ρ_ Y).hom ≫ c ≫ Y ◁ (ρ_ X).inv) ≫ Y ◁ ((i ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) =
      (i ⊗ₘ Y ◁ 𝟙 (𝟙_ C)) ≫ (λ_ (Y ⊗ 𝟙_ C)).hom := by
  have h' : c ≫ Y ◁ i = i ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv := by
    rw [← reassoc_of% h]
    simp
  rw [tensorHom_unit_leftUnitor, whiskerLeft_id, tensorHom_id, Category.assoc, Category.assoc,
    ← whiskerLeft_comp, Iso.inv_hom_id_assoc, h', whisker_exchange_assoc,
    leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma crossing_unit_right {X Y : C} {c : X ⊗ Y ⟶ Y ⊗ X} {j : Y ⟶ 𝟙_ C}
    (h : c ≫ j ▷ X ≫ (λ_ X).hom = X ◁ j ≫ (ρ_ X).hom) :
    (X ◁ (ρ_ Y).hom ≫ c ≫ Y ◁ (ρ_ X).inv) ≫ (j ⊗ₘ X ◁ 𝟙 (𝟙_ C)) ≫ (λ_ (X ⊗ 𝟙_ C)).hom =
      X ◁ ((j ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom) := by
  rw [tensorHom_unit_leftUnitor, whiskerLeft_id, tensorHom_id, Category.assoc, Category.assoc,
    whisker_exchange_assoc, leftUnitor_naturality, reassoc_of% h, Iso.hom_inv_id,
    Category.comp_id, whiskerLeft_comp]

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma crossing_unit_both {X Y : C} {c : X ⊗ Y ⟶ Y ⊗ X} {i : X ⟶ 𝟙_ C} {j : Y ⟶ 𝟙_ C}
    (h : c ≫ Y ◁ i ≫ (ρ_ Y).hom = i ▷ Y ≫ (λ_ Y).hom) :
    (X ◁ (ρ_ Y).hom ≫ c ≫ Y ◁ (ρ_ X).inv) ≫
        (j ⊗ₘ ((i ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom =
      (i ⊗ₘ ((j ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom := by
  have h' : c ≫ (j ⊗ₘ i) ≫ (λ_ (𝟙_ C)).hom = (i ⊗ₘ j) ≫ (λ_ (𝟙_ C)).hom := by
    conv_lhs => rw [tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality,
      reassoc_of% h, ← leftUnitor_naturality]
    rw [tensorHom_def, Category.assoc]
  rw [tensorHom_unit_leftUnitor, tensorHom_unit_leftUnitor, Category.assoc, Category.assoc,
    ← id_tensorHom Y, tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id_assoc,
    h', ← id_tensorHom X, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- An elementary tangle of the colour is the identity of the other end, if there is one. -/
lemma eval_eq_iso (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t →
      (endsObject F s ⟶ endsObject F t)) :
    ∀ (g : Generator κ Coupon), (∀ ⦃s t⦄ (box : Coupon s t), g ≠ .coupon box) →
      (∃ a ∈ g.src ++ g.tgt, a.1 = δ) →
      ∀ {u : List (TangleEnd κ)} (es : Erasure δ g.src u) (et : Erasure δ g.tgt u),
        g.eval F G ≫ (et.iso e₀).hom = (es.iso e₀).hom := by
  classical
  intro g hg hδ u es et
  match g, hg, hδ, es, et with
  | .coupon box, hg, _, _, _ => exact absurd rfl (hg box)
  | .cup a, _, hδ, es, et =>
    have ha : a.1 = δ := by
      obtain ⟨b, hb, rfl⟩ := hδ
      simp [Generator.src, Generator.tgt, TangleEnd.flip] at hb
      rcases hb with rfl | rfl <;> rfl
    obtain rfl := es.eq_eraseEnds
    rw [Subsingleton.elim es .nil,
      Subsingleton.elim et (Erasure.drop ha (Erasure.drop (a := a.flip) ha .nil))]
    show (cupMap F a ≫ endObject F a ◁ (ρ_ (endObject F a.flip)).inv) ≫ _ = 𝟙 _
    exact cup_unit (cupMap_erase δ e₀ ha ha)
  | .cap a, _, hδ, es, et =>
    have ha : a.1 = δ := by
      obtain ⟨b, hb, rfl⟩ := hδ
      simp [Generator.src, Generator.tgt, TangleEnd.flip] at hb
      rcases hb with rfl | rfl <;> rfl
    obtain rfl := et.eq_eraseEnds
    rw [Subsingleton.elim et .nil,
      Subsingleton.elim es (Erasure.drop ha (Erasure.drop (a := a.flip) ha .nil))]
    show (endObject F a ◁ (ρ_ (endObject F a.flip)).hom ≫ capMap F a) ≫ 𝟙 _ = _
    exact (Category.comp_id _).trans (cap_unit (capMap_erase δ e₀ ha ha))
  | .crossing a b o, _, hδ, es, et =>
    have hc : crossingMap F a b o = (β_ (endObject F a) (endObject F b)).hom ∨
        crossingMap F a b o = (β_ (endObject F b) (endObject F a)).inv := by
      cases o
      exacts [.inr rfl, .inl rfl]
    by_cases ha : a.1 = δ <;> by_cases hb : b.1 = δ
    · obtain rfl : u = [] := by rw [es.eq_eraseEnds]; simp [eraseEnds, Generator.src, ha, hb]
      rw [Subsingleton.elim es (.drop ha (.drop hb .nil)),
        Subsingleton.elim et (.drop hb (.drop ha .nil))]
      exact crossing_unit_both (crossing_to_unit (endIso e₀ a ha) _ hc)
    · obtain rfl : u = [b] := by rw [es.eq_eraseEnds]; simp [eraseEnds, Generator.src, ha, hb]
      rw [Subsingleton.elim es (.drop ha (.keep hb .nil)),
        Subsingleton.elim et (.keep hb (.drop ha .nil))]
      exact crossing_unit_left (crossing_to_unit (endIso e₀ a ha) _ hc)
    · obtain rfl : u = [a] := by rw [es.eq_eraseEnds]; simp [eraseEnds, Generator.src, ha, hb]
      rw [Subsingleton.elim es (.keep ha (.drop hb .nil)),
        Subsingleton.elim et (.drop hb (.keep ha .nil))]
      exact crossing_unit_right (crossing_to_unit' (endIso e₀ b hb) _ hc)
    · obtain ⟨x, hx, e⟩ := hδ
      have hx' : x = a ∨ x = b := by
        simp [Generator.src, Generator.tgt] at hx
        tauto
      rcases hx' with rfl | rfl
      exacts [absurd e ha, absurd e hb]

end Erasure

section Word

variable (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

open scoped Classical in
/-- A slice without the colour, unless the colour takes part in its elementary tangle. -/
def eraseSlice (x : Slice κ Coupon) : Option (Slice κ Coupon) :=
  if ∀ a ∈ x.gen.src ++ x.gen.tgt, a.1 ≠ δ then
    some ⟨eraseEnds δ x.left, x.gen, eraseEnds δ x.right⟩
  else none

/-- No coupon of the word has an end of the colour. -/
def CouponsAvoid (w : List (Slice κ Coupon)) : Prop :=
  ∀ x ∈ w, ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t), x.gen = .coupon box →
    ∀ a ∈ s ++ t, a.1 ≠ δ

variable {δ}

lemma CouponsAvoid.ne_coupon {w : List (Slice κ Coupon)} (hw : CouponsAvoid δ w)
    {x : Slice κ Coupon} (hx : x ∈ w) (h : ¬ ∀ a ∈ x.gen.src ++ x.gen.tgt, a.1 ≠ δ)
    ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t) : x.gen ≠ .coupon box := fun e =>
  h fun a ha => hw x hx box e a (by rw [e] at ha; exact ha)

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
/-- An elementary tangle of the colour, no coupon, has the same ends below and above without
that colour. -/
lemma eraseEnds_gen_eq (g : Generator κ Coupon) (hg : ∀ ⦃s t⦄ (box : Coupon s t), g ≠ .coupon box)
    (h : ¬ ∀ a ∈ g.src ++ g.tgt, a.1 ≠ δ) : eraseEnds δ g.src = eraseEnds δ g.tgt := by
  classical
  cases g with
  | coupon box => exact absurd rfl (hg box)
  | cup a =>
    by_cases ha : a.1 = δ
    · simp [eraseEnds, Generator.src, Generator.tgt, TangleEnd.flip, ha]
    · exact absurd (by simp [Generator.src, Generator.tgt, TangleEnd.flip, ha]) h
  | cap a =>
    by_cases ha : a.1 = δ
    · simp [eraseEnds, Generator.src, Generator.tgt, TangleEnd.flip, ha]
    · exact absurd (by simp [Generator.src, Generator.tgt, TangleEnd.flip, ha]) h
  | crossing a b o =>
    by_cases ha : a.1 = δ <;> by_cases hb : b.1 = δ
    all_goals first
      | simp [eraseEnds, Generator.src, Generator.tgt, ha, hb]; done
      | exact absurd (by simp [Generator.src, Generator.tgt, ha, hb]) h

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma Slice.eraseEnds_src_eq (x : Slice κ Coupon) :
    eraseEnds δ x.src = eraseEnds δ x.left ++ (eraseEnds δ x.gen.src ++ eraseEnds δ x.right) := by
  rw [Slice.src, eraseEnds_append, eraseEnds_append]

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma Slice.eraseEnds_tgt_eq (x : Slice κ Coupon) :
    eraseEnds δ x.tgt = eraseEnds δ x.left ++ (eraseEnds δ x.gen.tgt ++ eraseEnds δ x.right) := by
  rw [Slice.tgt, eraseEnds_append, eraseEnds_append]

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
/-- The word without the colour leads between the lines without it. -/
theorem IsPath.erase : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)},
    IsPath s w t → CouponsAvoid δ w →
      IsPath (eraseEnds δ s) (w.filterMap (eraseSlice δ)) (eraseEnds δ t)
  | _, _, [], h, _ => congrArg (eraseEnds δ) h
  | _, _, x :: w, h, hw => by
    have ih := IsPath.erase h.2 fun y hy => hw y (List.mem_cons_of_mem _ hy)
    rw [← h.1]
    by_cases hx : ∀ a ∈ x.gen.src ++ x.gen.tgt, a.1 ≠ δ
    · rw [List.filterMap_cons_some (show eraseSlice δ x = some _ from if_pos hx)]
      refine ⟨?_, ?_⟩
      · show _ ++ (x.gen.src ++ _) = _
        rw [x.eraseEnds_src_eq, eraseEnds_eq_self δ fun a ha => hx a (List.mem_append_left _ ha)]
      · convert ih using 1
        show _ ++ (x.gen.tgt ++ _) = _
        rw [x.eraseEnds_tgt_eq, eraseEnds_eq_self δ fun a ha => hx a (List.mem_append_right _ ha)]
    · rw [List.filterMap_cons_none (show eraseSlice δ x = none from if_neg hx), x.eraseEnds_src_eq,
        eraseEnds_gen_eq x.gen (hw.ne_coupon List.mem_cons_self hx) hx, ← x.eraseEnds_tgt_eq]
      exact ih

/-- **The morphism of a word is that of the word without a colour of the unit.** -/
theorem evalPath_erase : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)}
    (h : IsPath s w t) (_ : CouponsAvoid δ w) {s' t' : List (TangleEnd κ)}
    (h' : IsPath s' (w.filterMap (eraseSlice δ)) t') (es : Erasure δ s s') (et : Erasure δ t t'),
    evalPath F G w h ≫ (et.iso e₀).hom =
      (es.iso e₀).hom ≫ evalPath F G (w.filterMap (eraseSlice δ)) h'
  | _, _, [], h, _, _, _, h', es, et => by
    obtain rfl := h
    obtain rfl := h'
    rw [Subsingleton.elim et es]
    simp [evalPath]
  | _, _, x :: w, h, hw, s', t', h', es, et => by
    classical
    obtain ⟨rfl, hrest⟩ := h
    have hw' : CouponsAvoid δ w := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    let el := Erasure.canonical (δ := δ) x.left
    let er := Erasure.canonical (δ := δ) x.right
    simp only [evalPath, eqToHom_refl, Category.id_comp, Category.assoc]
    by_cases hx : ∀ a ∈ x.gen.src ++ x.gen.tgt, a.1 ≠ δ
    · have e : (x :: w).filterMap (eraseSlice δ) =
          ⟨eraseEnds δ x.left, x.gen, eraseEnds δ x.right⟩ :: w.filterMap (eraseSlice δ) :=
        List.filterMap_cons_some (show eraseSlice δ x = some _ from if_pos hx)
      have h'' := e ▸ h'
      obtain rfl : eraseEnds δ x.left ++ (x.gen.src ++ eraseEnds δ x.right) = s' := h''.1
      have hs := fun a ha => hx a (List.mem_append_left _ ha)
      have ht := fun a ha => hx a (List.mem_append_right _ ha)
      have gs : Erasure δ x.gen.src x.gen.src :=
        cast (by rw [eraseEnds_eq_self δ hs]) (Erasure.canonical (δ := δ) x.gen.src)
      have gt : Erasure δ x.gen.tgt x.gen.tgt :=
        cast (by rw [eraseEnds_eq_self δ ht]) (Erasure.canonical (δ := δ) x.gen.tgt)
      have key : x.eval F G ≫ ((el.append (gt.append er)).iso e₀).hom =
          ((el.append (gs.append er)).iso e₀).hom ≫
            padEnds F (eraseEnds δ x.left) (eraseEnds δ x.right) (x.gen.eval F G) :=
        Erasure.padEnds_iso δ e₀ el er gs gt (by
          rw [gs.iso_eq_eqToHom δ e₀ hs rfl, gt.iso_eq_eqToHom δ e₀ ht rfl]; simp)
      rw [evalPath_erase hrest hw' h''.2 (el.append (gt.append er)) et]
      obtain rfl : es = el.append (gs.append er) := Subsingleton.elim _ _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans
        ((Category.assoc _ _ _).trans (congrArg _ ?_)))
      exact eq_of_heq (by
        have := evalPath_heq F G (s := eraseEnds δ x.left ++ (x.gen.src ++ eraseEnds δ x.right))
          (t := t') rfl rfl e h' h''
        refine HEq.trans ?_ this.symm
        simp only [evalPath, Slice.eval]
        exact heq_of_eq (Category.id_comp _).symm)
    · have e : (x :: w).filterMap (eraseSlice δ) = w.filterMap (eraseSlice δ) :=
        List.filterMap_cons_none (show eraseSlice δ x = none from if_neg hx)
      have hg := hw.ne_coupon List.mem_cons_self hx
      have hs' : s' = eraseEnds δ x.left ++ (eraseEnds δ x.gen.src ++ eraseEnds δ x.right) :=
        es.eq_eraseEnds.trans x.eraseEnds_src_eq
      subst hs'
      have gs := Erasure.canonical (δ := δ) x.gen.src
      have gt : Erasure δ x.gen.tgt (eraseEnds δ x.gen.src) :=
        cast (by rw [eraseEnds_gen_eq x.gen hg hx]) (Erasure.canonical (δ := δ) x.gen.tgt)
      obtain ⟨a, ha, hne⟩ : ∃ a ∈ x.gen.src ++ x.gen.tgt, a.1 = δ := by
        push Not at hx; exact hx
      have key : x.eval F G ≫ ((el.append (gt.append er)).iso e₀).hom =
          ((el.append (gs.append er)).iso e₀).hom ≫
            padEnds F (eraseEnds δ x.left) (eraseEnds δ x.right) (𝟙 _) :=
        Erasure.padEnds_iso δ e₀ el er gs gt (by
          rw [Erasure.eval_eq_iso δ e₀ G x.gen hg ⟨a, ha, hne⟩ gs gt, Category.comp_id])
      rw [evalPath_erase hrest hw' (e ▸ h') (el.append (gt.append er)) et]
      obtain rfl : es = el.append (gs.append er) := Subsingleton.elim _ _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans
        ((Category.assoc _ _ _).trans (congrArg _ ?_)))
      rw [show padEnds F (eraseEnds δ x.left) (eraseEnds δ x.right)
          (𝟙 (endsObject F (eraseEnds δ x.gen.src))) = 𝟙 _ from padEnds_eqToHom F _ _ rfl,
        Category.id_comp]
      exact eq_of_heq (evalPath_heq F G rfl rfl e.symm _ _)

end Word

end SlicedTangle

end Canon
