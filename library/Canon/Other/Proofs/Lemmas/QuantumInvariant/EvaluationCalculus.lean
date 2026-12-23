import Canon.Other.Proofs.QuantumInvariant.Evaluation
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.TensorList

/-!
# Evaluation respects composition and juxtaposition with vertical strands
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w w'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} (F : κ → C)

/-- A morphism between lines of ends with identities on the left. -/
abbrev padLeft (l : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (f : endsObject F s ⟶ endsObject F t) : endsObject F (l ++ s) ⟶ endsObject F (l ++ t) :=
  (tensorListAppendIso _ l s).hom ≫ endsObject F l ◁ f ≫ (tensorListAppendIso _ l t).inv

/-- A morphism between lines of ends with identities on the right. -/
abbrev padRight {s t : List (TangleEnd κ)} (f : endsObject F s ⟶ endsObject F t)
    (r : List (TangleEnd κ)) : endsObject F (s ++ r) ⟶ endsObject F (t ++ r) :=
  (tensorListAppendIso _ s r).hom ≫ f ▷ endsObject F r ≫ (tensorListAppendIso _ t r).inv

variable {s t u : List (TangleEnd κ)}

lemma padEnds_eq (l r : List (TangleEnd κ)) (f : endsObject F s ⟶ endsObject F t) :
    padEnds F l r f = padLeft F l (padRight F f r) := rfl

lemma padLeft_comp (l : List (TangleEnd κ)) (f : endsObject F s ⟶ endsObject F t)
    (g : endsObject F t ⟶ endsObject F u) :
    padLeft F l (f ≫ g) = padLeft F l f ≫ padLeft F l g := by
  simp

lemma padRight_comp (f : endsObject F s ⟶ endsObject F t)
    (g : endsObject F t ⟶ endsObject F u) (r : List (TangleEnd κ)) :
    padRight F (f ≫ g) r = padRight F f r ≫ padRight F g r := by
  simp

lemma padLeft_congr {l l' s' t' : List (TangleEnd κ)} (hl : l = l') (hs : s = s') (ht : t = t')
    (f : endsObject F s ⟶ endsObject F t) :
    padLeft F l f ≫ eqToHom (congrArg (endsObject F) (congrArg₂ (· ++ ·) hl ht)) =
      eqToHom (congrArg (endsObject F) (congrArg₂ (· ++ ·) hl hs)) ≫
        padLeft F l' (eqToHom (congrArg (endsObject F) hs.symm) ≫ f ≫
          eqToHom (congrArg (endsObject F) ht)) := by
  subst hl; subst hs; subst ht; simp

lemma padLeft_append (a b : List (TangleEnd κ)) (f : endsObject F s ⟶ endsObject F t) :
    padLeft F (a ++ b) f ≫ eqToHom (congrArg (endsObject F) (List.append_assoc a b t)) =
      eqToHom (congrArg (endsObject F) (List.append_assoc a b s)) ≫
        padLeft F a (padLeft F b f) := by
  have hs := tensorListAppendIso_assoc (endObject F) a b s
  have ht := tensorListAppendIso_assoc (endObject F) a b t
  rw [← cancel_mono (tensorListAppendIso _ a (b ++ t)).hom,
    ← cancel_mono (endsObject F a ◁ (tensorListAppendIso (endObject F) b t).hom),
    ← cancel_mono (α_ _ _ _).inv]
  simp only [Category.assoc] at hs ht ⊢
  rw [← ht]
  simp only [whisker_exchange, Iso.inv_hom_id_assoc, whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc, associator_inv_naturality_right]
  rw [reassoc_of% hs]

lemma padRight_append (f : endsObject F s ⟶ endsObject F t) (a b : List (TangleEnd κ)) :
    padRight F (padRight F f a) b ≫
        eqToHom (congrArg (endsObject F) (List.append_assoc t a b)) =
      eqToHom (congrArg (endsObject F) (List.append_assoc s a b)) ≫
        padRight F f (a ++ b) := by
  have hs := tensorListAppendIso_assoc (endObject F) s a b
  have ht := tensorListAppendIso_assoc (endObject F) t a b
  rw [← cancel_mono (tensorListAppendIso _ t (a ++ b)).hom,
    ← cancel_mono (endsObject F t ◁ (tensorListAppendIso (endObject F) a b).hom),
    ← cancel_mono (α_ _ _ _).inv]
  simp only [Category.assoc] at hs ht ⊢
  rw [← ht]
  simp only [← whisker_exchange_assoc, Iso.inv_hom_id_assoc, comp_whiskerRight, Category.assoc,
    inv_hom_whiskerRight, Category.comp_id]
  rw [reassoc_of% hs, associator_inv_naturality_left]

lemma padRight_padLeft (l : List (TangleEnd κ)) (f : endsObject F s ⟶ endsObject F t)
    (r : List (TangleEnd κ)) :
    padRight F (padLeft F l f) r ≫
        eqToHom (congrArg (endsObject F) (List.append_assoc l t r)) =
      eqToHom (congrArg (endsObject F) (List.append_assoc l s r)) ≫
        padLeft F l (padRight F f r) := by
  have hs := tensorListAppendIso_assoc (endObject F) l s r
  have ht := tensorListAppendIso_assoc (endObject F) l t r
  rw [← cancel_mono (tensorListAppendIso _ l (t ++ r)).hom,
    ← cancel_mono (endsObject F l ◁ (tensorListAppendIso (endObject F) t r).hom),
    ← cancel_mono (α_ _ _ _).inv]
  simp only [Category.assoc] at hs ht ⊢
  rw [← ht]
  simp only [Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc, Category.comp_id,
    inv_hom_whiskerRight, associator_inv_naturality_middle]
  rw [reassoc_of% hs]

/-- Morphisms that differ by equalities of the lines of ends are equal up to transport. -/
lemma endsHom_heq {s' t' : List (TangleEnd κ)} (hs : s = s') (ht : t = t')
    {f : endsObject F s ⟶ endsObject F t} {g : endsObject F s' ⟶ endsObject F t'}
    (h : f ≫ eqToHom (congrArg (endsObject F) ht) = eqToHom (congrArg (endsObject F) hs) ≫ g) :
    HEq f g := by
  subst hs; subst ht; simpa using h

lemma endsComp_heq {s' t' u' : List (TangleEnd κ)} (hs : s = s') (ht : t = t') (hu : u = u')
    {f : endsObject F s ⟶ endsObject F t} {f' : endsObject F s' ⟶ endsObject F t'}
    {g : endsObject F t ⟶ endsObject F u} {g' : endsObject F t' ⟶ endsObject F u'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hs; subst ht; subst hu; rw [eq_of_heq hf, eq_of_heq hg]

lemma padEnds_comp (l r : List (TangleEnd κ)) (f : endsObject F s ⟶ endsObject F t)
    (g : endsObject F t ⟶ endsObject F u) :
    padEnds F l r (f ≫ g) = padEnds F l r f ≫ padEnds F l r g := by
  simp only [padEnds_eq, padRight_comp, padLeft_comp]

lemma padEnds_eqToHom (l r : List (TangleEnd κ)) (h : s = t) :
    padEnds F l r (eqToHom (congrArg (endsObject F) h)) =
      eqToHom (congrArg (endsObject F) (congrArg (fun x => l ++ (x ++ r)) h)) := by
  subst h; simp [padEnds]

lemma padEnds_padEnds (l r l' r' : List (TangleEnd κ)) (f : endsObject F s ⟶ endsObject F t) :
    HEq (padEnds F l' r' (padEnds F l r f)) (padEnds F (l' ++ l) (r ++ r') f) := by
  simp only [padEnds_eq]
  have h₁ : HEq (padRight F (padLeft F l (padRight F f r)) r')
      (padLeft F l (padRight F (padRight F f r) r')) :=
    endsHom_heq F (List.append_assoc _ _ _) (List.append_assoc _ _ _) (padRight_padLeft F _ _ _)
  have h₂ : HEq (padRight F (padRight F f r) r') (padRight F f (r ++ r')) :=
    endsHom_heq F (List.append_assoc _ _ _) (List.append_assoc _ _ _) (padRight_append F _ _ _)
  have h₃ : HEq (padLeft F (l' ++ l) (padRight F f (r ++ r')))
      (padLeft F l' (padLeft F l (padRight F f (r ++ r')))) :=
    endsHom_heq F (List.append_assoc _ _ _) (List.append_assoc _ _ _) (padLeft_append F _ _ _)
  have congr {a b a' b' : List (TangleEnd κ)} (m : List (TangleEnd κ)) (ha : a = a') (hb : b = b')
      {g : endsObject F a ⟶ endsObject F b} {g' : endsObject F a' ⟶ endsObject F b'}
      (h : HEq g g') : HEq (padLeft F m g) (padLeft F m g') := by
    subst ha; subst hb; rw [eq_of_heq h]
  exact (congr l' (by simp) (by simp)
    (h₁.trans (congr l (by simp) (by simp) h₂))).trans h₃.symm

lemma padEnds_nil_left (r : List (TangleEnd κ)) (f : endsObject F s ⟶ endsObject F t) :
    padEnds F [] r f = padRight F f r := by
  simp [padEnds]

lemma padEnds_nil_right (l : List (TangleEnd κ)) (f : endsObject F s ⟶ endsObject F t) :
    HEq (padEnds F l [] f) (padLeft F l f) := by
  have h₁ : padRight F f [] ≫ eqToHom (congrArg (endsObject F) (List.append_nil t)) =
      eqToHom (congrArg (endsObject F) (List.append_nil s)) ≫ f := by
    have ha := tensorListAppendIso_nil_right (endObject F) s
    have hb := tensorListAppendIso_nil_right (endObject F) t
    rw [← cancel_mono (ρ_ (endsObject F t)).inv, Category.assoc, Category.assoc, ← hb]
    simp only [ha]
    simp
    erw [Iso.inv_hom_id, Category.comp_id]
  rw [padEnds_eq]
  exact endsHom_heq F (by simp) (by simp) <| by
    rw [padLeft_congr F rfl (List.append_nil s) (List.append_nil t), h₁]; simp

namespace SlicedTangle

open RibbonCategory

variable [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

lemma evalPath_append {s t u : List (TangleEnd κ)} : ∀ {a b : List (Slice κ Coupon)}
    (ha : IsPath s a t) (hb : IsPath t b u) (hab : IsPath s (a ++ b) u),
    evalPath F G (a ++ b) hab = evalPath F G a ha ≫ evalPath F G b hb
  | [], b, ha, hb, hab => by
    obtain rfl : s = t := ha
    simp [evalPath]
  | x :: a, b, ha, hb, hab => by
    simp only [List.cons_append, evalPath, evalPath_append ha.2 hb hab.2, Category.assoc]

lemma eval_comp {s t u : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t)
    (e : SlicedTangle κ Coupon t u) : (d.comp e).eval F G = d.eval F G ≫ e.eval F G :=
  evalPath_append F G d.isPath e.isPath (d.comp e).isPath

lemma eval_id (s : List (TangleEnd κ)) :
    (SlicedTangle.id s : SlicedTangle κ Coupon s s).eval F G = 𝟙 (endsObject F s) := rfl

lemma eval_copy {s t s' t' : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t) (hs : s = s')
    (ht : t = t') :
    (d.copy hs ht).eval F G = eqToHom (congrArg (endsObject F) hs.symm) ≫ d.eval F G ≫
      eqToHom (congrArg (endsObject F) ht) := by
  subst hs; subst ht; simp [SlicedTangle.copy]

lemma Slice.eval_whisker (x : Slice κ Coupon) (l r : List (TangleEnd κ)) :
    HEq ((x.whisker l r).eval F G) (padEnds F l r (x.eval F G)) :=
  (padEnds_padEnds F x.left x.right l r (x.gen.eval F G)).symm

lemma evalPath_heq {s s' t t' : List (TangleEnd κ)} {w w' : List (Slice κ Coupon)} (hs : s = s')
    (ht : t = t') (hw : w = w') (h : IsPath s w t) (h' : IsPath s' w' t') :
    HEq (evalPath F G w h) (evalPath F G w' h') := by
  subst hs; subst ht; subst hw; rfl

omit [BraidedCategory C] [RibbonCategory C] in
lemma eqToHom_heq {a b a' b' : List (TangleEnd κ)} (ha : a = a') (hb : b = b') (h : a = b)
    (h' : a' = b') :
    HEq (eqToHom (congrArg (endsObject F) h)) (eqToHom (congrArg (endsObject F) h')) := by
  subst ha; subst hb; rfl

lemma evalPath_whisker (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)} :
    ∀ {w : List (Slice κ Coupon)} (h : IsPath s w t)
      (h' : IsPath (l ++ (s ++ r)) (w.map (Slice.whisker · l r)) (l ++ (t ++ r))),
      evalPath F G _ h' = padEnds F l r (evalPath F G w h)
  | [], h, h' => (padEnds_eqToHom F l r h).symm
  | x :: w, h, h' => by
    have hw : IsPath (l ++ (x.tgt ++ r)) (w.map (Slice.whisker · l r)) (l ++ (t ++ r)) :=
      h.2.whisker l r
    simp only [List.map_cons, evalPath, padEnds_comp, padEnds_eqToHom F l r h.1.symm,
      ← evalPath_whisker l r h.2 hw]
    exact eq_of_heq (endsComp_heq F rfl (x.src_whisker l r) rfl
      (eqToHom_heq F rfl (x.src_whisker l r) h'.1.symm
        (congrArg (fun z => l ++ (z ++ r)) h.1.symm))
      (endsComp_heq F (x.src_whisker l r) (x.tgt_whisker l r) rfl (x.eval_whisker F G l r)
        (evalPath_heq F G (x.tgt_whisker l r) rfl rfl _ _)))

lemma eval_whiskerLeft (l : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (d : SlicedTangle κ Coupon s t) :
    (d.whiskerLeft l).eval F G = padLeft F l (d.eval F G) := by
  have h := evalPath_whisker F G l [] d.isPath (d.isPath.whisker l [])
  exact eq_of_heq ((evalPath_heq F G (by simp) (by simp) rfl _ _).trans
    ((heq_of_eq h).trans (padEnds_nil_right F l _)))

lemma eval_whiskerRight {s t : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t)
    (r : List (TangleEnd κ)) :
    (d.whiskerRight r).eval F G = padRight F (d.eval F G) r := by
  have h := evalPath_whisker F G [] r d.isPath (d.isPath.whisker [] r)
  refine (eq_of_heq ((evalPath_heq F G rfl rfl rfl _ _).trans (heq_of_eq h))).trans ?_
  simp [padEnds, padRight, SlicedTangle.eval]

end SlicedTangle

end Canon
