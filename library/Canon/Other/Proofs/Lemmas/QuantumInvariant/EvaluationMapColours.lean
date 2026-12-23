import Canon.Other.Proofs.Knot.Tangle.MapColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationPadding

/-!
# Evaluation of a diagram with mapped colours

A diagram with mapped colours and coupons evaluates to the morphism of the diagram itself for the
composed colours, the coupons read through the equalities of the objects of lines.

## Main results

* `Canon.endsObject_map_comp`
* `Canon.SlicedTangle.evalPath_mapColours`
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w w' x x'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} {κ' : Type w'} (F : κ' → C) (σ : κ → κ')

/-- The ends with mapped colours stand for the objects of the composed colours. -/
theorem endsObject_map_comp : ∀ s : List (TangleEnd κ),
    endsObject F (s.map (Prod.map σ id)) = endsObject (F ∘ σ) s
  | [] => rfl
  | a :: s => congrArg (endObject (F ∘ σ) a ⊗ ·) (endsObject_map_comp s)

omit [RightRigidCategory C] in
private theorem whiskerLeft_conj (Z : C) {A A' B B' : C} (h : A = A') (h' : B = B') (f : A' ⟶ B')
    (p : Z ⊗ A = Z ⊗ A') (q : Z ⊗ B' = Z ⊗ B) :
    Z ◁ (eqToHom h ≫ f ≫ eqToHom h'.symm) = eqToHom p ≫ Z ◁ f ≫ eqToHom q := by
  subst h h'
  simp

omit [RightRigidCategory C] in
private theorem append_cons_conj {Z P P' A A' B B' : C} (hP : P = P') (hA : A = A') (hB : B = B')
    (i : P ⟶ A ⊗ B) (i' : P' ⟶ A' ⊗ B')
    (h : i = eqToHom hP ≫ i' ≫ eqToHom (by rw [hA, hB]))
    (q : Z ⊗ P = Z ⊗ P') (q' : (Z ⊗ A') ⊗ B' = (Z ⊗ A) ⊗ B) :
    Z ◁ i ≫ (α_ Z A B).inv = eqToHom q ≫ (Z ◁ i' ≫ (α_ Z A' B').inv) ≫ eqToHom q' := by
  subst hP hA hB h
  simp

theorem tensorListAppendIso_hom_map (r : List (TangleEnd κ)) : ∀ s : List (TangleEnd κ),
    (tensorListAppendIso (endObject (F ∘ σ)) s r).hom =
      eqToHom ((endsObject_map_comp F σ (s ++ r)).symm.trans
          (congrArg (endsObject F) List.map_append)) ≫
        (tensorListAppendIso (endObject F) (s.map (Prod.map σ id)) (r.map (Prod.map σ id))).hom ≫
        eqToHom (congrArg₂ (fun A B : C => A ⊗ B) (endsObject_map_comp F σ s)
          (endsObject_map_comp F σ r))
  | [] => by
    have k : ∀ {A B : C} (h : A = B) (q : (𝟙_ C) ⊗ A = 𝟙_ C ⊗ B) (p : B = A),
        (λ_ B).inv = eqToHom p ≫ (λ_ A).inv ≫ eqToHom q := by
      intro A B h q p
      subst h
      simp
    exact k (endsObject_map_comp F σ r) _ _
  | a :: s =>
    append_cons_conj (Z := endObject (F ∘ σ) a)
      ((endsObject_map_comp F σ (s ++ r)).symm.trans (congrArg (endsObject F) List.map_append))
      (endsObject_map_comp F σ s).symm (endsObject_map_comp F σ r).symm _ _
      (tensorListAppendIso_hom_map r s) _ _

omit [RightRigidCategory C] in
private theorem whiskerRight_conj {P P' Q Q' A A' B B' R R' : C} (hA : A = A') (hB : B = B')
    (hR : R = R') (hP : P = P') (hQ : Q = Q') (i : P ⟶ A ⊗ R) (i' : P' ⟶ A' ⊗ R')
    (j : Q ≅ B ⊗ R) (j' : Q' ≅ B' ⊗ R') (f : A' ⟶ B')
    (hi : i = eqToHom hP ≫ i' ≫ eqToHom (by rw [hA, hR]))
    (hj : j.hom = eqToHom hQ ≫ j'.hom ≫ eqToHom (by rw [hB, hR])) :
    i ≫ (eqToHom hA ≫ f ≫ eqToHom hB.symm) ▷ R ≫ j.inv =
      eqToHom hP ≫ (i' ≫ f ▷ R' ≫ j'.inv) ≫ eqToHom hQ.symm := by
  subst hA hB hR hP hQ
  obtain rfl : j = j' := Iso.ext (by simpa using hj)
  simp [hi]

theorem padEnds_map (r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (f : endsObject F (s.map (Prod.map σ id)) ⟶ endsObject F (t.map (Prod.map σ id))) :
    ∀ l : List (TangleEnd κ),
    padEnds (F ∘ σ) l r (eqToHom (endsObject_map_comp F σ s).symm ≫ f ≫
        eqToHom (endsObject_map_comp F σ t)) =
      eqToHom ((endsObject_map_comp F σ (l ++ (s ++ r))).symm.trans
          (congrArg (endsObject F) (by simp))) ≫
        padEnds F (l.map (Prod.map σ id)) (r.map (Prod.map σ id)) f ≫
        eqToHom ((congrArg (endsObject F) (by simp)).trans
          (endsObject_map_comp F σ (l ++ (t ++ r))))
  | [] => by
    show padEnds (F ∘ σ) [] r _ = eqToHom _ ≫ padEnds F [] (r.map (Prod.map σ id)) f ≫ eqToHom _
    simp only [padEnds_nil]
    exact whiskerRight_conj (endsObject_map_comp F σ s).symm (endsObject_map_comp F σ t).symm
      (endsObject_map_comp F σ r).symm _
      ((endsObject_map_comp F σ (t ++ r)).symm.trans (congrArg (endsObject F) List.map_append))
      _ _ _ _ f (tensorListAppendIso_hom_map F σ r s) (tensorListAppendIso_hom_map F σ r t)
  | a :: l => by
    show padEnds (F ∘ σ) (a :: l) r _ = eqToHom _ ≫
      padEnds F (Prod.map σ id a :: l.map (Prod.map σ id)) (r.map (Prod.map σ id)) f ≫ eqToHom _
    simp only [padEnds_cons, padEnds_map r f l]
    exact whiskerLeft_conj _ _ ((endsObject_map_comp F σ (l ++ (t ++ r))).symm.trans
      (congrArg (endsObject F) (by simp [List.map_append]))) _ _ _

namespace SlicedTangle

variable [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type x}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type x'}
  (G : ∀ ⦃s t : List (TangleEnd κ')⦄, Coupon' s t → (endsObject F s ⟶ endsObject F t))
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map σ _root_.id)) (t.map (Prod.map σ _root_.id)))

/-- The coupons of a diagram read in the composed colours. -/
abbrev pullCoupon : ∀ ⦃s t : List (TangleEnd κ)⦄,
    Coupon s t → (endsObject (F ∘ σ) s ⟶ endsObject (F ∘ σ) t) :=
  fun s t box => eqToHom (endsObject_map_comp F σ s).symm ≫ G (g box) ≫
    eqToHom (endsObject_map_comp F σ t)

private theorem evalPath_congr_src {s s' t : List (TangleEnd κ')} (e : s = s')
    {w : List (Slice κ' Coupon')} (h : IsPath s w t) (h' : IsPath s' w t) :
    evalPath F G w h = eqToHom (congrArg (endsObject F) e) ≫ evalPath F G w h' := by
  subst e
  simp

private theorem cupMap_map : ∀ a : TangleEnd κ,
    cupMap F (Prod.map σ _root_.id a) = cupMap (F ∘ σ) a
  | (_, true) => rfl
  | (_, false) => rfl

private theorem capMap_map : ∀ a : TangleEnd κ,
    capMap F (Prod.map σ _root_.id a) = capMap (F ∘ σ) a
  | (_, true) => rfl
  | (_, false) => rfl

omit [RibbonCategory C] in
private theorem crossingMap_map (a b : TangleEnd κ) (o : Bool) :
    crossingMap F (Prod.map σ _root_.id a) (Prod.map σ _root_.id b) o =
      crossingMap (F ∘ σ) a b o := by
  cases o <;> rfl

/-- A slice with mapped colours evaluates to the slice in the composed colours. -/
theorem eval_slice_mapColours : ∀ x : Slice κ Coupon,
    x.eval (F ∘ σ) (pullCoupon F σ G g) =
      eqToHom ((endsObject_map_comp F σ x.src).symm.trans
          (congrArg (endsObject F) (x.src_mapColours σ g).symm)) ≫
        (x.mapColours σ g).eval F G ≫
        eqToHom ((congrArg (endsObject F) (x.tgt_mapColours σ g)).trans
          (endsObject_map_comp F σ x.tgt))
  | ⟨l, .coupon box, r⟩ => padEnds_map F σ r (G (g box)) l
  | ⟨l, .crossing a b o, r⟩ => by
    refine Eq.trans (congrArg (padEnds (F ∘ σ) l r) ?_) (padEnds_map F σ r
        (s := [a, b]) (t := [b, a])
      ((Generator.crossing (Coupon := Coupon') (Prod.map σ _root_.id a) (Prod.map σ _root_.id b)
        o).eval F G) l)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)).symm
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)).symm
    simp only [Generator.eval, crossingMap_map]
    rfl
  | ⟨l, .cup a, r⟩ => by
    refine Eq.trans (congrArg (padEnds (F ∘ σ) l r) ?_) (padEnds_map F σ r (s := [])
      (t := [a, a.flip])
      ((Generator.cup (Coupon := Coupon') (Prod.map σ _root_.id a)).eval F G) l)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)).symm
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)).symm
    simp only [Generator.eval, cupMap_map]
    rfl
  | ⟨l, .cap a, r⟩ => by
    refine Eq.trans (congrArg (padEnds (F ∘ σ) l r) ?_) (padEnds_map F σ r (s := [a, a.flip])
      (t := [])
      ((Generator.cap (Coupon := Coupon') (Prod.map σ _root_.id a)).eval F G) l)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)).symm
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)).symm
    simp only [Generator.eval, capMap_map]
    rfl

/-- A path with mapped colours evaluates to the path in the composed colours. -/
theorem evalPath_mapColours : ∀ {s t : List (TangleEnd κ)} {w : List (Slice κ Coupon)}
    (h : IsPath s w t),
    evalPath (F ∘ σ) (pullCoupon F σ G g) w h =
      eqToHom (endsObject_map_comp F σ s).symm ≫
        evalPath F G (w.map (Slice.mapColours σ g)) (h.mapColours σ g) ≫
        eqToHom (endsObject_map_comp F σ t)
  | s, t, [], h => by
    obtain rfl : s = t := h
    simp [evalPath]
  | _, _, x :: w, h => by
    obtain ⟨rfl, h'⟩ := h
    simp only [evalPath, List.map_cons, evalPath_mapColours h', eval_slice_mapColours]
    rw [evalPath_congr_src F G (x.tgt_mapColours σ g).symm (h'.mapColours σ g)
      ((x.tgt_mapColours σ g).symm ▸ h'.mapColours σ g)]
    simp

end SlicedTangle

end Canon
