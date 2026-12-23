import Canon.Other.Proofs.Lemmas.Knot.Tangle.MapEnds
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationPadding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RenormalizedInvariant

/-!
# Evaluation under changed colours and directions

A word whose ends are replaced by a map that commutes with turning round evaluates to the morphism
of the word itself carried along by isomorphisms of the ends, provided these match the four
duality morphisms and the morphisms of the coupons; crossings then match by naturality of the
braiding.

## Main results

* `Canon.SlicedTangle.evalPath_mapEnds`
* `Canon.SlicedTangle.evalPath_turned`
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w w' x x'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} {κ' : Type w'} {F : κ → C} {F' : κ' → C} {T : TangleEnd κ → TangleEnd κ'}

/-- Isomorphisms of the ends give one of the lines of ends. -/
def lineTurn (ι : ∀ a, endObject F a ≅ endObject F' (T a)) :
    ∀ l : List (TangleEnd κ), endsObject F l ≅ endsObject F' (l.map T)
  | [] => Iso.refl _
  | a :: l => tensorIso (ι a) (lineTurn ι l)

namespace SlicedTangle

variable [BraidedCategory C] [RibbonCategory C]

/-- An elementary tangle without coupons with new ends. -/
def Generator.turned (T : TangleEnd κ → TangleEnd C) :
    Generator κ (NoCoupon κ) → Generator C (CouponColour C) :=
  Generator.mapEnds T fun box => nomatch box

/-- A slice without coupons with new ends. -/
def Slice.turned (T : TangleEnd κ → TangleEnd C) (x : Slice κ (NoCoupon κ)) :
    Slice C (CouponColour C) :=
  x.mapEnds T fun box => nomatch box

section Turned

variable {T : TangleEnd κ → TangleEnd C} (hT : ∀ a, T a.flip = (T a).flip)
include hT

omit [BraidedCategory C] [RibbonCategory C] in
theorem IsPath.turned {t u : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}
    (h : IsPath t w u) : IsPath (t.map T) (w.map (Slice.turned T)) (u.map T) :=
  h.mapEnds T _ hT

end Turned

variable (hT : ∀ a, T a.flip = (T a).flip)

/-- The isomorphisms of the ends match the four duality morphisms. -/
structure MatchesDualities (ι : ∀ a, endObject F a ≅ endObject F' (T a)) : Prop where
  cup : ∀ a, cupMap F a ≫ ((ι a).hom ⊗ₘ (ι a.flip).hom) =
    cupMap F' (T a) ≫ _ ◁ eqToHom (congrArg _ (hT a).symm)
  cap : ∀ a, capMap F a = ((ι a).hom ⊗ₘ (ι a.flip).hom) ≫
    _ ◁ eqToHom (congrArg _ (hT a)) ≫ capMap F' (T a)

omit [RightRigidCategory C] [RibbonCategory C] [BraidedCategory C] in
lemma crossing_square {A B A' B' R R' : C} {i : A ⟶ A'} {j : B ⟶ B'} {k : R ⟶ R'}
    {c : A ⊗ B ⟶ B ⊗ A} {c' : A' ⊗ B' ⟶ B' ⊗ A'} (h : c ≫ (j ⊗ₘ i) = (i ⊗ₘ j) ≫ c') :
    (i ⊗ₘ j ⊗ₘ k) ≫ (α_ A' B' R').inv ≫ c' ▷ R' ≫ (α_ B' A' R').hom =
      ((α_ A B R).inv ≫ c ▷ R ≫ (α_ B A R).hom) ≫ (j ⊗ₘ i ⊗ₘ k) := by
  rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, ← h,
    ← whiskerRight_comp_tensorHom_assoc, associator_naturality]
  simp only [Category.assoc]

lemma cup_turned {a' b' : TangleEnd κ'} (hb : a'.flip = b') {X Y R Z : C}
    {i : X ⟶ endObject F' a'} {j : Y ⟶ endObject F' b'} {k : R ⟶ Z}
    {c : 𝟙_ C ⟶ X ⊗ Y}
    (h : c ≫ (i ⊗ₘ j) = cupMap F' a' ≫
      endObject F' a' ◁ eqToHom (congrArg _ hb))
    (q : endObject F' a' ⊗ endObject F' a'.flip ⊗ Z =
      endObject F' a' ⊗ endObject F' b' ⊗ Z) :
    k ≫ ((λ_ Z).inv ≫ cupMap F' a' ▷ Z ≫
        (α_ (endObject F' a') (endObject F' a'.flip) Z).hom) ≫ eqToHom q =
      ((λ_ R).inv ≫ c ▷ R ≫ (α_ X Y R).hom) ≫ (i ⊗ₘ j ⊗ₘ k) := by
  subst hb
  simp only [eqToHom_refl, whiskerLeft_id, Category.comp_id] at h ⊢
  simp only [Category.assoc]
  rw [← associator_naturality, whiskerRight_comp_tensorHom_assoc, h, tensorHom_def'_assoc,
    leftUnitor_inv_naturality_assoc]

lemma cap_turned {a' b' : TangleEnd κ'} (hb : b' = a'.flip) {X Y R Z : C}
    {i : X ⟶ endObject F' a'} {j : Y ⟶ endObject F' b'} {k : R ⟶ Z}
    {c : X ⊗ Y ⟶ 𝟙_ C}
    (h : c = (i ⊗ₘ j) ≫ endObject F' a' ◁ eqToHom (congrArg _ hb) ≫
      capMap F' a')
    (p : endObject F' a' ⊗ endObject F' b' ⊗ Z =
      endObject F' a' ⊗ endObject F' a'.flip ⊗ Z) :
    (i ⊗ₘ j ⊗ₘ k) ≫ eqToHom p ≫
        (α_ (endObject F' a') (endObject F' a'.flip) Z).inv ≫
          capMap F' a' ▷ Z ≫ (λ_ Z).hom =
      ((α_ X Y R).inv ≫ c ▷ R ≫ (λ_ R).hom) ≫ k := by
  subst hb
  simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp] at h ⊢
  simp only [Category.assoc]
  rw [associator_inv_naturality_assoc, tensorHom_def_assoc (i ⊗ₘ j), h, comp_whiskerRight_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] in
lemma cons_turned {A A' X Y X' Y' X₁ Y₁ : C} {i : A ⟶ A'} {p : X ⟶ X'} {q : Y ⟶ Y'}
    {f : X₁ ⟶ Y₁} {h : X ⟶ Y} (e : X' = X₁) (e' : Y₁ = Y')
    (ih : p ≫ eqToHom e ≫ f ≫ eqToHom e' = h ≫ q) (P : A' ⊗ X' = A' ⊗ X₁)
    (Q : A' ⊗ Y₁ = A' ⊗ Y') :
    (i ⊗ₘ p) ≫ eqToHom P ≫ A' ◁ f ≫ eqToHom Q = A ◁ h ≫ (i ⊗ₘ q) := by
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ih ⊢
  rw [tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, ih]

section Padding

variable (ι : ∀ a, endObject F a ≅ endObject F' (T a))

/-- The isomorphism of a joined line is that of its two parts. -/
theorem lineTurn_append : ∀ l r : List (TangleEnd κ),
    (lineTurn ι (l ++ r)).hom ≫ eqToHom (congrArg (endsObject F') List.map_append) ≫
        (tensorListAppendIso (endObject F') (l.map T) (r.map T)).hom =
      (tensorListAppendIso (endObject F) l r).hom ≫
        ((lineTurn ι l).hom ⊗ₘ (lineTurn ι r).hom)
  | [], r => by
    simp only [lineTurn, List.nil_append, eqToHom_refl, Category.id_comp,
      Iso.refl_hom, tensorListAppendIso_nil, Iso.symm_hom]
    exact (leftUnitor_inv_naturality _).trans (congrArg (_ ≫ ·) (id_tensorHom _ _).symm)
  | a :: l, r => by
    have key : ∀ {X X' Y P Q P' Q' : C} (e : X' = Y) {A A' : C} {i : A ⟶ A'} {p : X ⟶ X'}
        {g : Y ⟶ P' ⊗ Q'} {g₀ : X ⟶ P ⊗ Q} {u : P ⟶ P'} {v : Q ⟶ Q'},
        p ≫ eqToHom e ≫ g = g₀ ≫ (u ⊗ₘ v) → ∀ E : A' ⊗ X' = A' ⊗ Y,
          (i ⊗ₘ p) ≫ eqToHom E ≫ A' ◁ g ≫ (α_ A' P' Q').inv =
            (A ◁ g₀ ≫ (α_ A P Q).inv) ≫ ((i ⊗ₘ u) ⊗ₘ v) := by
      intro X X' Y P Q P' Q' e A A' i p g g₀ u v h E
      subst e
      simp only [eqToHom_refl, Category.id_comp] at h ⊢
      rw [tensorHom_comp_whiskerLeft_assoc, h, Category.assoc, ← associator_inv_naturality,
        whiskerLeft_comp_tensorHom_assoc]
    exact key (congrArg (endsObject F') List.map_append) (lineTurn_append l r)
      (congrArg (endObject F' (T a) ⊗ ·) (congrArg (endsObject F') List.map_append))

/-- Identities put beside a middle commute with the isomorphisms of the lines. -/
theorem padEnds_turned (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    {f : endsObject F s ⟶ endsObject F t} {f' : endsObject F' (s.map T) ⟶ endsObject F' (t.map T)}
    (h : (lineTurn ι s).hom ≫ f' = f ≫ (lineTurn ι t).hom) :
    (lineTurn ι (l ++ (s ++ r))).hom ≫ eqToHom (by simp) ≫
        padEnds F' (l.map T) (r.map T) f' ≫ eqToHom (by simp) =
      padEnds F l r f ≫ (lineTurn ι (l ++ (t ++ r))).hom := by
  induction l with
  | nil =>
    have hs := lineTurn_append ι s r
    have ht := lineTurn_append ι t r
    have p₀ : ∀ {D : Type w} (G : D → C) (r' : List (TangleEnd D)) {s' t' : List (TangleEnd D)}
        (f₀ : endsObject G s' ⟶ endsObject G t'), padEnds G [] r' f₀ =
          (tensorListAppendIso (endObject G) s' r').hom ≫ f₀ ▷ endsObject G r' ≫
            (tensorListAppendIso (endObject G) t' r').inv := fun G r' _ _ f₀ => by
      simp [padEnds, tensorListAppendIso_nil]
    have p₁ : padEnds F' [] (r.map T) f' =
        (tensorListAppendIso (endObject F') (s.map T) (r.map T)).hom ≫ f' ▷ _ ≫
          (tensorListAppendIso (endObject F') (t.map T) (r.map T)).inv := by
      simp [padEnds, tensorListAppendIso_nil]
    erw [p₁, p₀ F, ← cancel_mono (eqToHom (congrArg (endsObject F') (List.map_append (f := T))) ≫
      (tensorListAppendIso (endObject F') (t.map T) (r.map T)).hom)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id, Category.comp_id]
    erw [reassoc_of% hs, ht, Iso.inv_hom_id_assoc, tensorHom_comp_whiskerRight, h,
      whiskerRight_comp_tensorHom]
  | cons a l ih =>
    have hs : endsObject F' ((l ++ (s ++ r)).map T) =
        endsObject F' (l.map T ++ (s.map T ++ r.map T)) := by simp
    have ht : endsObject F' (l.map T ++ (t.map T ++ r.map T)) =
        endsObject F' ((l ++ (t ++ r)).map T) := by simp
    refine Eq.trans ?_ ((cons_turned hs ht ih (congrArg (endObject F' (T a) ⊗ ·) hs)
      (congrArg _ ht) (i := (ι a).hom)).trans (congrArg (· ≫ _) (padEnds_cons F a l r f).symm))
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (· ≫ _)
      (padEnds_cons F' (T a) (l.map T) (r.map T) f')))

end Padding

variable {hT} {ι : ∀ a, endObject F a ≅ endObject F' (T a)}

omit [RibbonCategory C] in
lemma crossingMap_turned (a b : TangleEnd κ) (o : Bool) :
    crossingMap F a b o ≫ ((ι b).hom ⊗ₘ (ι a).hom) =
      ((ι a).hom ⊗ₘ (ι b).hom) ≫ crossingMap F' (T a) (T b) o := by
  cases o
  · simp only [crossingMap]
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, BraidedCategory.braiding_naturality]
  · exact (BraidedCategory.braiding_naturality _ _).symm

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type x}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type x'}
  {G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)}
  {G' : ∀ ⦃s t : List (TangleEnd κ')⦄, Coupon' s t → (endsObject F' s ⟶ endsObject F' t)}
  {g : ∀ {s t : List (TangleEnd κ)}, Coupon s t → Coupon' (s.map T) (t.map T)}
  (hG : ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
    (lineTurn ι s).hom ≫ G' (g box) = G box ≫ (lineTurn ι t).hom)

include hG in
theorem eval_slice_mapEnds (hι : MatchesDualities hT ι) :
    ∀ (l : List (TangleEnd κ)) (x : Generator κ Coupon) (r : List (TangleEnd κ)),
      (lineTurn ι (Slice.src ⟨l, x, r⟩)).hom ≫
          eqToHom (congrArg _ (Slice.src_mapEnds T g hT _).symm) ≫
          (Slice.mapEnds T g ⟨l, x, r⟩).eval F' G' ≫
          eqToHom (congrArg _ (Slice.tgt_mapEnds T g hT _)) =
        Slice.eval F G ⟨l, x, r⟩ ≫ (lineTurn ι (Slice.tgt ⟨l, x, r⟩)).hom
  | [], .crossing a b o, r => by
    refine Eq.trans ?_ ((crossing_square (k := (lineTurn ι r).hom)
      (crossingMap_turned (ι := ι) a b o)).trans
        (congrArg (· ≫ _) (padEnds_crossing F G a b o r).symm))
    refine congrArg (_ ≫ ·) ?_
    refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    exact padEnds_crossing F' G' (T a) (T b) o (r.map T)
  | [], .cup a, r => by
    refine Eq.trans ?_ ((cup_turned (hT a).symm (k := (lineTurn ι r).hom) (hι.cup a)
      (congrArg (fun b => endObject F' (T a) ⊗ endObject F' b ⊗
        endsObject F' (r.map T)) (hT a).symm)).trans
        (congrArg (· ≫ _) (padEnds_cup F G a r).symm))
    refine congrArg (_ ≫ ·) ((Category.id_comp _).trans ?_)
    exact congrArg (· ≫ _) (padEnds_cup F' G' (T a) (r.map T))
  | [], .cap a, r => by
    refine Eq.trans ?_ ((cap_turned (hT a) (k := (lineTurn ι r).hom) (hι.cap a)
      (congrArg (fun b => endObject F' (T a) ⊗ endObject F' b ⊗
        endsObject F' (r.map T)) (hT a))).trans
        (congrArg (· ≫ _) (padEnds_cap F G a r).symm))
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Category.comp_id _).trans ?_))
    exact padEnds_cap F' G' (T a) (r.map T)
  | [], .coupon box, r => padEnds_turned ι [] r (hG box)
  | a :: l, x, r => by
    have hs := congrArg (endsObject F') (Slice.src_mapEnds T g hT ⟨l, x, r⟩).symm
    have ht := congrArg (endsObject F') (Slice.tgt_mapEnds T g hT ⟨l, x, r⟩)
    refine Eq.trans ?_ ((cons_turned hs ht (eval_slice_mapEnds hι l x r)
      (congrArg (endObject F' (T a) ⊗ ·) hs) (congrArg _ ht) (i := (ι a).hom)).trans
        (congrArg (· ≫ _) (padEnds_cons F a l r _).symm))
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (· ≫ _) (padEnds_cons F' (T a) _ _ _)))

include hG in
/-- **A word with new ends evaluates to the morphism of the word carried along isomorphisms of
the ends that match the duality morphisms and the coupons.** -/
theorem evalPath_mapEnds (hι : MatchesDualities hT ι) : ∀ {t u : List (TangleEnd κ)}
    {w : List (Slice κ Coupon)} (h : IsPath t w u)
    (h' : IsPath (t.map T) (w.map (Slice.mapEnds T g)) (u.map T)),
    (lineTurn ι t).hom ≫ evalPath F' G' _ h' = evalPath F G w h ≫ (lineTurn ι u).hom
  | t, u, [], h, h' => by
    obtain rfl : t = u := h
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | t, u, x :: w, h, h' => by
    obtain ⟨rfl, h₂⟩ := h
    obtain ⟨e₁, h₂'⟩ := h'
    have hs := Slice.tgt_mapEnds T g hT x
    have ih := evalPath_mapEnds hι h₂ (by rw [← hs]; exact h₂')
    have cast : ∀ {p p' q : List (TangleEnd κ')} (e : p = p')
        (k : IsPath p (w.map (Slice.mapEnds T g)) q) (k' : IsPath p' (w.map (Slice.mapEnds T g)) q),
        evalPath F' G' _ k = eqToHom (congrArg _ e) ≫ evalPath F' G' _ k' := by
      rintro p _ q rfl k k'
      exact (Category.id_comp _).symm
    simp only [List.map_cons, evalPath, eqToHom_refl, Category.id_comp, Category.assoc]
    rw [cast hs h₂' (by rw [← hs]; exact h₂'), ← ih, ← Category.assoc _ _ (evalPath _ _ _ _),
      ← Category.assoc _ (lineTurn ι x.tgt).hom,
      ← eval_slice_mapEnds hG hι x.left x.gen x.right]
    simp only [Category.assoc]

/-- A word without coupons with new ends evaluates to the morphism of the word carried along the
isomorphisms. -/
theorem evalPath_turned {T : TangleEnd κ → TangleEnd C} {hT : ∀ a, T a.flip = (T a).flip}
    {ι : ∀ a, endObject F a ≅ endObject _root_.id (T a)} (hι : MatchesDualities hT ι)
    {t u : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))} (h : IsPath t w u)
    (h' : IsPath (t.map T) (w.map (Slice.turned T)) (u.map T)) :
    (lineTurn ι t).hom ≫ evalPath _root_.id RenormalizedInvariant.couponColour _ h' =
      evalPath F (noCouponMap F) w h ≫ (lineTurn ι u).hom :=
  evalPath_mapEnds (fun _ _ box => nomatch box) hι h h'

end SlicedTangle

end Canon
