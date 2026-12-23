import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeAlgebra

/-!
# Values of the diagrams of states

Every morphism from the unit into a product of two lines of ends is, up to a non-zero scalar, a sum
of turns through colours of the level of the first line, each followed by one morphism on either
side. A turn through a colour absorbs the colour on both of its strands, and a morphism under the
colours of its ends is their composite. All is said for diagrams of coupons, without extrema and
crossings.

## Main definitions

* `Canon.Skein.branchDiagram`: a coupon with two upper ends, each continued by a coupon.
* `Canon.Skein.squareLine`, `Canon.Skein.identityStar`: coupons on the ends of a line.

## Main statements

* `Canon.Skein.SkeinColours.exists_middle_relation`: a morphism out of the unit through colours.
* `Canon.Skein.SkeinColours.exists_absorb_relation`: a turn absorbs its colour.
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.Skein

universe w v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Every morphism from the unit into a tensor product is the coevaluation of the first factor
followed by a morphism out of its dual. -/
theorem exists_eq_coevaluation_comp {X Y : V} (h : 𝟙_ V ⟶ X ⊗ Y) :
    ∃ φ : (Xᘁ : V) ⟶ Y, h = η_ X Xᘁ ≫ X ◁ φ := by
  refine ⟨(ρ_ _).inv ≫ (tensorLeftHomEquiv (𝟙_ V) X Xᘁ Y).symm h, ?_⟩
  conv_lhs => rw [← (tensorLeftHomEquiv (𝟙_ V) X Xᘁ Y).apply_symm_apply h]
  generalize (tensorLeftHomEquiv (𝟙_ V) X Xᘁ Y).symm h = g
  change (λ_ (𝟙_ V)).inv ≫ (η_ X Xᘁ) ▷ 𝟙_ V ≫ (α_ _ _ _).hom ≫ X ◁ g = _
  rw [whiskerLeft_comp]
  monoidal

/-- A coupon with two upper ends, each continued by a coupon, the left one first if the flag is
set. -/
def branchDiagram {x y : TangleEnd V} {l r : List (TangleEnd V)} (e : CouponColour V [] [x, y])
    (f : CouponColour V [x] l) (g : CouponColour V [y] r) :
    Bool → SlicedTangle V (CouponColour V) [] (l ++ r)
  | true => (couponDiagram e).comp
      (((couponDiagram f).whiskerRight [y]).comp ((couponDiagram g).whiskerLeft l))
  | false => (couponDiagram e).comp
      (((couponDiagram g).whiskerLeft [x]).comp ((couponDiagram f).whiskerRight r))

/-- An end morphism beside strands on its left. -/
lemma padLeft_singleton (a : TangleEnd V) {s t : List (TangleEnd V)}
    (g : endsObject id s ⟶ endsObject id t) :
    padLeft id [a] g = endObject id a ◁ g := by
  change (endObject id a ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ (endObject id a ⊗ 𝟙_ V) ◁ g ≫
    (α_ _ _ _).hom ≫ endObject id a ◁ (λ_ _).hom = _
  monoidal

/-- On every end of a line one coupon with an endomorphism of its object, from left to right. -/
def squareLine {α : Type*} (e : α → TangleEnd V) (P : ∀ a, endObject id (e a) ⟶ endObject id (e a))
    :
    ∀ s : List α, SlicedTangle V (CouponColour V) (s.map e) (s.map e)
  | [] => SlicedTangle.id []
  | a :: s =>
    ((couponDiagram (endColour (e a) (P a))).whiskerRight (s.map e)).comp
      ((squareLine e P s).whiskerLeft [e a])

/-- A coupon over coupons of identities on the ends of its lower line. -/
def identityStar (s : List (TangleEnd V)) (f : CouponColour V s []) :
    SlicedTangle V (CouponColour V) s [] :=
  ((squareLine id (fun a => 𝟙 (endObject id a)) s).copy (List.map_id s) (List.map_id s)).comp
    (couponDiagram f)

variable [BraidedCategory V] [RibbonCategory V]

/-- In either order the two coupons of a branching diagram act side by side. -/
theorem eval_branchDiagram {x y : TangleEnd V} {l r : List (TangleEnd V)}
    (e : CouponColour V [] [x, y]) (f : CouponColour V [x] l) (g : CouponColour V [y] r)
    (b : Bool) :
    (branchDiagram e f g b).eval id (fun _ _ k => k) =
      e ≫ (tensorListAppendIso (endObject id) [x] [y]).hom ≫ (f ⊗ₘ g) ≫
        (tensorListAppendIso (endObject id) l r).inv := by
  cases b
  all_goals
    refine (SlicedTangle.eval_comp id _ _ _).trans (congrArg₂ (· ≫ ·) (eval_couponDiagram e) ?_)
    refine (SlicedTangle.eval_comp id _ _ _).trans ?_
    simp only [SlicedTangle.eval_whiskerRight, SlicedTangle.eval_whiskerLeft, eval_couponDiagram,
      padLeft, padRight, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_def]
  exact congrArg (_ ≫ ·) (whisker_exchange_assoc _ _ _)

/-- The value of squares on a line with one more end. -/
theorem eval_squareLine_cons {α : Type*} (e : α → TangleEnd V)
    (P : ∀ a, endObject id (e a) ⟶ endObject id (e a)) (a : α) (s : List α) :
    (squareLine e P (a :: s)).eval id (fun _ _ g => g) =
      P a ⊗ₘ (squareLine e P s).eval id (fun _ _ g => g) := by
  refine (SlicedTangle.eval_comp id _ ((couponDiagram (endColour (e a) (P a))).whiskerRight
    (s.map e)) ((squareLine e P s).whiskerLeft [e a])).trans ?_
  rw [SlicedTangle.eval_whiskerRight, SlicedTangle.eval_whiskerLeft, eval_couponDiagram,
    padRight_endColour, padLeft_singleton]
  exact (tensorHom_def _ _).symm

/-- A coupon over identities has its own value. -/
theorem eval_identityStar (s : List (TangleEnd V)) (f : CouponColour V s []) :
    (identityStar s f).eval id (fun _ _ g => g) = f := by
  have key : ∀ t : List (TangleEnd V), (squareLine id (fun a => 𝟙 (endObject id a)) t).eval id
      (fun _ _ g => g) = 𝟙 (endsObject id (t.map id)) := by
    intro t
    induction t with
    | nil => exact SlicedTangle.eval_id _ _ _
    | cons a t ih =>
      refine (eval_squareLine_cons id _ a t).trans ?_
      rw [ih]
      exact id_tensorHom_id _ _
  refine (SlicedTangle.eval_comp id _ _ _).trans ?_
  rw [eval_couponDiagram, SlicedTangle.eval_copy, key]
  simp
  exact Category.id_comp f

/-- A coupon with identities on its two upper ends has its own value. -/
theorem eval_branchDiagram_id {x y : TangleEnd V} (e : CouponColour V [] [x, y]) (b : Bool) :
    (branchDiagram e (endColour x (𝟙 _)) (endColour y (𝟙 _)) b).eval id (fun _ _ g => g) = e := by
  rw [eval_branchDiagram]
  simp [endColour]
  exact Category.comp_id e

namespace SkeinColours

variable [Preadditive V] {R : Type w} [CommRing R] [Linear R V] (C : SkeinColours V R)

/-- A turn up through a colour followed by morphisms on its two ends. -/
theorem bendUp_comp (a : C.Colour) {l r : List (TangleEnd V)}
    (f : CouponColour V [(C.obj a, true)] l) (g : CouponColour V [(C.obj a, false)] r) :
    C.bendUp a ≫ (tensorListAppendIso (endObject id) [(C.obj a, true)] [(C.obj a, false)]).hom ≫
        (f ⊗ₘ g) =
      η_ (C.obj a) (C.obj a)ᘁ ≫ (C.proj a ⊗ₘ (C.proj a)ᘁ) ≫
        ((ρ_ (C.obj a)).inv ⊗ₘ (ρ_ (C.obj a)ᘁ).inv) ≫ (f ⊗ₘ g) := by
  rw [bendUp]
  change (η_ (C.obj a) (C.obj a)ᘁ ≫ (C.proj a ⊗ₘ (C.proj a)ᘁ) ≫
      C.obj a ◁ (ρ_ (C.obj a)ᘁ).inv) ≫
    (C.obj a ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ (f ⊗ₘ g) = _
  simp only [Category.assoc, tensorHom_def]
  monoidal

variable [MonoidalPreadditive V] [MonoidalLinear R V] [IsDomain R]

omit [BraidedCategory V] [RibbonCategory V] [IsDomain R] in
/-- A turn through an endomorphism that squares to a multiple of itself, its two strands continued
into a second object and its dual, is a turn of the second object. -/
private lemma turn_relation {A L Y : V} (P : A ⟶ A) (p : L ⟶ A) (i : A ⟶ L) (φ : (Lᘁ : V) ⟶ Y)
    (u : R) (h : P ≫ P = u • P) :
    η_ A Aᘁ ≫ (P ⊗ₘ Pᘁ) ≫ (i ⊗ₘ (pᘁ ≫ φ)) = u • (η_ L Lᘁ ≫ (p ≫ P ≫ i) ▷ Lᘁ ≫ L ◁ φ) := by
  have slide : η_ A Aᘁ ≫ A ◁ ((Pᘁ ≫ pᘁ) ≫ φ) = η_ L Lᘁ ≫ (p ≫ P) ▷ Lᘁ ≫ A ◁ φ := by
    rw [← comp_rightAdjointMate, whiskerLeft_comp, coevaluation_comp_rightAdjointMate_assoc]
  calc _ = η_ A Aᘁ ≫ A ◁ ((Pᘁ ≫ pᘁ) ≫ φ) ≫ (P ≫ i) ▷ Y := by
        rw [tensorHom_comp_tensorHom, tensorHom_def', ← Category.assoc (Pᘁ)]
    _ = η_ L Lᘁ ≫ (p ≫ (P ≫ P) ≫ i) ▷ Lᘁ ≫ L ◁ φ := by
        rw [← Category.assoc (η_ A Aᘁ), slide]
        simp only [Category.assoc, whisker_exchange]
        rw [← comp_whiskerRight_assoc]
        simp only [Category.assoc]
    _ = _ := by
        rw [h]
        simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight]

/-- A turn up through a colour absorbs the colour on both of its ends, up to a non-zero scalar. -/
theorem exists_absorb_relation (a : C.Colour) : ∃ r : R, r ≠ 0 ∧ ∀ b,
    (branchDiagram (C.bendUp a) (endColour (C.obj a, true) (C.endProj (a, true)))
      (endColour (C.obj a, false) (C.endProj (a, false))) b).eval id (fun _ _ g => g) =
      r • C.bendUp a := by
  obtain ⟨r, hr, h⟩ := C.exists_pairProj_comp a a
  refine ⟨r, hr, fun b => ?_⟩
  rw [eval_branchDiagram, reassoc_of% C.bendUp_comp a]
  calc _ = η_ (C.obj a) (C.obj a)ᘁ ≫ ((C.proj a ⊗ₘ (C.proj a)ᘁ) ≫ (C.proj a ⊗ₘ (C.proj a)ᘁ)) ≫
        (C.bandIso a a).hom := by
        change (η_ _ _ ≫ (C.proj a ⊗ₘ (C.proj a)ᘁ) ≫ ((ρ_ _).inv ⊗ₘ (ρ_ _).inv) ≫
          (C.proj a ▷ 𝟙_ V ⊗ₘ (C.proj a)ᘁ ▷ 𝟙_ V)) ≫
            ((α_ _ _ _).hom ≫ C.obj a ◁ (λ_ _).hom) = _
        change _ = η_ _ _ ≫ _ ≫ C.obj a ◁ (ρ_ (C.obj a)ᘁ).inv
        simp only [tensorHom_def]
        monoidal
    _ = _ := by
        rw [h, bendUp, Linear.smul_comp, Linear.comp_smul]
        rfl

/-- Every morphism from the unit into two lines of ends is, up to a non-zero scalar, a sum of turns
through colours of the level of the first line, each followed by a morphism on either side. -/
theorem exists_middle_relation (l r : List (TangleEnd V)) (h : CouponColour V [] (l ++ r)) :
    ∃ (c : R) (m : ℕ) (a : Fin m → C.Colour) (f : ∀ k, CouponColour V [(C.obj (a k), true)] l)
      (g : ∀ k, CouponColour V [(C.obj (a k), false)] r), c ≠ 0 ∧
      (∀ k, a k ∈ C.colours (C.lvl (endsObject id l))) ∧
      ∀ b : Fin m → Bool,
        c • h = ∑ k, (branchDiagram (C.bendUp (a k)) (f k) (g k) (b k)).eval id
          (fun _ _ g => g) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_eq_coevaluation_comp (V := V)
    (h ≫ (tensorListAppendIso (endObject id) l r).hom)
  obtain ⟨c, m, a, p, i, hc, ha, hdec⟩ := C.exists_decomposition (endsObject id l)
  choose u hu hsq using fun k => C.exists_proj_comp (a k)
  let w : Fin m → R := fun k => ∏ j ∈ Finset.univ.erase k, u j
  let f : ∀ k, CouponColour V [(C.obj (a k), true)] l := fun k => (ρ_ _).hom ≫ i k
  let g : ∀ k, CouponColour V [(C.obj (a k), false)] r := fun k =>
    w k • ((ρ_ _).hom ≫ (p k)ᘁ ≫ φ)
  refine ⟨(∏ j, u j) * c, m, a, f, g,
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hu j) hc, ha, fun b => ?_⟩
  have key : ∀ k, (branchDiagram (C.bendUp (a k)) (f k) (g k) (b k)).eval id (fun _ _ g => g) =
      (∏ j, u j) • ((η_ (endsObject id l) (endsObject id l)ᘁ ≫
        (p k ≫ C.proj (a k) ≫ i k) ▷ _ ≫ endsObject id l ◁ φ) ≫
          (tensorListAppendIso (endObject id) l r).inv) := by
    intro k
    rw [eval_branchDiagram, reassoc_of% C.bendUp_comp (a k)]
    have e : η_ (C.obj (a k)) (C.obj (a k))ᘁ ≫ (C.proj (a k) ⊗ₘ (C.proj (a k))ᘁ) ≫
        ((ρ_ (C.obj (a k))).inv ⊗ₘ (ρ_ (C.obj (a k))ᘁ).inv) ≫ (f k ⊗ₘ g k) =
        (w k * u k) • (η_ (endsObject id l) (endsObject id l)ᘁ ≫
          (p k ≫ C.proj (a k) ≫ i k) ▷ _ ≫ endsObject id l ◁ φ) := by
      have hf : (ρ_ (C.obj (a k))).inv ≫ f k = i k := (ρ_ _).inv_hom_id_assoc _
      have hg : (ρ_ (C.obj (a k))ᘁ).inv ≫ g k = w k • ((p k)ᘁ ≫ φ) :=
        (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (w k • ·) ((ρ_ _).inv_hom_id_assoc _))
      calc _ = η_ (C.obj (a k)) (C.obj (a k))ᘁ ≫ (C.proj (a k) ⊗ₘ (C.proj (a k))ᘁ) ≫
            (i k ⊗ₘ w k • ((p k)ᘁ ≫ φ)) :=
            congrArg (_ ≫ _ ≫ ·) ((tensorHom_comp_tensorHom _ _ _ _).trans
              (congrArg₂ (· ⊗ₘ ·) hf hg))
        _ = w k • (η_ (C.obj (a k)) (C.obj (a k))ᘁ ≫ (C.proj (a k) ⊗ₘ (C.proj (a k))ᘁ) ≫
            (i k ⊗ₘ ((p k)ᘁ ≫ φ))) := by
            simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
        _ = _ := by rw [turn_relation _ _ _ φ _ (hsq k), smul_smul]
    rw [e]
    refine (Linear.smul_comp _ _ _ _ _ _).trans ?_
    exact congrArg (· • _) (Finset.prod_erase_mul Finset.univ u (Finset.mem_univ k))
  refine (mul_smul _ _ h).trans (Eq.trans (congrArg ((∏ j, u j) • ·) ?_)
    (Finset.smul_sum.trans (Finset.sum_congr rfl fun k _ => (key k).symm)))
  have h₁ : c • h = (η_ (endsObject id l) (endsObject id l)ᘁ ≫
      (c • 𝟙 (endsObject id l)) ▷ _ ≫ endsObject id l ◁ φ) ≫
        (tensorListAppendIso (endObject id) l r).inv := by
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, ← hφ]
    refine Eq.trans ?_ (Linear.smul_comp _ _ _ _ _ _).symm
    exact (congrArg (c • ·) ((Category.assoc h _ _).trans
      ((congrArg (h ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id h)))).symm
  refine h₁.trans ?_
  rw [hdec, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Preadditive.sum_comp _ _ _

end SkeinColours

end Canon.Skein

end
