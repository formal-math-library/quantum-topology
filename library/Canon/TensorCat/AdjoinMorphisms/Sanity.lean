/-
Tests for the category of ribbon graphs.
-/
import Canon.Lemmas.Homfly.SUNSkein.CouponTangles
import Canon.Lemmas.FurtherNotions.CouponGraphs.Space
import Canon.Lemmas.Tangle.Ribbon.SignedCountHom
import Canon.Lemmas.Tangle.Ribbon.TrefoilUnknot
import Canon.Lemmas.Tangle.Ribbon.WritheWeight
import Canon.Tangle.FramedRibbon.Sanity

/-!
# Tests: ribbon graphs

* Expressions are free, and isotopic exactly when they have the same values in all braided
  categories, for all values of the coupons.
* Framed tangles that are not isotopic stay different ribbon graphs, the trefoil and the unknot with
  any framings for example.  Isotopic graphs have the same number of coupons of each kind.
* Every ribbon graph is made of framed tangles and coupons.  Between which rows of ends there are
  ribbon graphs is computed, for the special ribbon graphs with `N` strands at each coupon too.
* The ribbon graphs form a ribbon category, whose tensor product, crossings, full turns, cups and
  caps are those of the framed tangles; a strand is not its own dual.  The dual of a coupon is the
  coupon turned round.
* Strands below a coupon can be turned and freed over it when nothing ends at its upper side, but a
  coupon with one strand at each side holds them.
* The functor of Reshetikhin and Turaev: every object of a ribbon category, with any values of the
  coupons, gives a ribbon functor on the ribbon graphs, and only one.
* The morphisms are the ribbon graphs in space: the ribbon graphs in the cube with coupons of the
  given kinds, up to deformation, with their composition, tensor product, crossings and full turns.
-/

noncomputable section

namespace TensorCat.WithCouponsTest

open CategoryTheory MonoidalCategory TangleB

universe w v u

/-! ### Expressions -/

section Expressions

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {dom cod : ι → C}

/-- **Expressions are free.**  Let morphisms of `C` and coupons have values, and let values be
composed and tensored in any way.  Then every expression has exactly one value. -/
theorem existsUnique_value {T : C → C → Type*} (o : ∀ {X Y}, (X ⟶ Y) → T X Y)
    (c : ∀ i, T (dom i) (cod i)) (m : ∀ {X Y Z}, T X Y → T Y Z → T X Z)
    (t : ∀ {X Y X' Y'}, T X Y → T X' Y' → T (X ⊗ X') (Y ⊗ Y')) :
    ∃! v : ∀ X Y, CouponExpr dom cod X Y → T X Y,
      (∀ X Y (f : X ⟶ Y), v X Y (.of f) = o f) ∧ (∀ i, v _ _ (.coupon i) = c i) ∧
      (∀ X Y Z (f : CouponExpr dom cod X Y) (g : CouponExpr dom cod Y Z),
        v X Z (f.comp g) = m (v X Y f) (v Y Z g)) ∧
      ∀ X Y X' Y' (f : CouponExpr dom cod X Y) (g : CouponExpr dom cod X' Y'),
        v _ _ (f.tensor g) = t (v X Y f) (v X' Y' g) := by
  refine ⟨fun X Y f => CouponExpr.rec (fun f => o f) c (fun _ _ x y => m x y)
    (fun _ _ x y => t x y) f, ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩, fun v ⟨ho, hc, hm, ht⟩ => ?_⟩
  funext X Y f
  induction f with
  | of f => exact ho _ _ f
  | coupon i => exact hc i
  | comp f g ihf ihg => exact (hm _ _ _ f g).trans (congrArg₂ _ ihf ihg)
  | tensor f g ihf ihg => exact (ht _ _ _ _ f g).trans (congrArg₂ _ ihf ihg)

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The kinds of the coupons of an expression. -/
def kinds : {X Y : C} → CouponExpr dom cod X Y → Multiset ι
  | _, _, .of _ => 0
  | _, _, .coupon i => {i}
  | _, _, .comp f g => kinds f + kinds g
  | _, _, .tensor f g => kinds f + kinds g

/-- Isotopic expressions have the same number of coupons of each kind. -/
theorem kinds_eq {X Y : C} {f g : CouponExpr dom cod X Y} (h : CouponExpr.Isotopic θ f g) :
    kinds f = kinds g := by
  induction h with
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' | tensor_congr _ _ ih ih' => exact congrArg₂ _ ih ih'
  | _ => simp only [kinds, zero_add, add_zero, add_assoc, add_comm, add_left_comm]

/-- Without coupons, expressions are isotopic exactly when they have the same value in `C`. -/
theorem isotopic_iff_value_eq [IsEmpty ι] {X Y : C} (f g : CouponExpr dom cod X Y) :
    CouponExpr.Isotopic θ f g ↔ WithCoupons.exprValue (𝟭 C) (fun i => isEmptyElim i) f =
      WithCoupons.exprValue (𝟭 C) (fun i => isEmptyElim i) g := by
  have h {X Y : C} (e : CouponExpr dom cod X Y) :
      CouponExpr.Isotopic θ e (.of (WithCoupons.exprValue (𝟭 C) (fun i => isEmptyElim i) e)) := by
    induction e with
    | of f => exact .refl _
    | coupon i => exact isEmptyElim i
    | comp f g ihf ihg => exact (ihf.comp_congr ihg).trans (CouponExpr.Isotopic.of_comp _ _).symm
    | tensor f g ihf ihg =>
      have e : WithCoupons.exprValue (𝟭 C) (fun i => isEmptyElim i) (f.tensor g) =
        (WithCoupons.exprValue (𝟭 C) (fun i => isEmptyElim i) f ⊗ₘ
          WithCoupons.exprValue (𝟭 C) (fun i => isEmptyElim i) g) := by
        simp [WithCoupons.exprValue]
      rw [e]
      exact (ihf.tensor_congr ihg).trans (CouponExpr.Isotopic.of_tensor _ _).symm
  exact ⟨WithCoupons.exprValue_eq_of_isotopic (𝟭 C) _ (θ' := θ) fun _ => rfl,
    fun e => (h f).trans (e ▸ (h g).symm)⟩

end Expressions

variable {ι : Type w} {dom cod : ι → FT}

/-- **Isotopy is equality of all values.**  Expressions are isotopic exactly when they have the same
value under every braided functor that respects the full turns, for all values of the coupons. -/
theorem isotopic_iff_forall_value {X Y : FT} (f g : CouponExpr dom cod X Y) :
    CouponExpr.Isotopic FT.twist f g ↔ ∀ (D : Type) [Category.{w} D] [MonoidalCategory D]
      [BraidedCategory D] (θD : 𝟭 D ≅ 𝟭 D) (F : FT ⥤ D) [F.Braided],
      (∀ X, F.map (FT.twist.hom.app X) = θD.hom.app (F.obj X)) →
        ∀ t : ∀ i, F.obj (dom i) ⟶ F.obj (cod i),
          WithCoupons.exprValue F t f = WithCoupons.exprValue F t g := by
  refine ⟨fun h D _ _ _ θD F _ hθ t => WithCoupons.exprValue_eq_of_isotopic F t hθ h, fun h => ?_⟩
  have key {X Y : FT} (e : CouponExpr dom cod X Y) :
      WithCoupons.exprValue WithCoupons.inclusion (fun i => WithCoupons.coupon i) e =
        (Quotient.mk (WithCoupons.setoid FT.twist dom cod X Y) e) := by
    induction e with
    | of f => rfl
    | coupon i => rfl
    | comp f g ihf ihg => exact congrArg₂ (· ≫ ·) ihf ihg
    | tensor f g ihf ihg =>
      change 𝟙 _ ≫ (_ ⊗ₘ _) ≫ 𝟙 _ = _
      rw [Category.id_comp, Category.comp_id, ihf, ihg]
      rfl
  exact Quotient.exact ((key f).symm.trans ((h (WithCoupons dom cod) WithCoupons.twist
    WithCoupons.inclusion (fun _ => rfl) fun i => WithCoupons.coupon i).trans (key g)))

/-! ### Isotopy classes -/

/-- Framed tangles that are not isotopic stay different, whatever coupons there are. -/
theorem inclusion_map_injective {X Y : FT} : Function.Injective
    fun f : X ⟶ Y => (WithCoupons.inclusion : FT ⥤ WithCoupons dom cod).map f :=
  WithCoupons.of_injective

/-- **A trefoil is not an unknot**: the closure of three crossings of two strands is not the closure
of one strand, whatever numbers `m` and `n` of full turns the strands have. -/
theorem trefoil_ne_unknot (m n : ℤ) :
    let P : FT := FT.of [true]
    let F : FT ⥤ WithCoupons dom cod := WithCoupons.inclusion
    F.map (ribbonTrace FT.twist (FT.turnedStrand m ▷ P ≫ (β_ P P).hom ≫ (β_ P P).hom ≫
      (β_ P P).hom)) ≠ F.map (ribbonTrace FT.twist (FT.turnedStrand n)) :=
  inclusion_map_injective.ne (FT.trefoil_ne_unknot m n)

/-- Coupons of different kinds are different graphs, also when they have the same ends. -/
theorem coupon_injective (X Y : FT) : Function.Injective fun i : ι =>
    WithCoupons.coupon (dom := fun _ : ι => X) (cod := fun _ => Y) i := fun _ _ h =>
  Multiset.singleton_inj.1 (congrArg (Quotient.lift kinds fun _ _ => kinds_eq) h)

/-! ### Objects and morphisms -/

/-- An object is nothing but a row of signs. -/
theorem inclusion_obj_bijective :
    Function.Bijective (WithCoupons.inclusion : FT ⥤ WithCoupons dom cod).obj :=
  Function.bijective_id

/-- Every ribbon graph is made of framed tangles and coupons: what holds for them, for composites
and for tensor products holds for every ribbon graph. -/
theorem induction_on_generators {P : ∀ X Y : WithCoupons dom cod, (X ⟶ Y) → Prop}
    (hof : ∀ (X Y : FT) (f : X ⟶ Y), P _ _ (WithCoupons.inclusion.map f))
    (hcoupon : ∀ i, P _ _ (WithCoupons.coupon i))
    (hcomp : ∀ (X Y Z : WithCoupons dom cod) (f : X ⟶ Y) (g : Y ⟶ Z),
      P X Y f → P Y Z g → P X Z (f ≫ g))
    (htensor : ∀ (X Y X' Y' : WithCoupons dom cod) (f : X ⟶ Y) (g : X' ⟶ Y'),
      P X Y f → P X' Y' g → P (X ⊗ X') (Y ⊗ Y') (f ⊗ₘ g))
    (X Y : WithCoupons dom cod) (f : X ⟶ Y) : P X Y f :=
  WithCoupons.hom_induction (P := fun {X Y} f => P X Y f) (hof _ _) hcoupon (hcomp _ _ _)
    (htensor _ _ _ _) f

/-- **Between which rows there are ribbon graphs**: the number of upward minus downward ends changes
by what the coupons add to it. -/
theorem nonempty_hom_iff (X Y : FT) :
    Nonempty ((WithCoupons.inclusion.obj X : WithCoupons dom cod) ⟶ WithCoupons.inclusion.obj Y) ↔
      FT.degree Y - FT.degree X ∈
        AddSubmonoid.closure (Set.range fun i => FT.degree (cod i) - FT.degree (dom i)) := by
  constructor
  · rintro ⟨f⟩
    refine induction_on_generators
      (P := fun X Y _ => FT.degree (WithCoupons.ends Y) - FT.degree (WithCoupons.ends X) ∈
      AddSubmonoid.closure (Set.range fun i => FT.degree (cod i) - FT.degree (dom i)))
      (fun X Y f => show FT.degree Y - FT.degree X ∈ _ by
        rw [FT.degree_eq f, sub_self]; exact zero_mem _)
      (fun i => AddSubmonoid.subset_closure ⟨i, rfl⟩)
      (fun _ _ _ _ _ hf hg => by simpa using add_mem hf hg)
      (fun X Y X' Y' _ _ hf hg => ?_) _ _ f
    have := add_mem hf hg
    rwa [← add_sub_add_comm, ← FT.degree_tensor, ← FT.degree_tensor] at this
  · intro h
    generalize hn : FT.degree Y - FT.degree X = n at h
    induction h using AddSubmonoid.closure_induction generalizing X Y with
    | mem n hi =>
      obtain ⟨i, rfl⟩ := hi
      obtain ⟨u, hu⟩ := FT.exists_degree_eq (FT.degree X - FT.degree (dom i))
      obtain ⟨f⟩ := FT.nonempty_hom_iff.2 (show FT.degree X = FT.degree (dom i ⊗ u) by
        rw [FT.degree_tensor]; omega)
      obtain ⟨g⟩ := FT.nonempty_hom_iff.2 (show FT.degree (cod i ⊗ u) = FT.degree Y by
        rw [FT.degree_tensor]; dsimp only at hn; omega)
      exact ⟨WithCoupons.inclusion.map f ≫ WithCoupons.coupon i ▷ WithCoupons.inclusion.obj u ≫
        WithCoupons.inclusion.map g⟩
    | zero =>
      obtain ⟨f⟩ := FT.nonempty_hom_iff.2 (sub_eq_zero.1 hn).symm
      exact ⟨WithCoupons.inclusion.map f⟩
    | add m n _ _ ihm ihn =>
      obtain ⟨u, hu⟩ := FT.exists_degree_eq (FT.degree X + m)
      obtain ⟨f⟩ := ihm X u (by omega)
      obtain ⟨g⟩ := ihn u Y (by omega)
      exact ⟨f ≫ g⟩

/-- The special ribbon graphs: `N` strands go up into a coupon of the kind `true`, and `N` strands
come up out of a coupon of the kind `false`. -/
abbrev Special (N : ℕ) := WithCoupons
  (fun b : Bool => FT.of (if b then List.replicate N false else []))
  (fun b : Bool => FT.of (if b then [] else List.replicate N false))

/-- There are special ribbon graphs between two rows exactly when the difference of their numbers of
upward minus downward ends is a multiple of `N`. -/
theorem nonempty_special_iff {N : ℕ} (X Y : FT) :
    Nonempty ((WithCoupons.inclusion.obj X : Special N) ⟶ WithCoupons.inclusion.obj Y) ↔
      (N : ℤ) ∣ FT.degree Y - FT.degree X := by
  have h : (Set.range fun b : Bool => FT.degree (FT.of (if b then [] else List.replicate N false)) -
      FT.degree (FT.of (if b then List.replicate N false else []))) = {(N : ℤ), -(N : ℤ)} := by
    ext n
    simp [FT.degree, signedCount, FT.of, List.count_replicate]
  rw [nonempty_hom_iff, h]
  refine ⟨fun h => Int.mem_zmultiples_iff.1 ((AddSubmonoid.closure_le
    (S := (AddSubgroup.zmultiples (N : ℤ)).toAddSubmonoid)).2 ?_ h), fun ⟨k, hk⟩ => ?_⟩
  · rintro _ (rfl | rfl) <;> simp
  · rw [hk]
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa [mul_comm] using nsmul_mem (AddSubmonoid.subset_closure
        (show (N : ℤ) ∈ ({(N : ℤ), -(N : ℤ)} : Set ℤ) by simp)) n
    · simpa [mul_comm] using nsmul_mem (AddSubmonoid.subset_closure
        (show -(N : ℤ) ∈ ({(N : ℤ), -(N : ℤ)} : Set ℤ) by simp)) n

/-! ### The ribbon category -/

section Inclusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {dom cod : ι → C}

/-- The inclusion of a braided category, such as the framed tangles, in the category with coupons
keeps tensor products and crossings. -/
theorem inclusion_strict {X Y X' Y' Z : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    let F : C ⥤ AdjoinMorphisms θ dom cod := WithCoupons.inclusion
    F.obj (X ⊗ X') = F.obj X ⊗ F.obj X' ∧ F.obj (𝟙_ C) = 𝟙_ _ ∧
      F.map (f ⊗ₘ g) = F.map f ⊗ₘ F.map g ∧
      F.map (α_ X Y Z).hom = (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ∧
      F.map (λ_ X).hom = (λ_ (F.obj X)).hom ∧ F.map (ρ_ X).hom = (ρ_ (F.obj X)).hom ∧
      F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom :=
  ⟨rfl, rfl, (WithCoupons.of_tensorHom (X := WithCoupons.inclusion.obj X)
    (Y := WithCoupons.inclusion.obj Y) (X' := WithCoupons.inclusion.obj X')
    (Y' := WithCoupons.inclusion.obj Y') f g).symm, rfl, rfl, rfl, rfl⟩

/-- The inclusion keeps duals, cups and caps. -/
theorem inclusion_rightDual [RightRigidCategory C] (X : C) :
    let F : C ⥤ AdjoinMorphisms θ dom cod := WithCoupons.inclusion
    F.obj Xᘁ = (F.obj X)ᘁ ∧ F.map (η_ X Xᘁ) = η_ (F.obj X) (F.obj X)ᘁ ∧
      F.map (ε_ X Xᘁ) = ε_ (F.obj X) (F.obj X)ᘁ :=
  ⟨rfl, rfl, rfl⟩

end Inclusion

/-- The twist of a row of strands is their full turn. -/
theorem twist_app (X : FT) : WithCoupons.twist.hom.app (WithCoupons.inclusion.obj X) =
    (WithCoupons.inclusion : FT ⥤ WithCoupons dom cod).map (FT.twist.hom.app X) :=
  rfl

/-- **The ribbon graphs form a ribbon category**: the full turn of two rows side by side is the full
turn of each row followed by a double crossing, and the full turn of the dual row is the dual of the
full turn. -/
theorem isRibbon_twist : IsRibbon (WithCoupons.twist (dom := dom) (cod := cod)) :=
  WithCoupons.isRibbon_twist

/-- The dual of a row is the reversed row of the opposite signs, so no strand is its own dual. -/
theorem rightDual_eq (v : List Bool) :
    let F : FT ⥤ WithCoupons dom cod := WithCoupons.inclusion
    (F.obj (FT.of v))ᘁ = F.obj (FT.of (v.map (!·)).reverse) := by
  change ((FT.of v)ᘁ : FT) = _
  induction v with
  | nil => rfl
  | cons s v ih =>
    rw [List.map_cons, List.reverse_cons]
    exact congrArg (· ++ [!s]) ih

/-- The coevaluation of a strand is a cup and its evaluation a cap, both without turns. -/
theorem cup_strand (s : Bool) :
    let F : FT ⥤ WithCoupons dom cod := WithCoupons.inclusion
    let P := F.obj (FT.of [s])
    η_ P Pᘁ = F.map (FramedHom.cup s : 𝟙_ FT ⟶ FT.of [s] ⊗ FT.of [!s]) ∧
      ε_ P Pᘁ = F.map (FramedHom.cap s : FT.of [!s] ⊗ FT.of [s] ⟶ 𝟙_ FT) :=
  ⟨congrArg WithCoupons.inclusion.map (FramedRibbonSanity.coevaluation_singleton s),
    congrArg WithCoupons.inclusion.map (FramedRibbonSanity.evaluation_singleton s)⟩

/-- The cups of a row are nested: that of the first strand lies round those of the others. -/
theorem cups_nested (s : Bool) (Y : WithCoupons dom cod) :
    let P : WithCoupons dom cod := WithCoupons.inclusion.obj (FT.of [s])
    η_ (P ⊗ Y) (P ⊗ Y)ᘁ = (η_ P Pᘁ ≫ P ◁ ((λ_ _).inv ≫ η_ Y Yᘁ ▷ Pᘁ ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv : 𝟙_ _ ⟶ (P ⊗ Y) ⊗ Yᘁ ⊗ Pᘁ) := by
  intro P
  let Z := WithCoupons.ends Y
  let _ := FT.strandPairing s
  have h : η_ (FT.of [s] ⊗ Z) (Zᘁ ⊗ FT.of [!s]) = η_ (FT.of [s]) (FT.of [!s]) ≫
      FT.of [s] ◁ ((λ_ _).inv ≫ η_ Z Zᘁ ▷ FT.of [!s] ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by
    rw [ExactPairing.tensor_coevaluation]
    monoidal
  rw [show η_ P Pᘁ = _ from (cup_strand s).1]
  change WithCoupons.of _ =
    WithCoupons.of _ ≫ P ◁ (WithCoupons.of _ ≫ WithCoupons.of _ ▷ _ ≫ WithCoupons.of _) ≫
      WithCoupons.of _
  erw [WithCoupons.of_whiskerRight (C := FT), WithCoupons.of_comp (C := FT),
    WithCoupons.of_comp (C := FT), WithCoupons.whiskerLeft_of (C := FT),
    WithCoupons.of_comp (C := FT), WithCoupons.of_comp (C := FT)]
  exact congrArg WithCoupons.of h

/-- **Duals of coupons.**  When the coupons are filled with framed tangles `t i`, a coupon that is
turned round by cups and caps is filled with the tangle turned round. -/
theorem fill_mate_coupon (t : ∀ i, dom i ⟶ cod i) (i : ι) :
    let F : WithCoupons dom cod ⥤ FT := WithCoupons.lift (𝟭 FT) t (θ' := FT.twist) fun _ => rfl
    F.map (WithCoupons.coupon i) = t i ∧
      F.map (rightAdjointMate (WithCoupons.coupon i)) = rightAdjointMate (t i) := by
  intro F
  have hl (X : WithCoupons dom cod) {Y Z : WithCoupons dom cod} (f : Y ⟶ Z) :
      F.map (X ◁ f) = F.obj X ◁ F.map f :=
    (Functor.Monoidal.map_whiskerLeft F X f).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hr {X Y : WithCoupons dom cod} (f : X ⟶ Y) (Z : WithCoupons dom cod) :
      F.map (f ▷ Z) = F.map f ▷ F.obj Z :=
    (Functor.Monoidal.map_whiskerRight F f Z).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  refine ⟨rfl, ?_⟩
  simp only [rightAdjointMate, Functor.map_comp, hl, hr]
  rfl

/-- When nothing ends at the upper side of a coupon, a full turn of the strands below it is undone
by turning the coupon, and a row `Z` that winds round them slips off over the coupon. -/
theorem free_coupon (X : FT) (Z : WithCoupons (fun _ : Unit => X) fun _ => 𝟙_ FT) :
    let c : WithCoupons.inclusion.obj X ⟶ 𝟙_ (WithCoupons (fun _ : Unit => X) fun _ => 𝟙_ FT) :=
      WithCoupons.coupon ()
    WithCoupons.twist.hom.app _ ≫ c = c ∧
      (β_ _ Z).hom ≫ (β_ Z _).hom ≫ (c ▷ Z) = c ▷ Z := by
  intro c
  constructor
  · refine (WithCoupons.twist.hom.naturality c).symm.trans ?_
    rw [isRibbon_twist.1.app_unit]
    exact Category.comp_id c
  · rw [← BraidedCategory.braiding_naturality_right,
      ← BraidedCategory.braiding_naturality_left_assoc]
    simp

/-- A coupon with one strand below it and one above it holds them: neither can a full turn of the
strand be undone, nor can a second strand that winds round it be freed. -/
theorem held_coupon :
    let P : WithCoupons (fun _ : Unit => FT.of [false]) fun _ => FT.of [false] :=
      WithCoupons.inclusion.obj (FT.of [false])
    let c : P ⟶ P := WithCoupons.coupon ()
    WithCoupons.twist.hom.app P ≫ c ≠ c ∧ (β_ P P).hom ≫ (β_ P P).hom ≫ (c ▷ P) ≠ c ▷ P := by
  intro P c
  obtain ⟨ψ, h1, hm, -, -, hθ, hβ⟩ := FT.exists_writheWeight
  let F := WithCoupons.lift (𝟭 FT) (dom := fun _ : Unit => FT.of [false])
    (cod := fun _ => FT.of [false]) (fun _ => 𝟙 _) (θ' := FT.twist) fun _ => rfl
  have hc : F.map (c ▷ P) = 𝟙 _ := by
    rw [Functor.Monoidal.map_whiskerRight, show F.map c = 𝟙 (F.obj P) from rfl, id_whiskerRight,
      Category.id_comp, Functor.Monoidal.δ_μ]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have h2 : FT.twist.hom.app (FT.of [false]) = 𝟙 _ :=
      (Category.comp_id _).symm.trans (congrArg F.map e)
    have h3 := hθ.symm.trans ((congrArg ψ h2).trans (h1 _))
    norm_num at h3
  · have e' := congrArg F.map e
    rw [F.map_comp, F.map_comp, hc, Category.comp_id] at e'
    have h2 : (β_ (FT.of [false]) (FT.of [false])).hom ≫ (β_ _ _).hom = 𝟙 _ := e'
    have h3 := (hm _ _).symm.trans ((congrArg ψ h2).trans (h1 _))
    rw [hβ] at h3
    norm_num at h3

/-! ### Values of ribbon graphs -/

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] [RigidCategory D]
  {θD : 𝟭 D ≅ 𝟭 D}

/-- **The functor of Reshetikhin and Turaev.**  Let `V` be an object of a ribbon category `D`.
There is a ribbon functor `F₀` on the framed tangles with the value `V` at the strand, and for all
values `t i` of the coupons there is a ribbon functor on the ribbon graphs that extends it and has
these values. -/
theorem exists_isRibbonFunctor (hD : IsRibbon θD) (V : D) :
    ∃ (F₀ : FT ⥤ D) (_ : F₀.Braided), F₀.obj (FT.of [true]) = V ∧
      ∀ t : ∀ i, F₀.obj (dom i) ⟶ F₀.obj (cod i),
        ∃ (F : WithCoupons dom cod ⥤ D) (_ : F.Braided),
          IsRibbonFunctor F WithCoupons.twist θD ∧
            ∃ α : WithCoupons.inclusion ⋙ F ≅ F₀, NatTrans.IsMonoidal α.hom ∧
              ∀ i, F.map (WithCoupons.coupon i) ≫ α.hom.app (cod i) = α.hom.app (dom i) ≫ t i := by
  obtain ⟨F₀, i₀, h₀, hV⟩ := FT.exists_isRibbonFunctor θD hD V
  exact ⟨F₀, i₀, hV, WithCoupons.exists_isRibbonFunctor θD F₀ h₀⟩

omit [BraidedCategory D] [RigidCategory D] in
/-- There is only one such functor: an isomorphism of two monoidal functors on the framed tangles
that fits the values of the coupons extends in exactly one way to the ribbon graphs. -/
theorem existsUnique_iso {F G : WithCoupons dom cod ⥤ D} [F.Monoidal] [G.Monoidal]
    (α : WithCoupons.inclusion ⋙ F ≅ WithCoupons.inclusion ⋙ G) [NatTrans.IsMonoidal α.hom]
    (h : ∀ i, F.map (WithCoupons.coupon i) ≫ α.hom.app (cod i) =
      α.hom.app (dom i) ≫ G.map (WithCoupons.coupon i)) :
    ∃! β : F ≅ G, Functor.isoWhiskerLeft WithCoupons.inclusion β = α := by
  refine ⟨WithCoupons.extendIso α h, rfl, fun β hβ => ?_⟩
  ext X
  exact congrArg (fun γ : WithCoupons.inclusion ⋙ F ≅ WithCoupons.inclusion ⋙ G =>
    γ.hom.app (WithCoupons.ends X)) hβ

/-! ### Ribbon graphs in space -/

section Space

open FurtherNotions.CouponGraphs RibbonDiagramB RibbonGraphB

/-- The ribbon graphs in the cube with the rows of ends `X` at the bottom and `Y` at the top: smooth
framed ribbons, and squares for the coupons.  Every coupon is of some kind `i` and has the ends
`dom i` at its lower side and `cod i` at its upper side.  The ribbons have no colours. -/
abbrev SpaceGraph (dom cod : ι → FT) (X Y : FreeMonoidalCategory (Plain ι × Bool)) :=
  {G : Diagram (boundary X) (boundary Y) // HasKinds dom cod G}

variable {X Y Z X' Y' : FreeMonoidalCategory (Plain ι × Bool)}

/-- A ribbon graph in the cube as a morphism. -/
def spaceClass (G : SpaceGraph dom cod X Y) : rowSigns dom cod X ⟶ rowSigns dom cod Y :=
  (existsUnique_isGraphOf G.2).exists.choose

theorem isGraphOf_spaceClass (G : SpaceGraph dom cod X Y) :
    IsGraphOf dom cod G.1 (spaceClass G) :=
  (existsUnique_isGraphOf G.2).exists.choose_spec

theorem spaceClass_eq {G : SpaceGraph dom cod X Y} {f} (hf : IsGraphOf dom cod G.1 f) :
    spaceClass G = f :=
  ((isGraphOf_spaceClass G).isDeformableTo_iff hf).1 (.refl _)

/-- **Isotopy is deformation in space**: two ribbon graphs in the cube are the same morphism exactly
when one can be deformed into the other. -/
theorem spaceClass_eq_iff (F G : SpaceGraph dom cod X Y) :
    spaceClass F = spaceClass G ↔ F.1.IsDeformableTo G.1 :=
  ((isGraphOf_spaceClass F).isDeformableTo_iff (isGraphOf_spaceClass G)).symm

/-- Every morphism comes from a ribbon graph in the cube. -/
theorem spaceClass_surjective : Function.Surjective (spaceClass (dom := dom) (cod := cod)
    (X := X) (Y := Y)) := fun f =>
  have ⟨G, hG, hf⟩ := exists_isGraphOf f
  ⟨⟨G, hG⟩, spaceClass_eq hf⟩

/-- Vertical ribbons are the identity. -/
theorem spaceClass_vertical {G : SpaceGraph dom cod X X} (hG : G.1.IsVertical) :
    spaceClass G = 𝟙 (rowSigns dom cod X) :=
  spaceClass_eq (isGraphOf_of_isVertical hG)

/-- A composite is the second graph on top of the first. -/
theorem spaceClass_stack {F : SpaceGraph dom cod X Y} {G : SpaceGraph dom cod Y Z}
    {S : SpaceGraph dom cod X Z} (hS : F.1.IsStack G.1 S.1) :
    spaceClass S = spaceClass F ≫ spaceClass G :=
  spaceClass_eq ((isGraphOf_spaceClass F).comp (isGraphOf_spaceClass G) hS)

/-- A tensor product is the second graph to the right of the first. -/
theorem spaceClass_tensor {F : SpaceGraph dom cod X Y} {G : SpaceGraph dom cod X' Y'}
    {S : SpaceGraph dom cod (X.tensor X') (Y.tensor Y')} (hS : F.1.IsTensor G.1 S.1) :
    spaceClass S = spaceClass F ⊗ₘ spaceClass G :=
  spaceClass_eq ((isGraphOf_spaceClass F).tensor (isGraphOf_spaceClass G) hS)

/-- The crossing of two rows of ribbons is the braiding. -/
theorem spaceClass_crossing {G : SpaceGraph dom cod (X.tensor Y) (Y.tensor X)}
    (hG : G.1.figure = (RibbonDiagramB.crossing X Y).figure) :
    spaceClass G = (β_ (rowSigns dom cod X) (rowSigns dom cod Y)).hom :=
  spaceClass_eq (isGraphOf_crossing hG)

/-- The full turn of a row of ribbons is the twist. -/
theorem spaceClass_twist {G : SpaceGraph dom cod X X}
    (hG : G.1.figure = (RibbonDiagramB.twist X).figure) :
    spaceClass G = WithCoupons.twist.hom.app (rowSigns dom cod X) :=
  spaceClass_eq (isGraphOf_twist hG)

/-- The ribbon with both ends at the top is the cup of framed tangles, and the one with both ends at
the bottom is the cap. -/
theorem spaceClass_cup_cap (V : Plain ι)
    {G : SpaceGraph dom cod .unit (.tensor (.of (V, true)) (.of (V, false)))}
    (hG : G.1.figure = (RibbonDiagramB.cup V).figure)
    {G' : SpaceGraph dom cod (.tensor (.of (V, false)) (.of (V, true))) .unit}
    (hG' : G'.1.figure = (RibbonDiagramB.cap V).figure) :
    spaceClass G = WithCoupons.inclusion.map (FramedHom.cup false) ∧
      spaceClass G' = WithCoupons.inclusion.map (FramedHom.cap false) :=
  ⟨spaceClass_eq (isGraphOf_cup V hG), spaceClass_eq (isGraphOf_cap V hG')⟩

/-- A square of the kind `i` with vertical ribbons at its sides is the coupon `i`. -/
theorem spaceClass_coupon {i : ι} {c : obj X ⟶ obj Y} (hc : Plain.kinds c = {i})
    (hX : rowSigns dom cod X = WithCoupons.inclusion.obj (dom i))
    (hY : WithCoupons.inclusion.obj (cod i) = rowSigns dom cod Y) {G : SpaceGraph dom cod X Y}
    (hG : G.1.figure = (RibbonDiagramB.coupon X Y c).figure) :
    spaceClass G = eqToHom hX ≫ WithCoupons.coupon i ≫ eqToHom hY :=
  spaceClass_eq (isGraphOf_coupon hc hX hY hG)

end Space

end TensorCat.WithCouponsTest

end
