import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.LineHom
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMoves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationPadding

/-!
# The two slicings of nested pants

Two pants one inside the other leave, in either order of nesting, a line module that is split
twice beside two minima. Both pictures have the same value: the minima slide to the top, and
splitting one after the other is splitting at once, because the identification of a line of
one-dimensional modules with the module of the sum respects concatenation.

## Main definitions

* `Canon.UnrolledWeightModule.fusionGenerator`: the coupon joining two lines.
* `Canon.UnrolledWeightModule.degreeIndices`: the indices of the lines of a list of degrees.
* `Canon.UnrolledWeightModule.nestLeftDiagram`, `nestRightDiagram`: the two pictures.

## Main results

* `Canon.UnrolledWeightModule.lineEndsIso_append`: concatenation of lines.
* `Canon.UnrolledWeightModule.eval_eq_of_splittings`: splittings beside minima, in either order.
* `Canon.UnrolledWeightModule.eval_nest_eq`: the two pictures have one value.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w w'

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private lemma concat_nil {X Y L : C} (f : X ⟶ Y) (z : 𝟙_ C ⟶ L) (g : L ⊗ Y ⟶ Y)
    (hg : z ▷ Y ≫ g = (λ_ Y).hom) : (λ_ X).inv ≫ z ▷ X ≫ L ◁ f ≫ g = f := by
  rw [← whisker_exchange_assoc, hg]
  simp

private lemma concat_cons {J X S U A B Y M Z T : C} (a : X ⟶ S ⊗ U) (φ : S ⟶ A) (ψ : U ⟶ B)
    (τ : A ⊗ B ⟶ Y) (t : J ⊗ Y ⟶ T) (t' : J ⊗ A ⟶ M) (τ' : M ⊗ B ⟶ Z) (c : Z ⟶ T)
    (h : J ◁ τ ≫ t = (α_ J A B).inv ≫ t' ▷ B ≫ τ' ≫ c) :
    J ◁ (a ≫ φ ▷ U ≫ A ◁ ψ ≫ τ) ≫ t =
      (J ◁ a ≫ (α_ J S U).inv) ≫ (J ◁ φ ≫ t') ▷ U ≫ M ◁ ψ ≫ τ' ≫ c := by
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [h, ← whisker_exchange_assoc]
  simp

private lemma whiskerLeft_transfer (F : ℤ → C) (J : C) (g : ℤ → ℤ)
    (τ : ∀ x, J ⊗ F x ≅ F (g x)) {x y x' y' : ℤ} (e : x = y) (ex : g x = x') (ey : g y = y')
    {X Y : C} (φ : X ≅ F x) (ψ : Y ≅ F y) (e' : x' = y') :
    J ◁ (φ.hom ≫ eqToHom (congrArg F e) ≫ ψ.inv) =
      (whiskerLeftIso J φ ≪≫ τ x ≪≫ eqToIso (congrArg F ex)).hom ≫ eqToHom (congrArg F e') ≫
        (whiskerLeftIso J ψ ≪≫ τ y ≪≫ eqToIso (congrArg F ey)).inv := by
  subst e ex ey
  simp

private lemma whiskerRight_transfer (F : ℤ → C) (K : C) (g : ℤ → ℤ)
    (τ : ∀ x, F x ⊗ K ≅ F (g x)) {x y x' y' : ℤ} (e : x = y) (ex : g x = x') (ey : g y = y')
    {X Y Z W W' W₁ W₁' : C} (φ : X ≅ F x) (ψ : Y ≅ F y) (χ : Z ≅ K) (a : W ⟶ X ⊗ Z)
    (b : W' ≅ Y ⊗ Z) (ha : W = W₁) (hb : W' = W₁') (Φ : W₁ ⟶ F x') (Ψ : W₁' ≅ F y')
    (e' : x' = y')
    (hΦ : Φ = (eqToHom ha.symm ≫ a) ≫
      φ.hom ▷ Z ≫ F x ◁ χ.hom ≫ (τ x).hom ≫ eqToHom (congrArg F ex))
    (hΨ : Ψ.hom = (eqToHom hb.symm ≫ b.hom) ≫
      ψ.hom ▷ Z ≫ F y ◁ χ.hom ≫ (τ y).hom ≫ eqToHom (congrArg F ey)) :
    (a ≫ (φ.hom ≫ eqToHom (congrArg F e) ≫ ψ.inv) ▷ Z ≫ b.inv) ≫ eqToHom hb =
      eqToHom ha ≫ Φ ≫ eqToHom (congrArg F e') ≫ Ψ.inv := by
  subst e ex ey ha hb
  have hi : Ψ = b ≪≫ whiskerRightIso ψ Z ≪≫ whiskerLeftIso _ χ ≪≫ τ x := Iso.ext (by simpa using hΨ)
  subst hΦ hi
  simp

end Coherence

namespace SlicedTangle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

variable {F G} in
/-- Being evaluated alike is symmetric. -/
theorem EvalEq.symm {w w' : List (Slice κ Coupon)} (h : EvalEq F G w w') : EvalEq F G w' w :=
  let ⟨s, t, p, p', e⟩ := h
  ⟨s, t, p', p, e.symm⟩

/-- A piece of a diagram may be replaced by a word that is evaluated alike. -/
theorem exists_eval_eq_of_evalEq {s t : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t)
    {before after w w' : List (Slice κ Coupon)} (l r : List (TangleEnd κ)) (hw : w ≠ [])
    (hd : d.slices = before ++ (w.map (Slice.whisker · l r) ++ after))
    (h : EvalEq F G w w') :
    ∃ d' : SlicedTangle κ Coupon s t,
      d'.slices = before ++ (w'.map (Slice.whisker · l r) ++ after) ∧
        d'.eval F G = d.eval F G := by
  have hp := d.isPath
  rw [hd] at hp
  obtain ⟨u, hb, hwa⟩ := isPath_append_iff.1 hp
  obtain ⟨v, hm, ha⟩ := isPath_append_iff.1 hwa
  have h₀ := h
  obtain ⟨s', t', p, p', hev⟩ := h
  obtain rfl := IsPath.src_unique (by simpa using hw) (p.whisker l r) hm
  obtain rfl := IsPath.tgt_unique (p.whisker l r) hm
  refine ⟨⟨_, hb.append ((p'.whisker l r).append ha)⟩, rfl, ?_⟩
  exact (eval_eq_of_step F G (R := EvalEq F G) (fun _ _ e => e)
    ⟨before, after, w, w', l, r, h₀, hd, rfl⟩).symm

omit [BraidedCategory C] [RibbonCategory C] in
/-- Nothing on either side changes nothing. -/
theorem padEnds_nil_nil_heq {s t : List (TangleEnd κ)} (f : endsObject F s ⟶ endsObject F t) :
    HEq (padEnds F [] [] f) f :=
  (padEnds_nil_right F [] f).trans (heq_of_eq (by simp [padLeft]))

/-- A coupon above a coupon is one coupon, coloured by the composite. -/
theorem evalEq_coupon_comp {s t t' u v : List (TangleEnd κ)} (x : Coupon s t) (y : Coupon u v)
    (z : Coupon s t') (l r : List (TangleEnd κ)) (hu : l ++ (u ++ r) = t)
    (hv : l ++ (v ++ r) = t') {f : endsObject F t ⟶ endsObject F t'}
    (hf : HEq (padEnds F l r (G y)) f) (hz : G x ≫ f = G z) :
    EvalEq F G [⟨[], .coupon x, []⟩, ⟨l, .coupon y, r⟩] [⟨[], .coupon z, []⟩] := by
  have a : ∀ {a b : List (TangleEnd κ)} (c : Coupon a b),
      (⟨[], .coupon c, []⟩ : Slice κ Coupon).src = a ∧
        (⟨[], .coupon c, []⟩ : Slice κ Coupon).tgt = b := fun c => by
    simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  refine ⟨s, t', ⟨(a x).1, hu.trans (a x).2.symm, hv⟩, ⟨(a z).1, (a z).2⟩, ?_⟩
  simp only [evalPath]
  refine eq_of_heq ((eqToHom_comp_heq ..).trans (HEq.trans ?_ (eqToHom_comp_heq ..).symm))
  refine HEq.trans ?_ ((comp_eqToHom_heq ..).trans (padEnds_nil_nil_heq F _)).symm
  refine HEq.trans ?_ (heq_of_eq hz)
  exact endsComp_heq F (a x).1 (a x).2 rfl (padEnds_nil_nil_heq F _)
    ((eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans hf))

end SlicedTangle

namespace UnrolledWeightModule

open SlicedTangle

variable {r : ℕ} [r.AtLeastTwo]

theorem lineEnds_append (s u : List ℤ) : lineEnds r (s ++ u) = lineEnds r s ++ lineEnds r u :=
  List.map_append

/-- The multiplication of one-dimensional modules is associative. -/
theorem lineModuleTensorIso_assoc (a b c : ℤ) :
    (lineModuleTensorIso a b).hom ▷ lineModule r c ≫ (lineModuleTensorIso (a + b) c).hom ≫
        eqToHom (congrArg (lineModule r) (add_assoc a b c)) =
      (α_ _ _ _).hom ≫ lineModule r a ◁ (lineModuleTensorIso b c).hom ≫
        (lineModuleTensorIso a (b + c)).hom := by
  refine hom_ext_linearMap ?_
  have e : ∀ {x y : ℤ} (h : x = y), linearMap (eqToHom (congrArg (lineModule r) h)) =
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    rintro x _ rfl
    rfl
  rw [linearMap_comp, linearMap_comp, linearMap_comp, linearMap_comp, e (add_assoc a b c)]
  exact lid_assoc

/-- The module of weight zero is a left unit of the multiplication. -/
theorem lineModuleTensorIso_zero (b : ℤ) :
    lineModuleZeroIso.inv ▷ lineModule r b ≫ (lineModuleTensorIso 0 b).hom ≫
        eqToHom (congrArg (lineModule r) (zero_add b)) = (λ_ (lineModule r b)).hom := by
  refine hom_ext_linearMap ?_
  have e : ∀ {x y : ℤ} (h : x = y), linearMap (eqToHom (congrArg (lineModule r) h)) =
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    rintro x _ rfl
    rfl
  rw [linearMap_comp, linearMap_comp, e (zero_add b)]
  exact lid_eq.symm

/-- Associativity, read at other names of the sums. -/
theorem lineModuleTensorIso_assoc' (a b c : ℤ) {x y z : ℤ} (hx : b + c = x) (hy : a + b = y)
    (hax : a + x = z) (hyc : y + c = z) :
    lineModule r a ◁ ((lineModuleTensorIso b c).hom ≫ eqToHom (congrArg (lineModule r) hx)) ≫
        (lineModuleTensorIso a x).hom ≫ eqToHom (congrArg (lineModule r) hax) =
      (α_ _ _ _).inv ≫
        ((lineModuleTensorIso a b).hom ≫ eqToHom (congrArg (lineModule r) hy)) ▷ lineModule r c ≫
          (lineModuleTensorIso y c).hom ≫ eqToHom (congrArg (lineModule r) hyc) := by
  subst hx hy hax
  simp only [eqToHom_refl, Category.comp_id]
  rw [Iso.eq_inv_comp]
  exact (lineModuleTensorIso_assoc a b c).symm

/-- The identification of a concatenation is the product of those of its parts. -/
theorem lineEndsIso_append : ∀ s u : List ℤ,
    (lineEndsIso r (s ++ u)).hom =
      (eqToHom (congrArg (endsObject id) (lineEnds_append s u)) ≫
        (tensorListAppendIso _ (lineEnds r s) (lineEnds r u)).hom) ≫
          (lineEndsIso r s).hom ▷ endsObject id (lineEnds r u) ≫
            lineModule r s.sum ◁ (lineEndsIso r u).hom ≫
              (lineModuleTensorIso s.sum u.sum).hom ≫
                eqToHom (congrArg (lineModule r) List.sum_append.symm)
  | [], u => by
    refine (concat_nil (lineEndsIso r u).hom _ _ (lineModuleTensorIso_zero u.sum)).symm.trans ?_
    exact congrArg (· ≫ _) (Category.id_comp _).symm
  | j :: s, u => by
    have e : eqToHom (congrArg (endsObject id) (lineEnds_append (r := r) (j :: s) u)) ≫
          (tensorListAppendIso _ (lineEnds r (j :: s)) (lineEnds r u)).hom =
        lineModule r j ◁ (eqToHom (congrArg (endsObject id) (lineEnds_append (r := r) s u)) ≫
          (tensorListAppendIso _ (lineEnds r s) (lineEnds r u)).hom) ≫ (α_ _ _ _).inv := by
      rw [whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc]
      rfl
    rw [e]
    refine Eq.trans ?_ (concat_cons (J := lineModule r j) _ (lineEndsIso r s).hom
      (lineEndsIso r u).hom _ _ _ _ _
      (lineModuleTensorIso_assoc' j s.sum u.sum List.sum_append.symm List.sum_cons.symm
        (z := (j :: (s ++ u)).sum) List.sum_cons.symm
        (by rw [List.sum_cons, List.sum_cons, List.sum_append, add_assoc])))
    exact congrArg (fun x => lineModule r j ◁ x ≫ (lineModuleTensorIso j (s ++ u).sum).hom ≫ _)
      (lineEndsIso_append s u)

/-- The elementary tangle of the coupon that joins two lines of equal sum. -/
abbrev fusionGenerator (s t : List ℤ) (h : s.sum = t.sum) :
    Generator (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  .coupon (s := lineEnds r s) (t := lineEnds r t) (lineFusionLabel r s t h).box

theorem fusionGenerator_congr {s s' t t' : List ℤ} (hs : s = s') (ht : t = t')
    (h : s.sum = t.sum) :
    fusionGenerator (r := r) s t h = fusionGenerator s' t' (hs ▸ ht ▸ h) := by
  subst hs ht
  rfl

/-- A line to the left of a coupon joins it. -/
theorem padEnds_lineFusion_left (s t : List ℤ) (h : s.sum = t.sum) : ∀ p : List ℤ,
    HEq (padEnds id (lineEnds r p) [] (lineFusionLabel r s t h).box)
      (lineFusionLabel r (p ++ s) (p ++ t) (by simp [h])).box
  | [] => padEnds_nil_nil_heq id _
  | j :: p => by
    have hs : ∀ q : List ℤ, lineEnds r p ++ (lineEnds r q ++ []) = lineEnds r (p ++ q) :=
      fun q => by simp [lineEnds]
    have hw : ∀ {a b a' b' : List (TangleEnd (UnrolledWeightModule r))}, a = a' → b = b' →
        ∀ {f : endsObject id a ⟶ endsObject id b} {g : endsObject id a' ⟶ endsObject id b'},
          HEq f g → HEq (lineModule r j ◁ f) (lineModule r j ◁ g) := by
      rintro a b _ _ rfl rfl f g e
      rw [eq_of_heq e]
    refine (heq_of_eq (padEnds_cons id _ _ _ _)).trans ?_
    refine (hw (hs s) (hs t) (padEnds_lineFusion_left s t h p)).trans (heq_of_eq ?_)
    exact whiskerLeft_transfer (lineModule r) (lineModule r j) (j + ·)
      (lineModuleTensorIso (r := r) j) (by simp [h]) List.sum_cons.symm List.sum_cons.symm
      (lineEndsIso r (p ++ s)) (lineEndsIso r (p ++ t)) (by simp [h])

/-- A line to the right of a coupon joins it. -/
theorem padEnds_lineFusion_right (s t u : List ℤ) (h : s.sum = t.sum) :
    HEq (padEnds id [] (lineEnds r u) (lineFusionLabel r s t h).box)
      (lineFusionLabel r (s ++ u) (t ++ u) (by simp [h])).box := by
  have e₁ := padEnds_nil_left id (s := lineEnds r s) (t := lineEnds r t) (lineEnds r u)
    (lineFusionLabel r s t h).box
  refine (heq_of_eq e₁).trans ?_
  refine endsHom_heq id (s := lineEnds r s ++ lineEnds r u) (t := lineEnds r t ++ lineEnds r u)
    (s' := lineEnds r (s ++ u)) (t' := lineEnds r (t ++ u))
    (lineEnds_append s u).symm (lineEnds_append t u).symm ?_
  exact whiskerRight_transfer (lineModule r) (lineModule r u.sum) (· + u.sum)
    (lineModuleTensorIso (r := r) · u.sum) h List.sum_append.symm List.sum_append.symm
    (lineEndsIso r s) (lineEndsIso r t) (lineEndsIso r u) _
    (tensorListAppendIso _ (lineEnds r t) (lineEnds r u)) _ _
    (lineEndsIso r (s ++ u)).hom (lineEndsIso r (t ++ u)) (by simp [h]) (lineEndsIso_append s u)
    (lineEndsIso_append t u)

/-- Coupons one on the other are one coupon, a line on the left. -/
theorem evalEq_fusion_left (n p m q : List ℤ) (h : n.sum = (p ++ m).sum) (h' : m.sum = q.sum) :
    EvalEq id (fun _ _ f => f)
      [(⟨[], fusionGenerator (r := r) n (p ++ m) h, []⟩ :
          Slice _ (CouponColour (UnrolledWeightModule r))),
        ⟨lineEnds r p, fusionGenerator m q h', []⟩]
      [⟨[], fusionGenerator n (p ++ q) (by simp_all), []⟩] :=
  evalEq_coupon_comp id _ _ _ _ _ _ (by simp [lineEnds]) (by simp [lineEnds])
    (padEnds_lineFusion_left m q h' p) (lineFusionLabel_box_comp n (p ++ m) (p ++ q) h _)

/-- Coupons one on the other are one coupon, a line on the right. -/
theorem evalEq_fusion_right (n m k q : List ℤ) (h : n.sum = (m ++ k).sum)
    (h' : m.sum = q.sum) :
    EvalEq id (fun _ _ f => f)
      [(⟨[], fusionGenerator (r := r) n (m ++ k) h, []⟩ :
          Slice _ (CouponColour (UnrolledWeightModule r))),
        ⟨[], fusionGenerator m q h', lineEnds r k⟩]
      [⟨[], fusionGenerator n (q ++ k) (by simp_all), []⟩] :=
  evalEq_coupon_comp id _ _ _ _ _ _ (by simp [lineEnds]) (by simp [lineEnds])
    (padEnds_lineFusion_right m q k h') (lineFusionLabel_box_comp n (m ++ k) (q ++ k) h _)

variable (A B : List (TangleEnd (UnrolledWeightModule r)))
  (a b : TangleEnd (UnrolledWeightModule r))

/-- Two splittings beside two minima have one value in either order of nesting. -/
theorem eval_eq_of_splittings {n p l k m m' : List ℤ}
    (h₁ : n.sum = (p ++ m).sum) (h₂ : m.sum = (l ++ k).sum)
    (h₃ : n.sum = (m' ++ k).sum) (h₄ : m'.sum = (p ++ l).sum)
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    (d d' : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) s t)
    (hd : d.slices =
      [⟨A, fusionGenerator n (p ++ m) h₁, B⟩,
        ⟨A ++ lineEnds r p, .cup a, lineEnds r m ++ B⟩,
        ⟨A ++ lineEnds r p ++ [a, a.flip], fusionGenerator m (l ++ k) h₂, B⟩,
        ⟨A ++ lineEnds r p ++ [a, a.flip] ++ lineEnds r l, .cup b, lineEnds r k ++ B⟩])
    (hd' : d'.slices =
      [⟨A, fusionGenerator n (m' ++ k) h₃, B⟩,
        ⟨A ++ lineEnds r m', .cup b, lineEnds r k ++ B⟩,
        ⟨A, fusionGenerator m' (p ++ l) h₄, [b, b.flip] ++ lineEnds r k ++ B⟩,
        ⟨A ++ lineEnds r p, .cup a, lineEnds r l ++ [b, b.flip] ++ lineEnds r k ++ B⟩]) :
    d.eval id (fun _ _ f => f) = d'.eval id (fun _ _ f => f) := by
  set G : ∀ ⦃u v : List (TangleEnd (UnrolledWeightModule r))⦄,
    CouponColour (UnrolledWeightModule r) u v → (endsObject id u ⟶ endsObject id v) :=
    fun _ _ f => f
  -- in the left picture the first minimum rises
  obtain ⟨d₁, hd₁, e₁⟩ := exists_eval_eq_of_evalEq id G d
    (before := [⟨A, fusionGenerator n (p ++ m) h₁, B⟩])
    (after := [⟨A ++ lineEnds r p ++ [a, a.flip] ++ lineEnds r l, .cup b, lineEnds r k ++ B⟩])
    (A ++ lineEnds r p) B (List.cons_ne_nil _ _)
    (hd.trans (by simp [Slice.whisker, Generator.src, Generator.tgt]))
    (evalEq_of_move id G (Move.interchange (.cup a) (fusionGenerator m (l ++ k) h₂) []))
  obtain ⟨d₂, hd₂, e₂⟩ := exists_eval_eq_of_evalEq id G d₁ (before := [])
    (after := [⟨A ++ lineEnds r p, .cup a, lineEnds r (l ++ k) ++ B⟩,
      ⟨A ++ lineEnds r p ++ [a, a.flip] ++ lineEnds r l, .cup b, lineEnds r k ++ B⟩])
    A B (List.cons_ne_nil _ _)
    (hd₁.trans (by simp [Slice.whisker, Generator.src, Generator.tgt]))
    (evalEq_fusion_left n p m (l ++ k) h₁ h₂)
  -- in the right picture the second minimum rises, and then changes its height with the first
  obtain ⟨d₃, hd₃, e₃⟩ := exists_eval_eq_of_evalEq id G d'
    (before := [⟨A, fusionGenerator n (m' ++ k) h₃, B⟩])
    (after := [⟨A ++ lineEnds r p, .cup a, lineEnds r l ++ [b, b.flip] ++ lineEnds r k ++ B⟩])
    A (lineEnds r k ++ B) (List.cons_ne_nil _ _)
    (hd'.trans (by simp [Slice.whisker, Generator.src, Generator.tgt]))
    (evalEq_of_move id G (Move.interchange (fusionGenerator m' (p ++ l) h₄) (.cup b) [])).symm
  obtain ⟨d₄, hd₄, e₄⟩ := exists_eval_eq_of_evalEq id G d₃ (before := [])
    (after := [⟨A ++ lineEnds r (p ++ l), .cup b, lineEnds r k ++ B⟩,
      ⟨A ++ lineEnds r p, .cup a, lineEnds r l ++ [b, b.flip] ++ lineEnds r k ++ B⟩])
    A B (List.cons_ne_nil _ _)
    (hd₃.trans (by simp [Slice.whisker, Generator.src, Generator.tgt]))
    (evalEq_fusion_right n m' k (p ++ l) h₃ h₄)
  obtain ⟨d₅, hd₅, e₅⟩ := exists_eval_eq_of_evalEq id G d₄
    (before := [⟨A, fusionGenerator n (p ++ l ++ k) (by simp_all), B⟩])
    (after := [])
    (A ++ lineEnds r p) (lineEnds r k ++ B) (List.cons_ne_nil _ _)
    (hd₄.trans (by simp [Slice.whisker, Generator.src, Generator.tgt, lineEnds]))
    (evalEq_of_move id G (Move.interchange (.cup a) (.cup b) (lineEnds r l))).symm
  have h : d₂ = d₅ := SlicedTangle.ext (by
    rw [hd₂, hd₅]
    simp only [fusionGenerator_congr rfl (List.append_assoc p l k)]
    simp [Slice.whisker, Generator.src, Generator.tgt, lineEnds])
  rw [← e₁, ← e₂, h, e₅, e₄, e₃]

/-- The indices of the lines of a list of degrees: a degree zero has none. -/
abbrev degreeIndices (r : ℕ) (ks : List ℤ) : List ℤ :=
  (ks.filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j

omit [r.AtLeastTwo] in
theorem degreeIndices_append (ks ks' : List ℤ) :
    degreeIndices r (ks ++ ks') = degreeIndices r ks ++ degreeIndices r ks' := by
  simp [degreeIndices]

omit [r.AtLeastTwo] in
theorem degreeIndices_pair (j j' : ℤ) :
    degreeIndices r [j, j'] = degreeIndices r [j] ++ degreeIndices r [j'] :=
  degreeIndices_append [j] [j']

omit [r.AtLeastTwo] in
theorem sum_degreeIndices (ks : List ℤ) :
    (degreeIndices r ks).sum = if Even r then ks.sum else 2 * ks.sum := by
  induction ks with
  | nil => simp [degreeIndices]
  | cons j ks ih =>
    by_cases hj : j = 0
    · simp [degreeIndices, hj] at ih ⊢
      exact ih
    · simp [degreeIndices, hj] at ih ⊢
      rw [ih]
      split <;> ring

omit [r.AtLeastTwo] in
theorem sum_degreeIndices_split (j j' : ℤ) :
    (degreeIndices r [j + j']).sum = (degreeIndices r [j', j]).sum := by
  rw [sum_degreeIndices, sum_degreeIndices]
  simp [add_comm]

variable (r) (k l p : ℤ)

/-- The slices of the picture in which the pants of `k` and `l` is the inner one. -/
def nestLeftSlices :
    List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :=
  [⟨A, fusionGenerator (degreeIndices r [k + l + p]) (degreeIndices r [p, k + l])
      (sum_degreeIndices_split (k + l) p), B⟩,
    ⟨A ++ lineEnds r (degreeIndices r [p]), .cup a, lineEnds r (degreeIndices r [k + l]) ++ B⟩,
    ⟨A ++ lineEnds r (degreeIndices r [p]) ++ [a, a.flip],
      fusionGenerator (degreeIndices r [k + l]) (degreeIndices r [l, k])
        (sum_degreeIndices_split k l), B⟩,
    ⟨A ++ lineEnds r (degreeIndices r [p]) ++ [a, a.flip] ++ lineEnds r (degreeIndices r [l]),
      .cup b, lineEnds r (degreeIndices r [k]) ++ B⟩]

/-- The slices of the picture in which the pants of `l` and `p` is the inner one. -/
def nestRightSlices :
    List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :=
  [⟨A, fusionGenerator (degreeIndices r [k + l + p]) (degreeIndices r [l + p, k])
      (by rw [add_assoc]; exact sum_degreeIndices_split k (l + p)), B⟩,
    ⟨A ++ lineEnds r (degreeIndices r [l + p]), .cup b, lineEnds r (degreeIndices r [k]) ++ B⟩,
    ⟨A, fusionGenerator (degreeIndices r [l + p]) (degreeIndices r [p, l])
      (sum_degreeIndices_split l p), [b, b.flip] ++ lineEnds r (degreeIndices r [k]) ++ B⟩,
    ⟨A ++ lineEnds r (degreeIndices r [p]), .cup a,
      lineEnds r (degreeIndices r [l]) ++ [b, b.flip] ++ lineEnds r (degreeIndices r [k]) ++ B⟩]

/-- The ends above both pictures. -/
abbrev nestTop : List (TangleEnd (UnrolledWeightModule r)) :=
  A ++ lineEnds r (degreeIndices r [p]) ++ [a, a.flip] ++ lineEnds r (degreeIndices r [l]) ++
    [b, b.flip] ++ lineEnds r (degreeIndices r [k]) ++ B

/-- The picture in which the pants of `k` and `l` is the inner one. -/
def nestLeftDiagram :
    SlicedTangle _ (CouponColour (UnrolledWeightModule r))
      (A ++ lineEnds r (degreeIndices r [k + l + p]) ++ B) (nestTop r A B a b k l p) :=
  ⟨nestLeftSlices r A B a b k l p, by
    simp [nestLeftSlices, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
      degreeIndices_pair, lineEnds_append]⟩

/-- The picture in which the pants of `l` and `p` is the inner one. -/
def nestRightDiagram :
    SlicedTangle _ (CouponColour (UnrolledWeightModule r))
      (A ++ lineEnds r (degreeIndices r [k + l + p]) ++ B) (nestTop r A B a b k l p) :=
  ⟨nestRightSlices r A B a b k l p, by
    simp [nestRightSlices, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
      degreeIndices_pair, lineEnds_append]⟩

/-- The two pictures have one value. -/
theorem eval_nest_eq {s t : List (TangleEnd (UnrolledWeightModule r))}
    (d d' : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) s t)
    (hd : d.slices = nestLeftSlices r A B a b k l p)
    (hd' : d'.slices = nestRightSlices r A B a b k l p) :
    d.eval id (fun _ _ f => f) = d'.eval id (fun _ _ f => f) := by
  refine eval_eq_of_splittings A B a b
    (n := degreeIndices r [k + l + p]) (p := degreeIndices r [p])
    (l := degreeIndices r [l]) (k := degreeIndices r [k])
    (m := degreeIndices r [k + l]) (m' := degreeIndices r [l + p]) ?_ ?_ ?_ ?_ d d'
    (hd.trans ?_) (hd'.trans ?_)
  · rw [← degreeIndices_pair]; exact sum_degreeIndices_split (k + l) p
  · rw [← degreeIndices_pair]; exact sum_degreeIndices_split k l
  · rw [← degreeIndices_pair, add_assoc]; exact sum_degreeIndices_split k (l + p)
  · rw [← degreeIndices_pair]; exact sum_degreeIndices_split l p
  · simp only [nestLeftSlices, fusionGenerator_congr rfl (degreeIndices_pair _ _)]
  · simp only [nestRightSlices, fusionGenerator_congr rfl (degreeIndices_pair _ _)]

end UnrolledWeightModule

end Canon
