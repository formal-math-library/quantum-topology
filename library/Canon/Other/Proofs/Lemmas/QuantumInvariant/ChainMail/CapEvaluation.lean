import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.RowEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Word

/-!
# The caps of the chain mail

A meridian evaluates to a closed loop round its bundle, and the caps to the closed row of the
functionals of the single triangles. Closing bundles by functionals is linear in each of them.

## Main definitions

* `Canon.ChainMail.sixEnds`: the two bundles of a triangle on one line.

## Main results

* `Canon.ChainMail.eval_meridian`, `Canon.ChainMail.eval_caps`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ChainMail

open SlicedTangle

universe v u w w' z t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))
  {V : Type t} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)
  (ec : T.Simplex 1 → κ) (dc : T.Simplex 2 → κ)

omit [BraidedCategory C] [RibbonCategory C] in
/-- A functional on a line beside nothing is itself. -/
theorem closeEnds_id {s : List (TangleEnd κ)} (φ : endsObject F s ⟶ 𝟙_ C) :
    closeEnds F φ (𝟙 (endsObject F [])) =
      eqToHom (congrArg (endsObject F) (List.append_nil s)) ≫ φ := by
  have h : (φ ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = (ρ_ (endsObject F s)).hom ≫ φ := by
    rw [unitors_equal, tensorHom_id, rightUnitor_naturality]
  change (tensorListAppendIso (endObject F) s []).hom ≫ (φ ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = _
  refine (congrArg (_ ≫ ·) h).trans ?_
  rw [tensorListAppendIso_nil_right]
  simp

omit [BraidedCategory C] [RibbonCategory C] in
theorem closeEnds_eqToHom_left {s s' t : List (TangleEnd κ)} (h : s' = s)
    (φ : endsObject F s ⟶ 𝟙_ C) (ψ : endsObject F t ⟶ 𝟙_ C) :
    closeEnds F (eqToHom (congrArg (endsObject F) h) ≫ φ) ψ =
      eqToHom (congrArg (endsObject F) (congrArg (· ++ t) h)) ≫ closeEnds F φ ψ := by
  subst h; simp

omit [BraidedCategory C] [RibbonCategory C] in
/-- Nothing on the left of a functional is no change. -/
theorem padLeft_nil {s : List (TangleEnd κ)} (φ : endsObject F s ⟶ endsObject F []) :
    padLeft F [] φ = φ := by
  change (λ_ (endsObject F s)).inv ≫ 𝟙_ C ◁ φ ≫
    (λ_ (endsObject F ([] : List (TangleEnd κ)))).hom = φ
  rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- A circle round a bundle evaluates to the closed loop of its colour round the bundle. -/
theorem eval_meridian (s : List (TangleEnd κ)) (δ : κ) :
    (meridian s δ : SlicedTangle κ Coupon s s).eval F G =
      rightPartialTrace (F δ) ((β_ (endsObject F s) (F δ)).hom ≫
        (β_ (F δ) (endsObject F s)).hom) := by
  have hb : ∀ a b : List (TangleEnd κ), (crossBundles true a b : SlicedTangle κ Coupon _ _).eval F G
      = (tensorListAppendIso (endObject F) a b).hom ≫
        (β_ (endsObject F a) (endsObject F b)).hom ≫
          (tensorListAppendIso (endObject F) b a).inv := fun a b =>
    eval_crossingDiagram F G true a b
  rw [meridian, eval_comp, eval_comp, eval_comp, eval_copy, eval_copy, eval_whiskerLeft,
    eval_whiskerLeft, eval_whiskerRight, eval_whiskerRight, eval_ofGenerator, eval_ofGenerator,
    hb, hb]
  simp only [padLeft, padRight, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc,
    inv_hom_whiskerRight_assoc]
  have k : ∀ {X W W' A B B' S₀ : C} (i : A ≅ X ⊗ (W ⊗ 𝟙_ C)) (j : B ≅ A ⊗ (W' ⊗ 𝟙_ C))
      (m : B' ≅ X ⊗ (W ⊗ (W' ⊗ 𝟙_ C))) (e : B' = B) (n : S₀ ≅ X ⊗ 𝟙_ C) (q : X = S₀)
      (η : 𝟙_ C ⟶ W ⊗ W') (ε : W ⊗ W' ⟶ 𝟙_ C) {U : C} (f : X ⊗ (W ⊗ 𝟙_ C) ⟶ U)
      (g : U ⟶ X ⊗ (W ⊗ 𝟙_ C)),
      j.hom ≫ i.hom ▷ (W' ⊗ 𝟙_ C) = eqToHom e.symm ≫ m.hom ≫
          X ◁ (W ◁ (λ_ (W' ⊗ 𝟙_ C)).inv ≫ (α_ W (𝟙_ C) (W' ⊗ 𝟙_ C)).inv) ≫ (α_ _ _ _).inv →
      eqToHom q ≫ n.hom = (ρ_ X).inv →
      eqToHom q ≫ n.hom ≫ X ◁ (η ≫ W ◁ (ρ_ W').inv) ≫ m.inv ≫ eqToHom e ≫ j.hom ≫
          i.hom ▷ _ ≫ f ▷ _ ≫ g ▷ _ ≫ i.inv ▷ _ ≫ j.inv ≫ eqToHom e.symm ≫ m.hom ≫
            X ◁ (W ◁ (ρ_ W').hom ≫ ε) ≫ n.inv ≫ eqToHom q.symm =
        (ρ_ X).inv ≫ X ◁ η ≫ (α_ X W W').inv ≫
          ((X ◁ (ρ_ W).inv ≫ f) ≫ g ≫ X ◁ (ρ_ W).hom) ▷ W' ≫ (α_ X W W').hom ≫ X ◁ ε ≫
            (ρ_ X).hom := by
    intro X W W' A B B' S₀ i j m e n q η ε U f g h₁ h₂
    subst e q
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₁ h₂ ⊢
    obtain rfl : n = (ρ_ X).symm := Iso.ext h₂
    have h₃ : i.inv ▷ (W' ⊗ 𝟙_ C) ≫ j.inv = (α_ _ _ _).hom ≫
        X ◁ ((α_ W (𝟙_ C) (W' ⊗ 𝟙_ C)).hom ≫ W ◁ (λ_ (W' ⊗ 𝟙_ C)).hom) ≫ m.inv := by
      have := congrArg Iso.inv (Iso.ext h₁ : j ≪≫ whiskerRightIso i _ =
        m ≪≫ whiskerLeftIso X (whiskerLeftIso W (λ_ (W' ⊗ 𝟙_ C)).symm ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm)
      simpa only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv,
        whiskerLeft_comp, Category.assoc] using this
    rw [reassoc_of% h₁, reassoc_of% h₃]
    simp only [Iso.inv_hom_id_assoc, Iso.symm_hom, Iso.symm_inv]
    monoidal
  refine (k (tensorListAppendIso _ s [(δ, true)]) _
    (tensorListAppendIso _ s [(δ, true), (δ, false)])
    (congrArg (endsObject F) (by simp)) (tensorListAppendIso _ s [])
    (congrArg (endsObject F) (List.append_nil s).symm) (η_ (F δ) (F δ)ᘁ)
    (RibbonCategory.leftEvaluation (F δ)) _ _ ?_ ?_).trans ?_
  · exact tensorListAppendIso_assoc (endObject F) s [(δ, true)] [(δ, false)]
  · rw [tensorListAppendIso_nil_right]
    simp
  · rw [rightPartialTrace, pivotalEvaluation_eq_leftEvaluation]
    have hβ : ∀ X W : C, (X ◁ (ρ_ W).inv ≫ (β_ X (W ⊗ 𝟙_ C)).hom) ≫
        (β_ (W ⊗ 𝟙_ C) X).hom ≫ X ◁ (ρ_ W).hom = (β_ X W).hom ≫ (β_ W X).hom := by
      intro X W
      rw [Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
        ← BraidedCategory.braiding_naturality_left, inv_hom_whiskerRight_assoc]
    rw [← hβ (endsObject F s) (F δ)]
    rfl

/-- The two bundles of a triangle on one line. -/
abbrev sixEnds (s : T.Simplex 2) : List (TangleEnd κ) :=
  sideEnds T ec (s, true) ++ sideEnds T ec (s, false)

/-- The row of the capped sides is the row of the pairs of bundles of the triangles. -/
theorem flatMap_triangleSides (ts : List (T.Simplex 2)) :
    (ts.flatMap (triangleSides T)).flatMap (sideEnds T ec) = ts.flatMap (sixEnds T ec) := by
  simp [List.flatMap_assoc, triangleSides]

/-- The functional of the two bundles of a triangle closed round its meridian. -/
def capValue (s : T.Simplex 2) : endsObject F (sixEnds T ec s) ⟶ 𝟙_ C :=
  padRight F (rightPartialTrace (F (dc s))
      ((β_ (endsObject F (sideEnds T ec (s, true))) (F (dc s))).hom ≫
        (β_ (F (dc s)) (endsObject F (sideEnds T ec (s, true)))).hom))
      (sideEnds T ec (s, false)) ≫
    (bundleCaps (Coupon := Coupon) (ec (s.edge 1 2 (by decide))) (ec (s.edge 0 2 (by decide)))
      (ec (s.edge 0 1 (by decide)))).eval F G

/-- The caps evaluate to the functionals of the triangles, side by side. -/
theorem eval_caps : ∀ ts : List (T.Simplex 2),
    (caps T ec dc ts : SlicedTangle κ Coupon _ _).eval F G =
      eqToHom (congrArg (endsObject F) (flatMap_triangleSides T ec ts)) ≫
        closeRow F (sixEnds T ec) (capValue F G T ec dc) ts
  | [] => (eval_id F G []).trans (Category.id_comp _).symm
  | s :: ts => by
    have hs : (triangleSides T s).flatMap (sideEnds T ec) = sixEnds T ec s := by
      simp [triangleSides, sixEnds]
    have h : (triangleCaps T ec dc s : SlicedTangle κ Coupon _ _).eval F G =
        eqToHom (congrArg (endsObject F) hs) ≫ capValue F G T ec dc s := by
      rw [triangleCaps, eval_copy, eqToHom_refl, Category.comp_id, capValue]
      refine congrArg (eqToHom _ ≫ ·) ((eval_comp F G _ _).trans ?_)
      rw [eval_whiskerRight, eval_meridian]
      rfl
    rw [caps, eval_copy, eqToHom_refl, Category.comp_id, SlicedTangle.tensor, eval_comp,
      eval_whiskerRight, eval_whiskerLeft, h]
    rw [padLeft_nil, eval_caps ts]
    refine (congrArg (eqToHom _ ≫ ·) ((padRight_closeEnds F _ _).trans
      (closeEnds_eqToHom_left F hs _ _))).trans ?_
    rw [closeEnds_eqToHom F (flatMap_triangleSides T ec ts), eqToHom_trans_assoc,
      eqToHom_trans_assoc]
    rfl

section Linear

variable {k : Type z} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [BraidedCategory C] [RibbonCategory C] in
theorem closeEnds_add_left {s t : List (TangleEnd κ)} (φ φ' : endsObject F s ⟶ 𝟙_ C)
    (ψ : endsObject F t ⟶ 𝟙_ C) :
    closeEnds F (φ + φ') ψ = closeEnds F φ ψ + closeEnds F φ' ψ := by
  simp [closeEnds, MonoidalPreadditive.add_tensor]

omit [BraidedCategory C] [RibbonCategory C] in
theorem closeEnds_add_right {s t : List (TangleEnd κ)} (φ : endsObject F s ⟶ 𝟙_ C)
    (ψ ψ' : endsObject F t ⟶ 𝟙_ C) :
    closeEnds F φ (ψ + ψ') = closeEnds F φ ψ + closeEnds F φ ψ' := by
  simp [closeEnds, MonoidalPreadditive.tensor_add]

omit [BraidedCategory C] [RibbonCategory C] in
theorem closeEnds_smul_left {s t : List (TangleEnd κ)} (c : k) (φ : endsObject F s ⟶ 𝟙_ C)
    (ψ : endsObject F t ⟶ 𝟙_ C) : closeEnds F (c • φ) ψ = c • closeEnds F φ ψ := by
  simp [closeEnds, tensorHom_def]

omit [BraidedCategory C] [RibbonCategory C] in
theorem closeEnds_smul_right {s t : List (TangleEnd κ)} (c : k) (φ : endsObject F s ⟶ 𝟙_ C)
    (ψ : endsObject F t ⟶ 𝟙_ C) : closeEnds F φ (c • ψ) = c • closeEnds F φ ψ := by
  simp [closeEnds, tensorHom_def]

end Linear

end Canon.ChainMail
