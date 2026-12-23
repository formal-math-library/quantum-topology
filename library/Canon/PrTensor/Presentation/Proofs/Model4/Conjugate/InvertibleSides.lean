import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.SidesLift
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.StringSides
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridPointAxioms

/-!
# Invertible strings with prescribed sides

Strings of Morita grids on one colour given on two opposite sides of a square, starting at them
and constant on the corners, lift to an invertible string starting at the square which is constant
on the other two sides, with exactly the given restrictions.

## Main results

* `BraidedDualizability.BrTensModel.moritaGridCondition.exists_string_square`: on strings.
* `BraidedDualizability.BrTensModel.moritaGridCondition.exists_lift_invertible_sides`: in the
  diagram of strings of grids.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

namespace GridCondition

variable {C : GridCondition k} {m : ℕ} {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]

/-- Equal restrictions of strings have equal vertices, strings, edges and comparisons of
identities. -/
theorem components_of_restrict_eq {m₁ m₂ : ℕ} {P₁ P₂ Q₁ Q₂ R₁ R₂ : Type} [Preorder P₁]
    [Preorder P₂] [Preorder Q₁] [Preorder Q₂] [Preorder R₁] [Preorder R₂] {φ₁ : ColourMap m m₁}
    {f₁ : P →o P₁} {e₁ : Q →o Q₁} {r₁ : R →o R₁} {φ₂ : ColourMap m m₂} {f₂ : P →o P₂}
    {e₂ : Q →o Q₂} {r₂ : R →o R₂} {x : C.StringCat m₁ P₁ Q₁ R₁} {y : C.StringCat m₂ P₂ Q₂ R₂}
    (h : (restrictStrings φ₁ f₁ e₁ r₁).obj x = (restrictStrings φ₂ f₂ e₂ r₂).obj y) :
    (∀ β, (x.1 (r₁ β)).1.pullback φ₁ f₁ e₁ = (y.1 (r₂ β)).1.pullback φ₂ f₂ e₂) ∧
      HEq (x.2.pullback φ₁ f₁ e₁ r₁) (y.2.pullback φ₂ f₂ e₂ r₂) ∧
      (∀ {β γ : R} (a : β ≤ γ), HEq ((x.2.map (r₁.monotone a)).pullback φ₁ f₁ e₁)
        ((y.2.map (r₂.monotone a)).pullback φ₂ f₂ e₂)) ∧
      ∀ β, HEq ((GridHom.pullbackFunctor φ₁ f₁ e₁).mapIso (x.2.idIso (r₁ β)))
        ((GridHom.pullbackFunctor φ₂ f₂ e₂).mapIso (y.2.idIso (r₂ β))) := by
  have key : ∀ {U U' : R → C.Obj m P Q} {x' : C.StringsWith U} {y' : C.StringsWith U'},
      (⟨U, x'⟩ : C.StringCat m P Q R) = ⟨U', y'⟩ →
      (∀ β, (U β).1 = (U' β).1) ∧ HEq x' y' ∧
        (∀ {β γ : R} (a : β ≤ γ), HEq (x'.map a) (y'.map a)) ∧
          ∀ β, HEq (x'.idIso β) (y'.idIso β) := by
    intro U U' x' y' h'
    cases h'
    exact ⟨fun _ ↦ rfl, HEq.rfl, fun _ ↦ HEq.rfl, fun _ ↦ HEq.rfl⟩
  exact key (U := fun β ↦ (x.1 (r₁ β)).pullback φ₁ f₁ e₁)
    (U' := fun β ↦ (y.1 (r₂ β)).pullback φ₂ f₂ e₂) (x' := x.2.pullback φ₁ f₁ e₁ r₁)
    (y' := y.2.pullback φ₂ f₂ e₂ r₂) h

end GridCondition

namespace GridString

variable {m m' m'' : ℕ} {P Q P' Q' P'' Q'' R R' R'' : Type} [Preorder P] [Preorder Q] [Preorder P']
  [Preorder Q'] [Preorder P''] [Preorder Q''] [Preorder R] [Preorder R'] [Preorder R'']

/-- Equal strings have equal restrictions. -/
theorem heq_pullback {V V' : R → GridData k m P Q} (hV : V = V') {x : GridString V}
    {y : GridString V'} (h : HEq x y) (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q)
    (r : R' →o R) : HEq (x.pullback φ f e r) (y.pullback φ f e r) := by
  subst hV
  cases h
  rfl

/-- Restricting along a map and back along a section of it is restricting along neither. -/
theorem pullback_section {V : R → GridData k m P Q} (y : GridString V) (c : Q' →o Q)
    (g : Q →o Q') (r : R' →o R) (h : c.comp g = OrderHom.id) :
    (∀ β, (((V (r β)).pullback (ColourMap.id m) OrderHom.id c).pullback (ColourMap.id m)
        OrderHom.id OrderHom.id).pullback (ColourMap.id m) OrderHom.id g =
      (V (r β)).pullback (ColourMap.id m) OrderHom.id OrderHom.id) ∧
    HEq (((y.pullback (ColourMap.id m) OrderHom.id c OrderHom.id).pullback (ColourMap.id m)
        OrderHom.id OrderHom.id r).pullback (ColourMap.id m) OrderHom.id g OrderHom.id)
      (y.pullback (ColourMap.id m) OrderHom.id OrderHom.id r) := by
  refine ⟨fun β ↦ ?_, ((heq_pullback (funext fun β ↦ GridData.pullback_pullback _ _ _ _ _ _ _)
    (y.heq_pullback_pullback _ _ _ _ _ _ _ _) _ _ _ _).trans
      (heq_pullback_pullback _ _ _ _ _ _ _ _ _)).trans
    (congr_arg_heq (fun g' ↦ y.pullback (ColourMap.id m) OrderHom.id g' r) h)⟩
  rw [GridData.pullback_pullback, GridData.pullback_pullback]
  exact congrArg (fun g' ↦ (V (r β)).pullback (ColourMap.id m) OrderHom.id g') h

end GridString

namespace moritaGridCondition

variable {d : Fin 2 → (Fin 1 →o Fin 2)} {c : Fin 2 →o Fin 1}

/-- Strings out of two opposite sides of a square over one colour, constant on the corners, are
sides of one out of the square with equivalences at its edge, constant on the other two sides. -/
theorem exists_string_square (hd : Function.Injective fun i : Fin 2 ↦ d i 0)
    (x : (moritaGridCondition k).StringCat 1 (Fin 2) (Fin 2) (Fin 1))
    (e : Fin 2 → (moritaGridCondition k).StringCat 1 (Fin 2) (Fin 1) (Fin 2))
    (z : Fin 2 → (moritaGridCondition k).StringCat 1 (Fin 1) (Fin 1) (Fin 1))
    (hx : ∀ j, (GridCondition.restrictStrings (ColourMap.id 1) (d j) OrderHom.id OrderHom.id).obj
        x = (GridCondition.restrictStrings (ColourMap.id 1) OrderHom.id c OrderHom.id).obj (z j))
    (he : ∀ i j,
      (GridCondition.restrictStrings (ColourMap.id 1) (d j) OrderHom.id OrderHom.id).obj (e i) =
        (GridCondition.restrictStrings (ColourMap.id 1) OrderHom.id OrderHom.id c).obj (z j))
    (hs : ∀ i, (GridCondition.restrictStrings (ColourMap.id 1) OrderHom.id OrderHom.id
        (OrderHom.const (Fin 1) (0 : Fin 2))).obj (e i) =
      (GridCondition.restrictStrings (ColourMap.id 1) OrderHom.id (d i) OrderHom.id).obj x) :
    ∃ f : (moritaGridCondition k).StringCat 1 (Fin 2) (Fin 2) (Fin 2),
      (∀ S p q g i j h,
        ((((f.2.map (Fin.zero_le (1 : Fin 2))).hom S).row p q g).app i j h).IsEquivalence) ∧
      (GridCondition.restrictStrings (ColourMap.id 1) OrderHom.id OrderHom.id
        (OrderHom.const (Fin 1) (0 : Fin 2))).obj f = x ∧
      (∀ i, (GridCondition.restrictStrings (ColourMap.id 1) OrderHom.id (d i) OrderHom.id).obj f =
        e i) ∧
      ∀ j, (GridCondition.restrictStrings (ColourMap.id 1) (d j) OrderHom.id OrderHom.id).obj f =
        (GridCondition.restrictStrings (ColourMap.id 1) OrderHom.id OrderHom.id c).obj
          ((GridCondition.restrictStrings (ColourMap.id 1) OrderHom.id c OrderHom.id).obj
            (z j)) := by
  obtain ⟨V, s⟩ := x
  let U : Fin 2 → Fin 2 → GridData k 1 (Fin 1) (Fin 2) := fun j β ↦
    (((z j).1 (c β)).1.pullback (ColourMap.id 1) OrderHom.id c).pullback (ColourMap.id 1)
      OrderHom.id OrderHom.id
  let u : ∀ j, GridString (U j) := fun j ↦
    ((z j).2.pullback (ColourMap.id 1) OrderHom.id c OrderHom.id).pullback (ColourMap.id 1)
      OrderHom.id OrderHom.id c
  have X := fun j ↦ GridCondition.components_of_restrict_eq (hx j)
  have S := fun i ↦ GridCondition.components_of_restrict_eq (hs i)
  have E := fun i j ↦ GridCondition.components_of_restrict_eq (he i j)
  have hc : c 0 = 0 := Subsingleton.elim _ _
  have hu : ∀ {A B : GridData k 1 (Fin 1) (Fin 1)} (F : GridHom A B) (p q : Fin 1) (g : p ≤ q)
      (i₁ i₂ : Fin 1) (h : i₁ ≤ i₂),
      (((F.hom (fullColour 1)).row p q g).app i₁ i₂ h).IsEquivalence := by
    intro A B F p q g i₁ i₂ h
    obtain rfl : p = q := Subsingleton.elim p q
    exact (F.hom (fullColour 1)).vequiv p i₁ i₂ h
  -- the constant sides agree with the given ones at the corners
  have hw : ∀ i j : Fin 2, (∀ β : Fin 2,
        ((e i).1 β).1.pullback (ColourMap.id 1) (d j) OrderHom.id =
          (U j β).pullback (ColourMap.id 1) OrderHom.id (d i)) ∧
      HEq ((e i).2.pullback (ColourMap.id 1) (d j) OrderHom.id OrderHom.id)
        ((u j).pullback (ColourMap.id 1) OrderHom.id (d i) OrderHom.id) := by
    intro i j
    obtain ⟨h₁, h₂⟩ := (z j).2.pullback_section c (d i) c
      (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim _ _))
    exact ⟨fun β ↦ ((E i j).1 β).trans (h₁ β).symm, (E i j).2.1.trans h₂.symm⟩
  have hUL : ∀ j, (V 0).1.pullback (ColourMap.id 1) (d j) OrderHom.id = U j 0 ∧
      HEq ((s.map (le_refl (0 : Fin 1))).pullback (ColourMap.id 1) (d j) OrderHom.id)
        ((u j).map (le_refl (0 : Fin 2))) ∧
      HEq ((GridHom.pullbackFunctor (ColourMap.id 1) (d j) OrderHom.id).mapIso (s.idIso 0))
        ((u j).idIso 0) := by
    intro j
    have key : ∀ b : Fin 1, b = 0 →
        (V 0).1.pullback (ColourMap.id 1) (d j) OrderHom.id =
            (((z j).1 b).1.pullback (ColourMap.id 1) OrderHom.id c).pullback (ColourMap.id 1)
              OrderHom.id OrderHom.id ∧
          HEq ((s.map (le_refl (0 : Fin 1))).pullback (ColourMap.id 1) (d j) OrderHom.id)
            ((((z j).2.map (le_refl b)).pullback (ColourMap.id 1) OrderHom.id c).pullback
              (ColourMap.id 1) OrderHom.id OrderHom.id) ∧
          HEq ((GridHom.pullbackFunctor (ColourMap.id 1) (d j) OrderHom.id).mapIso (s.idIso 0))
            ((GridHom.pullbackFunctor (ColourMap.id 1) OrderHom.id OrderHom.id).mapIso
              ((GridHom.pullbackFunctor (ColourMap.id 1) OrderHom.id c).mapIso
                ((z j).2.idIso b))) := by
      rintro _ rfl
      exact ⟨((X j).1 0).trans (GridData.pullback_id _).symm,
        ((X j).2.2.1 (le_refl (0 : Fin 1))).trans (GridHom.heq_pullback_id _).symm,
        ((X j).2.2.2 0).trans (GridHom.heq_mapIso_id _).symm⟩
    obtain ⟨h₁, h₂, h₃⟩ := key (c 0) hc
    refine ⟨h₁, h₂, h₃.trans ((GridString.heq_pullback_idIso _ _ _ _ c 0).trans
      (GridHom.heq_mapIso rfl (heq_of_eq (GridHom.id_pullback _ _ _ _).symm) HEq.rfl
        (GridString.heq_pullback_idIso (z j).2 _ _ _ OrderHom.id (c 0)) _ _ _)).symm⟩
  obtain ⟨W, t, hW, hinv, h₀, hQ, hP⟩ := GridData.exists_string_sides (L := (V 0).1) (V 0).2.1
    (V 0).2.2 (f := d) (e := d) hd hd (s.map (le_refl (0 : Fin 1))) (s.idIso 0)
    (W := fun i β ↦ ((e i).1 β).1) (fun i β ↦ ((e i).1 β).2.2) (fun i ↦ (e i).2)
    (U := U) (fun j β ↦ (((z j).1 (c β)).2.2.pullback _ _ _).pullback _ _ _) u
    (fun j p q g i₁ i₂ h ↦
      hu ((z j).2.map (c.monotone (Fin.zero_le (1 : Fin 2)))) (c p) (c q) (c.monotone g) i₁ i₂ h)
    (fun i ↦ ⟨((S i).1 0).symm.trans ((e i).1 0).1.pullback_id,
      ((S i).2.2.1 (le_refl (0 : Fin 1))).symm.trans
        ((e i).2.map (le_refl (0 : Fin 2))).heq_pullback_id,
      ((S i).2.2.2 0).symm.trans (GridHom.heq_mapIso_id ((e i).2.idIso (0 : Fin 2)))⟩)
    hUL hw
  refine ⟨⟨fun β ↦ ⟨W β, hW β⟩, t⟩, hinv, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hV : ∀ β : Fin 1, (W 0).pullback (ColourMap.id 1) OrderHom.id OrderHom.id = (V β).1 :=
      fun β ↦ by
        obtain rfl := Subsingleton.elim β 0
        exact (GridData.pullback_id _).trans h₀.1
    refine GridCondition.stringCat_ext (funext fun β ↦ Subtype.ext (hV β))
      (GridString.heq_of_idIso (fun {β γ _} _ _ ↦ .inl (Subsingleton.elim β γ)) (funext hV) ?_ ?_)
    · intro β γ a
      obtain rfl := Subsingleton.elim β 0
      obtain rfl := Subsingleton.elim γ 0
      exact (GridHom.heq_pullback_id _).trans h₀.2.1
    · intro β
      obtain rfl := Subsingleton.elim β 0
      exact (GridString.heq_pullback_idIso t _ _ _ _ _).trans
        ((GridHom.heq_mapIso_id _).trans h₀.2.2)
  · exact GridCondition.stringCat_ext (funext fun β ↦ Subtype.ext ((hQ i).1 β)) (hQ i).2
  · exact GridCondition.stringCat_ext (funext fun β ↦ Subtype.ext ((hP j).1 β)) (hP j).2

/-- Strings starting at two opposite sides of a square, constant on the corners, lift to an
invertible string starting at the square which is constant on the other two sides. -/
theorem exists_lift_invertible_sides (x : (moritaGridCondition k).stringDiagram.cat 1 1 1 0)
    (e : Fin 2 → (moritaGridCondition k).stringDiagram.cat 1 1 0 1)
    (z : Fin 2 → (moritaGridCondition k).stringDiagram.cat 1 0 0 0)
    (hx : ∀ j : Fin 2,
      ((moritaGridCondition k).stringDiagram.restrP 1 (SimplexCategory.δ j) 1 0).obj x =
        ((moritaGridCondition k).stringDiagram.restrQ 1 0 (SimplexCategory.σ 0) 0).obj (z j))
    (he : ∀ i j : Fin 2,
      ((moritaGridCondition k).stringDiagram.restrP 1 (SimplexCategory.δ j) 0 1).obj (e i) =
        ((moritaGridCondition k).stringDiagram.restrS 1 0 0 (SimplexCategory.σ 0)).obj (z j))
    (hs : ∀ i : Fin 2,
      ((moritaGridCondition k).stringDiagram.restrS 1 1 0 (SimplexCategory.δ 1)).obj (e i) =
        ((moritaGridCondition k).stringDiagram.restrQ 1 1 (SimplexCategory.δ i) 0).obj x) :
    ∃ f : (moritaGridCondition k).stringDiagram.cat 1 1 1 1,
      Universe.IsInvertibleString
          ((moritaGridCondition k).stringDiagram.column (SegalGamma.mk 1) (op ⦋1⦌) (op ⦋1⦌)) f ∧
        ((moritaGridCondition k).stringDiagram.restrS 1 1 1 (SimplexCategory.δ 1)).obj f = x ∧
        (∀ i : Fin 2,
          ((moritaGridCondition k).stringDiagram.restrQ 1 1 (SimplexCategory.δ i) 1).obj f = e i) ∧
        ∀ j : Fin 2,
          ((moritaGridCondition k).stringDiagram.restrP 1 (SimplexCategory.δ j) 1 1).obj f =
            ((moritaGridCondition k).stringDiagram.restrS 1 0 1 (SimplexCategory.σ 0)).obj
              (((moritaGridCondition k).stringDiagram.restrQ 1 0 (SimplexCategory.σ 0) 0).obj
                (z j)) := by
  simp only [GridCondition.restrP_stringDiagram, GridCondition.restrQ_stringDiagram,
    GridCondition.restrS_stringDiagram, ← GridCondition.restrictStrings_id_eq] at hx he hs ⊢
  have h₀ : (SimplexCategory.δ (n := 0) 1).toOrderHom = OrderHom.const (Fin 1) (0 : Fin 2) :=
    OrderHom.ext _ _ (funext fun β ↦ by
      obtain rfl := Subsingleton.elim (α := Fin 1) β 0
      rfl)
  rw [h₀] at hs ⊢
  obtain ⟨f, hf, hf₀, hfe, hfz⟩ := exists_string_square
    (d := fun i ↦ (SimplexCategory.δ (n := 0) i).toOrderHom)
    (c := (SimplexCategory.σ (n := 0) 0).toOrderHom)
    (by decide) x e z hx he hs
  exact ⟨f, ((moritaGridCondition k).isInvertibleString_iff ⦋1⦌ (SegalGamma.mk 1) (op ⦋1⦌) f).2 hf,
    hf₀, hfe, hfz⟩

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
