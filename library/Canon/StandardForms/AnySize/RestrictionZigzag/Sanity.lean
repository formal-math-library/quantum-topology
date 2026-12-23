import Canon.CobordismLurie.FunctorCategory.Sanity
import Canon.CobordismLurie.UncollapsedFun.Sanity
import Canon.StandardForms.AnySize.RestrictionZigzag

/-!
# Tests for the natural map of the universal property of the functor category

* The zigzag is natural in `E`, at both ends by restriction along a map `E' → E`.
* In one direction it is a single map, which curries: a strict transformation `α : A × E → C` goes
  to the map with the value `α (a, E(f) e)` at a point `e` of `E_k` and a cell `f` of `Θ(k)`.
* In one direction it is an equivalence for `E` the category `0 → 1 → ⋯ → k`, for all `A` and `C`.
* In two directions, for `E` the representable of `(0, 1)`, which is no 2-fold Segal space, it is
  no equivalence: the transformations have three components and the maps into the functor category
  have two.
-/

namespace StandardForms.AnySize.RestrictionZigzagSanity

open CategoryTheory Simplicial Opposite MonoidalCategory Limits HigherCat CobordismLurie
open FunctorCategorySanity

universe u

/-- The zigzag is natural in `E`: a map `g : E' → E` restricts the transformations out of `A × E`
and the maps out of `E`. -/
theorem exists_natTrans {n : ℕ} (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {E E' : NUpleSimplicialSpace.{u} n} (g : E' ⟶ E) :
    ∃ τ : restrictionZigzag A C E ⟶ restrictionZigzag A C E',
      τ.app .left = coherentNat.precomp (Functor.uncurry.obj A ◁ Functor.whiskerLeft
        (CategoryTheory.Prod.snd SegalGamma _) g) (Functor.uncurry.obj C) ∧
      τ.app .right = coherentNat.precomp g (symmMonoidalFun A C) :=
  ⟨cospanHomMk (coherentNat.precomp g (uncollapsedFun A C)) _ _
    (restrictAlongSimplices_natural A C g) (toUncollapsedMaps_natural A C g), rfl, rfl⟩

/-- In one direction the zigzag is a single map, and this map curries. -/
theorem exists_curry_one (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (E : NUpleSimplicialSpace.{u} 1) :
    ∃ r : (restrictionZigzag A C E).obj .left ⟶ (restrictionZigzag A C E).obj .right,
      r ≫ (restrictionZigzag A C E).map WalkingCospan.Hom.inr =
        (restrictionZigzag A C E).map WalkingCospan.Hom.inl ∧
      ∀ (α : Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E) ⟶
          Functor.uncurry.obj C)
        (k : (Fin 1 → SimplexCategory)ᵒᵖ) (e : (E.obj k) _⦋0⦌)
        (d : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
        (a : ((Functor.uncurry.obj A).obj d) _⦋0⦌) (f : d.2.unop ⟶ k.unop),
        (r ≫ coherentNat.evalAt (F := E) k e ≫
          coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
            (NUpleSimplicialSpace.cell.{u} 1).obj k.unop)) d
            ⟨a, ULift.up (Quot.mk _ f)⟩).app (op ⦋0⦌) (coherentNat.ofNatTrans α) =
          (α.app d).app (op ⦋0⦌) (a, (E.map f.op).app (op ⦋0⦌) e) := by
  have := isIso_toUncollapsedMaps_one A C E
  obtain ⟨r, hr⟩ : ∃ r, r ≫ toUncollapsedMaps A C E = restrictAlongSimplices A C E :=
    ⟨restrictAlongSimplices A C E ≫ inv (toUncollapsedMaps A C E), by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  refine ⟨r, hr, fun α k e d a f => ?_⟩
  have h := congrArg (fun t => t ≫ coherentNat.evalAt (F := E) k e ≫
    coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
      (representableFunctor.{u} 1).obj k.unop)) (G := Functor.uncurry.obj C) d
      ⟨a, ULift.up f⟩) hr
  refine Eq.trans ?_ (restrictAlongSimplices_ofNatTrans A C E α k e d a f)
  refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) (coherentNat.ofNatTrans α)) h)
  exact congrArg (fun t => t.app (op ⦋0⦌) (r.app (op ⦋0⦌) (coherentNat.ofNatTrans α)))
    (toUncollapsedMaps_evalAt A C E k e d a f).symm

/-- In one direction the natural map is an equivalence for `E` a representable, which is the
category `0 → 1 → ⋯ → k`, whatever `A` and `C` are. -/
theorem isWeakEquivalence_map_representable (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (a : Fin 1 → SimplexCategory) :
    IsWeakEquivalence ((restrictionZigzag A C ((representableFunctor.{u} 1).obj a)).map
        WalkingCospan.Hom.inl) ∧
      IsWeakEquivalence ((restrictionZigzag A C ((representableFunctor.{u} 1).obj a)).map
        WalkingCospan.Hom.inr) :=
  have := isIso_toUncollapsedMaps_one A C ((representableFunctor.{u} 1).obj a)
  ⟨isWeakEquivalence_restrictAlongSimplices_representable A C a,
    isWeakEquivalence_of_isIso (toUncollapsedMaps A C ((representableFunctor.{u} 1).obj a))⟩

/-- Out of the free `Γ`-object on one object, into the constant `Γ`-object at the representable of
`(0, 1)` and for `E` this representable, the transformations have three components: the monotone
maps from an arrow to an arrow. -/
theorem card_π₀_left :
    Nat.card ((restrictionZigzag
      (coyoneda.obj (op (1 : ℕ)) ⋙ discrete ⋙ Functor.const (Fin 2 → SimplexCategory)ᵒᵖ)
      ((Functor.const SegalGamma).obj ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]))
      ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])).obj .left).π₀ = 3 := by
  have h := UncollapsedFunSanity.isWeakEquivalence_evalAt_uncollapsedFun_freeGamma
    ((Functor.const SegalGamma).obj ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]))
    (op ![⦋0⦌, ⦋1⦌])
  exact (Nat.card_congr ((Equiv.ofBijective _ h.bijective_mapπ₀).trans
    (π₀DiscreteEquiv (ULift.{0, 0} ((![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) ⟶ ![⦋0⦌, ⦋1⦌]))))).trans
      UncollapsedFunSanity.card_representableFunctor

/-- The walking cell of `(0, 1)` is a point. -/
theorem isIso_cell_map_toZero :
    IsIso ((NUpleSimplicialSpace.cell.{0} 2).map
      (toZero (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory))) := by
  have : ∀ l q, IsIso ((((NUpleSimplicialSpace.cell.{0} 2).map
      (toZero (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory))).app l).app q) := fun l q => by
    rw [isIso_iff_bijective]
    refine ⟨fun x y _ => congrArg ULift.up ?_, ?_⟩
    · obtain ⟨x⟩ := x
      obtain ⟨y⟩ := y
      induction x using Quot.inductionOn with
      | _ f =>
      induction y using Quot.inductionOn with
      | _ g =>
      refine Quot.sound ⟨0, fun j hj => ?_, 0, SimplexCategory.isTerminalZero.hom_ext _ _⟩
      obtain rfl : j = 0 := Fin.le_zero_iff.1 hj
      exact SimplexCategory.isTerminalZero.hom_ext _ _
    · rintro ⟨y⟩
      induction y using Quot.inductionOn with
      | _ f =>
      exact ⟨ULift.up (Quot.mk _ fun i => SimplexCategory.const _ _ 0), congrArg ULift.up
        (congrArg (Quot.mk _) (funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _))⟩
  have : ∀ l, IsIso (((NUpleSimplicialSpace.cell.{0} 2).map
      (toZero (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory))).app l) := fun l =>
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- In the same case the maps into the functor category have two components: the functor category
has two objects, and no arrows in the second direction between objects. -/
theorem card_π₀_right :
    Nat.card ((restrictionZigzag
      (coyoneda.obj (op (1 : ℕ)) ⋙ discrete ⋙ Functor.const (Fin 2 → SimplexCategory)ᵒᵖ)
      ((Functor.const SegalGamma).obj ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]))
      ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])).obj .right).π₀ = 2 := by
  let B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
    (Functor.const SegalGamma).obj ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])
  have h := CellSanity.isWeakEquivalence_evalAt_representable
    (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) (symmMonoidalFun (MonoidalFunSanity.freeGamma 2) B)
  have := isIso_cell_map_toZero
  have : IsIso ((symmMonoidalFun (MonoidalFunSanity.freeGamma 2) B).map
      (toZero (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory)).op) :=
    MonoidalFunSanity.isIso_precomp (Functor.uncurry.obj (MonoidalFunSanity.freeGamma 2) ◁
      Functor.whiskerLeft (CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ)
        ((NUpleSimplicialSpace.cell.{0} 2).map
          (toZero (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory)))) (Functor.uncurry.obj B)
  have h' := isWeakEquivalence_of_isIso ((symmMonoidalFun (MonoidalFunSanity.freeGamma 2) B).map
    (toZero (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory)).op)
  refine (Nat.card_congr ((Equiv.ofBijective _ h.bijective_mapπ₀).trans
    ((Equiv.ofBijective _ h'.bijective_mapπ₀).symm.trans
      ((Equiv.ofBijective _ (MonoidalFunSanity.bijective_mapπ₀_evalObj_freeGamma B)).trans
        (π₀DiscreteEquiv (ULift.{0, 0} (zeroIndex 2 ⟶ ![⦋0⦌, ⦋1⦌]))))))).trans ?_
  refine (Nat.card_congr ((Equiv.ulift.trans (piFinTwoEquiv fun i : Fin 2 =>
      (⦋0⦌ : SimplexCategory) ⟶ (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) i)).trans
    (Equiv.prodCongr SimplexCategory.homEquivOrderHom SimplexCategory.homEquivOrderHom))).trans ?_
  show Nat.card ((Fin 1 →o Fin 1) × (Fin 1 →o Fin 2)) = 2
  rw [Nat.card_congr (Equiv.prodCongr
    (⟨fun f => ⟨f, f.monotone⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩ :
      (Fin 1 →o Fin 1) ≃ {f : Fin 1 → Fin 1 // Monotone f})
    (⟨fun f => ⟨f, f.monotone⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩ :
      (Fin 1 →o Fin 2) ≃ {f : Fin 1 → Fin 2 // Monotone f})), Nat.card_eq_fintype_card]
  decide

/-- Hence the natural map is no equivalence there: `E` is no 2-fold Segal space, since its objects
in the first direction have arrows in the second. -/
theorem not_isWeakEquivalence_map :
    ¬ (IsWeakEquivalence ((restrictionZigzag
          (coyoneda.obj (op (1 : ℕ)) ⋙ discrete ⋙ Functor.const (Fin 2 → SimplexCategory)ᵒᵖ)
          ((Functor.const SegalGamma).obj ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]))
          ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])).map WalkingCospan.Hom.inl) ∧
        IsWeakEquivalence ((restrictionZigzag
          (coyoneda.obj (op (1 : ℕ)) ⋙ discrete ⋙ Functor.const (Fin 2 → SimplexCategory)ᵒᵖ)
          ((Functor.const SegalGamma).obj ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]))
          ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])).map WalkingCospan.Hom.inr)) := by
  rintro ⟨h, h'⟩
  have e := Nat.card_congr ((Equiv.ofBijective _ h.bijective_mapπ₀).trans
    (Equiv.ofBijective _ h'.bijective_mapπ₀).symm)
  rw [card_π₀_left, card_π₀_right] at e
  omega

end StandardForms.AnySize.RestrictionZigzagSanity
