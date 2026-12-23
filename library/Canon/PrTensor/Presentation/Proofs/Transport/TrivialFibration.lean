import Canon.CobordismGeneral.Values.Proofs.Exchange.HoPullbackTrivialFibration
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.PathArrow
import Canon.TensorCat.TC.Presentation

/-!
# Maps of n-uple simplicial spaces that are trivial fibrations at every level

A map of n-uple simplicial spaces that lifts against monomorphisms at every level induces maps
of this kind on spaces of arrows and of composition witnesses, is surjective on objects and
reflects equivalence of objects, and so reflects composites, invertibility and commuting
squares. No Segal condition and no fibrancy is needed.

## Main definitions and results

* `BraidedDualizability.Transport.IsLevelTrivialFibration f`: the notion.
* `BraidedDualizability.Transport.IsLevelTrivialFibration.homSpaceMapOfEq`,
  `BraidedDualizability.Transport.IsLevelTrivialFibration.compSpaceMap`: closure.
* `BraidedDualizability.Transport.IsLevelTrivialFibration.exists_objMap_eq`: surjectivity.
* `BraidedDualizability.Transport.IsLevelTrivialFibration.isEquivalentObj_iff`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace BraidedDualizability.Transport

open _root_.HigherCat _root_.HigherCat.NUpleSimplicialSpace

open TensorCat (IsCompositeArrow)
open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare)

variable {n : ℕ}

/-- A map of n-uple simplicial spaces that lifts against all monomorphisms at every level. -/
def IsLevelTrivialFibration {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) : Prop :=
  ∀ M, (MorphismProperty.monomorphisms SSet.{u}).rlp (f.app M)

/-- An object is equivalent to itself. -/
theorem isEquivalentObj_self : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x : X.Obj),
    IsEquivalentObj X x x
  | 0, _, _ => rfl
  | _ + 1, X, x => by
    refine ⟨Quot.mk _ (X.idHom x), Quot.mk _ (X.idHom x), ⟨X.idComp x, ?_, ?_, ?_⟩,
      ⟨X.idComp x, ?_, ?_, ?_⟩⟩
    all_goals first
      | exact congrArg (Quot.mk _) (X.compFirst_idComp x)
      | exact congrArg (Quot.mk _) (X.compSecond_idComp x)
      | exact congrArg (Quot.mk _) (X.compComposite_idComp x)

/-- A map that lifts against monomorphisms is surjective on vertices. -/
theorem exists_app_eq_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (y : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌, p.app (op ⦋0⦌) x = y := by
  have : HasLiftingProperty (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι p :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to X) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι p
      (SSet.yonedaEquiv.symm y) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
  rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- Maps that lift against monomorphisms are closed under products of two maps. -/
theorem rlp_monomorphisms_tensorHom {X₁ Y₁ X₂ Y₂ : SSet.{u}} {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂}
    (h₁ : (MorphismProperty.monomorphisms SSet.{u}).rlp p₁)
    (h₂ : (MorphismProperty.monomorphisms SSet.{u}).rlp p₂) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (p₁ ⊗ₘ p₂) := by
  intro A B i hi
  refine ⟨fun {s t} sq => ?_⟩
  have := h₁ i hi
  have := h₂ i hi
  have sq₁ : CommSq (s ≫ fst _ _) i p₁ (t ≫ fst _ _) :=
    ⟨by rw [Category.assoc, ← tensorHom_fst p₁ p₂, sq.w_assoc]⟩
  have sq₂ : CommSq (s ≫ snd _ _) i p₂ (t ≫ snd _ _) :=
    ⟨by rw [Category.assoc, ← tensorHom_snd p₁ p₂, sq.w_assoc]⟩
  refine CommSq.HasLift.mk' ⟨lift sq₁.lift sq₂.lift, ?_, ?_⟩
  · ext : 1 <;> simp [sq₁.fac_left, sq₂.fac_left]
  · ext : 1 <;> simp [sq₁.fac_right, sq₂.fac_right]

namespace IsLevelTrivialFibration

/-- An identity map is a levelwise trivial fibration. -/
theorem id (X : NUpleSimplicialSpace.{u} n) : IsLevelTrivialFibration (𝟙 X) := fun M => by
  intro A B i _
  change HasLiftingProperty i (𝟙 (X.obj M))
  infer_instance

/-- A levelwise trivial fibration is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_app {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    (hf : IsLevelTrivialFibration f) (M : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (f.app M) :=
  isWeakEquivalence_of_rlp_monomorphisms (hf M)

/-- A levelwise trivial fibration is surjective on objects. -/
theorem exists_objMap_eq {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    (hf : IsLevelTrivialFibration f) (y : Y.Obj) : ∃ x : X.Obj, objMap f x = y :=
  exists_app_eq_of_rlp_monomorphisms (hf _) y

variable {X Y : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y}

/-- The map of first slices of a levelwise trivial fibration is one. -/
theorem curryMap_app (hf : IsLevelTrivialFibration f) (a : SimplexCategoryᵒᵖ) :
    IsLevelTrivialFibration ((curryMap f).app a) := fun _ => hf _

/-- A levelwise trivial fibration induces one on spaces of arrows, with named ends. -/
theorem homSpaceMapOfEq (hf : IsLevelTrivialFibration f) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') :
    IsLevelTrivialFibration (NUpleSimplicialSpace.homSpaceMapOfEq f hx hy) := fun M => by
  dsimp only [NUpleSimplicialSpace.homSpaceMapOfEq, hoPullbackFunctor.map]
  refine CobordismGeneral.Exchange.rlp_hoPullback_map _ _ _ _ _ (hf.curryMap_app _ M) ?_
    (rlp_monomorphisms_tensorHom (hf.curryMap_app _ M) (hf.curryMap_app _ M))
  intro A B i _
  exact (inferInstance : HasLiftingProperty i (𝟙 (Δ[0] : SSet.{u})))

/-- A levelwise trivial fibration induces one on spaces of arrows. -/
theorem homSpaceMap (hf : IsLevelTrivialFibration f) (x y : X.Obj) :
    IsLevelTrivialFibration (NUpleSimplicialSpace.homSpaceMap f x y) :=
  hf.homSpaceMapOfEq (x := x) (y := y) rfl rfl

/-- A levelwise trivial fibration induces one on spaces of composition witnesses. -/
theorem compSpaceMap (hf : IsLevelTrivialFibration f) (x y z : X.Obj) :
    IsLevelTrivialFibration (NUpleSimplicialSpace.compSpaceMap f x y z) := fun M => by
  dsimp only [NUpleSimplicialSpace.compSpaceMap, hoPullbackFunctor.map]
  refine CobordismGeneral.Exchange.rlp_hoPullback_map _ _ _ _ _ (hf.curryMap_app _ M) ?_
    (rlp_monomorphisms_tensorHom (hf.curryMap_app _ M)
      (rlp_monomorphisms_tensorHom (hf.curryMap_app _ M) (hf.curryMap_app _ M)))
  intro A B i _
  exact (inferInstance : HasLiftingProperty i (𝟙 (Δ[0] : SSet.{u})))

end IsLevelTrivialFibration

/-- A map of spaces of composition witnesses commutes with taking the first arrow. -/
theorem objMap_compFirst_compSpaceMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    objMap (Y.compFirst _ _ _) (objMap (compSpaceMap f x y z) t) =
      objMap (homSpaceMap f x y) (objMap (X.compFirst x y z) t) :=
  congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compFirst f x y z)

/-- A map of spaces of composition witnesses commutes with taking the second arrow. -/
theorem objMap_compSecond_compSpaceMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    objMap (Y.compSecond _ _ _) (objMap (compSpaceMap f x y z) t) =
      objMap (homSpaceMap f y z) (objMap (X.compSecond x y z) t) :=
  congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compSecond f x y z)

/-- A map of spaces of composition witnesses commutes with taking the composite arrow. -/
theorem objMap_compComposite_compSpaceMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    {x y z : X.Obj} (t : (X.compSpace x y z).Obj) :
    objMap (Y.compComposite _ _ _) (objMap (compSpaceMap f x y z) t) =
      objMap (homSpaceMap f x z) (objMap (X.compComposite x y z) t) :=
  congrArg (fun φ => objMap φ t) (compSpaceMap_comp_compComposite f x y z)

/-- A levelwise trivial fibration reflects equivalence of objects. -/
theorem IsLevelTrivialFibration.isEquivalentObj_of_map : ∀ {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}, IsLevelTrivialFibration f →
    ∀ {x x' : X.Obj}, IsEquivalentObj Y (objMap f x) (objMap f x') → IsEquivalentObj X x x'
  | 0, _, _, _, hf, _, _, h =>
    (isWeakEquivalence_of_rlp_monomorphisms (hf _)).bijective_mapπ₀.1 h
  | n + 1, X, Y, f, hf, x, x', ⟨u, v, ⟨t, h₁, h₂, h₃⟩, ⟨t', h₁', h₂', h₃'⟩⟩ => by
    let F : ∀ a b : X.Obj, Quot (IsEquivalentObj (X.homSpace a b)) →
        Quot (IsEquivalentObj (Y.homSpace (objMap f a) (objMap f b))) := fun a b =>
      Quot.map (objMap (NUpleSimplicialSpace.homSpaceMap f a b)) fun _ _ h =>
        isEquivalentObj_objMap (NUpleSimplicialSpace.homSpaceMap f a b) h
    have hr : ∀ (a b : X.Obj) {p q : (X.homSpace a b).Obj},
        IsEquivalentObj (Y.homSpace _ _) (objMap (NUpleSimplicialSpace.homSpaceMap f a b) p)
          (objMap (NUpleSimplicialSpace.homSpaceMap f a b) q) →
        IsEquivalentObj (X.homSpace a b) p q := fun a b _ _ =>
      (hf.homSpaceMap a b).isEquivalentObj_of_map
    -- the induced map on classes of arrows is injective: it has a left inverse by lifting
    have hF : ∀ a b, Function.Injective (F a b) := fun a b => by
      choose σ hσ using (hf.homSpaceMap a b).exists_objMap_eq
      let G : Quot (IsEquivalentObj (Y.homSpace (objMap f a) (objMap f b))) →
          Quot (IsEquivalentObj (X.homSpace a b)) := Quot.map σ fun p q h =>
        hr a b (by rw [hσ, hσ]; exact h)
      refine Function.LeftInverse.injective (g := G) fun q => ?_
      induction q using Quot.ind with
      | mk p => exact Quot.sound (hr a b (by rw [hσ]; exact isEquivalentObj_self _ _))
    have hS : ∀ a b, Function.Surjective (F a b) := fun a b q => by
      induction q using Quot.ind with
      | mk p =>
        obtain ⟨p, rfl⟩ := (hf.homSpaceMap a b).exists_objMap_eq p
        exact ⟨Quot.mk _ p, rfl⟩
    obtain ⟨u, rfl⟩ := hS x x' u
    obtain ⟨v, rfl⟩ := hS x' x v
    obtain ⟨t, rfl⟩ := (hf.compSpaceMap x x' x).exists_objMap_eq t
    obtain ⟨t', rfl⟩ := (hf.compSpaceMap x' x x').exists_objMap_eq t'
    rw [objMap_compFirst_compSpaceMap] at h₁ h₁'
    rw [objMap_compSecond_compSpaceMap] at h₂ h₂'
    rw [objMap_compComposite_compSpaceMap, ← objMap_homSpaceMap_idHom] at h₃ h₃'
    exact ⟨u, v, ⟨t, hF _ _ h₁, hF _ _ h₂, hF _ _ h₃⟩,
      ⟨t', hF _ _ h₁', hF _ _ h₂', hF _ _ h₃'⟩⟩

/-- A levelwise trivial fibration preserves and reflects equivalence of objects. -/
theorem IsLevelTrivialFibration.isEquivalentObj_iff {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    (hf : IsLevelTrivialFibration f) {x x' : X.Obj} {y y' : Y.Obj} (hx : objMap f x = y)
    (hx' : objMap f x' = y') : IsEquivalentObj Y y y' ↔ IsEquivalentObj X x x' := by
  subst hx hx'
  exact ⟨hf.isEquivalentObj_of_map, isEquivalentObj_objMap f⟩

variable {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- Maps preserve composites of arrows. -/
theorem isCompositeArrow_objMap (f : X ⟶ Y) {x y z : X.Obj} {a : (X.homSpace x y).Obj}
    {b : (X.homSpace y z).Obj} {c : (X.homSpace x z).Obj} (h : IsCompositeArrow X a b c) :
    IsCompositeArrow Y (objMap (homSpaceMap f x y) a) (objMap (homSpaceMap f y z) b)
      (objMap (homSpaceMap f x z) c) := by
  obtain ⟨t, h₁, h₂, h₃⟩ := h
  refine ⟨objMap (compSpaceMap f x y z) t, ?_, ?_, ?_⟩
  · rw [objMap_compFirst_compSpaceMap]; exact isEquivalentObj_objMap _ h₁
  · rw [objMap_compSecond_compSpaceMap]; exact isEquivalentObj_objMap _ h₂
  · rw [objMap_compComposite_compSpaceMap]; exact isEquivalentObj_objMap _ h₃

/-- Maps preserve invertibility of arrows. -/
theorem isInvertibleArrow_objMap (f : X ⟶ Y) {x y : X.Obj} {a : (X.homSpace x y).Obj}
    (h : IsInvertibleArrow X a) : IsInvertibleArrow Y (objMap (homSpaceMap f x y) a) := by
  obtain ⟨b, h₁, h₂⟩ := h
  refine ⟨objMap (homSpaceMap f y x) b, ?_, ?_⟩
  · rw [← objMap_homSpaceMap_idHom]; exact isCompositeArrow_objMap f h₁
  · rw [← objMap_homSpaceMap_idHom]; exact isCompositeArrow_objMap f h₂

/-- Maps preserve commuting squares. -/
theorem isCommutingSquare_objMap (f : X ⟶ Y) {a b c d : X.Obj} {p : (X.homSpace a b).Obj}
    {q : (X.homSpace b d).Obj} {p' : (X.homSpace a c).Obj} {q' : (X.homSpace c d).Obj}
    (h : IsCommutingSquare X p q p' q') :
    IsCommutingSquare Y (objMap (homSpaceMap f a b) p) (objMap (homSpaceMap f b d) q)
      (objMap (homSpaceMap f a c) p') (objMap (homSpaceMap f c d) q') := by
  obtain ⟨r, h₁, h₂⟩ := h
  exact ⟨_, isCompositeArrow_objMap f h₁, isCompositeArrow_objMap f h₂⟩

namespace IsLevelTrivialFibration

variable {f : X ⟶ Y}

/-- A levelwise trivial fibration reflects composites of arrows. -/
theorem isCompositeArrow_of_map (hf : IsLevelTrivialFibration f) {x y z : X.Obj}
    {a : (X.homSpace x y).Obj} {b : (X.homSpace y z).Obj} {c : (X.homSpace x z).Obj}
    (h : IsCompositeArrow Y (objMap (NUpleSimplicialSpace.homSpaceMap f x y) a)
      (objMap (NUpleSimplicialSpace.homSpaceMap f y z) b)
      (objMap (NUpleSimplicialSpace.homSpaceMap f x z) c)) : IsCompositeArrow X a b c := by
  obtain ⟨t, h₁, h₂, h₃⟩ := h
  obtain ⟨t, rfl⟩ := (hf.compSpaceMap x y z).exists_objMap_eq t
  rw [objMap_compFirst_compSpaceMap] at h₁
  rw [objMap_compSecond_compSpaceMap] at h₂
  rw [objMap_compComposite_compSpaceMap] at h₃
  exact ⟨t, (hf.homSpaceMap x y).isEquivalentObj_of_map h₁,
    (hf.homSpaceMap y z).isEquivalentObj_of_map h₂,
    (hf.homSpaceMap x z).isEquivalentObj_of_map h₃⟩

/-- A levelwise trivial fibration reflects invertibility of arrows. -/
theorem isInvertibleArrow_of_map (hf : IsLevelTrivialFibration f) {x y : X.Obj}
    {a : (X.homSpace x y).Obj}
    (h : IsInvertibleArrow Y (objMap (NUpleSimplicialSpace.homSpaceMap f x y) a)) :
    IsInvertibleArrow X a := by
  obtain ⟨b, h₁, h₂⟩ := h
  obtain ⟨b, rfl⟩ := (hf.homSpaceMap y x).exists_objMap_eq b
  rw [← objMap_homSpaceMap_idHom] at h₁ h₂
  exact ⟨b, hf.isCompositeArrow_of_map h₁, hf.isCompositeArrow_of_map h₂⟩

/-- A levelwise trivial fibration reflects commuting squares. -/
theorem isCommutingSquare_of_map (hf : IsLevelTrivialFibration f) {a b c d : X.Obj}
    {p : (X.homSpace a b).Obj} {q : (X.homSpace b d).Obj} {p' : (X.homSpace a c).Obj}
    {q' : (X.homSpace c d).Obj}
    (h : IsCommutingSquare Y (objMap (NUpleSimplicialSpace.homSpaceMap f a b) p)
      (objMap (NUpleSimplicialSpace.homSpaceMap f b d) q)
      (objMap (NUpleSimplicialSpace.homSpaceMap f a c) p')
      (objMap (NUpleSimplicialSpace.homSpaceMap f c d) q')) :
    IsCommutingSquare X p q p' q' := by
  obtain ⟨r, h₁, h₂⟩ := h
  obtain ⟨r, rfl⟩ := (hf.homSpaceMap a d).exists_objMap_eq r
  exact ⟨r, hf.isCompositeArrow_of_map h₁, hf.isCompositeArrow_of_map h₂⟩

end IsLevelTrivialFibration

end BraidedDualizability.Transport
