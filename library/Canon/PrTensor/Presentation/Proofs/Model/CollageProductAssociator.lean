import Canon.PrTensor.Presentation.Proofs.Model.Trifunctor
import Canon.PrTensor.Presentation.Proofs.Model.CollageBases

/-!
# Coherence isomorphisms on Deligne–Kelly products of cells

The composition on products of the cells of two collages has an associator and unitors; each is
the unique extension of the componentwise one on pure tensors.

## Main definitions

* `BraidedDualizability.TensModel.CollageBases.assoc`: the associator.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

universe u

open Collage

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B : Collage k P}

namespace CollageBases

variable (D : CollageBases A B) {i j l p : P}

/-- A product of pairs of cells. -/
abbrev bx (h : i ≤ j) (x : Pair A B i j h) : (D.hom i j h).Obj := (D.box i j h).obj x

/-- Composition of objects. -/
abbrev mul (h : i ≤ j) (h' : j ≤ l) (X : (D.hom i j h).Obj) (Y : (D.hom j l h').Obj) :
    (D.hom i l (h.trans h')).Obj :=
  ((D.comp h h').obj X).obj Y

/-- Composition with a fixed first factor on morphisms. -/
abbrev mulL (h : i ≤ j) (h' : j ≤ l) (X : (D.hom i j h).Obj) {Y Y' : (D.hom j l h').Obj}
    (g : Y ⟶ Y') : D.mul h h' X Y ⟶ D.mul h h' X Y' :=
  ((D.comp h h').obj X).map g

/-- Composition with a fixed second factor on morphisms. -/
abbrev mulR (h : i ≤ j) (h' : j ≤ l) {X X' : (D.hom i j h).Obj} (f : X ⟶ X')
    (Y : (D.hom j l h').Obj) : D.mul h h' X Y ⟶ D.mul h h' X' Y :=
  ((D.comp h h').map f).app Y

/-- Morphisms in the two factors of a composite may be applied in either order. -/
theorem exchange (h : i ≤ j) (h' : j ≤ l) {X X' : (D.hom i j h).Obj} (f : X ⟶ X')
    {Y Y' : (D.hom j l h').Obj} (g : Y ⟶ Y') :
    D.mulL h h' X g ≫ D.mulR h h' f Y' = D.mulR h h' f Y ≫ D.mulL h h' X' g :=
  ((D.comp h h').map f).naturality g

/-- The associativity comparison on pairs. -/
def baseAssoc (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (x : Pair A B i j h) (y : Pair A B j l h')
    (z : Pair A B l p h'') :
    D.mul (h.trans h') h'' (D.mul h h' (D.bx h x) (D.bx h' y)) (D.bx h'' z) ≅
      D.mul h (h'.trans h'') (D.bx h x) (D.mul h' h'' (D.bx h' y) (D.bx h'' z)) :=
  ((D.comp (h.trans h') h'').mapIso (D.e h h' x y)).app (D.bx h'' z) ≪≫
    D.e (h.trans h') h'' _ z ≪≫ (D.box i p _).mapIso (pairAssoc A B h h' h'' x y z) ≪≫
      (D.e h (h'.trans h'') x _).symm ≪≫
        ((D.comp h (h'.trans h'')).obj (D.bx h x)).mapIso (D.e h' h'' y z).symm

/-- The comparison on pairs is the componentwise associator after composing the products. -/
theorem baseAssoc_e (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (x : Pair A B i j h)
    (y : Pair A B j l h') (z : Pair A B l p h'') :
    (D.baseAssoc h h' h'' x y z).hom ≫
        D.mulL h (h'.trans h'') (D.bx h x) (D.e h' h'' y z).hom ≫
          (D.e h (h'.trans h'') x _).hom =
      D.mulR (h.trans h') h'' (D.e h h' x y).hom (D.bx h'' z) ≫ (D.e (h.trans h') h'' _ z).hom ≫
        (D.box i p _).map (pairAssoc A B h h' h'' x y z).hom := by
  simp [baseAssoc, mulL, mulR, ← Functor.map_comp_assoc]

/-- The composition is associative, as on pairs. -/
theorem exists_assoc (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) :
    ∃ η : bifunctorComp₁₂ (D.comp h h') (D.comp (h.trans h') h'') ≅
        bifunctorComp₂₃ (D.comp h (h'.trans h'')) (D.comp h' h''),
      ∀ x y z, ((η.hom.app (D.bx h x)).app (D.bx h' y)).app (D.bx h'' z) =
        (D.baseAssoc h h' h'' x y z).hom := by
  refine (D.isBase i j h).exists_trifunctorIso (D.isBase j l h')
    (D.isBase l p h'')
    (isCocontinuousTrilinear_comp₁₂ (D.cocontinuous_left h h') (D.cocontinuous_right h h')
      (D.cocontinuous_left _ h'') (D.cocontinuous_right _ h''))
    (isCocontinuousTrilinear_comp₂₃ (D.cocontinuous_left h _) (D.cocontinuous_right h _)
      (D.cocontinuous_left h' h'') (D.cocontinuous_right h' h''))
    (D.baseAssoc h h' h'') (fun {x x'} f y z ↦ ?_) (fun x {y y'} g z ↦ ?_)
    (fun x y {z z'} e ↦ ?_)
  · change D.mulR _ h'' (D.mulR h h' ((D.box i j h).map f) _) _ ≫ _ =
      _ ≫ D.mulR h _ ((D.box i j h).map f) _
    rw [← cancel_mono (D.mulL h (h'.trans h'') (D.bx h x') (D.e h' h'' y z).hom ≫
      (D.e h (h'.trans h'') x' _).hom), Category.assoc, Category.assoc, baseAssoc_e,
      ← NatTrans.naturality_assoc, D.e_left, reassoc_of% (D.baseAssoc_e h h' h'' x y z),
      ← NatTrans.comp_app_assoc, ← Functor.map_comp, D.e_left, Functor.map_comp,
      NatTrans.comp_app_assoc, reassoc_of% (D.e_left (h.trans h') h''), ← Functor.map_comp,
      ← Functor.map_comp]
    exact congrArg (fun t ↦ _ ≫ _ ≫ (D.box i p _).map t)
      (pairAssoc_naturality_left A B h h' h'' f y z)
  · change D.mulR _ h'' (D.mulL h h' _ ((D.box j l h').map g)) _ ≫ _ =
      _ ≫ D.mulL h _ _ (D.mulR h' h'' ((D.box j l h').map g) _)
    rw [← cancel_mono (D.mulL h (h'.trans h'') (D.bx h x) (D.e h' h'' y' z).hom ≫
      (D.e h (h'.trans h'') x _).hom), Category.assoc, Category.assoc, baseAssoc_e,
      ← Functor.map_comp_assoc, D.e_left, Functor.map_comp_assoc, D.e_right,
      reassoc_of% (D.baseAssoc_e h h' h'' x y z), ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      D.e_right, Functor.map_comp, NatTrans.comp_app_assoc,
      reassoc_of% (D.e_left (h.trans h') h''), ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun t ↦ _ ≫ _ ≫ (D.box i p _).map t)
      (pairAssoc_naturality_middle A B h h' h'' x g z)
  · change D.mulL _ h'' _ ((D.box l p h'').map e) ≫ _ =
      _ ≫ D.mulL h _ _ (D.mulL h' h'' _ ((D.box l p h'').map e))
    rw [← cancel_mono (D.mulL h (h'.trans h'') (D.bx h x) (D.e h' h'' y z').hom ≫
      (D.e h (h'.trans h'') x _).hom), Category.assoc, Category.assoc, baseAssoc_e,
      ← Functor.map_comp_assoc, D.e_right, Functor.map_comp_assoc, D.e_right,
      reassoc_of% (D.baseAssoc_e h h' h'' x y z), NatTrans.naturality_assoc,
      reassoc_of% (D.e_right (h.trans h') h''), ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun t ↦ _ ≫ _ ≫ (D.box i p _).map t)
      (pairAssoc_naturality_right A B h h' h'' x y e)

/-- The associator. -/
def assoc (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (X : (D.hom i j h).Obj) (Y : (D.hom j l h').Obj)
    (Z : (D.hom l p h'').Obj) :
    D.mul (h.trans h') h'' (D.mul h h' X Y) Z ≅ D.mul h (h'.trans h'') X (D.mul h' h'' Y Z) :=
  (((D.exists_assoc h h' h'').choose.app X).app Y).app Z

/-- The associator is natural in the first cell. -/
theorem assoc_left (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) {X X' : (D.hom i j h).Obj} (f : X ⟶ X')
    (Y : (D.hom j l h').Obj) (Z : (D.hom l p h'').Obj) :
    D.mulR (h.trans h') h'' (D.mulR h h' f Y) Z ≫ (D.assoc h h' h'' X' Y Z).hom =
      (D.assoc h h' h'' X Y Z).hom ≫ D.mulR h (h'.trans h'') f (D.mul h' h'' Y Z) :=
  congr_app (congr_app ((D.exists_assoc h h' h'').choose.hom.naturality f) Y) Z

/-- The associator is natural in the middle cell. -/
theorem assoc_middle (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (X : (D.hom i j h).Obj)
    {Y Y' : (D.hom j l h').Obj} (g : Y ⟶ Y') (Z : (D.hom l p h'').Obj) :
    D.mulR (h.trans h') h'' (D.mulL h h' X g) Z ≫ (D.assoc h h' h'' X Y' Z).hom =
      (D.assoc h h' h'' X Y Z).hom ≫ D.mulL h (h'.trans h'') X (D.mulR h' h'' g Z) :=
  congr_app (((D.exists_assoc h h' h'').choose.hom.app X).naturality g) Z

/-- The associator is natural in the last cell. -/
theorem assoc_right (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (X : (D.hom i j h).Obj)
    (Y : (D.hom j l h').Obj) {Z Z' : (D.hom l p h'').Obj} (e : Z ⟶ Z') :
    D.mulL (h.trans h') h'' (D.mul h h' X Y) e ≫ (D.assoc h h' h'' X Y Z').hom =
      (D.assoc h h' h'' X Y Z).hom ≫ D.mulL h (h'.trans h'') X (D.mulL h' h'' Y e) :=
  (((D.exists_assoc h h' h'').choose.hom.app X).app Y).naturality e

/-- On pairs the associator is the componentwise one. -/
theorem assoc_e (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (x : Pair A B i j h)
    (y : Pair A B j l h') (z : Pair A B l p h'') :
    (D.assoc h h' h'' (D.bx h x) (D.bx h' y) (D.bx h'' z)).hom ≫
        D.mulL h (h'.trans h'') (D.bx h x) (D.e h' h'' y z).hom ≫
          (D.e h (h'.trans h'') x _).hom =
      D.mulR (h.trans h') h'' (D.e h h' x y).hom (D.bx h'' z) ≫ (D.e (h.trans h') h'' _ z).hom ≫
        (D.box i p _).map (pairAssoc A B h h' h'' x y z).hom :=
  (congrArg (· ≫ _) ((D.exists_assoc h h' h'').choose_spec x y z)).trans
    (D.baseAssoc_e h h' h'' x y z)

/-- The unit over a point. -/
abbrev unit (i : P) : (D.hom i i le_rfl).Obj := D.bx le_rfl (A.unit i, B.unit i)

/-- The unit acts trivially from the left. -/
theorem exists_leftUnitor (h : i ≤ j) :
    ∃ η : (D.comp le_rfl h).obj (D.unit i) ≅ 𝟭 _, ∀ x, η.hom.app (D.bx h x) =
      (D.e le_rfl h (A.unit i, B.unit i) x).hom ≫
        (D.box i j h).map (pairLu A B h x).hom :=
  (D.isBase i j h).exists_natIso (G' := 𝟭 (D.hom i j h).Obj) (D.cocontinuous_left le_rfl h _)
    ⟨inferInstance, inferInstance, inferInstance⟩
    (NatIso.ofComponents (fun x ↦ D.e le_rfl h (A.unit i, B.unit i) x ≪≫
      (D.box i j h).mapIso (pairLu A B h x)) fun {x y} f ↦ by
        change D.mulL _ h _ ((D.box i j h).map f) ≫ (D.e _ h _ y).hom ≫ (D.box i j h).map _ =
          ((D.e _ h _ x).hom ≫ (D.box i j h).map _) ≫ (D.box i j h).map f
        rw [reassoc_of% (D.e_right le_rfl h), Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp]
        exact congrArg (fun t ↦ _ ≫ (D.box i j h).map t) (pairLu_naturality A B h f))

/-- The unit acts trivially from the right. -/
theorem exists_rightUnitor (h : i ≤ j) :
    ∃ η : (D.comp h le_rfl).flip.obj (D.unit j) ≅ 𝟭 _, ∀ x, η.hom.app (D.bx h x) =
      (D.e h le_rfl x (A.unit j, B.unit j)).hom ≫
        (D.box i j h).map (pairRu A B h x).hom :=
  (D.isBase i j h).exists_natIso (G' := 𝟭 (D.hom i j h).Obj) (D.cocontinuous_right h le_rfl _)
    ⟨inferInstance, inferInstance, inferInstance⟩
    (NatIso.ofComponents (fun x ↦ D.e h le_rfl x (A.unit j, B.unit j) ≪≫
      (D.box i j h).mapIso (pairRu A B h x)) fun {x y} f ↦ by
        change D.mulR h _ ((D.box i j h).map f) _ ≫ (D.e h _ y _).hom ≫ (D.box i j h).map _ =
          ((D.e h _ x _).hom ≫ (D.box i j h).map _) ≫ (D.box i j h).map f
        rw [reassoc_of% (D.e_left h le_rfl), Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp]
        exact congrArg (fun t ↦ _ ≫ (D.box i j h).map t) (pairRu_naturality A B h f))

/-- The left unitor. -/
def leftUnitor (h : i ≤ j) : (D.comp le_rfl h).obj (D.unit i) ≅ 𝟭 _ :=
  (D.exists_leftUnitor h).choose

/-- On pairs the left unitor is componentwise. -/
theorem leftUnitor_bx (h : i ≤ j) (x : Pair A B i j h) :
    (D.leftUnitor h).hom.app (D.bx h x) = (D.e le_rfl h (A.unit i, B.unit i) x).hom ≫
      (D.box i j h).map (pairLu A B h x).hom :=
  (D.exists_leftUnitor h).choose_spec x

/-- The right unitor. -/
def rightUnitor (h : i ≤ j) : (D.comp h le_rfl).flip.obj (D.unit j) ≅ 𝟭 _ :=
  (D.exists_rightUnitor h).choose

/-- On pairs the right unitor is componentwise. -/
theorem rightUnitor_bx (h : i ≤ j) (x : Pair A B i j h) :
    (D.rightUnitor h).hom.app (D.bx h x) = (D.e h le_rfl x (A.unit j, B.unit j)).hom ≫
      (D.box i j h).map (pairRu A B h x).hom :=
  (D.exists_rightUnitor h).choose_spec x

end CollageBases

end BraidedDualizability.TensModel

end
