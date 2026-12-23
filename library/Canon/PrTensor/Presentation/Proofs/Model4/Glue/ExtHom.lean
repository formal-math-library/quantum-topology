import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneInterchange
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ExtBasic

/-!
# Associativity and unitality of comparisons along the second direction on composite boxes

Morphisms of the rows of two planes come with comparisons of compositions and units along the
second direction that commute with composition along the first. If these are associative, or
unital, on two boxes next to each other and composition of the rows through their common side is
universal, they are so on the composite box.

## Main results

* `BraidedDualizability.BrTensModel.homAssoc_of_parts`: associativity on a composite box.
* `BraidedDualizability.BrTensModel.homLeftUnit_of_parts`,
  `BraidedDualizability.BrTensModel.homRightUnit_of_parts`: unitality on a composite box.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q}
  (F : ∀ (p q : Q) (g : p ≤ q), CollageHom (A.row p q g) (B.row p q g))
  (ν : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : A.Cell i j h p q g) (Y : A.Cell i j h q r g'),
    B.vmul g g' h (((F p q g).app i j h).obj X) (((F q r g').app i j h).obj Y) ≅
      ((F p r (g.trans g')).app i j h).obj (A.vmul g g' h X Y))
  (ε : ∀ (p : Q) {i j : P} (h : i ≤ j),
    (B.vpoint p).cell i j h ≅ ((F p p le_rfl).app i j h).obj ((A.vpoint p).cell i j h))
  (nat : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    {X X' : A.Cell i j h p q g} (f : X ⟶ X') {Y Y' : A.Cell i j h q r g'} (f' : Y ⟶ Y'),
    (B.vprod g g').map h (((F p q g).app i j h).map f) (((F q r g').app i j h).map f') ≫
        (ν g g' h X' Y').hom =
      (ν g g' h X Y).hom ≫ ((F p r (g.trans g')).app i j h).map ((A.vprod g g').map h f f'))
  (comp : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : A.Cell i j h p q g) (Y : A.Cell i j h q r g') (X' : A.Cell j l h' p q g)
    (Y' : A.Cell j l h' q r g'),
    ((B.vprod g g').interchange h h' _ _ _ _).hom ≫
        (B.vprod g g').map (h.trans h') ((F p q g).μ h h' X X').hom
          ((F q r g').μ h h' Y Y').hom ≫ (ν g g' (h.trans h') _ _).hom =
      (B.row p r (g.trans g')).mulHom h h' (ν g g' h X Y).hom (ν g g' h' X' Y').hom ≫
        ((F p r (g.trans g')).μ h h' _ _).hom ≫
          ((F p r (g.trans g')).app i l (h.trans h')).map
            ((A.vprod g g').interchange h h' X Y X' Y').hom)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

section Assoc

variable {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s)

/-- The comparisons are associative at one box. -/
def HomAssoc {i j : P} (h : i ≤ j) : Prop :=
  ∀ (X : A.Cell i j h p q g) (Y : A.Cell i j h q r g') (Z : A.Cell i j h r s g''),
    (B.vprod (g.trans g') g'').map h (ν g g' h X Y).hom (𝟙 (((F r s g'').app i j h).obj Z)) ≫
        (ν (g.trans g') g'' h (A.vmul g g' h X Y) Z).hom ≫
          ((F p s ((g.trans g').trans g'')).app i j h).map (A.vassoc g g' g'' h X Y Z).hom =
      (B.vassoc g g' g'' h _ _ _).hom ≫
        (B.vprod g (g'.trans g'')).map h (𝟙 (((F p q g).app i j h).obj X))
            (ν g' g'' h Y Z).hom ≫
          (ν g (g'.trans g'') h X (A.vmul g' g'' h Y Z)).hom

/-- The exchange of three values of the morphisms, nested to the left, with composition. -/
def homExchange {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h p q g)
    (Y : A.Cell i j h q r g') (Z : A.Cell i j h r s g'') (X' : A.Cell j l h' p q g)
    (Y' : A.Cell j l h' q r g') (Z' : A.Cell j l h' r s g'') :
    (B.row p s ((g.trans g').trans g'')).mul h h'
        (B.vmul (g.trans g') g'' h (B.vmul g g' h (((F p q g).app i j h).obj X)
          (((F q r g').app i j h).obj Y)) (((F r s g'').app i j h).obj Z))
        (B.vmul (g.trans g') g'' h' (B.vmul g g' h' (((F p q g).app j l h').obj X')
          (((F q r g').app j l h').obj Y')) (((F r s g'').app j l h').obj Z')) ≅
      B.vmul (g.trans g') g'' (h.trans h')
        (B.vmul g g' (h.trans h') (((F p q g).app i l _).obj ((A.row p q g).mul h h' X X'))
          (((F q r g').app i l _).obj ((A.row q r g').mul h h' Y Y')))
        (((F r s g'').app i l _).obj ((A.row r s g'').mul h h' Z Z')) :=
  (B.vprod (g.trans g') g'').interchange h h' _ _ _ _ ≪≫
    (B.vprod (g.trans g') g'').mapIso (h.trans h')
      ((B.vprod g g').interchange h h' _ _ _ _ ≪≫
        (B.vprod g g').mapIso (h.trans h') ((F p q g).μ h h' X X') ((F q r g').μ h h' Y Y'))
      ((F r s g'').μ h h' Z Z')

include nat comp

/-- The comparisons are associative on a composite box if they are on the parts. -/
theorem homAssoc_of_parts {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (u₁ : ((A.row p q g).balanced h h').IsBalancedDeligneKellyProduct)
    (u₂ : ((A.row q r g').balanced h h').IsBalancedDeligneKellyProduct)
    (u₃ : ((A.row r s g'').balanced h h').IsBalancedDeligneKellyProduct)
    (e₁ : HomAssoc F ν g g' g'' h) (e₂ : HomAssoc F ν g g' g'' h') :
    HomAssoc F ν g g' g'' (h.trans h') := by
  let T₁ := fun X Y Z ↦
    (B.vprod (g.trans g') g'').map (h.trans h') (ν g g' (h.trans h') X Y).hom
        (𝟙 (((F r s g'').app i l (h.trans h')).obj Z)) ≫
      (ν (g.trans g') g'' (h.trans h') (A.vmul g g' (h.trans h') X Y) Z).hom ≫
        ((F p s ((g.trans g').trans g'')).app i l (h.trans h')).map
          (A.vassoc g g' g'' (h.trans h') X Y Z).hom
  let T₂ := fun X Y Z ↦
    (B.vassoc g g' g'' (h.trans h') _ _ _).hom ≫
      (B.vprod g (g'.trans g'')).map (h.trans h')
          (𝟙 (((F p q g).app i l (h.trans h')).obj X)) (ν g' g'' (h.trans h') Y Z).hom ≫
        (ν g (g'.trans g'') (h.trans h') X (A.vmul g' g'' (h.trans h') Y Z)).hom
  have nl : ∀ {X X'} (a : X ⟶ X') {Y Y'} (b : Y ⟶ Y') {Z Z'} (c : Z ⟶ Z'),
      (B.vprod (g.trans g') g'').map (h.trans h')
          ((B.vprod g g').map (h.trans h') (((F p q g).app i l _).map a)
            (((F q r g').app i l _).map b)) (((F r s g'').app i l _).map c) ≫ T₁ X' Y' Z' =
        T₁ X Y Z ≫ ((F p s ((g.trans g').trans g'')).app i l (h.trans h')).map
          ((A.vprod g (g'.trans g'')).map _ a ((A.vprod g' g'').map _ b c)) :=
    fun a _ _ b _ _ c ↦ by
      simp only [T₁, Category.assoc]
      rw [CollageProduct.map_comp_assoc, nat g g', Category.comp_id,
        ← Category.id_comp (((F r s g'').app i l (h.trans h')).map c),
        ← CollageProduct.map_comp_assoc, reassoc_of% nat (g.trans g') g'', ← Functor.map_comp,
        A.vassoc_naturality, Functor.map_comp]
  have nr : ∀ {X X'} (a : X ⟶ X') {Y Y'} (b : Y ⟶ Y') {Z Z'} (c : Z ⟶ Z'),
      (B.vprod (g.trans g') g'').map (h.trans h')
          ((B.vprod g g').map (h.trans h') (((F p q g).app i l _).map a)
            (((F q r g').app i l _).map b)) (((F r s g'').app i l _).map c) ≫ T₂ X' Y' Z' =
        T₂ X Y Z ≫ ((F p s ((g.trans g').trans g'')).app i l (h.trans h')).map
          ((A.vprod g (g'.trans g'')).map _ a ((A.vprod g' g'').map _ b c)) :=
    fun a _ _ b _ _ c ↦ by
      simp only [T₂, Category.assoc]
      rw [B.vassoc_naturality_assoc, CollageProduct.map_comp_assoc, nat g' g'', Category.comp_id,
        ← Category.id_comp (((F p q g).app i l (h.trans h')).map a),
        ← CollageProduct.map_comp_assoc, nat g (g'.trans g'')]
  intro X Y Z
  change T₁ X Y Z = T₂ X Y Z
  refine app_eq_of_mul u₁
    ((((F p q g).cocontinuous i l _).comp ((B.vprod g g').cocontinuous_right i l _
        (((F q r g').app i l _).obj Y))).comp
      ((B.vprod (g.trans g') g'').cocontinuous_right i l _ (((F r s g'').app i l _).obj Z)))
    (((A.vprod g (g'.trans g'')).cocontinuous_right i l _
      (A.vmul g' g'' (h.trans h') Y Z)).comp ((F p s _).cocontinuous i l _))
    (fun X ↦ T₁ X Y Z) (fun X ↦ T₂ X Y Z) (fun w ↦ ?_) (fun w ↦ ?_) (fun a a' ↦ ?_) X
  · simpa [bimap] using nl w (𝟙 Y) (𝟙 Z)
  · simpa [bimap] using nr w (𝟙 Y) (𝟙 Z)
  refine app_eq_of_mul u₂
    ((((F q r g').cocontinuous i l _).comp ((B.vprod g g').cocontinuous_left i l _
        (((F p q g).app i l _).obj ((A.row p q g).mul h h' a a')))).comp
      ((B.vprod (g.trans g') g'').cocontinuous_right i l _ (((F r s g'').app i l _).obj Z)))
    ((((A.vprod g' g'').cocontinuous_right i l _ Z).comp
        ((A.vprod g (g'.trans g'')).cocontinuous_left i l _
          ((A.row p q g).mul h h' a a'))).comp ((F p s _).cocontinuous i l _))
    (fun Y ↦ T₁ _ Y Z) (fun Y ↦ T₂ _ Y Z) (fun w ↦ ?_) (fun w ↦ ?_) (fun b b' ↦ ?_) Y
  · simpa [bimap] using nl (𝟙 ((A.row p q g).mul h h' a a')) w (𝟙 Z)
  · simpa [bimap] using nr (𝟙 ((A.row p q g).mul h h' a a')) w (𝟙 Z)
  refine app_eq_of_mul u₃
    (((F r s g'').cocontinuous i l _).comp ((B.vprod (g.trans g') g'').cocontinuous_left i l _
      (B.vmul g g' (h.trans h') (((F p q g).app i l _).obj ((A.row p q g).mul h h' a a'))
        (((F q r g').app i l _).obj ((A.row q r g').mul h h' b b')))))
    ((((A.vprod g' g'').cocontinuous_left i l _ ((A.row q r g').mul h h' b b')).comp
        ((A.vprod g (g'.trans g'')).cocontinuous_left i l _
          ((A.row p q g).mul h h' a a'))).comp ((F p s _).cocontinuous i l _))
    (fun Z ↦ T₁ _ _ Z) (fun Z ↦ T₂ _ _ Z) (fun w ↦ ?_) (fun w ↦ ?_) (fun c c' ↦ ?_) Z
  · simpa [bimap] using nl (𝟙 ((A.row p q g).mul h h' a a')) (𝟙 ((A.row q r g').mul h h' b b')) w
  · simpa [bimap] using nr (𝟙 ((A.row p q g).mul h h' a a')) (𝟙 ((A.row q r g').mul h h' b b')) w
  have hl : (homExchange F g g' g'' h h' a b c a' b' c').hom ≫ T₁ _ _ _ =
      (B.row p s ((g.trans g').trans g'')).mulHom h h'
          ((B.vprod (g.trans g') g'').map h (ν g g' h a b).hom (𝟙 _) ≫
            (ν (g.trans g') g'' h _ c).hom ≫
              ((F p s _).app i j h).map (A.vassoc g g' g'' h a b c).hom)
          ((B.vprod (g.trans g') g'').map h' (ν g g' h' a' b').hom (𝟙 _) ≫
            (ν (g.trans g') g'' h' _ c').hom ≫
              ((F p s _).app j l h').map (A.vassoc g g' g'' h' a' b' c').hom) ≫
        ((F p s ((g.trans g').trans g'')).μ h h' _ _).hom ≫
          ((F p s ((g.trans g').trans g'')).app i l (h.trans h')).map
            (((A.vprod g (g'.trans g'')).interchange h h' a _ a' _).hom ≫
              (A.vprod g (g'.trans g'')).map (h.trans h') (𝟙 _)
                ((A.vprod g' g'').interchange h h' b c b' c').hom) := by
    simp only [T₁, homExchange, Iso.trans_hom, CollageProduct.mapIso_hom, Category.assoc]
    rw [CollageProduct.map_comp_assoc, Category.assoc, comp g g' h h' a b a' b',
      Category.comp_id, ← Category.id_comp ((F r s g'').μ h h' c c').hom,
      ← CollageProduct.map_comp_assoc, ← Collage.mulHom_id (B.row r s g'') h h',
      ← reassoc_of% (B.vprod (g.trans g') g'').interchange_naturality h h',
      ← Category.comp_id ((F r s g'').μ h h' c c').hom,
      ← CollageProduct.map_comp_assoc, ← ((F r s g'').app i l (h.trans h')).map_id,
      reassoc_of% nat (g.trans g') g'', reassoc_of% comp (g.trans g') g'' h h',
      ← Functor.map_comp, ← Functor.map_comp, A.vassoc_comp, Functor.map_comp,
      ← CollageHom.μ_naturality_assoc, Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc]
    simp only [Category.assoc]
  have hr : (homExchange F g g' g'' h h' a b c a' b' c').hom ≫ T₂ _ _ _ =
      (B.row p s ((g.trans g').trans g'')).mulHom h h'
          ((B.vassoc g g' g'' h _ _ _).hom ≫
            (B.vprod g (g'.trans g'')).map h (𝟙 _) (ν g' g'' h b c).hom ≫
              (ν g (g'.trans g'') h a _).hom)
          ((B.vassoc g g' g'' h' _ _ _).hom ≫
            (B.vprod g (g'.trans g'')).map h' (𝟙 _) (ν g' g'' h' b' c').hom ≫
              (ν g (g'.trans g'') h' a' _).hom) ≫
        ((F p s ((g.trans g').trans g'')).μ h h' _ _).hom ≫
          ((F p s ((g.trans g').trans g'')).app i l (h.trans h')).map
            (((A.vprod g (g'.trans g'')).interchange h h' a _ a' _).hom ≫
              (A.vprod g (g'.trans g'')).map (h.trans h') (𝟙 _)
                ((A.vprod g' g'').interchange h h' b c b' c').hom) := by
    simp only [T₂, homExchange, Iso.trans_hom, CollageProduct.mapIso_hom, Category.assoc]
    rw [← Category.id_comp ((F r s g'').μ h h' c c').hom,
      ← CollageProduct.map_comp_assoc, B.vassoc_naturality_assoc,
      reassoc_of% B.vassoc_comp g g' g'' h h', CollageProduct.map_comp_assoc,
      CollageProduct.map_comp_assoc, Category.id_comp, Category.comp_id, Category.assoc,
      comp g' g'' h h' b c b' c', ← Category.id_comp ((F p q g).μ h h' a a').hom,
      ← CollageProduct.map_comp_assoc, ← Collage.mulHom_id (B.row p q g) h h',
      ← reassoc_of% (B.vprod g (g'.trans g'')).interchange_naturality h h',
      ← Category.comp_id ((F p q g).μ h h' a a').hom,
      ← CollageProduct.map_comp_assoc, ← ((F p q g).app i l (h.trans h')).map_id,
      nat g (g'.trans g''), reassoc_of% comp g (g'.trans g'') h h',
      ← Functor.map_comp, Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc]
    simp only [Category.assoc]
  rw [← cancel_epi (homExchange F g g' g'' h h' a b c a' b' c').hom, hl, hr, e₁ a b c, e₂ a' b' c']

end Assoc

section Units

variable {p q : Q} (g : p ≤ q)
  (ε_comp : ∀ (p : Q) {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    ((B.vpoint p).compIso h h').hom ≫ (ε p (h.trans h')).hom =
      (B.row p p le_rfl).mulHom h h' (ε p h).hom (ε p h').hom ≫
        ((F p p le_rfl).μ h h' _ _).hom ≫
          ((F p p le_rfl).app i l (h.trans h')).map ((A.vpoint p).compIso h h').hom)

/-- The comparisons are unital on the left at one box. -/
def HomLeftUnit {i j : P} (h : i ≤ j) : Prop :=
  ∀ X : A.Cell i j h p q g,
    (B.vprod le_rfl g).map h (ε p h).hom (𝟙 (((F p q g).app i j h).obj X)) ≫
        (ν le_rfl g h ((A.vpoint p).cell i j h) X).hom ≫
          ((F p q g).app i j h).map ((A.vleftUnitor g h).hom.app X) =
      (B.vleftUnitor g h).hom.app (((F p q g).app i j h).obj X)

/-- The comparisons are unital on the right at one box. -/
def HomRightUnit {i j : P} (h : i ≤ j) : Prop :=
  ∀ X : A.Cell i j h p q g,
    (B.vprod g le_rfl).map h (𝟙 (((F p q g).app i j h).obj X)) (ε q h).hom ≫
        (ν g le_rfl h X ((A.vpoint q).cell i j h)).hom ≫
          ((F p q g).app i j h).map ((A.vrightUnitor g h).hom.app X) =
      (B.vrightUnitor g h).hom.app (((F p q g).app i j h).obj X)

include nat comp ε_comp

/-- The comparisons are unital on the left on a composite box if they are on the parts. -/
theorem homLeftUnit_of_parts {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (u : ((A.row p q g).balanced h h').IsBalancedDeligneKellyProduct)
    (e₁ : HomLeftUnit F ν ε g h) (e₂ : HomLeftUnit F ν ε g h') :
    HomLeftUnit F ν ε g (h.trans h') := by
  intro X
  refine app_eq_of_mul u
    (((F p q g).cocontinuous i l _).comp ((B.vprod le_rfl g).cocontinuous_left i l _
      ((B.vpoint p).cell i l _)))
    ((F p q g).cocontinuous i l _)
    (fun X ↦ (B.vprod le_rfl g).map (h.trans h') (ε p (h.trans h')).hom
        (𝟙 (((F p q g).app i l _).obj X)) ≫
      (ν le_rfl g (h.trans h') ((A.vpoint p).cell i l _) X).hom ≫
        ((F p q g).app i l _).map ((A.vleftUnitor g (h.trans h')).hom.app X))
    (fun X ↦ (B.vleftUnitor g (h.trans h')).hom.app (((F p q g).app i l _).obj X))
    (fun {X X'} w ↦ ?_) (fun w ↦ (B.vleftUnitor g _).hom.naturality _) (fun a a' ↦ ?_) X
  · have e : (B.vprod le_rfl g).map (h.trans h') (𝟙 _) (((F p q g).app i l _).map w) ≫
        (B.vprod le_rfl g).map (h.trans h') (ε p (h.trans h')).hom (𝟙 _) =
      (B.vprod le_rfl g).map (h.trans h') (ε p (h.trans h')).hom (𝟙 _) ≫
        (B.vprod le_rfl g).map (h.trans h')
          (((F p p le_rfl).app i l _).map (𝟙 ((A.vpoint p).cell i l _)))
          (((F p q g).app i l _).map w) := by
      simp only [CategoryTheory.Functor.map_id, CollageProduct.map_comp, Category.id_comp,
        Category.comp_id]
    have hw : (((B.vprod le_rfl g).functor i l (h.trans h')).obj ((B.vpoint p).cell i l _)).map
          (((F p q g).app i l _).map w) =
        (B.vprod le_rfl g).map (h.trans h') (𝟙 _) (((F p q g).app i l _).map w) := by
      simp [bimap]
    change (((B.vprod le_rfl g).functor i l (h.trans h')).obj _).map _ ≫ _ = _
    rw [hw, reassoc_of% e, reassoc_of% nat, ← Functor.map_comp, A.vleftUnitor_naturality,
      Functor.map_comp]
    simp only [Category.assoc]
  rw [← cancel_epi ((B.vprod le_rfl g).interchange h h' _ _ _ _ ≪≫
    (B.vprod le_rfl g).mapIso (h.trans h') ((B.vpoint p).compIso h h')
      ((F p q g).μ h h' a a')).hom]
  simp only [Iso.trans_hom, CollageProduct.mapIso_hom, Category.assoc]
  rw [CollageProduct.map_comp_assoc, ε_comp, Category.comp_id,
    ← Category.id_comp ((F p q g).μ h h' a a').hom, ← CollageProduct.map_comp_assoc,
    ← Collage.mulHom_id (B.row p q g) h h',
    ← reassoc_of% (B.vprod le_rfl g).interchange_naturality h h',
    ← Category.comp_id ((F p q g).μ h h' a a').hom, ← CollageProduct.map_comp_assoc,
    ← ((F p q g).app i l (h.trans h')).map_id, reassoc_of% nat, reassoc_of% comp,
    ← Functor.map_comp, ← Functor.map_comp, A.vleftUnitor_comp, ← CollageHom.μ_naturality,
    Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc]
  simp only [CategoryTheory.Functor.map_id, Category.assoc, Category.comp_id]
  rw [e₁, e₂, Collage.mulHom_id, ← Category.comp_id ((B.vpoint p).compIso h h').hom,
    ← CollageProduct.map_comp_assoc, B.vleftUnitor_naturality,
    reassoc_of% B.vleftUnitor_comp]
  rfl

/-- The comparisons are unital on the right on a composite box if they are on the parts. -/
theorem homRightUnit_of_parts {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (u : ((A.row p q g).balanced h h').IsBalancedDeligneKellyProduct)
    (e₁ : HomRightUnit F ν ε g h) (e₂ : HomRightUnit F ν ε g h') :
    HomRightUnit F ν ε g (h.trans h') := by
  intro X
  refine app_eq_of_mul u
    (((F p q g).cocontinuous i l _).comp ((B.vprod g le_rfl).cocontinuous_right i l _
      ((B.vpoint q).cell i l _)))
    ((F p q g).cocontinuous i l _)
    (fun X ↦ (B.vprod g le_rfl).map (h.trans h') (𝟙 (((F p q g).app i l _).obj X))
        (ε q (h.trans h')).hom ≫
      (ν g le_rfl (h.trans h') X ((A.vpoint q).cell i l _)).hom ≫
        ((F p q g).app i l _).map ((A.vrightUnitor g (h.trans h')).hom.app X))
    (fun X ↦ (B.vrightUnitor g (h.trans h')).hom.app (((F p q g).app i l _).obj X))
    (fun {X X'} w ↦ ?_) (fun w ↦ (B.vrightUnitor g _).hom.naturality _) (fun a a' ↦ ?_) X
  · have e : (B.vprod g le_rfl).map (h.trans h') (((F p q g).app i l _).map w) (𝟙 _) ≫
        (B.vprod g le_rfl).map (h.trans h') (𝟙 _) (ε q (h.trans h')).hom =
      (B.vprod g le_rfl).map (h.trans h') (𝟙 _) (ε q (h.trans h')).hom ≫
        (B.vprod g le_rfl).map (h.trans h') (((F p q g).app i l _).map w)
          (((F q q le_rfl).app i l _).map (𝟙 ((A.vpoint q).cell i l _))) := by
      simp only [CategoryTheory.Functor.map_id, CollageProduct.map_comp, Category.id_comp,
        Category.comp_id]
    have hw : (((B.vprod g le_rfl).functor i l (h.trans h')).map
          (((F p q g).app i l _).map w)).app ((B.vpoint q).cell i l _) =
        (B.vprod g le_rfl).map (h.trans h') (((F p q g).app i l _).map w) (𝟙 _) := by
      simp [bimap]
    change (((B.vprod g le_rfl).functor i l (h.trans h')).map _).app _ ≫ _ = _
    rw [hw, reassoc_of% e, reassoc_of% nat, ← Functor.map_comp, A.vrightUnitor_naturality,
      Functor.map_comp]
    simp only [Category.assoc]
  rw [← cancel_epi ((B.vprod g le_rfl).interchange h h' _ _ _ _ ≪≫
    (B.vprod g le_rfl).mapIso (h.trans h') ((F p q g).μ h h' a a')
      ((B.vpoint q).compIso h h')).hom]
  simp only [Iso.trans_hom, CollageProduct.mapIso_hom, Category.assoc]
  rw [CollageProduct.map_comp_assoc, ε_comp, Category.comp_id,
    ← Category.id_comp ((F p q g).μ h h' a a').hom, ← CollageProduct.map_comp_assoc,
    ← Collage.mulHom_id (B.row p q g) h h',
    ← reassoc_of% (B.vprod g le_rfl).interchange_naturality h h',
    ← Category.comp_id ((F p q g).μ h h' a a').hom, ← CollageProduct.map_comp_assoc,
    ← ((F p q g).app i l (h.trans h')).map_id, reassoc_of% nat, reassoc_of% comp,
    ← Functor.map_comp, ← Functor.map_comp, A.vrightUnitor_comp, ← CollageHom.μ_naturality,
    Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc]
  simp only [CategoryTheory.Functor.map_id, Category.assoc, Category.comp_id]
  rw [e₁, e₂, Collage.mulHom_id, ← Category.comp_id ((B.vpoint q).compIso h h').hom,
    ← CollageProduct.map_comp_assoc, B.vrightUnitor_naturality,
    reassoc_of% B.vrightUnitor_comp]
  rfl

end Units

end BraidedDualizability.BrTensModel

end
