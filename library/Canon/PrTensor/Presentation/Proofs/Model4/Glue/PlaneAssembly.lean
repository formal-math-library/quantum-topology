import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneLemmas
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ExtSides

/-!
# Assembly of a glued plane

Rows, products, points and constraints on a chain with two added top elements which commute with
composition along the first direction and restrict to two given planes form a plane with exactly
these restrictions: units are checked on the sides and coherence passes to crossing boxes.

## Main results

* `BraidedDualizability.BrTensModel.Plane.exists_of_sides`: the plane from its parts.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {I Q : Type} [Preorder I] [Preorder Q]

set_option genSizeOf false in
set_option genInjectivity false in
/-- The data of a plane on a chain with two added top elements whose laws are those that do not
follow from the two sides. -/
structure GlueParts (k : Type u) [Field k] (I Q : Type) [Preorder I] [Preorder Q] where
  /-- The rows. -/
  row : ∀ p q : Q, p ≤ q → Collage k (WithTop (WithTop I))
  /-- The rows are Morita diagrams. -/
  isMorita_row : ∀ p q g, (row p q g).IsMoritaDiagram
  /-- Composition along `Q`. -/
  vprod : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r),
    CollageProduct (row p q g) (row q r g') (row p r (g.trans g'))
  /-- The units along `Q`. -/
  vpoint : ∀ p : Q, CollagePoint (row p p le_rfl)
  /-- The associator along `Q`. -/
  vassoc : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : WithTop (WithTop I)}
    (h : i ≤ j) (X : (row p q g).Cell i j h) (Y : (row q r g').Cell i j h)
    (Z : (row r s g'').Cell i j h),
    (vprod (g.trans g') g'').obj h ((vprod g g').obj h X Y) Z ≅
      (vprod g (g'.trans g'')).obj h X ((vprod g' g'').obj h Y Z)
  /-- The associator is natural. -/
  vassoc_naturality : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s)
    {i j : WithTop (WithTop I)} (h : i ≤ j) {X X' : (row p q g).Cell i j h} (f : X ⟶ X')
    {Y Y' : (row q r g').Cell i j h} (f' : Y ⟶ Y') {Z Z' : (row r s g'').Cell i j h}
    (f'' : Z ⟶ Z'),
    (vprod (g.trans g') g'').map h ((vprod g g').map h f f') f'' ≫
        (vassoc g g' g'' h X' Y' Z').hom =
      (vassoc g g' g'' h X Y Z).hom ≫
        (vprod g (g'.trans g'')).map h f ((vprod g' g'').map h f' f'')
  /-- The left unitor along `Q`. -/
  vleftUnitor : ∀ {p q : Q} (g : p ≤ q) {i j : WithTop (WithTop I)} (h : i ≤ j),
    ((vprod le_rfl g).functor i j h).obj ((vpoint p).cell i j h) ≅ 𝟭 _
  /-- The right unitor along `Q`. -/
  vrightUnitor : ∀ {p q : Q} (g : p ≤ q) {i j : WithTop (WithTop I)} (h : i ≤ j),
    ((vprod g le_rfl).functor i j h).flip.obj ((vpoint q).cell i j h) ≅ 𝟭 _
  /-- The associator commutes with composition along the first direction. -/
  vassoc_comp : ∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s)
    {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l) (X : (row p q g).Cell i j h)
    (Y : (row q r g').Cell i j h) (Z : (row r s g'').Cell i j h) (X' : (row p q g).Cell j l h')
    (Y' : (row q r g').Cell j l h') (Z' : (row r s g'').Cell j l h'),
    ((vprod (g.trans g') g'').interchange h h' ((vprod g g').obj h X Y) Z
          ((vprod g g').obj h' X' Y') Z').hom ≫
        (vprod (g.trans g') g'').map (h.trans h')
            ((vprod g g').interchange h h' X Y X' Y').hom (𝟙 _) ≫
          (vassoc g g' g'' (h.trans h') ((row p q g).mul h h' X X')
            ((row q r g').mul h h' Y Y') ((row r s g'').mul h h' Z Z')).hom =
      (row p s ((g.trans g').trans g'')).mulHom h h' (vassoc g g' g'' h X Y Z).hom
          (vassoc g g' g'' h' X' Y' Z').hom ≫
        ((vprod g (g'.trans g'')).interchange h h' X ((vprod g' g'').obj h Y Z) X'
          ((vprod g' g'').obj h' Y' Z')).hom ≫
          (vprod g (g'.trans g'')).map (h.trans h') (𝟙 _)
            ((vprod g' g'').interchange h h' Y Z Y' Z').hom
  /-- The left unitor commutes with composition along the first direction. -/
  vleftUnitor_comp : ∀ {p q : Q} (g : p ≤ q) {i j l : WithTop (WithTop I)} (h : i ≤ j)
    (h' : j ≤ l) (X : (row p q g).Cell i j h) (X' : (row p q g).Cell j l h'),
    ((vprod le_rfl g).interchange h h' ((vpoint p).cell i j h) X ((vpoint p).cell j l h')
          X').hom ≫
        (vprod le_rfl g).map (h.trans h') ((vpoint p).compIso h h').hom (𝟙 _) ≫
          (vleftUnitor g (h.trans h')).hom.app ((row p q g).mul h h' X X') =
      (row p q g).mulHom h h' ((vleftUnitor g h).hom.app X) ((vleftUnitor g h').hom.app X')
  /-- The right unitor commutes with composition along the first direction. -/
  vrightUnitor_comp : ∀ {p q : Q} (g : p ≤ q) {i j l : WithTop (WithTop I)} (h : i ≤ j)
    (h' : j ≤ l) (X : (row p q g).Cell i j h) (X' : (row p q g).Cell j l h'),
    ((vprod g le_rfl).interchange h h' X ((vpoint q).cell i j h) X'
          ((vpoint q).cell j l h')).hom ≫
        (vprod g le_rfl).map (h.trans h') (𝟙 _) ((vpoint q).compIso h h').hom ≫
          (vrightUnitor g (h.trans h')).hom.app ((row p q g).mul h h' X X') =
      (row p q g).mulHom h h' ((vrightUnitor g h).hom.app X) ((vrightUnitor g h').hom.app X')

namespace GlueParts

variable (T : GlueParts k I Q) {P : Type} [Preorder P] (f : P →o WithTop (WithTop I))
  (B : Plane k P Q)

/-- The parts restrict along a map of points to the data of a plane. -/
structure RestrictsTo : Prop where
  /-- The rows restrict to the rows. -/
  row : ∀ p q g, (T.row p q g).restrict f = B.row p q g
  /-- The products restrict to the products. -/
  vprod : ∀ {p q r} (g : p ≤ q) (g' : q ≤ r), HEq ((T.vprod g g').restrict f) (B.vprod g g')
  /-- The points restrict to the points. -/
  vpoint : ∀ p, HEq ((T.vpoint p).restrict f) (B.vpoint p)
  /-- The associators restrict to the associators. -/
  vassoc : ∀ {p q r s} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P} (h : i ≤ j),
    HEq (T.vassoc g g' g'' (f.monotone h)) (B.vassoc g g' g'' h)
  /-- The left unitors restrict to the left unitors. -/
  vleftUnitor : ∀ {p q} (g : p ≤ q) {i j : P} (h : i ≤ j),
    HEq (T.vleftUnitor g (f.monotone h)) (B.vleftUnitor g h)
  /-- The right unitors restrict to the right unitors. -/
  vrightUnitor : ∀ {p q} (g : p ≤ q) {i j : P} (h : i ≤ j),
    HEq (T.vrightUnitor g (f.monotone h)) (B.vrightUnitor g h)

variable {T f B}

/-- Where parts restrict to a plane, they satisfy all laws of planes that only concern the
restricted points. -/
theorem RestrictsTo.laws (r : T.RestrictsTo f B) :
    (∀ {p q r s t : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) (e : s ≤ t) {i j : P} (h : i ≤ j)
      X Y Z W, pentagonLong T.vprod T.vassoc g g' g'' e (f.monotone h) X Y Z W =
        pentagonShort T.vprod T.vassoc g g' g'' e (f.monotone h) X Y Z W) ∧
    (∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j),
      Triangle (T.vleftUnitor g') (T.vrightUnitor g) (Φ := T.vprod g g')
        (fun e X Z Y ↦ T.vassoc g le_rfl g' e X Z Y) (f.monotone h)) ∧
    (∀ {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) (i : P),
      ((T.vprod (g.trans g') g'').unitIso (f i)).hom ≫
          (T.vprod (g.trans g') g'').map le_rfl ((T.vprod g g').unitIso (f i)).hom (𝟙 _) ≫
            (T.vassoc g g' g'' le_rfl ((T.row p q g).unit (f i)) ((T.row q r g').unit (f i))
              ((T.row r s g'').unit (f i))).hom =
        ((T.vprod g (g'.trans g'')).unitIso (f i)).hom ≫
          (T.vprod g (g'.trans g'')).map le_rfl (𝟙 _)
            ((T.vprod g' g'').unitIso (f i)).hom) ∧
    (∀ {p q : Q} (g : p ≤ q) (i : P),
      ((T.vprod le_rfl g).unitIso (f i)).hom ≫
          (T.vprod le_rfl g).map le_rfl ((T.vpoint p).unitIso (f i)).hom (𝟙 _) ≫
            (T.vleftUnitor g le_rfl).hom.app ((T.row p q g).unit (f i)) = 𝟙 _) ∧
    (∀ {p q : Q} (g : p ≤ q) (i : P),
      ((T.vprod g le_rfl).unitIso (f i)).hom ≫
          (T.vprod g le_rfl).map le_rfl (𝟙 _) ((T.vpoint q).unitIso (f i)).hom ≫
            (T.vrightUnitor g le_rfl).hom.app ((T.row p q g).unit (f i)) = 𝟙 _) := by
  obtain ⟨R, V, U, a, _, _, _, l, ρ, pen, tri, _, au, _, _, lu, ru⟩ := B
  obtain ⟨hR, hV, hU, ha, hl, hρ⟩ := r
  obtain rfl : R = fun p q g ↦ (T.row p q g).restrict f :=
    funext fun p ↦ funext fun q ↦ funext fun g ↦ (hR p q g).symm
  obtain rfl : @V = fun {p q r} g g' ↦ (T.vprod g g').restrict f := by
    funext p q r g g'
    exact (eq_of_heq (hV g g')).symm
  obtain rfl : U = fun p ↦ (T.vpoint p).restrict f := funext fun p ↦ (eq_of_heq (hU p)).symm
  obtain rfl : @a = fun {p q r s} g g' g'' {i j} h ↦ T.vassoc g g' g'' (f.monotone h) := by
    funext p q r s g g' g'' i j h
    exact (eq_of_heq (ha g g' g'' h)).symm
  obtain rfl : @l = fun {p q} g {i j} h ↦ T.vleftUnitor g (f.monotone h) := by
    funext p q g i j h
    exact (eq_of_heq (hl g h)).symm
  obtain rfl : @ρ = fun {p q} g {i j} h ↦ T.vrightUnitor g (f.monotone h) := by
    funext p q g i j h
    exact (eq_of_heq (hρ g h)).symm
  refine ⟨fun g g' g'' e i j h X Y Z W ↦ ?_, fun g g' i j h X Y ↦ ?_, au, lu, ru⟩
  · exact (pentagonLong_eq_short_iff T.vprod T.vassoc g g' g'' e (f.monotone h) X Y Z W).2
      (pen g g' g'' e h X Y Z W)
  · simp only [bimap, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.comp_id]
    exact tri g g' h X Y

end GlueParts

namespace Plane

/-- Parts that restrict to planes on the old points and on the two last points form a plane with
exactly these rows and these two restrictions. -/
theorem exists_of_sides (T : GlueParts k I Q) {B : Plane k (WithTop I) Q}
    {K : Plane k (WithTop PUnit.{1}) Q} (hB : T.RestrictsTo (Tail.oldPoints I) B)
    (hK : T.RestrictsTo (Tail.lastPoints I) K) :
    ∃ A : Plane k (WithTop (WithTop I)) Q, A.row = T.row ∧
      A.restrict (Tail.oldPoints I) OrderHom.id = B ∧
        A.restrict (Tail.lastPoints I) OrderHom.id = K := by
  obtain ⟨pen₁, tri₁, au₁, lu₁, ru₁⟩ := hB.laws
  obtain ⟨pen₂, tri₂, au₂, lu₂, ru₂⟩ := hK.laws
  let A : Plane k (WithTop (WithTop I)) Q :=
    { row := T.row
      vprod := T.vprod
      vpoint := T.vpoint
      vassoc := T.vassoc
      vassoc_naturality_left := fun g g' g'' i j h X X' w Y Z ↦ by
        simpa [bimap] using T.vassoc_naturality g g' g'' h w (𝟙 Y) (𝟙 Z)
      vassoc_naturality_middle := fun g g' g'' i j h X Y Y' w Z ↦ by
        simpa [bimap] using T.vassoc_naturality g g' g'' h (𝟙 X) w (𝟙 Z)
      vassoc_naturality_right := fun g g' g'' i j h X Y Z Z' w ↦ by
        simpa [bimap] using T.vassoc_naturality g g' g'' h (𝟙 X) (𝟙 Y) w
      vleftUnitor := T.vleftUnitor
      vrightUnitor := T.vrightUnitor
      vpentagon := fun g g' g'' e i j h X Y Z W ↦
        (pentagonLong_eq_short_iff T.vprod T.vassoc g g' g'' e h X Y Z W).1
          (pentagon_of_sides T.vprod T.vassoc T.vassoc_naturality T.vassoc_comp T.isMorita_row
            g g' g'' e (fun x y h' ↦ pen₁ g g' g'' e h') (fun x y h' ↦ pen₂ g g' g'' e h') h
            X Y Z W)
      vtriangle := fun g g' i j h X Y ↦ by
        have e := triangle_of_sides T.vprod T.vassoc T.vassoc_naturality T.vassoc_comp
          T.isMorita_row g g' (T.vleftUnitor g') (T.vrightUnitor g) (T.vleftUnitor_comp g')
          (T.vrightUnitor_comp g) (fun x y h' ↦ tri₁ g g' h') (fun x y h' ↦ tri₂ g g' h') h X Y
        simpa [bimap] using e
      vassoc_comp := T.vassoc_comp
      vassoc_unit := fun g g' g'' i ↦
        match i with
        | some x => au₁ g g' g'' x
        | none => au₂ g g' g'' ⊤
      vleftUnitor_comp := T.vleftUnitor_comp
      vrightUnitor_comp := T.vrightUnitor_comp
      vleftUnitor_unit := fun g i ↦
        match i with
        | some x => lu₁ g x
        | none => lu₂ g ⊤
      vrightUnitor_unit := fun g i ↦
        match i with
        | some x => ru₁ g x
        | none => ru₂ g ⊤ }
  exact ⟨A, rfl,
    ext_of_heq hB.row (fun g g' ↦ hB.vprod g g') (fun p ↦ hB.vpoint p)
      (fun g g' g'' i j h ↦ hB.vassoc g g' g'' h) (fun g i j h ↦ hB.vleftUnitor g h)
      (fun g i j h ↦ hB.vrightUnitor g h),
    ext_of_heq hK.row (fun g g' ↦ hK.vprod g g') (fun p ↦ hK.vpoint p)
      (fun g g' g'' i j h ↦ hK.vassoc g g' g'' h) (fun g i j h ↦ hK.vleftUnitor g h)
      (fun g i j h ↦ hK.vrightUnitor g h)⟩

end Plane

end BraidedDualizability.BrTensModel

end
