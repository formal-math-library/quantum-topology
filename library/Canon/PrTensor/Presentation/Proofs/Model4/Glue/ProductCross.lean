import Canon.PrTensor.Presentation.Proofs.Model.Spine.GlueHom
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductJunction

/-!
# Products on crossing cells, presented on quadruples

On the cells from an old point to the new one the product of two glued products is presented by
the products on the two sides; at the shared point it is the product on the two last points. It
commutes with composition from either side, by isomorphisms prescribed on quadruples.

## Main definitions

* `BraidedDualizability.BrTensModel.ProductGlue.cross`: the presented product on crossing cells.
* `BraidedDualizability.BrTensModel.ProductGlue.interchangeLast`,
  `BraidedDualizability.BrTensModel.ProductGlue.interchangeFirst`: exchange with composition.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel.ProductGlue

open Canon TensModel
open TensModel.CollageHom (firstLast junction le_junction universal_junction)

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]
  {A B C : Collage k (WithTop (WithTop I))}
  (Φo : CollageProduct (A.restrict (Tail.oldPoints I)) (B.restrict (Tail.oldPoints I))
    (C.restrict (Tail.oldPoints I)))
  (Φl : CollageProduct (A.restrict (Tail.lastPoints I)) (B.restrict (Tail.lastPoints I))
    (C.restrict (Tail.lastPoints I)))
  (hj : atJunctionOld Φo = atJunctionLast Φl) (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- `interchange_assoc`, solved for the last exchange. -/
theorem interchange_assoc_inv {P : Type} [Preorder P] {A B C : Collage k P}
    (Φ : CollageProduct A B C) {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h')
    (X'' : A.Cell l p h'') (Y'' : B.Cell l p h'') :
    (Φ.interchange h (h'.trans h'') X Y (A.mul h' h'' X' X'') (B.mul h' h'' Y' Y'')).hom ≫
        Φ.map (h.trans (h'.trans h'')) (A.assoc h h' h'' X X' X'').inv
            (B.assoc h h' h'' Y Y' Y'').inv ≫
          (Φ.interchange (h.trans h') h'' (A.mul h h' X X') (B.mul h h' Y Y') X'' Y'').inv =
      (C.mulLeft h (h'.trans h'') (Φ.obj h X Y) (Φ.interchange h' h'' X' Y' X'' Y'').inv ≫
        (C.assoc h h' h'' _ _ _).inv) ≫
          C.mulRight (h.trans h') h'' (Φ.interchange h h' X Y X' Y').hom (Φ.obj h'' X'' Y'') ≫
            C.mulLeft (h.trans h') h'' (Φ.obj (h.trans h') (A.mul h h' X X') (B.mul h h' Y Y'))
              (𝟙 (Φ.obj h'' X'' Y'')) := by
  rw [← cancel_mono
      (Φ.interchange (h.trans h') h'' (A.mul h h' X X') (B.mul h h' Y Y') X'' Y'').hom,
    ← cancel_mono (Φ.mapIso ((h.trans h').trans h'') (A.assoc h h' h'' X X' X'')
      (B.assoc h h' h'' Y Y' Y'')).hom]
  simp only [CollageProduct.mapIso_hom, Category.assoc, CollageProduct.map_comp,
    Iso.inv_hom_id, CollageProduct.map_id, Category.comp_id]
  simp only [Collage.mulLeft, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [Φ.interchange_assoc h h' h'' X Y X' Y' X'' Y'']
  simp [Collage.mulLeft, ← Functor.map_comp_assoc]

/-- `interchange_assoc`, solved for the associators. -/
theorem interchange_assoc_inv_first {P : Type} [Preorder P] {A B C : Collage k P}
    (Φ : CollageProduct A B C) {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h')
    (X'' : A.Cell l p h'') (Y'' : B.Cell l p h'') :
    ((C.assoc h h' h'' _ _ _).inv ≫
        C.mulRight (h.trans h') h'' (Φ.interchange h h' X Y X' Y').hom (Φ.obj h'' X'' Y'')) ≫
        (Φ.interchange (h.trans h') h'' (A.mul h h' X X') (B.mul h h' Y Y') X'' Y'').hom =
      C.mulRight h (h'.trans h'') (𝟙 (Φ.obj h X Y))
          (C.mul h' h'' (Φ.obj h' X' Y') (Φ.obj h'' X'' Y'')) ≫
        C.mulLeft h (h'.trans h'') (Φ.obj h X Y) (Φ.interchange h' h'' X' Y' X'' Y'').hom ≫
          (Φ.interchange h (h'.trans h'') X Y (A.mul h' h'' X' X'') (B.mul h' h'' Y' Y'')).hom ≫
            Φ.map (h.trans (h'.trans h'')) (A.assoc h h' h'' X X' X'').inv
              (B.assoc h h' h'' Y Y' Y'').inv := by
  rw [← cancel_mono (Φ.mapIso ((h.trans h').trans h'') (A.assoc h h' h'' X X' X'')
      (B.assoc h h' h'' Y Y' Y'')).hom]
  simp only [CollageProduct.mapIso_hom, Category.assoc, CollageProduct.map_comp, Iso.inv_hom_id,
    CollageProduct.map_id, Category.comp_id]
  erw [Φ.interchange_assoc h h' h'' X Y X' Y' X'' Y'']
  simp [Collage.mulRight]

/-- The type of a presented product on the cells from `x` to the new point. -/
abbrev CrossPresentation (A B C : Collage k (WithTop (WithTop I))) (x : WithTop I) :=
  QuadPresentation
    (A.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤) (le_junction x) le_top)
    (B.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤) (le_junction x) le_top)
    (C.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤) (le_junction x) le_top)

/-- The type of a presented bifunctor on the cells from `y` with values in those from `x`. -/
abbrev CrossPresentation' (A B C : Collage k (WithTop (WithTop I))) (y x : WithTop I) :=
  QuadPresentation
    (A.balanced (i := (y : WithTop (WithTop I))) (j := junction I) (l := ⊤) (le_junction y) le_top)
    (B.balanced (i := (y : WithTop (WithTop I))) (j := junction I) (l := ⊤) (le_junction y) le_top)
    (C.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤) (le_junction x) le_top)

/-- The presented extension of the products of the two sides to crossing cells. -/
def crossExtension (x : WithTop I) : CrossPresentation A B C x :=
  let e := exists_crossBifunctor Φo Φl hj x hA hB
  { functor := e.choose
    cocontinuous_left := e.choose_spec.1
    cocontinuous_right := e.choose_spec.2.1
    fst := Φo.functor x ⊤ le_top
    snd := (lastProduct Φo Φl hj).functor firstLast ⊤ le_top
    scalar := fun c d ↦ Φo.obj (i := ⊤) (j := ⊤) le_rfl c d
    fstIso := fun W W' c d ↦
      (Φo.interchange (i := x) (j := ⊤) (l := ⊤) le_top le_rfl W W' c d).symm
    sndIso := fun c d n n' ↦
      (lastProduct Φo Φl hj).interchange (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top
        c d n n'
    iso := fun m m' n n' ↦ (e.choose_spec.2.2.choose.app (m, m')).app (n, n')
    iso_naturality := fun {m₁ m₂} f {m₁' m₂'} f' {n₁ n₂} g {n₁' n₂'} g' ↦ by
      let t := e.choose_spec.2.2.choose.hom
      have hn := NatTrans.congr_app (t.naturality (X := (m₁, m₁')) (Y := (m₂, m₂'))
        ((f, f') : (m₁, m₁') ⟶ (m₂, m₂'))) (n₁, n₁')
      have hg := (t.app (m₂, m₂')).naturality (X := (n₁, n₁')) (Y := (n₂, n₂'))
        ((g, g') : (n₁, n₁') ⟶ (n₂, n₂'))
      refine Eq.trans ?_ (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _))))))
      exact congrArg (· ≫ (t.app (m₂, m₂')).app (n₂, n₂')) (bimap_comp e.choose _ _ _ _).symm
    iso_balance := fun m m' c d n n' ↦ by
      have h := e.choose_spec.2.2.choose_spec (m, m') (c, d) (n, n')
      refine h.trans (congrArg (_ ≫ ·) ?_)
      rfl }

/-- At the shared point the product on the two last points is presented by the two sides. -/
def crossJunction : CrossPresentation A B C (⊤ : WithTop I) where
  functor := (lastProduct Φo Φl hj).functor firstLast ⊤ le_top
  cocontinuous_left X := (lastProduct Φo Φl hj).cocontinuous_left firstLast ⊤ le_top X
  cocontinuous_right Y := (lastProduct Φo Φl hj).cocontinuous_right firstLast ⊤ le_top Y
  fst := Φo.functor ⊤ ⊤ le_rfl
  snd := (lastProduct Φo Φl hj).functor firstLast ⊤ le_top
  scalar c d := Φo.obj (i := ⊤) (j := ⊤) le_rfl c d
  fstIso W W' c d :=
    (Φo.interchange (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl W W' c d).symm
  sndIso c d n n' :=
    (lastProduct Φo Φl hj).interchange (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top
      c d n n'
  iso m m' n n' := ((lastProduct Φo Φl hj).interchange (i := firstLast) (j := firstLast) (l := ⊤)
    le_rfl le_top m m' n n').symm
  iso_naturality {m₁ m₂} f {m₁' m₂'} f' {n₁ n₂} g {n₁' n₂'} g' := by
    refine (Iso.comp_inv_eq _).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (Iso.eq_inv_comp _).mpr ((lastProduct Φo Φl hj).interchange_naturality
      (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top f f' g g').symm
  iso_balance m m' c d n n' := by
    have e := (lastProduct Φo Φl hj).interchange_assoc (i := firstLast) (j := firstLast)
      (l := firstLast) (p := ⊤) le_rfl le_rfl le_top m m' c d n n'
    rw [lastProduct_interchange Φo Φl hj m m' c d] at e
    refine (Iso.comp_inv_eq _).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Iso.eq_inv_comp _).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Iso.eq_inv_comp (((C.comp le_rfl le_top).mapIso
      (Φo.interchange (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl m m' c d)).app _)).mpr ?_
    exact e.trans (Category.assoc _ _ _).symm

/-- The products on the cells from an old point to the new one. -/
def crossObj : ∀ x : WithTop I, A.Cell (x : WithTop (WithTop I)) ⊤ le_top ⥤
    B.Cell (x : WithTop (WithTop I)) ⊤ le_top ⥤ C.Cell (x : WithTop (WithTop I)) ⊤ le_top
  | none => (crossJunction Φo Φl hj).functor
  | some x => (crossExtension Φo Φl hj hA hB x).functor

/-- The value of the products on crossing cells on a quadruple. -/
def crossIso : ∀ (x : WithTop I) (m : A.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x))
    (m' : B.Cell (x : WithTop (WithTop I)) (junction I) (le_junction x))
    (n : A.Cell (junction I) ⊤ le_top) (n' : B.Cell (junction I) ⊤ le_top),
    ((crossObj Φo Φl hj hA hB x).obj (A.mul (le_junction x) le_top m n)).obj
        (B.mul (le_junction x) le_top m' n') ≅
      C.mul (le_junction x) le_top (Φo.obj le_top m m')
        ((lastProduct Φo Φl hj).obj (i := firstLast) (j := ⊤) le_top n n')
  | none => (crossJunction Φo Φl hj).iso
  | some x => (crossExtension Φo Φl hj hA hB x).iso

/-- The presented product on the cells from `x` to the new point. -/
def cross (x : WithTop I) : CrossPresentation A B C x where
  functor := crossObj Φo Φl hj hA hB x
  cocontinuous_left := match x with
    | none => (crossJunction Φo Φl hj).cocontinuous_left
    | some x => (crossExtension Φo Φl hj hA hB x).cocontinuous_left
  cocontinuous_right := match x with
    | none => (crossJunction Φo Φl hj).cocontinuous_right
    | some x => (crossExtension Φo Φl hj hA hB x).cocontinuous_right
  fst := Φo.functor x ⊤ le_top
  snd := (lastProduct Φo Φl hj).functor firstLast ⊤ le_top
  scalar c d := Φo.obj (i := ⊤) (j := ⊤) le_rfl c d
  fstIso W W' c d :=
    (Φo.interchange (i := x) (j := ⊤) (l := ⊤) le_top le_rfl W W' c d).symm
  sndIso c d n n' :=
    (lastProduct Φo Φl hj).interchange (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top
      c d n n'
  iso := crossIso Φo Φl hj hA hB x
  iso_naturality := match x with
    | none => (crossJunction Φo Φl hj).iso_naturality
    | some x => (crossExtension Φo Φl hj hA hB x).iso_naturality
  iso_balance := match x with
    | none => (crossJunction Φo Φl hj).iso_balance
    | some x => (crossExtension Φo Φl hj hA hB x).iso_balance

variable {x y : WithTop I}

/-- Left composition with a product, then the products, as a presented bifunctor. -/
abbrev lastSource (h : x ≤ y) (X : A.Cell x y (WithTop.coe_le_coe.2 h))
    (Y : B.Cell x y (WithTop.coe_le_coe.2 h)) : CrossPresentation' A B C y x :=
  (cross Φo Φl hj hA hB y).postcomp
    (C.leftPresentation (WithTop.coe_le_coe.2 h) (le_junction y) le_top (Φo.obj h X Y))

/-- The products after left composition in both sources, as a presented bifunctor. -/
abbrev lastTarget (h : x ≤ y) (X : A.Cell x y (WithTop.coe_le_coe.2 h))
    (Y : B.Cell x y (WithTop.coe_le_coe.2 h)) : CrossPresentation' A B C y x :=
  (cross Φo Φl hj hA hB x).precomp
    (A.leftPresentation (WithTop.coe_le_coe.2 h) (le_junction y) le_top X)
    (B.leftPresentation (WithTop.coe_le_coe.2 h) (le_junction y) le_top Y)

/-- Composition with cells of the old points commutes with the products on crossing cells. -/
theorem exists_interchangeLast (h : x ≤ y) (X : A.Cell x y (WithTop.coe_le_coe.2 h))
    (Y : B.Cell x y (WithTop.coe_le_coe.2 h)) :
    ∃ e : (lastSource Φo Φl hj hA hB h X Y).functor ≅ (lastTarget Φo Φl hj hA hB h X Y).functor,
      QuadPresentation.IsPresented (lastSource Φo Φl hj hA hB h X Y)
        (lastTarget Φo Φl hj hA hB h X Y) e.hom
        (fun W W' ↦ (Φo.interchange (i := x) (j := y) (l := ⊤) h le_top X Y W W').hom)
        fun _ _ ↦ 𝟙 _ := by
  refine QuadPresentation.exists_isPresented_iso (S := lastSource Φo Φl hj hA hB h X Y)
    (T := lastTarget Φo Φl hj hA hB h X Y) (universal_junction hA y) (universal_junction hB y)
    (fun W W' ↦ Φo.interchange (i := x) (j := y) (l := ⊤) h le_top X Y W W')
    (fun _ _ ↦ Iso.refl _) (fun _ _ ↦ Iso.refl _) ?_ ?_ ?_ ?_
  · intro m₁ m₂ f m₁' m₂' f'
    have e := Φo.interchange_naturality (i := x) (j := y) (l := ⊤) h le_top (𝟙 X) (𝟙 Y) f f'
    erw [bimap_id, Collage.mulHom_id_left, Collage.mulHom_id_left, Collage.mulHom_id_left] at e
    exact (congrArg (· ≫ _) (map_bimap (Φo.functor y ⊤ le_top)
      ((C.comp (WithTop.coe_le_coe.2 h) (le_junction y)).obj (Φo.obj h X Y)) f f')).trans e
  · intro n₁ n₂ g n₁' n₂' g'
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro m m' c d
    exact interchange_assoc_inv Φo (i := x) (j := y) (l := ⊤) (p := ⊤) h le_top le_rfl X Y m m' c d
  · intro c d n n'
    refine (Category.comp_id _).trans ((Category.id_comp _).trans ?_)
    change _ = C.mulRight le_rfl le_top (𝟙 _) _ ≫ C.mulLeft le_rfl le_top _ (𝟙 _) ≫
      _ ≫ bimap ((lastProduct Φo Φl hj).functor firstLast ⊤ le_top) (𝟙 _) (𝟙 _)
    refine Eq.trans ?_ (C.mul_id_id_comp le_rfl le_top _ _ _).symm
    exact ((congrArg (_ ≫ ·) (bimap_id _ _ _)).trans (Category.comp_id _)).symm

/-- The products followed by composition with a product at the new point, as a presented
bifunctor. -/
abbrev firstSource (x : WithTop I) (t : A.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl)
    (u : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) : CrossPresentation A B C x :=
  (cross Φo Φl hj hA hB x).postcomp (C.rightPresentation (le_junction x) le_top le_rfl
    ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t u))

/-- The products after right composition in both sources, as a presented bifunctor. -/
abbrev firstTarget (x : WithTop I) (t : A.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl)
    (u : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) : CrossPresentation A B C x :=
  (cross Φo Φl hj hA hB x).precomp (A.rightPresentation (le_junction x) le_top le_rfl t)
    (B.rightPresentation (le_junction x) le_top le_rfl u)

/-- Composition with cells at the new point commutes with the products on crossing cells. -/
theorem exists_interchangeFirst (x : WithTop I) (t : A.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl)
    (u : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) :
    ∃ e : (firstSource Φo Φl hj hA hB x t u).functor ≅ (firstTarget Φo Φl hj hA hB x t u).functor,
      QuadPresentation.IsPresented (firstSource Φo Φl hj hA hB x t u)
        (firstTarget Φo Φl hj hA hB x t u) e.hom (fun _ _ ↦ 𝟙 _)
        fun n n' ↦ ((lastProduct Φo Φl hj).interchange (i := firstLast) (j := ⊤) (l := ⊤)
          le_top le_rfl n n' t u).hom := by
  refine QuadPresentation.exists_isPresented_iso (S := firstSource Φo Φl hj hA hB x t u)
    (T := firstTarget Φo Φl hj hA hB x t u) (universal_junction hA x) (universal_junction hB x)
    (fun _ _ ↦ Iso.refl _)
    (fun n n' ↦ (lastProduct Φo Φl hj).interchange (i := firstLast) (j := ⊤) (l := ⊤)
      le_top le_rfl n n' t u)
    (fun _ _ ↦ Iso.refl _) ?_ ?_ ?_ ?_
  · intro m₁ m₂ f m₁' m₂' f'
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro n₁ n₂ g n₁' n₂' g'
    have e := (lastProduct Φo Φl hj).interchange_naturality (i := firstLast) (j := ⊤) (l := ⊤)
      le_top le_rfl g g' (𝟙 t) (𝟙 u)
    erw [bimap_id, Collage.mulHom_id_right, Collage.mulHom_id_right, Collage.mulHom_id_right] at e
    exact (congrArg (· ≫ _) (map_bimap ((lastProduct Φo Φl hj).functor firstLast ⊤ le_top)
      ((C.comp (i := junction I) le_top le_rfl).flip.obj
        ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t u)) g g')).trans e
  · intro m m' c d
    refine (Category.id_comp _).trans ?_
    change bimap (Φo.functor x ⊤ le_top) (𝟙 _) (𝟙 _) ≫ _ =
      (_ ≫ 𝟙 _) ≫ C.mulRight (le_junction x) le_rfl (𝟙 _) _ ≫
        C.mulLeft (le_junction x) le_rfl _ (𝟙 _)
    refine Eq.trans ((congrArg (· ≫ _) (bimap_id _ _ _)).trans (Category.id_comp _)) ?_
    exact (Category.comp_id _).symm.trans (congrArg₂ (fun e e' ↦ e ≫ e') (Category.comp_id _).symm
      (C.mul_id_id (le_junction x) le_rfl _ _).symm)
  · intro c d n n'
    exact interchange_assoc_inv_first (lastProduct Φo Φl hj) (i := firstLast) (j := firstLast)
      (l := ⊤) (p := ⊤) le_rfl le_top le_rfl c d n n' t u

/-- The chosen exchange with composition on the left. -/
def interchangeLast (h : x ≤ y) (X : A.Cell x y (WithTop.coe_le_coe.2 h))
    (Y : B.Cell x y (WithTop.coe_le_coe.2 h)) :
    (lastSource Φo Φl hj hA hB h X Y).functor ≅ (lastTarget Φo Φl hj hA hB h X Y).functor :=
  (exists_interchangeLast Φo Φl hj hA hB h X Y).choose

/-- The left exchange is presented on quadruples by the exchange on the old points. -/
theorem isPresented_interchangeLast (h : x ≤ y) (X : A.Cell x y (WithTop.coe_le_coe.2 h))
    (Y : B.Cell x y (WithTop.coe_le_coe.2 h)) :
    QuadPresentation.IsPresented (lastSource Φo Φl hj hA hB h X Y)
      (lastTarget Φo Φl hj hA hB h X Y) (interchangeLast Φo Φl hj hA hB h X Y).hom
      (fun W W' ↦ (Φo.interchange (i := x) (j := y) (l := ⊤) h le_top X Y W W').hom)
      fun _ _ ↦ 𝟙 _ :=
  (exists_interchangeLast Φo Φl hj hA hB h X Y).choose_spec

/-- The chosen exchange with composition on the right. -/
def interchangeFirst (x : WithTop I) (t : A.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl)
    (u : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) :
    (firstSource Φo Φl hj hA hB x t u).functor ≅ (firstTarget Φo Φl hj hA hB x t u).functor :=
  (exists_interchangeFirst Φo Φl hj hA hB x t u).choose

/-- The right exchange is presented on quadruples by the exchange on the two last points. -/
theorem isPresented_interchangeFirst (x : WithTop I)
    (t : A.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl)
    (u : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) :
    QuadPresentation.IsPresented (firstSource Φo Φl hj hA hB x t u)
      (firstTarget Φo Φl hj hA hB x t u) (interchangeFirst Φo Φl hj hA hB x t u).hom
      (fun _ _ ↦ 𝟙 _)
      fun n n' ↦ ((lastProduct Φo Φl hj).interchange (i := firstLast) (j := ⊤) (l := ⊤)
        le_top le_rfl n n' t u).hom :=
  (exists_interchangeFirst Φo Φl hj hA hB x t u).choose_spec

end BraidedDualizability.BrTensModel.ProductGlue

end
