import Canon.PrTensor.Presentation.Proofs.Model.Spine.HomSides

/-!
# Compatibility of a glued morphism with composition

The cocontinuous functors extending the two halves of a morphism commute with composition from
either side; the isomorphisms are prescribed on pairs meeting at the shared point by the
comparisons of the halves.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel.CollageHom

open Canon

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]
  {B B' : Collage k (WithTop (WithTop I))}
  (s : CollageHom (B.restrict (Tail.oldPoints I)) (B'.restrict (Tail.oldPoints I)))
  (t : CollageHom (B.restrict (Tail.lastPoints I)) (B'.restrict (Tail.lastPoints I)))
  (ξ : atJunctionOld s ≅ atJunctionLast t) (hB : B.IsMoritaDiagram)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

open PairPresentation

/-- Every old point lies below the shared point. -/
theorem le_junction (x : WithTop I) : (x : WithTop (WithTop I)) ≤ junction I :=
  WithTop.coe_le_coe.2 le_top

/-- Composition at the shared point is a balanced Deligne–Kelly product. -/
theorem universal_junction (hB : B.IsMoritaDiagram) (x : WithTop I) :
    (B.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤)
      (le_junction x) le_top).IsBalancedDeligneKellyProduct :=
  hB.universal _ _

/-- The extended functor on a new category, with its values on pairs. -/
abbrev newPresentation (x : WithTop I) :
    PairPresentation
      (B.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤)
        (le_junction x) le_top)
      (B'.balanced (i := (x : WithTop (WithTop I))) (j := junction I) (l := ⊤)
        (le_junction x) le_top) :=
  sidesPresentation s t ξ x (universal_junction hB x)

/-- `μ_assoc`, solved for the last comparison. -/
theorem μ_assoc_inv {P : Type} [Preorder P] {C C' : Collage k P} (F : CollageHom C C')
    {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (X : C.Cell i j h) (Y : C.Cell j l h')
    (Z : C.Cell l p h'') :
    (F.μ h (h'.trans h'') X (C.mul h' h'' Y Z)).hom ≫
        (F.app i p (h.trans (h'.trans h''))).map (C.assoc h h' h'' X Y Z).inv ≫
          (F.μ (h.trans h') h'' (C.mul h h' X Y) Z).inv =
      (C'.mulLeft h (h'.trans h'') ((F.app i j h).obj X) (F.μ h' h'' Y Z).inv ≫
        (C'.assoc h h' h'' ((F.app i j h).obj X) ((F.app j l h').obj Y)
          ((F.app l p h'').obj Z)).inv) ≫
          C'.mulRight (h.trans h') h'' (F.μ h h' X Y).hom ((F.app l p h'').obj Z) ≫
            C'.mulLeft (h.trans h') h'' ((F.app i l (h.trans h')).obj (C.mul h h' X Y))
              (𝟙 ((F.app l p h'').obj Z)) := by
  rw [← cancel_mono (F.μ (h.trans h') h'' (C.mul h h' X Y) Z).hom,
    ← cancel_mono ((F.app i p ((h.trans h').trans h'')).map (C.assoc h h' h'' X Y Z).hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id, F.μ_assoc h h' h'' X Y Z]
  simp [Collage.mulLeft, ← Functor.map_comp_assoc]

/-- `μ_assoc`, solved for the associators. -/
theorem μ_assoc_inv_first {P : Type} [Preorder P] {C C' : Collage k P} (F : CollageHom C C')
    {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (X : C.Cell i j h) (Y : C.Cell j l h')
    (Z : C.Cell l p h'') :
    ((C'.assoc h h' h'' ((F.app i j h).obj X) ((F.app j l h').obj Y)
          ((F.app l p h'').obj Z)).inv ≫
        C'.mulRight (h.trans h') h'' (F.μ h h' X Y).hom ((F.app l p h'').obj Z)) ≫
        (F.μ (h.trans h') h'' (C.mul h h' X Y) Z).hom =
      C'.mulRight h (h'.trans h'') (𝟙 ((F.app i j h).obj X))
          (C'.mul h' h'' ((F.app j l h').obj Y) ((F.app l p h'').obj Z)) ≫
        C'.mulLeft h (h'.trans h'') ((F.app i j h).obj X) (F.μ h' h'' Y Z).hom ≫
          (F.μ h (h'.trans h'') X (C.mul h' h'' Y Z)).hom ≫
            (F.app i p (h.trans (h'.trans h''))).map (C.assoc h h' h'' X Y Z).inv := by
  rw [← cancel_mono ((F.app i p ((h.trans h').trans h'')).map (C.assoc h h' h'' X Y Z).hom)]
  simp only [Category.assoc, F.μ_assoc h h' h'' X Y Z, Iso.inv_hom_id_assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  simp [Collage.mulRight]

variable {x y : WithTop I}

/-- The value of `s` between two old points. -/
abbrev oldHom (h : (x : WithTop (WithTop I)) ≤ y) :
    B.Cell (x : WithTop (WithTop I)) y h ⥤ B'.Cell (x : WithTop (WithTop I)) y h :=
  s.app x y (WithTop.coe_le_coe.1 h)

/-- The value of `t` at the top point. -/
abbrev endApp : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl ⥤
    B'.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl :=
  (rightHom s t ξ).app ⊤ ⊤ le_rfl

/-- The new functors commute with left composition. -/
theorem exists_μLast (h : (x : WithTop (WithTop I)) ≤ y)
    (X : B.Cell (x : WithTop (WithTop I)) y h) :
    ∃ e : ((newPresentation s t ξ hB y).comp
        (B'.leftPresentation h (le_junction y) le_top ((oldHom s h).obj X))).functor ≅
      ((B.leftPresentation h (le_junction y) le_top X).comp
        (newPresentation s t ξ hB x)).functor,
      IsPresented
        ((newPresentation s t ξ hB y).comp
          (B'.leftPresentation h (le_junction y) le_top ((oldHom s h).obj X)))
        ((B.leftPresentation h (le_junction y) le_top X).comp (newPresentation s t ξ hB x)) e.hom
        (fun W ↦ (s.μ (i := x) (j := y) (l := ⊤) (WithTop.coe_le_coe.1 h) le_top X W).hom)
        fun _ ↦ 𝟙 _ := by
  refine exists_isPresented_iso
    (S := (newPresentation s t ξ hB y).comp
      (B'.leftPresentation h (le_junction y) le_top ((oldHom s h).obj X)))
    (T := (B.leftPresentation h (le_junction y) le_top X).comp (newPresentation s t ξ hB x))
    (universal_junction hB y)
    (fun W ↦ s.μ (i := x) (j := y) (l := ⊤) (WithTop.coe_le_coe.1 h) le_top X W)
    (fun _ ↦ Iso.refl _) (fun _ ↦ 𝟙 _) ?_ ?_ ?_ ?_
  · intro m m' f
    exact s.μ_naturality_right (i := x) (j := y) (l := ⊤) (WithTop.coe_le_coe.1 h) le_top X f
  · intro n n' g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro m c
    have hy : (y : WithTop (WithTop I)) ≤ junction I := le_junction y
    change (s.μ (i := x) (j := y) (l := ⊤) (WithTop.coe_le_coe.1 h) le_top X
          (B.mul hy le_rfl m c)).hom ≫
        (oldApp s x).map (B.assoc h hy le_rfl X m c).inv ≫
          (s.μ (i := x) (j := ⊤) (l := ⊤) le_top le_rfl (B.mul h hy X m) c).inv =
      (B'.mulLeft h hy ((oldHom s h).obj X)
          (s.μ (i := y) (j := ⊤) (l := ⊤) le_top le_rfl m c).inv ≫
        (B'.assoc h hy le_rfl ((oldHom s h).obj X) ((oldApp s y).obj m)
          ((midApp s).obj c)).inv) ≫
        B'.mulRight (le_junction x) le_rfl
            (s.μ (i := x) (j := y) (l := ⊤) (WithTop.coe_le_coe.1 h) le_top X m).hom
            ((midApp s).obj c) ≫
          B'.mulLeft (le_junction x) le_rfl ((oldApp s x).obj (B.mul h hy X m))
            (𝟙 ((midApp s).obj c))
    exact μ_assoc_inv s (i := x) (j := y) (l := ⊤) (p := ⊤) (WithTop.coe_le_coe.1 h) le_top le_rfl
      X m c
  · intro c n
    change (𝟙 _ ≫ _) ≫ 𝟙 _ = B'.mulRight le_rfl le_top (𝟙 _) _ ≫
      B'.mulLeft le_rfl le_top _ (𝟙 _) ≫ _ ≫ (newApp s t ξ).map (𝟙 _)
    simp only [Functor.id_obj, Functor.comp_obj, Functor.mapIso_hom, Category.comp_id,
      Collage.mulRight, CategoryTheory.Functor.map_id, NatTrans.id_app, Collage.mulLeft,
      Category.id_comp]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The new functors commute with right composition. -/
theorem exists_μFirst (x : WithTop I) (d : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) :
    ∃ e : ((newPresentation s t ξ hB x).comp
        (B'.rightPresentation (le_junction x) le_top le_rfl ((endApp s t ξ).obj d))).functor ≅
      ((B.rightPresentation (le_junction x) le_top le_rfl d).comp
        (newPresentation s t ξ hB x)).functor,
      IsPresented
        ((newPresentation s t ξ hB x).comp
          (B'.rightPresentation (le_junction x) le_top le_rfl ((endApp s t ξ).obj d)))
        ((B.rightPresentation (le_junction x) le_top le_rfl d).comp (newPresentation s t ξ hB x))
        e.hom (fun _ ↦ 𝟙 _)
        fun n ↦ ((rightHom s t ξ).μ (i := firstLast) (j := ⊤) (l := ⊤) le_top le_rfl n d).hom := by
  refine exists_isPresented_iso
    (S := (newPresentation s t ξ hB x).comp
      (B'.rightPresentation (le_junction x) le_top le_rfl ((endApp s t ξ).obj d)))
    (T := (B.rightPresentation (le_junction x) le_top le_rfl d).comp (newPresentation s t ξ hB x))
    (universal_junction hB x) (fun _ ↦ Iso.refl _)
    (fun n ↦ (rightHom s t ξ).μ (i := firstLast) (j := ⊤) (l := ⊤) le_top le_rfl n d)
    (fun _ ↦ 𝟙 _) ?_ ?_ ?_ ?_
  · intro m m' f
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro n n' g
    exact (rightHom s t ξ).μ_naturality_left (i := firstLast) (j := ⊤) (l := ⊤) le_top le_rfl g d
  · intro m c
    change 𝟙 _ ≫ (oldApp s x).map (𝟙 _) ≫ _ = (_ ≫ 𝟙 _) ≫
      B'.mulRight (le_junction x) le_rfl (𝟙 _) _ ≫ B'.mulLeft (le_junction x) le_rfl _ (𝟙 _)
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp,
      Functor.mapIso_hom, Collage.mulRight, NatTrans.id_app, Collage.mulLeft, Category.comp_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · intro c n
    change ((B'.assoc le_rfl le_top le_rfl ((midApp s).obj c) ((newApp s t ξ).obj n)
          ((endApp s t ξ).obj d)).inv ≫
        B'.mulRight le_top le_rfl
          ((rightHom s t ξ).μ (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top c n).hom
          ((endApp s t ξ).obj d)) ≫
        ((rightHom s t ξ).μ (i := firstLast) (j := ⊤) (l := ⊤) le_top le_rfl
          (B.mul le_rfl le_top c n) d).hom =
      B'.mulRight le_rfl le_top (𝟙 ((midApp s).obj c)) _ ≫
        B'.mulLeft le_rfl le_top ((midApp s).obj c)
            ((rightHom s t ξ).μ (i := firstLast) (j := ⊤) (l := ⊤) le_top le_rfl n d).hom ≫
          ((rightHom s t ξ).μ (i := firstLast) (j := firstLast) (l := ⊤) le_rfl le_top c
              (B.mul le_top le_rfl n d)).hom ≫
            (newApp s t ξ).map (B.assoc le_rfl le_top le_rfl c n d).inv
    exact μ_assoc_inv_first (rightHom s t ξ) (i := firstLast) (j := firstLast) (l := ⊤) (p := ⊤)
      le_rfl le_top le_rfl c n d

end BraidedDualizability.TensModel.CollageHom

end
