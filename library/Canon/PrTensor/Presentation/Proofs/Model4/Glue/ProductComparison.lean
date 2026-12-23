import Canon.PrTensor.Presentation.Proofs.Model.QuadrupleExtension
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Comparisons of two products of collages across a point

Two pseudofunctors of two variables between the same collages are compared box by box. Where the
compositions of the sources through a point are balanced Deligne–Kelly products, a comparison on
the long box is fixed by the comparisons on the two short ones and their compatibility with
composition; conversely such a comparison exists, and compatibility spreads to the other ways of
cutting the long box.

## Main definitions

* `BraidedDualizability.TensModel.CollageProduct.Compatible`: comparisons on three boxes commute
  with composition.

## Main results

* `BraidedDualizability.TensModel.CollageProduct.existsUnique_compatible`: the comparison on the
  long box.
* `BraidedDualizability.TensModel.CollageProduct.Compatible.of_cut_left`,
  `BraidedDualizability.TensModel.CollageProduct.Compatible.of_cut_right`: the other cuts.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Canon

namespace BraidedDualizability.TensModel.CollageProduct

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}
  (Φ Ψ : CollageProduct A B C)

/-- A natural comparison of the values of two products on one box. -/
abbrev Compar (i j : P) (h : i ≤ j) : Type (u + 1) :=
  (Φ.functor i j h : A.Cell i j h ⥤ B.Cell i j h ⥤ C.Cell i j h) ⟶ Ψ.functor i j h

variable {Φ Ψ} {i j l p : P}

/-- The value of a comparison on a pair of cells. -/
abbrev compar {h : i ≤ j} (τ : Compar Φ Ψ i j h) (X : A.Cell i j h) (Y : B.Cell i j h) :
    Φ.obj h X Y ⟶ Ψ.obj h X Y :=
  (τ.app X).app Y

/-- The values of a comparison are natural in both cells. -/
theorem compar_naturality {h : i ≤ j} (τ : Compar Φ Ψ i j h) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell i j h} (g : Y ⟶ Y') :
    Φ.map h f g ≫ compar τ X' Y' = compar τ X Y ≫ Ψ.map h f g := by
  change (((Φ.functor i j h).map f).app Y ≫ ((Φ.functor i j h).obj X').map g) ≫
      (τ.app X').app Y' =
    (τ.app X).app Y ≫ ((Ψ.functor i j h).map f).app Y ≫ ((Ψ.functor i j h).obj X').map g
  rw [Category.assoc, (τ.app X').naturality, ← Category.assoc, ← NatTrans.comp_app, τ.naturality,
    NatTrans.comp_app, Category.assoc]

/-- Comparisons on two composable boxes and on the long one commute with composition. -/
def Compatible {h : i ≤ j} {h' : j ≤ l} (a : Compar Φ Ψ i j h) (b : Compar Φ Ψ j l h')
    (c : Compar Φ Ψ i l (h.trans h')) : Prop :=
  ∀ (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h'),
    (Φ.interchange h h' X Y X' Y').hom ≫ compar c (A.mul h h' X X') (B.mul h h' Y Y') =
      C.mulHom h h' (compar a X Y) (compar b X' Y') ≫ (Ψ.interchange h h' X Y X' Y').hom

/-- The value on composites that compatibility prescribes. -/
def crossed {h : i ≤ j} {h' : j ≤ l} (a : Compar Φ Ψ i j h) (b : Compar Φ Ψ j l h')
    (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h') :
    Φ.obj (h.trans h') (A.mul h h' X X') (B.mul h h' Y Y') ⟶
      Ψ.obj (h.trans h') (A.mul h h' X X') (B.mul h h' Y Y') :=
  (Φ.interchange h h' X Y X' Y').inv ≫ C.mulHom h h' (compar a X Y) (compar b X' Y') ≫
    (Ψ.interchange h h' X Y X' Y').hom

/-- Comparisons are compatible when the long one takes the prescribed values on composites. -/
theorem compatible_iff {h : i ≤ j} {h' : j ≤ l} {a : Compar Φ Ψ i j h} {b : Compar Φ Ψ j l h'}
    {c : Compar Φ Ψ i l (h.trans h')} :
    Compatible a b c ↔ ∀ X Y X' Y', compar c (A.mul h h' X X') (B.mul h h' Y Y') =
      crossed a b X Y X' Y' := by
  simp [Compatible, crossed, Iso.eq_inv_comp]

/-- The prescribed values are natural. -/
theorem crossed_naturality {h : i ≤ j} {h' : j ≤ l} (a : Compar Φ Ψ i j h)
    (b : Compar Φ Ψ j l h') {X₁ X₂ : A.Cell i j h} (f : X₁ ⟶ X₂) {Y₁ Y₂ : B.Cell i j h}
    (g : Y₁ ⟶ Y₂) {X₁' X₂' : A.Cell j l h'} (f' : X₁' ⟶ X₂') {Y₁' Y₂' : B.Cell j l h'}
    (g' : Y₁' ⟶ Y₂') :
    Φ.map (h.trans h') (A.mulHom h h' f f') (B.mulHom h h' g g') ≫
        crossed a b X₂ Y₂ X₂' Y₂' =
      crossed a b X₁ Y₁ X₁' Y₁' ≫
        Ψ.map (h.trans h') (A.mulHom h h' f f') (B.mulHom h h' g g') := by
  rw [← cancel_epi (Φ.interchange h h' X₁ Y₁ X₁' Y₁').hom]
  simp only [crossed, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% (Φ.interchange_naturality h h' f g f' g'), Iso.hom_inv_id_assoc,
    ← Ψ.interchange_naturality, Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc]
  exact congrArg₂ (fun q r ↦ C.mulHom h h' q r ≫ _) (compar_naturality a f g)
    (compar_naturality b f' g')

/-- The prescribed values commute with associators. -/
theorem crossed_assoc {h : i ≤ j} {h' : j ≤ l} {h'' : l ≤ p} {a : Compar Φ Ψ i j h}
    {b : Compar Φ Ψ j l h'} {c : Compar Φ Ψ l p h''} {ab : Compar Φ Ψ i l (h.trans h')}
    {bc : Compar Φ Ψ j p (h'.trans h'')} (hab : Compatible a b ab) (hbc : Compatible b c bc)
    (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h')
    (X'' : A.Cell l p h'') (Y'' : B.Cell l p h'') :
    Φ.map ((h.trans h').trans h'') (A.assoc h h' h'' X X' X'').hom
          (B.assoc h h' h'' Y Y' Y'').hom ≫
        crossed a bc X Y (A.mul h' h'' X' X'') (B.mul h' h'' Y' Y'') =
      crossed ab c (A.mul h h' X X') (B.mul h h' Y Y') X'' Y'' ≫
        Ψ.map ((h.trans h').trans h'') (A.assoc h h' h'' X X' X'').hom
          (B.assoc h h' h'' Y Y' Y'').hom := by
  rw [← cancel_epi (Φ.interchange (h.trans h') h'' _ _ X'' Y'').hom,
    ← cancel_epi (C.mulRight (h.trans h') h'' (Φ.interchange h h' X Y X' Y').hom
      (Φ.obj h'' X'' Y''))]
  have eΦ := Φ.interchange_assoc h h' h'' X Y X' Y' X'' Y''
  simp only [map] at eΦ ⊢
  rw [reassoc_of% eΦ]
  simp only [crossed, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← C.mulHom_id_left h (h'.trans h''), Collage.mulHom_comp_assoc, Category.id_comp,
    hbc X' Y' X'' Y'', ← C.mulHom_id_right (h.trans h') h'', Collage.mulHom_comp_assoc,
    Category.id_comp, hab X Y X' Y']
  conv_rhs => rw [← Category.comp_id (compar c X'' Y''), ← Collage.mulHom_comp_assoc,
    C.mulHom_id_right]
  conv_lhs => rw [← Category.comp_id (compar a X Y), ← Collage.mulHom_comp_assoc,
    C.mulHom_id_left]
  rw [Ψ.interchange_assoc, Collage.assoc_naturality_assoc]

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction
  prodLeftAction prodRightAction

section Extension

variable {h : i ≤ j} {h' : j ≤ l}
  (hA : (A.balanced h h').IsBalancedDeligneKellyProduct)
  (hB : (B.balanced h h').IsBalancedDeligneKellyProduct)

include hA hB

/-- Comparisons on a box agree if they agree on composites through a point. -/
theorem compar_ext {c c' : Compar Φ Ψ i l (h.trans h')}
    (e : ∀ X Y X' Y', compar c (A.mul h h' X X') (B.mul h h' Y Y') =
      compar c' (A.mul h h' X X') (B.mul h h' Y Y')) : c = c' :=
  quadTrans_ext hA hB (Φ.cocontinuous_left i l _) (Φ.cocontinuous_right i l _)
    (Ψ.cocontinuous_left i l _) (Ψ.cocontinuous_right i l _) fun X X' Y Y' ↦ e X Y X' Y'

/-- The comparison on the long box of comparisons on the two short ones and the point between. -/
theorem existsUnique_compatible {a : Compar Φ Ψ i j h} {b : Compar Φ Ψ j l h'}
    {o : Compar Φ Ψ j j le_rfl} (ha : Compatible a o a) (hb : Compatible o b b) :
    ∃! c : Compar Φ Ψ i l (h.trans h'), Compatible a b c := by
  let t : quadFunctor (A.balanced h h') (B.balanced h h') (Φ.functor i l (h.trans h')) ⟶
      quadFunctor (A.balanced h h') (B.balanced h h') (Ψ.functor i l (h.trans h')) :=
    { app := fun x ↦
        { app := fun y ↦ crossed a b x.1 x.2 y.1 y.2
          naturality := fun y y' g ↦ by
            have e := crossed_naturality a b (𝟙 x.1) (𝟙 x.2) g.1 g.2
            simp only [Collage.mulHom_id_left] at e
            exact e }
      naturality := fun x x' f ↦ NatTrans.ext (funext fun y ↦ by
        have e := crossed_naturality a b f.1 f.2 (𝟙 y.1) (𝟙 y.2)
        simp only [Collage.mulHom_id_right] at e
        exact e) }
  have ht : (quadBalancing (A.balanced h h') (B.balanced h h')
      (Φ.functor i l (h.trans h'))).Commutes
      (quadBalancing (A.balanced h h') (B.balanced h h') (Ψ.functor i l (h.trans h')))
      fun x y ↦ (t.app x).app y := fun x c y ↦
    crossed_assoc ha hb x.1 x.2 c.1 c.2 y.1 y.2
  obtain ⟨τ, hτ⟩ := exists_quadTrans hA hB (Φ.cocontinuous_left i l _)
    (Φ.cocontinuous_right i l _) (Ψ.cocontinuous_left i l _) (Ψ.cocontinuous_right i l _) t ht
  refine ⟨τ, compatible_iff.2 fun X Y X' Y' ↦ hτ (X, Y) (X', Y'), fun c hc ↦ ?_⟩
  exact compar_ext hA hB fun X Y X' Y' ↦
    (compatible_iff.1 hc X Y X' Y').trans (hτ (X, Y) (X', Y')).symm

/-- A compatible comparison is invertible where the two short ones are. -/
theorem Compatible.isIso {a : Compar Φ Ψ i j h} {b : Compar Φ Ψ j l h'}
    {o : Compar Φ Ψ j j le_rfl} {c : Compar Φ Ψ i l (h.trans h')} [IsIso a] [IsIso b] [IsIso o]
    (ha : Compatible a o a) (hb : Compatible o b b) (hc : Compatible a b c) : IsIso c := by
  have inv : ∀ {i j l : P} {h : i ≤ j} {h' : j ≤ l} {a : Compar Φ Ψ i j h}
      {b : Compar Φ Ψ j l h'} {c : Compar Φ Ψ i l (h.trans h')} [IsIso a] [IsIso b] [IsIso c],
      Compatible a b c → Compatible (inv a) (inv b) (inv c) := fun {i j l h h' a b c} _ _ _ e ↦ by
    intro X Y X' Y'
    rw [← cancel_mono (compar c (A.mul h h' X X') (B.mul h h' Y Y')), Category.assoc,
      Category.assoc, e X Y X' Y', Collage.mulHom_comp_assoc]
    simp [compar]
  obtain ⟨c', hc', -⟩ := existsUnique_compatible hA hB (inv ha) (inv hb)
  refine ⟨c', compar_ext hA hB fun X Y X' Y' ↦ ?_, compar_ext hA hB fun X Y X' Y' ↦ ?_⟩
  · change compar c _ _ ≫ compar c' _ _ = 𝟙 _
    rw [compatible_iff.1 hc, compatible_iff.1 hc', crossed, crossed]
    simp [Collage.mulHom_comp_assoc, compar]
  · change compar c' _ _ ≫ compar c _ _ = 𝟙 _
    rw [compatible_iff.1 hc, compatible_iff.1 hc', crossed, crossed]
    simp [Collage.mulHom_comp_assoc, compar]

end Extension

/-- Compatibility at a point spreads to a point before it: for `i ≤ j ≤ l ≤ p` with composites
through `l` universal, compatibility at the cuts `(i,j,l)`, `(j,l,p)` and `(i,l,p)` gives it at
`(i,j,p)`. -/
theorem Compatible.of_cut_left {h : i ≤ j} {h' : j ≤ l} {h'' : l ≤ p}
    (hA : (A.balanced h' h'').IsBalancedDeligneKellyProduct)
    (hB : (B.balanced h' h'').IsBalancedDeligneKellyProduct) {a : Compar Φ Ψ i j h}
    {b : Compar Φ Ψ j l h'} {c : Compar Φ Ψ l p h''} {ab : Compar Φ Ψ i l (h.trans h')}
    {bc : Compar Φ Ψ j p (h'.trans h'')} {d : Compar Φ Ψ i p ((h.trans h').trans h'')}
    (hab : Compatible a b ab) (hbc : Compatible b c bc) (hd : Compatible ab c d) :
    Compatible (h := h) (h' := h'.trans h'') a bc d := by
  refine compatible_iff.2 fun X Y Z W ↦ ?_
  let H := h.trans (h'.trans h'')
  -- both sides as transformations in the pair of cells on the right box
  let S : A.Cell j p (h'.trans h'') ⥤ B.Cell j p (h'.trans h'') ⥤ C.Cell i p H :=
    (A.comp h (h'.trans h'')).obj X ⋙ Φ.functor i p H ⋙
      (Functor.whiskeringLeft _ _ _).obj ((B.comp h (h'.trans h'')).obj Y)
  let T : A.Cell j p (h'.trans h'') ⥤ B.Cell j p (h'.trans h'') ⥤ C.Cell i p H :=
    (A.comp h (h'.trans h'')).obj X ⋙ Ψ.functor i p H ⋙
      (Functor.whiskeringLeft _ _ _).obj ((B.comp h (h'.trans h'')).obj Y)
  let u : S ⟶ T := Functor.whiskerLeft _ (Functor.whiskerRight d _)
  let v : S ⟶ T :=
    { app := fun Z ↦
        { app := fun W ↦ crossed a bc X Y Z W
          naturality := fun W W' g ↦ by
            simpa [S, T, map, bimap, Collage.mulHom, Collage.mulLeft, Collage.mulRight]
              using crossed_naturality a bc (𝟙 X) (𝟙 Y) (𝟙 Z) g }
      naturality := fun Z Z' f ↦ NatTrans.ext (funext fun W ↦ by
        simpa [S, T, map, bimap, Collage.mulHom, Collage.mulLeft, Collage.mulRight]
          using crossed_naturality a bc (𝟙 X) (𝟙 Y) f (𝟙 W)) }
  have huv : u = v := quadTrans_ext hA hB
    (fun _ ↦ (B.cocontinuous_left h _ Y).comp (Φ.cocontinuous_left i p H _))
    (fun W ↦ ((A.cocontinuous_left h _ X).comp (Φ.cocontinuous_right i p H
      (B.mul h (h'.trans h'') Y W))).of_iso (Iso.refl _))
    (fun _ ↦ (B.cocontinuous_left h _ Y).comp (Ψ.cocontinuous_left i p H _))
    (fun W ↦ ((A.cocontinuous_left h _ X).comp (Ψ.cocontinuous_right i p H
      (B.mul h (h'.trans h'') Y W))).of_iso (Iso.refl _))
    fun X' X'' Y' Y'' ↦ by
      change compar d (A.mul h _ X (A.mul h' h'' X' X'')) (B.mul h _ Y (B.mul h' h'' Y' Y'')) =
        crossed a bc X Y (A.mul h' h'' X' X'') (B.mul h' h'' Y' Y'')
      rw [← cancel_epi (Φ.mapIso H (A.assoc h h' h'' X X' X'') (B.assoc h h' h'' Y Y' Y'')).hom,
        mapIso_hom]
      refine (compar_naturality d _ _).trans ?_
      rw [compatible_iff.1 hd, ← crossed_assoc hab hbc]
  exact congr_app (congr_app huv Z) W

/-- Compatibility at a point spreads to a point after it: for `i ≤ j ≤ l ≤ p` with composites
through `j` universal, compatibility at the cuts `(i,j,l)`, `(j,l,p)` and `(i,j,p)` gives it at
`(i,l,p)`. -/
theorem Compatible.of_cut_right {h : i ≤ j} {h' : j ≤ l} {h'' : l ≤ p}
    (hA : (A.balanced h h').IsBalancedDeligneKellyProduct)
    (hB : (B.balanced h h').IsBalancedDeligneKellyProduct) {a : Compar Φ Ψ i j h}
    {b : Compar Φ Ψ j l h'} {c : Compar Φ Ψ l p h''} {ab : Compar Φ Ψ i l (h.trans h')}
    {bc : Compar Φ Ψ j p (h'.trans h'')} {d : Compar Φ Ψ i p ((h.trans h').trans h'')}
    (hab : Compatible a b ab) (hbc : Compatible b c bc)
    (hd : Compatible (h := h) (h' := h'.trans h'') a bc d) :
    Compatible (h := h.trans h') (h' := h'') ab c d := by
  refine compatible_iff.2 fun Z W X'' Y'' ↦ ?_
  let H := (h.trans h').trans h''
  let S : A.Cell i l (h.trans h') ⥤ B.Cell i l (h.trans h') ⥤ C.Cell i p H :=
    (A.comp (h.trans h') h'').flip.obj X'' ⋙ Φ.functor i p H ⋙
      (Functor.whiskeringLeft _ _ _).obj ((B.comp (h.trans h') h'').flip.obj Y'')
  let T : A.Cell i l (h.trans h') ⥤ B.Cell i l (h.trans h') ⥤ C.Cell i p H :=
    (A.comp (h.trans h') h'').flip.obj X'' ⋙ Ψ.functor i p H ⋙
      (Functor.whiskeringLeft _ _ _).obj ((B.comp (h.trans h') h'').flip.obj Y'')
  let u : S ⟶ T := Functor.whiskerLeft _ (Functor.whiskerRight d _)
  let v : S ⟶ T :=
    { app := fun Z ↦
        { app := fun W ↦ crossed ab c Z W X'' Y''
          naturality := fun W W' g ↦ by
            simpa [S, T, map, bimap, Collage.mulHom, Collage.mulLeft, Collage.mulRight]
              using crossed_naturality ab c (𝟙 Z) g (𝟙 X'') (𝟙 Y'') }
      naturality := fun Z Z' f ↦ NatTrans.ext (funext fun W ↦ by
        simpa [S, T, map, bimap, Collage.mulHom, Collage.mulLeft, Collage.mulRight]
          using crossed_naturality ab c f (𝟙 W) (𝟙 X'') (𝟙 Y'')) }
  have huv : u = v := quadTrans_ext hA hB
    (fun _ ↦ (B.cocontinuous_right (h.trans h') h'' Y'').comp (Φ.cocontinuous_left i p H _))
    (fun W ↦ ((A.cocontinuous_right (h.trans h') h'' X'').comp (Φ.cocontinuous_right i p H
      (B.mul (h.trans h') h'' W Y''))).of_iso (Iso.refl _))
    (fun _ ↦ (B.cocontinuous_right (h.trans h') h'' Y'').comp (Ψ.cocontinuous_left i p H _))
    (fun W ↦ ((A.cocontinuous_right (h.trans h') h'' X'').comp (Ψ.cocontinuous_right i p H
      (B.mul (h.trans h') h'' W Y''))).of_iso (Iso.refl _))
    fun X X' Y Y' ↦ by
      change compar d (A.mul _ h'' (A.mul h h' X X') X'') (B.mul _ h'' (B.mul h h' Y Y') Y'') =
        crossed ab c (A.mul h h' X X') (B.mul h h' Y Y') X'' Y''
      rw [← cancel_mono (Ψ.mapIso H (A.assoc h h' h'' X X' X'') (B.assoc h h' h'' Y Y' Y'')).hom,
        mapIso_hom]
      refine (compar_naturality d _ _).symm.trans ?_
      rw [compatible_iff.1 hd, crossed_assoc hab hbc]
  exact congr_app (congr_app huv Z) W

end BraidedDualizability.TensModel.CollageProduct

end
