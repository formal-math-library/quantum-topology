import Canon.PrTensor.Presentation.Proofs.Model.CollageProductExists

/-!
# Products of collages on given Deligne–Kelly products of their cells

Coded Deligne–Kelly products of the cells of two collages, given box by box, carry a composition
which acts componentwise on pure tensors. So rows and columns of planes may share their boxes.

## Main definitions

* `BraidedDualizability.TensModel.CollageBases.ofBoxes`: the bases on given products.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon Collage

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B : Collage k P}

namespace CollageBases

variable (code : ∀ i j : P, i ≤ j → PrCode k)
  (box : ∀ (i j : P) (h : i ≤ j), Pair A B i j h ⥤ (code i j h).Obj)
  (hd : ∀ i j h, IsDeligneKellyProduct k (Functor.curry.obj (box i j h)))
  (hb : ∀ i j h, IsBase k (box i j h))

include hd in
theorem exists_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    ∃ T : (code i j h).Obj ⥤ (code j l h').Obj ⥤ (code i l (h.trans h')).Obj,
      (∀ X, IsCocontinuousLinear k (T.obj X)) ∧ (∀ Y, IsCocontinuousLinear k (T.flip.obj Y)) ∧
      ∃ e : ∀ x y, (T.obj ((box i j h).obj x)).obj ((box j l h').obj y) ≅
          (box i l (h.trans h')).obj (((pairComp A B h h').obj x).obj y),
        (∀ {x x'} (f : x ⟶ x') y, (T.map ((box i j h).map f)).app ((box j l h').obj y) ≫
            (e x' y).hom = (e x y).hom ≫
              (box i l (h.trans h')).map (((pairComp A B h h').map f).app y)) ∧
        ∀ x {y y'} (g : y ⟶ y'), (T.obj ((box i j h).obj x)).map ((box j l h').map g) ≫
            (e x y').hom = (e x y).hom ≫
              (box i l (h.trans h')).map (((pairComp A B h h').obj x).map g) :=
  (hd i j h).exists_bifunctor (hd j l h')
    (pairComp A B h h' ⋙ (Functor.whiskeringRight _ _ _).obj (box i l (h.trans h')))
    (fun x ↦ (hd i l (h.trans h')).isCocontinuousBilinear.prod_comp
      (A.cocontinuous_left h h' x.1) (B.cocontinuous_left h h' x.2))
    (fun y ↦ ((hd i l (h.trans h')).isCocontinuousBilinear.prod_comp
      (A.cocontinuous_right h h' y.1) (B.cocontinuous_right h h' y.2)).of_iso
        (Functor.curry.mapIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
          (fun f ↦ (Category.comp_id _).trans (Category.id_comp _).symm))))

/-- The bases on given coded products. -/
def ofBoxes : CollageBases A B where
  hom := code
  box := box
  isDeligneProduct := hd
  isBase := hb
  comp h h' := (exists_comp code box hd h h').choose
  cocontinuous_left h h' := (exists_comp code box hd h h').choose_spec.1
  cocontinuous_right h h' := (exists_comp code box hd h h').choose_spec.2.1
  e h h' := (exists_comp code box hd h h').choose_spec.2.2.choose
  e_left h h' _ _ f y := (exists_comp code box hd h h').choose_spec.2.2.choose_spec.1 f y
  e_right h h' x _ _ g := (exists_comp code box hd h h').choose_spec.2.2.choose_spec.2 x g

end CollageBases

end BraidedDualizability.TensModel

end
