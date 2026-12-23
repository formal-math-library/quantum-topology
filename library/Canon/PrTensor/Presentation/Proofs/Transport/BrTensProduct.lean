import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ProductFamilies
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence
import Canon.PrTensor.Presentation.Proofs.Transport.Squares

/-!
# Products of labels of `BrTens` along maps

Named images of labels whose monoidal product is the Deligne–Kelly product have this product, and
levelwise trivial fibrations reflect it.

The levels of spaces of arrows are spelled `n + 1` (`Obj (n := 1 + 1)` rather than at `2`) where
their objects bound further spaces of arrows: a mixture makes definitional checks unfold them.

## Main results

* `BraidedDualizability.Transport.matchesProduct_objMap`,
  `BraidedDualizability.Transport.matchesProduct_of_objMap`
-/

universe w u v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor
open TensorCat (IsSymmetricTensorFamily)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver MatchesProduct)

noncomputable section

namespace BraidedDualizability.Transport

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (φ : A ⟶ A')
  (obj : S.Obj → (A.obj (1 : ℕ)).Obj)
  (one : ∀ {X Y : S.Obj}, S.One X Y →
    Obj (n := 2 + 1) ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)))
  (two : ∀ {X Y : S.Obj} {C D : S.One X Y},
    S.Two C D →
    Obj (n := 1 + 1) (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)))
  (three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
    S.Three M N → Obj (n := 0 + 1) ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C)
      (one D)).homSpace (two M) (two N)))
  (four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
    (f.1 ⟶ g.1) → (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).homSpace (three f) (three g)).Obj)
  (obj' : S.Obj → (A'.obj (1 : ℕ)).Obj)
  (one' : ∀ {X Y : S.Obj}, S.One X Y →
    Obj (n := 2 + 1) ((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)))
  (two' : ∀ {X Y : S.Obj} {C D : S.One X Y},
    S.Two C D →
    Obj (n := 1 + 1) (((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)).homSpace (one' C) (one' D)))
  (three' : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
    Obj (n := 0 + 1) ((((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)).homSpace (one' C)
      (one' D)).homSpace (two' M) (two' N)))
  (four' : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
    (f.1 ⟶ g.1) → (((((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)).homSpace (one' C)
      (one' D)).homSpace (two' M) (two' N)).homSpace (three' f) (three' g)).Obj)
  (hobj : ∀ X, objMap (φ.app (1 : ℕ)) (obj X) = obj' X)
  (hone : ∀ {X Y : S.Obj} (C : S.One X Y),
    objMap (m := 2 + 1) (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (one C) = one' C)
  (htwo : ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D),
    objMap (m := 1 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y))
      (hone C) (hone D)) (two M) = two' M)
  (hthree : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N),
    objMap (m := 0 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ))
      (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N)) (three f) = three' f)
  (hfour : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
    (η : f.1 ⟶ g.1), objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N))
      (hthree f) (hthree g)) (four η) = four' η)


include hfour

/-- Named images of labels whose product is the Deligne–Kelly product have this product. -/
theorem matchesProduct_objMap (hA' : IsSymmetricMonoidal A')
    (h : MatchesProduct S A obj @one @two @three @four) :
    MatchesProduct S A' obj' @one' @two' @three' @four' := by
  have q₁ := fun X Y : S.Obj =>
    (BrTensModel.homSpaceMapOfEq_homSpaceArrow (φ.app (1 : ℕ)) (hobj X) (hobj Y)).symm
  have q₂ := fun (X Y : S.Obj) (C D : S.One X Y) =>
    BrTensModel.arrowsOver_comp_curryMap (q₁ X Y) (hone C) (hone D)
  have q₃ := fun (X Y : S.Obj) (C D : S.One X Y) (M N : S.Two C D) =>
    BrTensModel.arrowsOver_comp_curryMap (q₂ X Y C D) (htwo M) (htwo N)
  refine ⟨isSymmetricTensorFamily_objMap φ (fun τ => hobj τ.1.1) (fun τ => hobj τ.1.2.1)
      (fun τ => hobj τ.1.2.2) (fun s => hone s.1.1) (fun s => hone s.1.2.1) (fun s => hone s.1.2.2)
      (fun _ => objMap_homSpaceMapOfEq_idHom _ _) (fun _ => objMap_homSpaceMapOfEq_idHom _ _)
      (fun _ => objMap_homSpaceMapOfEq_idHom _ _) hA' h.1, ?_, ?_, ?_⟩
  · intro X Y X' Y' XX YY PX PY
    exact isSymmetricTensorFamily_objMap_named (Functor.whiskerRight φ (arrowsFunctor 3))
      (q₁ X Y) (q₁ X' Y') (q₁ XX YY)
      (T := Σ p : S.One X Y × S.One X' Y' × S.One XX YY,
        CentralAlg.Product p.1.1 p.2.1.1 PX PY p.2.2.1)
      (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
        S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.Product s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
      (fun τ => hone τ.1.1) (fun τ => hone τ.1.2.1)
      (fun τ => hone τ.1.2.2) (fun s => htwo s.1.1) (fun s => htwo s.1.2.1)
      (fun s => htwo s.1.2.2) hA'.comp_arrowsFunctor (h.2.1 PX PY)
  · intro X Y X' Y' XX YY C D C' D' PX PY CC DD PC PD
    exact isSymmetricTensorFamily_objMap_named
      (Functor.whiskerRight φ (arrowsFunctor 3 ⋙ arrowsFunctor 2))
      (q₂ X Y C D) (q₂ X' Y' C' D') (q₂ XX YY CC DD)
      (T := Σ p : S.Two C D × S.Two C' D' × S.Two CC DD,
        CenteredBimod.Product p.1.1 p.2.1.1 PC PD p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          BimodCatB.IsProductFunctor τ.2.toExternalProduct τ'.2.toExternalProduct s.1.1.toHom
            s.2.1.1.toHom s.2.2.1.toHom})
      (fun τ => htwo τ.1.1)
      (fun τ => htwo τ.1.2.1) (fun τ => htwo τ.1.2.2) (fun s => hthree s.1.1)
      (fun s => hthree s.1.2.1) (fun s => hthree s.1.2.2)
      hA'.comp_arrowsFunctor.comp_arrowsFunctor (h.2.2.1 PC PD)
  · intro X Y X' Y' XX YY C D C' D' PX PY CC DD PC PD M N M' N' Q R E E'
    exact isSymmetricTensorFamily_objMap_named
      (Functor.whiskerRight φ (arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1))
      (q₃ X Y C D M N) (q₃ X' Y' C' D' M' N') (q₃ XX YY CC DD Q R)
      (T := Σ p : S.Three M N × S.Three M' N' × S.Three Q R,
        {e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct p.1.1.toHom
            p.2.1.1.toHom p.2.2.1.toHom //
          BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct p.1.1.toHom
            p.2.1.1.toHom p.2.2.1.toHom e})
      (S := fun τ τ' => {s : (τ.1.1.1 ⟶ τ'.1.1.1) × (τ.1.2.1.1 ⟶ τ'.1.2.1.1) ×
        (τ.1.2.2.1 ⟶ τ'.1.2.2.1) //
          BimodCatB.IsProductTransformation E.toExternalProduct E'.toExternalProduct
            (F := τ.1.1.1.toHom) (F' := τ'.1.1.1.toHom) (G := τ.1.2.1.1.toHom)
            (G' := τ'.1.2.1.1.toHom) (H := τ.1.2.2.1.toHom) (H' := τ'.1.2.2.1.toHom)
            τ.2.1 τ'.2.1 s.1 s.2.1 s.2.2})
      (fun τ => hthree τ.1.1)
      (fun τ => hthree τ.1.2.1) (fun τ => hthree τ.1.2.2) (fun s => hfour s.1.1)
      (fun s => hfour s.1.2.1) (fun s => hfour s.1.2.2)
      hA'.comp_arrowsFunctor.comp_arrowsFunctor.comp_arrowsFunctor (h.2.2.2 E E')

/-- A levelwise trivial fibration reflects that the product is the Deligne–Kelly product. -/
theorem matchesProduct_of_objMap (hφ : ∀ m, IsLevelTrivialFibration (φ.app m))
    (hA : IsSymmetricMonoidalComplete A) (hA' : IsSymmetricMonoidalComplete A')
    (h : MatchesProduct S A' obj' @one' @two' @three' @four') :
    MatchesProduct S A obj @one @two @three @four := by
  have q₁ := fun X Y : S.Obj =>
    (BrTensModel.homSpaceMapOfEq_homSpaceArrow (φ.app (1 : ℕ)) (hobj X) (hobj Y)).symm
  have q₂ := fun (X Y : S.Obj) (C D : S.One X Y) =>
    BrTensModel.arrowsOver_comp_curryMap (q₁ X Y) (hone C) (hone D)
  have q₃ := fun (X Y : S.Obj) (C D : S.One X Y) (M N : S.Two C D) =>
    BrTensModel.arrowsOver_comp_curryMap (q₂ X Y C D) (htwo M) (htwo N)
  have a₁ := IsSymmetricMonoidalComplete.compArrowsFunctor hA
  have a₁' := IsSymmetricMonoidalComplete.compArrowsFunctor hA'
  refine ⟨isSymmetricTensorFamily_of_objMap φ (fun τ => hobj τ.1.1) (fun τ => hobj τ.1.2.1)
      (fun τ => hobj τ.1.2.2) (fun s => hone s.1.1) (fun s => hone s.1.2.1) (fun s => hone s.1.2.2)
      (fun _ => objMap_homSpaceMapOfEq_idHom _ _) (fun _ => objMap_homSpaceMapOfEq_idHom _ _)
      (fun _ => objMap_homSpaceMapOfEq_idHom _ _) hA.1 (hφ _) (hφ _) (hA.2 _) (hA.2 _) (hA'.2 _)
      (hA'.2 _) h.1, ?_, ?_, ?_⟩
  · intro X Y X' Y' XX YY PX PY
    exact isSymmetricTensorFamily_of_objMap_named (Functor.whiskerRight φ (arrowsFunctor 3))
      (q₁ X Y) (q₁ X' Y') (q₁ XX YY)
      (T := Σ p : S.One X Y × S.One X' Y' × S.One XX YY,
        CentralAlg.Product p.1.1 p.2.1.1 PX PY p.2.2.1)
      (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
        S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.Product s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
      (fun τ => hone τ.1.1) (fun τ => hone τ.1.2.1)
      (fun τ => hone τ.1.2.2) (fun s => htwo s.1.1) (fun s => htwo s.1.2.1)
      (fun s => htwo s.1.2.2) a₁ a₁' ((hφ _).curryMap_app _) ((hφ _).curryMap_app _) (h.2.1 PX PY)
  · intro X Y X' Y' XX YY C D C' D' PX PY CC DD PC PD
    exact isSymmetricTensorFamily_of_objMap_named
      (Functor.whiskerRight φ (arrowsFunctor 3 ⋙ arrowsFunctor 2))
      (q₂ X Y C D) (q₂ X' Y' C' D') (q₂ XX YY CC DD)
      (T := Σ p : S.Two C D × S.Two C' D' × S.Two CC DD,
        CenteredBimod.Product p.1.1 p.2.1.1 PC PD p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          BimodCatB.IsProductFunctor τ.2.toExternalProduct τ'.2.toExternalProduct s.1.1.toHom
            s.2.1.1.toHom s.2.2.1.toHom})
      (fun τ => htwo τ.1.1)
      (fun τ => htwo τ.1.2.1) (fun τ => htwo τ.1.2.2) (fun s => hthree s.1.1)
      (fun s => hthree s.1.2.1) (fun s => hthree s.1.2.2)
      (IsSymmetricMonoidalComplete.compArrowsFunctor a₁)
      (IsSymmetricMonoidalComplete.compArrowsFunctor a₁')
      (((hφ _).curryMap_app _).curryMap_app _)
      (((hφ _).curryMap_app _).curryMap_app _) (h.2.2.1 PC PD)
  · intro X Y X' Y' XX YY C D C' D' PX PY CC DD PC PD M N M' N' Q R E E'
    exact isSymmetricTensorFamily_of_objMap_named
      (Functor.whiskerRight φ (arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1))
      (q₃ X Y C D M N) (q₃ X' Y' C' D' M' N') (q₃ XX YY CC DD Q R)
      (T := Σ p : S.Three M N × S.Three M' N' × S.Three Q R,
        {e : BimodCatB.ProductComparison E.toExternalProduct E'.toExternalProduct p.1.1.toHom
            p.2.1.1.toHom p.2.2.1.toHom //
          BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct p.1.1.toHom
            p.2.1.1.toHom p.2.2.1.toHom e})
      (S := fun τ τ' => {s : (τ.1.1.1 ⟶ τ'.1.1.1) × (τ.1.2.1.1 ⟶ τ'.1.2.1.1) ×
        (τ.1.2.2.1 ⟶ τ'.1.2.2.1) //
          BimodCatB.IsProductTransformation E.toExternalProduct E'.toExternalProduct
            (F := τ.1.1.1.toHom) (F' := τ'.1.1.1.toHom) (G := τ.1.2.1.1.toHom)
            (G' := τ'.1.2.1.1.toHom) (H := τ.1.2.2.1.toHom) (H' := τ'.1.2.2.1.toHom)
            τ.2.1 τ'.2.1 s.1 s.2.1 s.2.2})
      (fun τ => hthree τ.1.1)
      (fun τ => hthree τ.1.2.1) (fun τ => hthree τ.1.2.2) (fun s => hfour s.1.1)
      (fun s => hfour s.1.2.1) (fun s => hfour s.1.2.2)
      (IsSymmetricMonoidalComplete.compArrowsFunctor
        (IsSymmetricMonoidalComplete.compArrowsFunctor a₁))
      (IsSymmetricMonoidalComplete.compArrowsFunctor
        (IsSymmetricMonoidalComplete.compArrowsFunctor a₁'))
      ((((hφ _).curryMap_app _).curryMap_app _).curryMap_app _)
      ((((hφ _).curryMap_app _).curryMap_app _).curryMap_app _) (h.2.2.2 E E')

end BraidedDualizability.Transport
