import Canon.PrTensor.Presentation.Proofs.Model4.CompB.InducedPlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositePairingPlane
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HCompositePairingHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingIconDiag
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingPlaneHomFaces

/-!
# Morphisms of planes induced on horizontal composites

A diagram of centered bimodule functors and transformations induced on horizontal composites
gives morphisms of the planes on `[2] × [1]` of the composites and icons between them, with the
planes of the three diagrams as faces and identities at the two composites of central algebras.

## Main definitions

* `BraidedDualizability.BrTensModel.hcompositePlaneHomFunctor`: morphisms of the pairings of two
  horizontal composites as morphisms of their planes.

## Main results

* `BraidedDualizability.BrTensModel.exists_hinducedPlaneHom`: the morphisms and icons of planes.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u v w

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction bimoduleCategory

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M M' : PrTensor.CenteredBimod C₁ D₁}
  {N N' : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q Q' : PrTensor.CenteredBimod CC DD}

section Functor

variable (c : PrTensor.CenteredBimod.HComposite M N cC cD Q)
  (c' : PrTensor.CenteredBimod.HComposite M' N' cC cD Q')

/-- Morphisms of the pairings of two horizontal composites as morphisms of their planes. -/
def hcompositePlaneHomFunctor :
    CentredPairing.Hom (hcompositePairing c) (hcompositePairing c') ⥤
      PlaneHom (hcompositePairingPlane c) (hcompositePairingPlane c') :=
  CentredPairing.Hom.toPlaneHomFunctor (A₁ := TensorCat.code (tens A₁.toTensCat))
    (A₂ := TensorCat.code (tens A₂.toTensCat)) (A₃ := TensorCat.code (tens A₃.toTensCat))

end Functor

variable {c : PrTensor.CenteredBimod.HComposite M N cC cD Q}
  {c' : PrTensor.CenteredBimod.HComposite M' N' cC cD Q'}

/-- Equal morphisms of planes have equal rows. -/
private theorem heq_row {P Q : Type} [Preorder P] [Preorder Q] {A A' B B' : Plane k P Q}
    (hA : A = A') (hB : B = B') {F : PlaneHom A B} {G : PlaneHom A' B'} (h : HEq F G) (p q : Q)
    (g : p ≤ q) : HEq (F.row p q g) (G.row p q g) := by
  subst hA hB; cases h; rfl

section Diagram

variable {J : Type w} [Category.{v} J] {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
  {Φ₃ : J ⥤ (Q ⟶ Q')} (h : PrTensor.CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃)

/-- The morphism of planes of an induced diagram is the identity at the source. -/
theorem hinducedPlaneHom_source (j : J) :
    HEq (((hcompositePlaneHomFunctor c c').obj ((hinducedPairingFunctor h).obj j)).restrict
        OrderHom.id (SimplexCategory.δ (1 : Fin 2)).toOrderHom)
      (PlaneHom.id (compositePairingPlane cC)) := by
  refine HEq.trans ?_
    (heq_of_eq (CentredPairing.Hom.toPlaneHom_id (compositePairing cC)))
  refine PlaneHom.heq_of_heq (hcompositePairingPlane_source c) (hcompositePairingPlane_source c')
    (fun p q g ↦ ?_) (fun {p q r} g g' {a b} e X Y X' Y' hX hY ↦ ?_) fun p {a b} e ↦ ?_
  · fin_cases p; fin_cases q
    refine CollageHom.heq_of_heq
      (congrArg (fun B ↦ Plane.row B 0 0 g) (hcompositePairingPlane_source c))
      (congrArg (fun B ↦ Plane.row B 0 0 g) (hcompositePairingPlane_source c'))
      (fun a b e ↦ ?_) (fun {a b l} e e' X Y X' Y' hX hY ↦ ?_) fun a ↦ ?_
    · fin_cases a <;> fin_cases b <;> first | exact absurd e (by decide) | exact HEq.rfl
    · induction a, b, l, e, e' using Collage.forall_monotone_three <;>
        (cases hX; cases hY; exact HEq.rfl)
    · fin_cases a <;> exact HEq.rfl
  · fin_cases p; fin_cases q; fin_cases r
    fin_cases a <;> fin_cases b <;> (try exact absurd e (by decide)) <;>
      (cases hX; cases hY; exact HEq.rfl)
  · fin_cases p
    fin_cases a <;> fin_cases b <;> first | exact absurd e (by decide) | exact HEq.rfl

/-- The morphism of planes of an induced diagram is the identity at the target. -/
theorem hinducedPlaneHom_target (j : J) :
    HEq (((hcompositePlaneHomFunctor c c').obj ((hinducedPairingFunctor h).obj j)).restrict
        OrderHom.id (SimplexCategory.δ (0 : Fin 2)).toOrderHom)
      (PlaneHom.id (compositePairingPlane cD)) := by
  refine HEq.trans ?_
    (heq_of_eq (CentredPairing.Hom.toPlaneHom_id (compositePairing cD)))
  refine PlaneHom.heq_of_heq (hcompositePairingPlane_target c) (hcompositePairingPlane_target c')
    (fun p q g ↦ ?_) (fun {p q r} g g' {a b} e X Y X' Y' hX hY ↦ ?_) fun p {a b} e ↦ ?_
  · fin_cases p; fin_cases q
    refine CollageHom.heq_of_heq
      (congrArg (fun B ↦ Plane.row B 0 0 g) (hcompositePairingPlane_target c))
      (congrArg (fun B ↦ Plane.row B 0 0 g) (hcompositePairingPlane_target c'))
      (fun a b e ↦ ?_) (fun {a b l} e e' X Y X' Y' hX hY ↦ ?_) fun a ↦ ?_
    · fin_cases a <;> fin_cases b <;> first | exact absurd e (by decide) | exact HEq.rfl
    · induction a, b, l, e, e' using Collage.forall_monotone_three <;>
        (cases hX; cases hY; exact HEq.rfl)
    · fin_cases a <;> exact HEq.rfl
  · fin_cases p; fin_cases q; fin_cases r
    fin_cases a <;> fin_cases b <;> (try exact absurd e (by decide)) <;>
      (cases hX; cases hY; exact HEq.rfl)
  · fin_cases p
    fin_cases a <;> fin_cases b <;> first | exact absurd e (by decide) | exact HEq.rfl

/-- An icon of an induced diagram is the identity at the source. -/
theorem hinducedPlaneIcon_source {i j : J} (s : i ⟶ j) :
    HEq ((PlaneHom.restrictFunctor OrderHom.id (SimplexCategory.δ (1 : Fin 2)).toOrderHom).map
        ((hcompositePlaneHomFunctor c c').map ((hinducedPairingFunctor h).map s)))
      (𝟙 (PlaneHom.id (compositePairingPlane cC))) := by
  refine PlaneHom.icon_heq_of_heq (hcompositePairingPlane_source c)
    (hcompositePairingPlane_source c') (hinducedPlaneHom_source h i)
    (hinducedPlaneHom_source h j) fun p q g ↦ ?_
  fin_cases p; fin_cases q
  refine CollageHom.icon_heq_of_heq
    (congrArg (fun B ↦ Plane.row B 0 0 g) (hcompositePairingPlane_source c))
    (congrArg (fun B ↦ Plane.row B 0 0 g) (hcompositePairingPlane_source c')) ?_ ?_ fun a b e ↦ ?_
  · exact heq_row (hcompositePairingPlane_source c) (hcompositePairingPlane_source c')
      (hinducedPlaneHom_source h i) 0 0 g
  · exact heq_row (hcompositePairingPlane_source c) (hcompositePairingPlane_source c')
      (hinducedPlaneHom_source h j) 0 0 g
  · fin_cases a <;> fin_cases b <;> first | exact absurd e (by decide) | exact HEq.rfl

/-- An icon of an induced diagram is the identity at the target. -/
theorem hinducedPlaneIcon_target {i j : J} (s : i ⟶ j) :
    HEq ((PlaneHom.restrictFunctor OrderHom.id (SimplexCategory.δ (0 : Fin 2)).toOrderHom).map
        ((hcompositePlaneHomFunctor c c').map ((hinducedPairingFunctor h).map s)))
      (𝟙 (PlaneHom.id (compositePairingPlane cD))) := by
  refine PlaneHom.icon_heq_of_heq (hcompositePairingPlane_target c)
    (hcompositePairingPlane_target c') (hinducedPlaneHom_target h i)
    (hinducedPlaneHom_target h j) fun p q g ↦ ?_
  fin_cases p; fin_cases q
  refine CollageHom.icon_heq_of_heq
    (congrArg (fun B ↦ Plane.row B 0 0 g) (hcompositePairingPlane_target c))
    (congrArg (fun B ↦ Plane.row B 0 0 g) (hcompositePairingPlane_target c')) ?_ ?_ fun a b e ↦ ?_
  · exact heq_row (hcompositePairingPlane_target c) (hcompositePairingPlane_target c')
      (hinducedPlaneHom_target h i) 0 0 g
  · exact heq_row (hcompositePairingPlane_target c) (hcompositePairingPlane_target c')
      (hinducedPlaneHom_target h j) 0 0 g
  · fin_cases a <;> fin_cases b <;> first | exact absurd e (by decide) | exact HEq.rfl

include h in
/-- An induced diagram gives morphisms of the planes of the horizontal composites, one for each
index, with the three functors as faces and identities at the two composites of central algebras,
and for each arrow an icon, invertible on degenerate boxes, with the three transformations as
faces and identities at the two ends. -/
theorem exists_hinducedPlaneHom :
    ∃ L : J → PlaneHom (hcompositePairingPlane c) (hcompositePairingPlane c'),
      (∀ j, HEq ((L j).restrict (SimplexCategory.δ (2 : Fin 3)).toOrderHom OrderHom.id)
            ((centeredPlaneHomFunctor M M').obj (Φ₁.obj j)) ∧
          HEq ((L j).restrict (SimplexCategory.δ (0 : Fin 3)).toOrderHom OrderHom.id)
            ((centeredPlaneHomFunctor N N').obj (Φ₂.obj j)) ∧
          HEq ((L j).restrict (SimplexCategory.δ (1 : Fin 3)).toOrderHom OrderHom.id)
            ((centeredPlaneHomFunctor Q Q').obj (Φ₃.obj j)) ∧
          HEq ((L j).restrict OrderHom.id (SimplexCategory.δ (1 : Fin 2)).toOrderHom)
            (PlaneHom.id (compositePairingPlane cC)) ∧
          HEq ((L j).restrict OrderHom.id (SimplexCategory.δ (0 : Fin 2)).toOrderHom)
            (PlaneHom.id (compositePairingPlane cD))) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ v : L i ⟶ L j, PlaneHom.IsIsoDiag v ∧
        HEq ((PlaneHom.restrictFunctor (SimplexCategory.δ (2 : Fin 3)).toOrderHom
            OrderHom.id).map v) ((centeredPlaneHomFunctor M M').map (Φ₁.map s)) ∧
        HEq ((PlaneHom.restrictFunctor (SimplexCategory.δ (0 : Fin 3)).toOrderHom
            OrderHom.id).map v) ((centeredPlaneHomFunctor N N').map (Φ₂.map s)) ∧
        HEq ((PlaneHom.restrictFunctor (SimplexCategory.δ (1 : Fin 3)).toOrderHom
            OrderHom.id).map v) ((centeredPlaneHomFunctor Q Q').map (Φ₃.map s)) ∧
        HEq ((PlaneHom.restrictFunctor OrderHom.id
            (SimplexCategory.δ (1 : Fin 2)).toOrderHom).map v)
          (𝟙 (PlaneHom.id (compositePairingPlane cC))) ∧
        HEq ((PlaneHom.restrictFunctor OrderHom.id
            (SimplexCategory.δ (0 : Fin 2)).toOrderHom).map v)
          (𝟙 (PlaneHom.id (compositePairingPlane cD))) := by
  let P := hinducedPairingFunctor h
  refine ⟨fun j ↦ (hcompositePlaneHomFunctor c c').obj (P.obj j),
    fun j ↦ ⟨(P.obj j).toPlaneHom_first, (P.obj j).toPlaneHom_second,
      (P.obj j).toPlaneHom_composed, hinducedPlaneHom_source h j, hinducedPlaneHom_target h j⟩,
    fun {i j} s ↦
    ⟨(hcompositePlaneHomFunctor c c').map (P.map s),
      CentredPairing.Hom.isIsoDiag_toPlaneHomFunctor (P.map s) ?_ ?_ ?_,
      CentredPairing.Hom.toPlaneHomFunctor_map_first (P.map s),
      CentredPairing.Hom.toPlaneHomFunctor_map_second (P.map s),
      CentredPairing.Hom.toPlaneHomFunctor_map_composed (P.map s),
      hinducedPlaneIcon_source h s, hinducedPlaneIcon_target h s⟩⟩
  iterate 3 exact fun p X ↦ by fin_cases p <;> exact inferInstanceAs (IsIso (𝟙 _))

end Diagram

end BraidedDualizability.BrTensModel

end
