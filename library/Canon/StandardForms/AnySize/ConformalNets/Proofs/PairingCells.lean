import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.Classes
import Canon.CobordismLurie.DualizablePart.Proofs.Bicat.NamedPairing
import Canon.StandardForms.AnySize.ConformalNets.Proofs.AdjointsAmong
import Canon.StandardForms.AnySize.ConformalNets.Proofs.FirstDirection
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.ExactPairing

/-!
# Dualities as adjunctions of the bar construction

In a symmetric monoidal complete n-fold Segal space of any universe, `n ≥ 1`, an exact pairing of
the homotopy category gives an adjunction cell of the bar construction. Its unit and counit lie in
the components of the coevaluation and the evaluation.

## Main definitions

* `StandardForms.AnySize.morClass`: the component of a morphism of the homotopy category.

## Main results

* `StandardForms.AnySize.arrClass_eq_morClass`: the component of the class of an arrow.
* `StandardForms.AnySize.exists_cells_of_exactPairing`: the adjunction cell.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open CobordismLurie.DualizablePart hiding raise HasAdjointsAmong isFullyDualizable_of_adjointsAmong
open FusionFieldTheory
open FusionFieldTheory.Dualizable (arrowClass arrowClass_homMk arrowClass_comp_left
  arrowClass_comp_right)

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ}

/-- A morphism of indices of the value at `⟨1⟩`, with the entry `⦋1⦌` put in front. -/
def barOperator {K : Fin (n + 1) → SimplexCategory}
    (ν : (fun j : Fin (n + 1) => (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋1⦌) j.succ) ⟶ K) :
    (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋1⦌) ⟶ (Canon.MultiSimplex.cons (n + 1)).obj (⦋1⦌, K) :=
  Fin.cases (𝟙 _) ν

/-- A restriction of the value at `⟨1⟩` is one of the bar construction. -/
theorem deloopingSpace_map_barOperator (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
    {K : Fin (n + 1) → SimplexCategory}
    (ν : (fun j : Fin (n + 1) => (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋1⦌) j.succ) ⟶ K)
    (z : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    (((deloopingSpace A).map (barOperator ν).op).app (op ⦋0⦌) z :
        ((deloopingSpace A).obj (op ((cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋1⦌)))) _⦋0⦌) =
      ((A.obj (1 : ℕ)).map ν.op).app (op ⦋0⦌) z :=
  have h : A.map (SegalGamma.ofSimplex.map (𝟙 (op ⦋1⦌))) = 𝟙 (A.obj (1 : ℕ)) :=
    (congrArg A.map (SegalGamma.ofSimplex.map_id _)).trans (A.map_id _)
  congrArg (fun s : A.obj (1 : ℕ) ⟶ A.obj (1 : ℕ) =>
    ((A.obj (1 : ℕ)).map ν.op).app (op ⦋0⦌) ((s.app (op K)).app (op ⦋0⦌) z)) h

section Component

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (hA : IsSymmetricMonoidalComplete A)

/-- The component, among the 2-morphisms of the bar construction, of a morphism of the value at
`⟨1⟩`. -/
def morClass {p q : hoCat (A.obj (1 : ℕ))} (φ : p ⟶ q) :
    SSet.π₀ ((((deloopingSpace A).cells (1 + 1)) _⦋1⦌) _⦋0⦌) :=
  let c : SSet.π₀ ((A.obj (1 : ℕ)).zeroSlice _⦋1⦌) :=
    arrowClass (hA.2 (1 : ℕ)) (x := p.as) (y := q.as) φ
  raise (SSet.mapπ₀ (((eqToHom (barSpace_line A)).app (op ⦋1⦌)).app (op ⦋1⦌)) c)

/-- An isomorphism before keeps the component. -/
theorem morClass_comp_left {p q r : hoCat (A.obj (1 : ℕ))} (i : p ⟶ q) [IsIso i] (φ : q ⟶ r) :
    morClass hA (i ≫ φ) = morClass hA φ :=
  congrArg (fun c : SSet.π₀ ((A.obj (1 : ℕ)).zeroSlice _⦋1⦌) => raise (SSet.mapπ₀ _ c))
    (@arrowClass_comp_left _ _ (hA.2 (1 : ℕ)) p.as q.as r.as i ‹_› φ)

/-- An isomorphism after keeps the component. -/
theorem morClass_comp_right {p q r : hoCat (A.obj (1 : ℕ))} (φ : p ⟶ q) (j : q ⟶ r) [IsIso j] :
    morClass hA (φ ≫ j) = morClass hA φ :=
  congrArg (fun c : SSet.π₀ ((A.obj (1 : ℕ)).zeroSlice _⦋1⦌) => raise (SSet.mapπ₀ _ c))
    (@arrowClass_comp_right _ _ (hA.2 (1 : ℕ)) p.as q.as r.as φ j ‹_›)

/-- Isomorphic morphisms have one component. -/
theorem morClass_eq_of_arrowIso {p q p' q' : hoCat (A.obj (1 : ℕ))} {φ : p ⟶ q} {ψ : p' ⟶ q'}
    (i : Arrow.mk φ ≅ Arrow.mk ψ) : morClass hA φ = morClass hA ψ :=
  (morClass_comp_right hA φ i.hom.right).symm.trans
    ((congrArg (morClass hA) (Arrow.w i.hom).symm).trans (morClass_comp_left hA i.hom.left ψ))

end Component

/-- The class of an arrow is the component of its morphism. -/
theorem arrClass_eq_morClass {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 2)}
    (hA : IsSymmetricMonoidalComplete A) {x y : (A.obj (1 : ℕ)).Obj}
    (a : ((A.obj (1 : ℕ)).homSpace x y).Obj) :
    arrClass (hA.2 (1 : ℕ)) (deloopingCells A one_pos) a = morClass hA (hoCat.homMk a) := by
  let X := A.obj (1 : ℕ)
  let D := deloopingSpace A
  let e := eqToHom (Functor.congr_obj (barIndex_eq_lineIndex (n + 1)) (⦋1⦌, ⦋1⦌))
  let z : (X.obj (op ((consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1))))) _⦋0⦌ :=
    objMap (TensorCat.TCPresentation.homSpaceArrow X x y) a
  refine (arrClass_eq _ _ a).trans ?_
  refine (congrArg SSet.π₀.mk (deloopingCells_app_map A one_pos ⦋1⦌ ⦋0⦌ _ _)).trans ?_
  unfold morClass
  refine Eq.trans ?_ ((congrArg (fun c => raise (SSet.mapπ₀ _ c)) (arrowClass_homMk _ a)).trans
    ((congrArg raise (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _))).symm
  refine congrArg SSet.π₀.mk ?_
  rw [eqToHom_barSpace_line_app_app]
  refine Eq.trans ?_ (congrArg ((D.map _).app (op ⦋0⦌)) (deloopingSpace_map_barOperator A e z))
  refine Eq.trans ?_ (map_map_app_point D (barOperator e)
    (eqToHom (Functor.congr_obj (sectR_one_eq_sectL_succ 1 (n + 3)) ⦋1⦌).symm) z).symm
  let z' : (D.obj (op ((Canon.MultiSimplex.cons (n + 2)).obj
    (⦋1⦌, (consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1)))))) _⦋0⦌ := z
  refine congrArg (fun v => (D.map (Quiver.Hom.op v)).app (op ⦋0⦌) z') ?_
  funext i
  refine Eq.trans ?_ (congrArg (· ≫ barOperator e i)
    (CategoryTheory.Functor.eqToHom_proj _ i)).symm
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      have h : e 0 = 𝟙 (⦋1⦌ : SimplexCategory) := CategoryTheory.Functor.eqToHom_proj _ 0
      exact (congrArg (fun u : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ => 𝟙 _ ≫ u) h).symm
    | succ i => exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (hA : IsSymmetricMonoidalComplete A)

/-- The component of the arrow of a morphism of the first direction, among the 2-morphisms of the
bar construction, is that of its morphism. -/
theorem raise_barClass {p q : gammaLevel (hoDiagram (A ⋙ lineFunctor n)) 1} (f : p ⟶ q) :
    raise (SSet.mapπ₀ (((lineCells A).app (op ⦋1⦌)).app (op ⦋1⦌))
        (barClass (isSymmetricMonoidalComplete_line hA) f)) =
      morClass hA ((fromLine (A.obj (1 : ℕ))).map f) := by
  have h : (barSpaceIso (A ⋙ lineFunctor n)).inv ≫ lineCells A = eqToHom (barSpace_line A) :=
    Iso.inv_hom_id_assoc _ _
  refine congrArg raise ((SSet.mapπ₀_comp_apply _ _ _).symm.trans ?_)
  refine (congrArg (fun k : barSpace (A ⋙ lineFunctor n) ⟶ (deloopingSpace A).cells 1 =>
    SSet.mapπ₀ ((k.app (op ⦋1⦌)).app (op ⦋1⦌)) _) h).trans (congrArg (SSet.mapπ₀ _) ?_)
  exact (edgeClass_levelArrow (isSymmetricMonoidalComplete_line hA) f).trans
    (arrowClass_fromLine (hA.2 (1 : ℕ)) f).symm

/-- The point of an object of the first direction. -/
theorem mapPoint_lineCells (x : (A.obj (1 : ℕ)).Obj) :
    mapPoint (lineCells A) (deloopingArrow (A ⋙ lineFunctor n) ((A.obj (1 : ℕ)).objZero x)) =
      deloopingArrow A x := by
  refine (congrArg (mapPoint (eqToHom (barSpace_line A)))
    ((barSpaceIso_deloopingArrow (A ⋙ lineFunctor n) ((A.obj (1 : ℕ)).objZero x)).trans
      (ofSimplicial_objZero _ _))).trans ?_
  refine (congrArg (fun f => f.app (op ⦋0⦌) ((A.obj (1 : ℕ)).objZero x))
    (eqToHom_barSpace_line_app_app A (op ⦋1⦌) (op ⦋0⦌))).trans ?_
  have h : (A.obj (1 : ℕ)).map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫
      (A.obj (1 : ℕ)).map (eqToHom (Functor.congr_obj (barIndex_eq_lineIndex n) (⦋1⦌, ⦋0⦌))).op =
        (A.obj (1 : ℕ)).map
          (toZero fun j : Fin (n + 1) => (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) j.succ).op :=
    ((A.obj (1 : ℕ)).map_comp _ _).symm.trans
      (congrArg (fun t => (A.obj (1 : ℕ)).map t) (congrArg Quiver.Hom.op (hom_zeroIndex_ext _ _)))
  exact congrArg (fun t => t.app (op ⦋0⦌) x) h

/-- **A duality gives an adjunction cell of the bar construction**, whose unit and counit have the
components of the coevaluation and the evaluation. -/
theorem exists_cells_of_exactPairing {x y : (A.obj (1 : ℕ)).Obj}
    (p : letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
        (segalDiagram_hoDiagram hA).monoidalCategory
      ExactPairing (hoCat.mk x) (hoCat.mk y)) :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
      (segalDiagram_hoDiagram hA).monoidalCategory
    ∃ (ω : levelPoint ((deloopingSpace A).cells 1) 4)
      (η ε : HoArrow (((deloopingSpace A).cells 1) _⦋1⦌)),
      UnitCounitCellOf ((deloopingSpace A).cells 1) ω η ε ∧
        SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 1) ω 1 2) =
          SSet.π₀.mk (deloopingArrow A x) ∧
        SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 1) ω 2 3) =
          SSet.π₀.mk (deloopingArrow A y) ∧
        raise η.edgeClass = morClass hA p.coevaluation' ∧
        raise ε.edgeClass = morClass hA p.evaluation' := by
  let hP := segalDiagram_hoDiagram hA
  let hL := isSymmetricMonoidalComplete_line hA
  let hQ := CobordismLow.DualLink.segalDiagram_hoDiagram hL.1
  let _ : MonoidalCategory (gammaLevel (hoDiagram (A ⋙ lineFunctor n)) 1) := hQ.monoidalCategory
  let _ : SymmetricCategory (gammaLevel (hoDiagram (A ⋙ lineFunctor n)) 1) := hQ.symmetricCategory
  let _ : MonoidalCategory (gammaLevel (hoDiagram A) 1) := hP.monoidalCategory
  let _ : SymmetricCategory (gammaLevel (hoDiagram A) 1) := hP.symmetricCategory
  let Φ := SegalDiagram.levelFunctor (lineDiagramMap A) 1
  obtain ⟨b⟩ := SegalDiagram.nonempty_braided_map (lineDiagramMap A) hQ hP
  let _ := b.toMonoidal
  have : Φ.Full := full_fromLine (hA.2 (1 : ℕ))
  have : Φ.Faithful := faithful_fromLine (hA.2 (1 : ℕ))
  let L (z : (A.obj (1 : ℕ)).Obj) : gammaLevel (hoDiagram (A ⋙ lineFunctor n)) 1 :=
    hoCat.mk ((A.obj (1 : ℕ)).objZero z)
  let e (z : (A.obj (1 : ℕ)).Obj) : Φ.obj (L z) ≅ hoCat.mk z :=
    eqToIso (congrArg hoCat.mk (objectOf_objZero z))
  obtain ⟨q, hq, hq'⟩ := FieldTheoryResults.exists_exactPairing_preimage (D := gammaLevel (hoDiagram A) 1) Φ
    (morClass hA) (morClass_comp_left hA) (morClass_comp_right hA) (e x) (e y) p
  obtain ⟨ω, η, ε, hω, h₁, h₂, hη, hε⟩ := exists_unitCounitCellOf_of_exactPairing hL q
  refine ⟨_, _, _, hω.map (lineCells A),
    (Bridge.π₀_mk_edgeOf_map _ ω 1 2).trans ?_,
    (Bridge.π₀_mk_edgeOf_map _ ω 2 3).trans ?_, ?_, ?_⟩
  · exact (congrArg (SSet.mapπ₀ _) h₁).trans ((SSet.mapπ₀_mk _ _).trans
      (congrArg SSet.π₀.mk (mapPoint_lineCells x)))
  · exact (congrArg (SSet.mapπ₀ _) h₂).trans ((SSet.mapπ₀_mk _ _).trans
      (congrArg SSet.π₀.mk (mapPoint_lineCells y)))
  · rw [FusionFieldTheory.edgeClass_map, hη, raise_barClass hA]
    exact hq
  · rw [FusionFieldTheory.edgeClass_map, hε, raise_barClass hA]
    exact hq'

end StandardForms.AnySize
