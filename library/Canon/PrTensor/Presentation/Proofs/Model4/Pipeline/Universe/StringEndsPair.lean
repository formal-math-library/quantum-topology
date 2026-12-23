import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CoreProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.EndsPair
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringEndsLift

/-!
# Equivalences of pairs of vertices lift in a fibrant replacement

In a fibrant diagram receiving a levelwise weak equivalence from the spaces of strings, over one
point every pair of edges in the direction of lengths of strings starting at the two vertices of an
edge of the first direction lifts to an equivalence starting at that edge.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Universe.TensorMoritaDiagram

open Canon

open MultiSimplicialSpace

variable {P : TensorMoritaDiagram.{w}} {X : GammaSpace.{w} 3} {η : P.stringSpace ⟶ X}

/-- The index of the vertices of edges over one point, with chains of length zero. -/
abbrev endsPairIndex : (MultiSimplex 2)ᵒᵖ := op ![⦋0⦌, ⦋0⦌]

variable (P) in
/-- The category of pairs of strings of a given length on the vertices. -/
abbrev vertexStrings (b : ℕ) : Cat.{w, w} := Cat.of (∀ _ : Fin 2, (P.cat 1 0 b : Type w))

variable (P) in
/-- The starts of a pair of strings. -/
abbrev pairStarts : vertexStrings P 1 ⥤ vertexStrings P 0 :=
  Functor.pi' fun i ↦ Pi.eval (fun _ : Fin 2 ↦ (P.cat 1 0 1 : Type w)) i ⋙
    P.restrB 1 0 (SimplexCategory.δ (1 : Fin 2))

variable (P) in
/-- The pair of vertices of an edge. -/
abbrev edgeVertices (b : ℕ) : P.cat 1 1 b ⥤ vertexStrings P b :=
  Functor.pi' fun i ↦ P.restrA 1 (SimplexCategory.δ i) b

variable (η) in
/-- The comparison of pairs of strings on the vertices with pairs of vertices. -/
noncomputable def pairUnit (l : ℕ) :
    coreNerve.{w}.obj (vertexStrings P l, op ⦋0⦌) ⟶
      (GammaSpace.vertexPairs X (SegalGamma.mk 1) endsPairIndex).obj (op ⦋l⦌) :=
  ((IsPullback.of_hasPullback
    (SimplicialSpace.isTerminalPoint.from (laterLine 0 endsPairIndex.unop
      (X.levels.obj (SegalGamma.mk 1)) ⦋0⦌))
    (SimplicialSpace.isTerminalPoint.from (laterLine 0 endsPairIndex.unop
      (X.levels.obj (SegalGamma.mk 1)) ⦋0⦌))).map
        ((evaluation SimplexCategoryᵒᵖ SSet.{w}).obj (op ⦋l⦌))).lift
    (coreNerve.{w}.map (X := (vertexStrings P l, op ⦋0⦌)) (Y := (P.cat 1 0 l, op ⦋0⦌))
      ((Pi.eval (fun _ : Fin 2 ↦ (P.cat 1 0 l : Type w)) 1).toCatHom, 𝟙 _) ≫
        P.columnUnit ⦋0⦌ η 1 0 l)
    (coreNerve.{w}.map (X := (vertexStrings P l, op ⦋0⦌)) (Y := (P.cat 1 0 l, op ⦋0⦌))
      ((Pi.eval (fun _ : Fin 2 ↦ (P.cat 1 0 l : Type w)) 0).toCatHom, 𝟙 _) ≫
        P.columnUnit ⦋0⦌ η 1 0 l)
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The first component of the comparison of pairs. -/
theorem pairUnit_fst (l : ℕ) :
    pairUnit η l ≫ (pullback.fst _ _ : GammaSpace.vertexPairs X _ endsPairIndex ⟶ _).app _ =
      coreNerve.{w}.map (X := (vertexStrings P l, op ⦋0⦌)) (Y := (P.cat 1 0 l, op ⦋0⦌))
        ((Pi.eval (fun _ : Fin 2 ↦ (P.cat 1 0 l : Type w)) 1).toCatHom, 𝟙 _) ≫
          P.columnUnit ⦋0⦌ η 1 0 l :=
  IsPullback.lift_fst _ _ _ _

/-- The second component of the comparison of pairs. -/
theorem pairUnit_snd (l : ℕ) :
    pairUnit η l ≫ (pullback.snd _ _ : GammaSpace.vertexPairs X _ endsPairIndex ⟶ _).app _ =
      coreNerve.{w}.map (X := (vertexStrings P l, op ⦋0⦌)) (Y := (P.cat 1 0 l, op ⦋0⦌))
        ((Pi.eval (fun _ : Fin 2 ↦ (P.cat 1 0 l : Type w)) 0).toCatHom, 𝟙 _) ≫
          P.columnUnit ⦋0⦌ η 1 0 l :=
  IsPullback.lift_snd _ _ _ _

/-- Pairs of strings are weakly equivalent to pairs of vertices. -/
theorem isWeakEquivalence_pairUnit (hη : IsLevelwiseWeakEquivalence η) (l : ℕ) :
    IsWeakEquivalence (pairUnit η l) := by
  let A := fun _ : Fin 2 ↦ P.cat 1 0 l
  let L := (laterLine 0 endsPairIndex.unop (X.levels.obj (SegalGamma.mk 1)) ⦋0⦌).obj (op ⦋l⦌)
  let u : ∀ _ : Fin 2, coreNerve.{w}.obj
      (P.cat 1 0 l, op ⦋0⦌) ⟶ L := fun _ ↦ P.columnUnit ⦋0⦌ η 1 0 l
  let sq := (IsPullback.of_hasPullback
    (SimplicialSpace.isTerminalPoint.from (laterLine 0 endsPairIndex.unop
      (X.levels.obj (SegalGamma.mk 1)) ⦋0⦌))
    (SimplicialSpace.isTerminalPoint.from (laterLine 0 endsPairIndex.unop
      (X.levels.obj (SegalGamma.mk 1)) ⦋0⦌))).map
        ((evaluation SimplexCategoryᵒᵖ SSet.{w}).obj (op ⦋l⦌))
  let e : (∏ᶜ fun _ : Fin 2 ↦ L) ⟶
      (GammaSpace.vertexPairs X (SegalGamma.mk 1) endsPairIndex).obj (op ⦋l⦌) :=
    sq.lift (Pi.π (fun _ : Fin 2 ↦ L) 1) (Pi.π (fun _ : Fin 2 ↦ L) 0)
      (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  have e₁ := sq.lift_fst (Pi.π (fun _ : Fin 2 ↦ L) 1) (Pi.π (fun _ : Fin 2 ↦ L) 0)
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  have e₂ := sq.lift_snd (Pi.π (fun _ : Fin 2 ↦ L) 1) (Pi.π (fun _ : Fin 2 ↦ L) 0)
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  have he : IsIso e := by
    refine ⟨Pi.lift fun i ↦ if i = 1 then (pullback.fst _ _ :
      GammaSpace.vertexPairs X _ endsPairIndex ⟶ _).app _ else (pullback.snd _ _ :
      GammaSpace.vertexPairs X _ endsPairIndex ⟶ _).app _, Pi.hom_ext _ _ fun i ↦ ?_,
      sq.hom_ext ?_ ?_⟩
    · rw [Category.assoc, Pi.lift_π, Category.id_comp]
      fin_cases i
      exacts [e₂, e₁]
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans
        ((Pi.lift_π _ _).trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂).trans
        ((Pi.lift_π _ _).trans (Category.id_comp _).symm))
  let q := Pi.lift fun j : Fin 2 ↦ coreNerve.{w}.map (X := (Cat.of (∀ j, A j), op ⦋0⦌))
    (Y := (A j, op ⦋0⦌)) ((Pi.eval (fun j ↦ (A j : Type w)) j).toCatHom, 𝟙 _)
  have hfac : pairUnit η l = q ≫ Limits.Pi.map u ≫ e := by
    refine sq.hom_ext ((pairUnit_fst l).trans ?_) ((pairUnit_snd l).trans ?_)
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        ((congrArg (q ≫ ·) (Category.assoc _ _ _)).trans
        (congrArg (q ≫ Limits.Pi.map u ≫ ·) e₁))).symm
      rw [Limits.Pi.map_π, Pi.lift_π_assoc]
      rfl
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        ((congrArg (q ≫ ·) (Category.assoc _ _ _)).trans
        (congrArg (q ≫ Limits.Pi.map u ≫ ·) e₂))).symm
      rw [Limits.Pi.map_π, Pi.lift_π_assoc]
      rfl
  rw [hfac]
  exact (isWeakEquivalence_coreNerve_pi A _).comp
    ((isWeakEquivalence_piMap u fun _ ↦ hη _).comp (IsWeakEquivalence.of_isIso e))

/-- Restriction to an end along the second direction, on strings. -/
theorem map_indexMap_eq_frontEnd (j : Fin 2) (l : ℕ) :
    ((X.directionFamily 1).map (indexMap (𝟙 (SegalGamma.mk 1)) (SimplexCategory.δ j) ⦋0⦌)).app
        (op ⦋l⦌) =
      (laterLineMap 0 endsPairIndex.unop (X.levels.obj (SegalGamma.mk 1))
        (SimplexCategory.δ j)).app (op ⦋l⦌) := by
  rw [GammaSpace.directionFamily_map_app]
  refine congrArg X.map (Prod.ext rfl (congrArg Quiver.Hom.op (funext fun i ↦ ?_)))
  fin_cases i <;> rfl

variable (η) in
/-- Taking starts commutes with the comparison of pairs. -/
theorem pairUnit_start :
    coreNerve.{w}.map (X := (vertexStrings P 1, op ⦋0⦌)) (Y := (vertexStrings P 0, op ⦋0⦌))
        ((pairStarts P).toCatHom, 𝟙 _) ≫ pairUnit η 0 =
      pairUnit η 1 ≫ (GammaSpace.vertexPairs X (SegalGamma.mk 1) endsPairIndex).map
        (SimplexCategory.δ (1 : Fin 2)).op := by
  refine ((IsPullback.of_hasPullback
    (SimplicialSpace.isTerminalPoint.from (laterLine 0 endsPairIndex.unop
      (X.levels.obj (SegalGamma.mk 1)) ⦋0⦌))
    (SimplicialSpace.isTerminalPoint.from (laterLine 0 endsPairIndex.unop
      (X.levels.obj (SegalGamma.mk 1)) ⦋0⦌))).map
        ((evaluation SimplexCategoryᵒᵖ SSet.{w}).obj (op ⦋0⦌))).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pairUnit_fst 0)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (pairUnit η 1 ≫ ·)
      ((pullback.fst _ _ : GammaSpace.vertexPairs X _ endsPairIndex ⟶ _).naturality
        (SimplexCategory.δ (1 : Fin 2)).op))).symm
    refine Eq.trans ?_ ((congrArg (· ≫ _) (pairUnit_fst 1)).symm.trans (Category.assoc _ _ _))
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (P.columnUnit_endMap ⦋0⦌ η 1)).trans
      (Category.assoc _ _ _).symm)
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (coreNerve.{w}.map_comp _ _).symm)).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (coreNerve.{w}.map_comp _ _).symm)).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pairUnit_snd 0)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (pairUnit η 1 ≫ ·)
      ((pullback.snd _ _ : GammaSpace.vertexPairs X _ endsPairIndex ⟶ _).naturality
        (SimplexCategory.δ (1 : Fin 2)).op))).symm
    refine Eq.trans ?_ ((congrArg (· ≫ _) (pairUnit_snd 1)).symm.trans (Category.assoc _ _ _))
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (P.columnUnit_endMap ⦋0⦌ η 1)).trans
      (Category.assoc _ _ _).symm)
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (coreNerve.{w}.map_comp _ _).symm)).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (coreNerve.{w}.map_comp _ _).symm)).symm)

variable (η) in
/-- Restricting to the vertices commutes with the comparisons. -/
theorem pairUnit_edge (l : ℕ) :
    coreNerve.{w}.map (X := (P.cat 1 1 l, op ⦋0⦌)) (Y := (vertexStrings P l, op ⦋0⦌))
        ((edgeVertices P l).toCatHom, 𝟙 _) ≫ pairUnit η l =
      P.columnUnit ⦋0⦌ η 1 1 l ≫
        (GammaSpace.endsPair X (SegalGamma.mk 1) endsPairIndex).app (op ⦋l⦌) := by
  have key : ∀ i : Fin 2, coreNerve.{w}.map (X := (P.cat 1 1 l, op ⦋0⦌)) (Y :=
      (P.cat 1 0 l, op ⦋0⦌))
      ((P.restrA 1 (SimplexCategory.δ i) l).toCatHom, 𝟙 _) ≫ P.columnUnit ⦋0⦌ η 1 0 l =
        P.columnUnit ⦋0⦌ η 1 1 l ≫ (laterLineMap 0 endsPairIndex.unop
          (X.levels.obj (SegalGamma.mk 1)) (SimplexCategory.δ i)).app (op ⦋l⦌) := fun i ↦ by
    rw [← map_indexMap_eq_frontEnd (X := X) i l]
    exact P.columnUnit_natural ⦋0⦌ η (𝟙 (SegalGamma.mk 1)) (SimplexCategory.δ i) l
  refine ((IsPullback.of_hasPullback
    (SimplicialSpace.isTerminalPoint.from (laterLine 0 endsPairIndex.unop
      (X.levels.obj (SegalGamma.mk 1)) ⦋0⦌))
    (SimplicialSpace.isTerminalPoint.from (laterLine 0 endsPairIndex.unop
      (X.levels.obj (SegalGamma.mk 1)) ⦋0⦌))).map
        ((evaluation SimplexCategoryᵒᵖ SSet.{w}).obj (op ⦋l⦌))).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pairUnit_fst l)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (NatTrans.congr_app (pullback.lift_fst _ _ _) (op ⦋l⦌)))).symm
    refine Eq.trans ?_ (key 1)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (coreNerve.{w}.map_comp _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pairUnit_snd l)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (NatTrans.congr_app (pullback.lift_snd _ _ _) (op ⦋l⦌)))).symm
    refine Eq.trans ?_ (key 0)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (coreNerve.{w}.map_comp _ _).symm)

variable (P) in
/-- Taking starts commutes with restricting to the vertices. -/
theorem edgePair_comm :
    coreNerve.{w}.map (X := (P.cat 1 1 1, op ⦋0⦌)) (Y := (vertexStrings P 1, op ⦋0⦌))
        ((edgeVertices P 1).toCatHom, 𝟙 _) ≫
      coreNerve.{w}.map (X := (vertexStrings P 1, op ⦋0⦌)) (Y := (vertexStrings P 0, op ⦋0⦌))
        ((pairStarts P).toCatHom, 𝟙 _) =
    P.endMap (op ⦋0⦌) 1 1 1 ≫ coreNerve.{w}.map (X := (P.cat 1 1 0, op ⦋0⦌))
      (Y := (vertexStrings P 0, op ⦋0⦌)) ((edgeVertices P 0).toCatHom, 𝟙 _) := by
  have e : edgeVertices P 1 ⋙ pairStarts P =
      P.restrB 1 1 (SimplexCategory.δ (1 : Fin 2)) ⋙ edgeVertices P 0 :=
    Functor.pi_ext _ _ fun i ↦
      (P.restrB_restrA (SimplexCategory.δ i) (SimplexCategory.δ (1 : Fin 2))).symm
  exact congrArg (fun G ↦ nerveMap (Functor.mapComposableArrows G 0).core) e

variable (P) in
/-- Strings of length `1` on an edge over pairs of a pair of strings on the vertices and a start on
the edge which agree up to a path. -/
noncomputable abbrev edgePair : coreNerve.{w}.obj (P.cat 1 1 1, op ⦋0⦌) ⟶
    haveI := kanComplex_coreNerve (vertexStrings P 0, op ⦋0⦌)
    homotopyFiberProduct
      (coreNerve.{w}.map (X := (vertexStrings P 1, op ⦋0⦌)) (Y := (vertexStrings P 0, op ⦋0⦌))
        ((pairStarts P).toCatHom, 𝟙 _))
      (coreNerve.{w}.map (X := (P.cat 1 1 0, op ⦋0⦌)) (Y := (vertexStrings P 0, op ⦋0⦌))
        ((edgeVertices P 0).toCatHom, 𝟙 _)) :=
  haveI := kanComplex_coreNerve (vertexStrings P 0, op ⦋0⦌)
  homotopyFiberProduct.lift _ _ P.edgePair_comm

/-- Every pair of strings on the vertices and start on the edge under them come, up to a path,
from an invertible string on the edge. -/
theorem IsSegalDiagram.exists_invertibleString_edgePair (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram)
    (y : SSet.π₀ (haveI := kanComplex_coreNerve (vertexStrings P 0, op ⦋0⦌)
      homotopyFiberProduct
        (coreNerve.{w}.map (X := (vertexStrings P 1, op ⦋0⦌)) (Y := (vertexStrings P 0, op ⦋0⦌))
          ((pairStarts P).toCatHom, 𝟙 _))
        (coreNerve.{w}.map (X := (P.cat 1 1 0, op ⦋0⦌)) (Y := (vertexStrings P 0, op ⦋0⦌))
          ((edgeVertices P 0).toCatHom, 𝟙 _)))) :
    ∃ f : P.cat 1 1 1, IsInvertibleString (P.column (SegalGamma.mk 1) (op ⦋1⦌)) f ∧
      SSet.mapπ₀ P.edgePair (SSet.π₀.mk (stringVertex f (op ⦋0⦌))) = y := by
  have := kanComplex_coreNerve (vertexStrings P 0, op ⦋0⦌)
  have := kanComplex_nerve (Core (ComposableArrows (∀ _ : Fin 2, (P.cat 1 0 0 : Type w)) 0))
  have : Quiver.IsThin (Core (ComposableArrows (∀ _ : Fin 2, (P.cat 1 0 0 : Type w)) 0)) :=
    fun _ _ ↦ ⟨fun s t ↦ Core.hom_ext (NatTrans.ext (funext fun _ ↦ funext fun _ ↦
      (h.isThin 1 0 _ _).allEq _ _))⟩
  let G := pairStarts P
  let G' := edgeVertices P 0
  obtain ⟨r, rfl⟩ := (isWeakEquivalence_coreNervePullback G G' 0).bijective_mapπ₀.2 y
  induction r with
  | mk r =>
    let r₀ : ComposableArrows (Core (ComposableArrows (CategoricalPullback G G') 0)) 0 := r
    let r' : CategoricalPullback G G' := (r₀.obj 0).of.obj 0
    obtain ⟨f, hf, ⟨u⟩, hv⟩ := hs.exists_lift_invertible r'.snd r'.fst fun i ↦
      ⟨(Pi.eval (fun _ : Fin 2 ↦ (P.cat 1 0 0 : Type w)) i).mapIso r'.iso⟩
    let v : (edgeVertices P 1).obj f ≅ r'.fst := Pi.isoMk fun i ↦ (hv i).some
    refine ⟨f, hf, ?_⟩
    let T : P.cat 1 1 1 ⥤ CategoricalPullback G G' :=
      (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback G G' _).obj
        ⟨edgeVertices P 1, P.restrB 1 1 (SimplexCategory.δ (1 : Fin 2)),
          NatIso.ofComponents (fun x ↦ Pi.isoMk fun i ↦ eqToIso (Functor.congr_obj
            (P.restrB_restrA (SimplexCategory.δ i) (SimplexCategory.δ (1 : Fin 2))).symm x))
            fun _ ↦ funext fun _ ↦ (h.isThin 1 0 _ _).allEq _ _⟩
    let w : ComposableArrows (Core (ComposableArrows (P.cat 1 1 1) 0)) 0 :=
      ComposableArrows.mk₀ ⟨(Functor.const _).obj f⟩
    let t : ComposableArrows (Core (ComposableArrows (CategoricalPullback G G') 0)) 0 :=
      w ⋙ (T.mapComposableArrows 0).core
    have ht : SSet.π₀.mk (X := nerve (Core (ComposableArrows (CategoricalPullback G G') 0))) t =
        SSet.π₀.mk r₀ := by
      refine (π₀_mk_eq_iff_nonempty_iso _ _).2 ⟨Core.isoMk (NatIso.ofComponents
        (fun i ↦ CategoricalPullback.mkIso v u (funext fun _ ↦ (h.isThin 1 0 _ _).allEq _ _) ≪≫
          eqToIso (congrArg _ (Subsingleton.elim (α := Fin 1) 0 i)))
        fun {a b} g ↦ by
          obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
          obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
          obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
          exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
            (Category.id_comp _)).trans
            ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
              (Category.comp_id _)).symm)⟩
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (congrArg (SSet.mapπ₀ _) ht))
    refine Eq.trans (congrArg SSet.π₀.mk ?_) (SSet.mapπ₀_mk _ _).symm
    exact homotopyFiberProduct_ext_of_isThin
      (Z := Core (ComposableArrows (∀ _ : Fin 2, (P.cat 1 0 0 : Type w)) 0)) _ _ rfl rfl

variable (hs : P.IsSegalDiagram) (h : P.IsStringDiagram) (hX : IsInjectivelyFibrant X)
  (hη : IsLevelwiseWeakEquivalence η)

include hs h hX hη in
/-- Over one point pairs of edges starting at the vertices of an edge lift to equivalences starting
at it. -/
theorem hasLiftingProperty_invertibleArrowsOver_endsPair :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{w}).Subcomplex).ι
      (SSet.invertibleArrowsOver (SimplicialSpace.levelVerticesMap
        (GammaSpace.endsPair X (SegalGamma.mk 1) endsPairIndex))) := by
  have hd := GammaSpace.isDiscretelyFibrant_vertexPairs (SegalGamma.mk 1) endsPairIndex hX
  have hs₀ := GammaSpace.isSegalSpace_vertexPairs (SegalGamma.mk 1) endsPairIndex hX
    (isSegalSpace_cell h hX hη 1 0 ⦋0⦌)
  have : SSet.KanComplex
      ((GammaSpace.vertexPairs X (SegalGamma.mk 1) endsPairIndex).obj (op ⦋0⦌)) := hs₀.isKan _
  have := kanComplex_cell hX 1 1 ⦋0⦌ 0
  have := kanComplex_coreNerve (vertexStrings P 0, op ⦋0⦌)
  have := kanComplex_coreNerve (vertexStrings P 1, op ⦋0⦌)
  have := kanComplex_coreNerve (P.cat 1 1 0, op ⦋0⦌)
  have := hs₀.isKan (op ⦋1⦌)
  refine hasLiftingProperty_invertibleArrowsOver_of_π₀
    (SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
      (GammaSpace.isInjectiveFibration_endsPair _ _ hX))
    (isDiscretelyFibrant_direction (hX.gammaLevel _) 1 _) hd
    (isSegalSpace_cell h hX hη 1 1 ⦋0⦌) fun y ↦ ?_
  have hn₁ := pairUnit_start η
  have hn₂ := pairUnit_edge η 0
  have hξ := isWeakEquivalence_hofibMap hn₁ hn₂ (isWeakEquivalence_pairUnit hη 1) (hη _)
    (isWeakEquivalence_pairUnit hη 0)
  obtain ⟨r, hr⟩ := hξ.bijective_mapπ₀.2 y
  obtain ⟨f, hf, hfr⟩ := hs.exists_invertibleString_edgePair h r
  refine ⟨_, isInvertibleEdge_columnUnit (η := η) ⦋0⦌ hf, ?_⟩
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (hofibMap hn₁ hn₂)) hfr).trans hr)
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans (congrArg SSet.π₀.mk ?_)
    ((congrArg (SSet.mapπ₀ (hofibMap hn₁ hn₂)) (SSet.mapπ₀_mk _ _)).trans
      (SSet.mapπ₀_mk _ _)).symm)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((homotopyFiberProduct.lift_hofibMap P.edgePair_comm hn₁ hn₂).trans
      ((homotopyFiberProduct.lift_congr (pairUnit_edge η 1)
        (P.columnUnit_endMap ⦋0⦌ η 1)).trans
          (homotopyFiberProduct.comp_lift (P.columnUnit ⦋0⦌ η 1 1 1)
            (NatTrans.naturality _ _).symm).symm)) (op ⦋0⦌))
    (stringVertex f (op ⦋0⦌))).symm

end BraidedDualizability.BrTensModel.Universe.TensorMoritaDiagram
