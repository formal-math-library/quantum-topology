import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ObjectComponents
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Points
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringEndsLift

/-!
# Components of the points of grids

At strings and chains of length zero every vertex of the classified strings of grids lies in the
component of the point of a grid, and grids joined by an invertible string have points in one
component.

## Main results

* `GridDiagram.exists_π₀_mk_gridPoint`
* `GridDiagram.π₀_mk_gridPoint_eq_of_isInvertibleString`
* `GridDiagram.π₀_mk_gridPoint_eq_of_iso`
-/

universe w

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel

open Canon Universe MultiSimplicialSpace Canon.GammaSpace

/-- The index of grids on `[a] × [q]` with strings and chains of length zero. -/
abbrev gridIndex (a q : ℕ) : MultiSimplex 4 :=
  ![⦋a⦌, ⦋q⦌, ⦋0⦌, ⦋0⦌]

theorem directionObjects_gridIndex (X : MultiSimplicialSpace.{w} 4) (a q : ℕ) :
    directionObjects 2 X (op (gridIndex a q)) =
      ((directionVertices 2 X).obj (op (gridIndex a q))).core :=
  directionObjects_eq_core (gridIndex a q) fun l hl ↦ by fin_cases l <;> first | rfl | simp at hl

variable {X : MultiSimplicialSpace.{w} 4} [∀ k, SSet.Quasicategory ((directionVertices 2 X).obj k)]
  {a q : ℕ}

/-- A vertex at strings of length zero as a vertex along the lengths of strings. -/
def stringsVertex (v : (X.obj (op (gridIndex a q))) _⦋0⦌) :
    ((directionVertices 2 X).obj (op (gridIndex a q))) _⦋0⦌ :=
  (X.map (directionSelf 2 (gridIndex a q)).op).app (op ⦋0⦌) v

/-- The point of the classification at a vertex. -/
noncomputable def classifyVertex (v : (X.obj (op (gridIndex a q))) _⦋0⦌) :
    ((classify 2 X).obj (op (gridIndex a q))) _⦋0⦌ :=
  ⟨ihomVertex (SSet.const (stringsVertex v)), (mem_pinnedMaps_iff _ _ _).2 fun p ↦ by
    rw [evalVertex_ihomVertex]
    exact ((directionObjects_gridIndex X a q).ge (op ⦋0⦌)) (vertex_mem_core _)⟩

/-- Vertices joined by an equivalence along the lengths of strings have points in one component
of the classification. -/
theorem π₀_mk_classifyVertex_eq {v w : (X.obj (op (gridIndex a q))) _⦋0⦌}
    (g : ((directionVertices 2 X).obj (op (gridIndex a q))) _⦋1⦌)
    (hg : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' g))
    (h₁ : ((directionVertices 2 X).obj (op (gridIndex a q))).δ 1 g = stringsVertex v)
    (h₀ : ((directionVertices 2 X).obj (op (gridIndex a q))).δ 0 g = stringsVertex w) :
    SSet.π₀.mk (classifyVertex v) = SSet.π₀.mk (classifyVertex w) := by
  let S := (directionVertices 2 X).obj (op (gridIndex a q))
  let T := directionObjects 2 X (op (gridIndex a q))
  let P : SSet.{w} := SSet.stdSimplex.obj (gridIndex a q 2)
  let c : (T : SSet.{w}) ⟶ (pinnedMaps T P : SSet.{w}) :=
    SSet.Subcomplex.lift (T.ι ≫ constantFamilyMaps P S) (by
      rintro m _ ⟨s, rfl⟩
      refine (mem_pinnedMaps_iff T P _).2 fun p ↦ ?_
      refine (congrArg (· ∈ T.obj m) ?_).mpr s.2
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (constantFamilyMaps_evalVertex p S) m) s.1)
  have hmem : g ∈ T.obj (op ⦋1⦌) := by
    rw [show T = _ from directionObjects_gridIndex X a q]
    exact SSet.edge_mem_core hg
  let E : (T : SSet.{w}) _⦋1⦌ := ⟨g, hmem⟩
  have hv : ∀ (j : Fin 2) (z : (X.obj (op (gridIndex a q))) _⦋0⦌), S.δ j g = stringsVertex z →
      ((classify 2 X).obj (op (gridIndex a q))).δ j (c.app _ E) = classifyVertex z :=
    fun j z hz ↦ by
      refine (NatTrans.naturality_apply c _ E).symm.trans (Subtype.ext ?_)
      exact (congrArg ((constantFamilyMaps P S).app _) hz).trans (constantFamilyMaps_app_vertex _)
  exact SSet.π₀.sound (SSet.Edge.mk (c.app _ E) (hv 1 v h₁) (hv 0 w h₀))

/-- The inverse of the identification of an index with its own value along the lengths of
strings. -/
def toStrings (a q : ℕ) : gridIndex a q ⟶ (directionFunctor 2 (gridIndex a q)).obj ⦋0⦌ :=
  fun l ↦ eqToHom (by fin_cases l <;> rfl)

omit [∀ k, SSet.Quasicategory ((directionVertices 2 X).obj k)] in
/-- At strings of length zero every vertex along their lengths comes from a vertex. -/
theorem exists_stringsVertex (u : ((directionVertices 2 X).obj (op (gridIndex a q))) _⦋0⦌) :
    ∃ v : (X.obj (op (gridIndex a q))) _⦋0⦌, stringsVertex v = u := by
  refine ⟨(X.map (toStrings a q).op).app (op ⦋0⦌) u, ?_⟩
  have e : directionSelf 2 (gridIndex a q) ≫ toStrings a q =
      𝟙 ((directionFunctor 2 (gridIndex a q)).obj ⦋0⦌) :=
    funext fun l ↦ by fin_cases l <;> rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((X.map_comp (toStrings a q).op (directionSelf 2 (gridIndex a q)).op).symm.trans
      ((congrArg (fun t ↦ X.map (Quiver.Hom.op t)) e).trans (X.map_id _))) (op ⦋0⦌)) u

/-- Every vertex of the classification at strings of length zero is the point at a vertex. -/
theorem exists_classifyVertex (z : ((classify 2 X).obj (op (gridIndex a q))) _⦋0⦌) :
    ∃ v, classifyVertex v = z := by
  obtain ⟨u, hu⟩ := ihomVertex_surjective z.1
  let p : (SSet.stdSimplex.obj (gridIndex a q 2) : SSet.{w}) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ _ 0)
  obtain ⟨v, hv⟩ := exists_stringsVertex (X := X) (a := a) (q := q) (u.app _ p)
  refine ⟨v, Subtype.ext (Eq.trans ?_ hu)⟩
  refine congrArg ihomVertex (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const _).trans ?_))
  refine hv.trans ?_
  exact congrArg (u.app _) (SSet.stdSimplex.objEquiv.injective
    (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _))

/-- Vertices in one component have points in one component of the classification. -/
theorem π₀_mk_classifyVertex_of_π₀ (hX : IsInjectivelyFibrant X) (hS : IsSegalAlong 2 X)
    {v w : (X.obj (op (gridIndex a q))) _⦋0⦌} (h : SSet.π₀.mk v = SSet.π₀.mk w) :
    SSet.π₀.mk (classifyVertex v) = SSet.π₀.mk (classifyVertex w) := by
  let k := gridIndex a q
  let L := X.direction 2 k
  have : SSet.KanComplex (X.obj (op k)) := IsInjectivelyFibrant.kanComplex_obj hX _
  have := SimplicialSpace.fibration_ends (isInjectivelyFibrant_direction hX 2 k)
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq h
  let d := X.map (directionSelf 2 k).op
  let z : (L _⦋1⦌) _⦋0⦌ := (L.σ 0).app _ (stringsVertex v)
  have hz : ∀ j : Fin 2, (L.δ j).app _ z = stringsVertex v := fun j ↦ by
    have e : L.σ 0 ≫ L.δ j = 𝟙 _ := by
      show L.map _ ≫ L.map _ = _
      rw [← L.map_comp, ← L.map_id]
      exact congrArg L.map (Quiver.Hom.unop_inj
        (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (stringsVertex v)
  obtain ⟨G, hG, hG'⟩ := exists_lift_edge (lift (L.δ (1 : Fin 2)) (L.δ (0 : Fin 2))) z 1
    (((SSet.Edge.id v).map d).edge, (E.map d).edge) (Prod.ext
      (((SSet.Edge.id v).map d).src_eq.trans (hz 1).symm) ((E.map d).src_eq.trans (hz 0).symm))
  have hend : ∀ (p : L _⦋1⦌ ⟶ L _⦋0⦌) (e : (L _⦋0⦌) _⦋1⦌), p.app _ G = e →
      p.app _ ((L _⦋1⦌).δ 0 G) = (L _⦋0⦌).δ 0 e := fun p e he ↦
    (NatTrans.naturality_apply p _ G).trans (congrArg _ he)
  exact π₀_mk_classifyVertex_eq ((L _⦋1⦌).δ 0 G)
    ((hS.isDiscretelyFibrant _).isEquivalenceEdge_of_π₀_eq_σ (hS.isSegalSpace _)
      (SSet.π₀.sound (SSet.Edge.mk G hG rfl)).symm)
    ((hend _ _ (congrArg Prod.fst hG')).trans ((SSet.Edge.id v).map d).tgt_eq)
    ((hend _ _ (congrArg Prod.snd hG')).trans (E.map d).tgt_eq)

/-- A map of simplicial spaces commutes with faces of vertices. -/
theorem app_δ_vertex {Z L : SimplicialSpace.{w}} (F : Z ⟶ L) (j : Fin 2)
    (z : (Z.obj (op ⦋1⦌)) _⦋0⦌) :
    (F.app (op ⦋0⦌)).app (op ⦋0⦌) ((Z.δ j).app (op ⦋0⦌) z) =
      (L.δ j).app (op ⦋0⦌) ((F.app (op ⦋1⦌)).app (op ⦋0⦌) z) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.naturality (SimplexCategory.δ j).op) (op ⦋0⦌)) z

omit [∀ k, SSet.Quasicategory ((directionVertices 2 X).obj k)] in
/-- A map of multi-simplicial spaces commutes with the vertices along the lengths of strings. -/
theorem app_stringsVertex {Y : MultiSimplicialSpace.{w} 4} (T : Y ⟶ X)
    (v : (Y.obj (op (gridIndex a q))) _⦋0⦌) :
    (T.app (op ((directionFunctor 2 (gridIndex a q)).obj ⦋0⦌))).app (op ⦋0⦌)
        ((Y.map (directionSelf 2 (gridIndex a q)).op).app (op ⦋0⦌) v) =
      stringsVertex ((T.app (op (gridIndex a q))).app (op ⦋0⦌) v) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (T.naturality (directionSelf 2 (gridIndex a q)).op) (op ⦋0⦌)) v

/-- A map of simplicial sets carries vertices in one component to vertices in one component. -/
theorem π₀_mk_app_congr {S T : SSet.{w}} (f : S ⟶ T) {v v' : S _⦋0⦌}
    (h : SSet.π₀.mk v = SSet.π₀.mk v') :
    SSet.π₀.mk (f.app (op ⦋0⦌) v) = SSet.π₀.mk (f.app (op ⦋0⦌) v') :=
  ((SSet.mapπ₀_mk f v).symm.trans (congrArg (SSet.mapπ₀ f) h)).trans (SSet.mapπ₀_mk f v')

namespace GridDiagram

variable (G : GridDiagram.{w})

/-- A string of grids as a vertex of the spaces of strings. -/
def stringPoint {m a q b : ℕ} (x : G.cat m a q b) :
    (vertexDiagram G.stringSpace).obj
      (Canon.SegalGamma.mk m, op (![⦋a⦌, ⦋q⦌, ⦋b⦌, ⦋0⦌] : MultiSimplex 4)) :=
  ComposableArrows.mk₀ (⟨ComposableArrows.mk₀ x⟩ : Core (ComposableArrows (G.cat m a q b) 0))

/-- A string of grids as a vertex of the line of lengths of strings. -/
def linePoint {m a q b : ℕ} (x : G.cat m a q b) :
    (((G.stringSpace.level m).direction 2 (gridIndex a q)).obj (op ⦋b⦌)) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨ComposableArrows.mk₀ x⟩ : Core (ComposableArrows (G.cat m a q b) 0))

/-- Along its own line a grid is itself. -/
theorem map_directionSelf_stringPoint {m a q : ℕ} (x : G.cat m a q 0) :
    ((G.stringSpace.level m).map (directionSelf 2 (gridIndex a q)).op).app (op ⦋0⦌)
      (G.stringPoint x) = G.linePoint x := by
  refine ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ ?_))
  show (G.map (𝟙 (Canon.SegalGamma.mk m, op (⦋a⦌ : SimplexCategory), op (⦋q⦌ : SimplexCategory),
    op (⦋0⦌ : SimplexCategory)))).toFunctor.obj x = x
  rw [G.map_id]
  rfl

/-- The ends of a string of grids on its line. -/
theorem δ_linePoint {m a q : ℕ} (j : Fin 2) (f : G.cat m a q 1) :
    (((G.stringSpace.level m).direction 2 (gridIndex a q)).δ j).app (op ⦋0⦌) (G.linePoint f) =
      G.linePoint ((restrictFunctor ((G.atSecond ⦋q⦌).column (Canon.SegalGamma.mk m) (op ⦋a⦌))
        (SimplexCategory.δ j)).obj f) :=
  ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))

/-- Every vertex at chains of length zero is a string of grids. -/
theorem exists_stringPoint {m a q b : ℕ}
    (v : (vertexDiagram G.stringSpace).obj
      (Canon.SegalGamma.mk m, op (![⦋a⦌, ⦋q⦌, ⦋b⦌, ⦋0⦌] : MultiSimplex 4))) :
    ∃ x, G.stringPoint x = v :=
  ⟨((show ComposableArrows (Core (ComposableArrows (G.cat m a q b) 0)) 0 from v).obj 0).of.obj 0,
    ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))⟩

/-- A grid as a vertex constant along the lengths of strings. -/
def gridVertex {m a q : ℕ} (x : G.cat m a q 0) :
    (constantPart (vertexDiagram G.stringSpace) {2}).obj
      (Canon.SegalGamma.mk m, op (gridIndex a q)) :=
  ⟨G.stringPoint x, fun i hi ↦ by
    obtain rfl : i = 2 := hi
    exact isConstantAlong_of_vanishing (k := gridIndex a q) _ fun j hj ↦ by
      fin_cases j <;> first | rfl | simp at hj⟩

/-- The point of the replaced grids at a grid. -/
noncomputable def gridPoint {m a q : ℕ} (x : G.cat m a q 0) :
    (G.replacedGrids.obj (Canon.SegalGamma.mk m, op (gridIndex a q))) _⦋0⦌ :=
  (G.constantPointMap.app (Canon.SegalGamma.mk m, op (gridIndex a q))).app (op ⦋0⦌)
    (G.gridVertex x)

/-- The replaced strings at a string of grids. -/
noncomputable def replacedPoint {m a q b : ℕ} (x : G.cat m a q b) :
    ((G.replacedStrings.level m).obj (op (![⦋a⦌, ⦋q⦌, ⦋b⦌, ⦋0⦌] : MultiSimplex 4))) _⦋0⦌ :=
  ((InjectiveReplacement.unit G.stringSpace).app (Canon.SegalGamma.mk m, op _)).app (op ⦋0⦌)
    (G.stringPoint x)

/-- The point of a grid is the point of the classification at its replacement. -/
theorem gridPoint_eq {m a q : ℕ}
    [∀ k, SSet.Quasicategory ((directionVertices 2 (G.replacedStrings.level m)).obj k)]
    (x : G.cat m a q 0) :
    G.gridPoint x = ((InjectiveReplacement.unit G.gridSpace).app
      (Canon.SegalGamma.mk m, op (gridIndex a q))).app (op ⦋0⦌)
        (classifyVertex (X := G.replacedStrings.level m) (G.replacedPoint x)) := by
  refine congrArg (((InjectiveReplacement.unit G.gridSpace).app
    (Canon.SegalGamma.mk m, op (gridIndex a q))).app (op ⦋0⦌)) ?_
  refine (ofVertices_app_zero
    (X := G.gridSpace.obj (Canon.SegalGamma.mk m, op (gridIndex a q))) _ (G.gridVertex x)).trans
    (Subtype.ext (congrArg ihomVertex (SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv.apply_symm_apply _).trans ?_))))
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  exact congrArg (fun u ↦ ((G.replacedStrings.level m).map
    (directionSelf 2 (gridIndex a q)).op).app (op ⦋0⦌) u)
      (congrArg (((InjectiveReplacement.unit G.stringSpace).app _).app (op ⦋0⦌))
        (constantInclusion_app _ _ _ (G.gridVertex x)))

variable {G}

/-- At strings and chains of length zero every component of the replaced grids contains the
point of a grid. -/
theorem exists_π₀_mk_gridPoint (h : ∀ q, (G.atSecond q).IsStringDiagram) {m a q : ℕ}
    (z : (G.replacedGrids.obj (Canon.SegalGamma.mk m, op (gridIndex a q))) _⦋0⦌) :
    ∃ x : G.cat m a q 0, SSet.π₀.mk (G.gridPoint x) = SSet.π₀.mk z := by
  have hX : IsInjectivelyFibrant G.replacedStrings :=
    InjectiveReplacement.isInjectivelyFibrant G.kanComplex_stringSpace
  have hη := InjectiveReplacement.isLevelwiseWeakEquivalence_unit G.stringSpace
  have : ∀ k, SSet.Quasicategory ((directionVertices 2 (G.replacedStrings.level m)).obj k) :=
    fun k ↦ quasicategory_directionVertices (isSegalAlong_level h hX hη m) k
  obtain ⟨d, hd⟩ := ((InjectiveReplacement.isLevelwiseWeakEquivalence_unit G.gridSpace)
    (Canon.SegalGamma.mk m, op (gridIndex a q))).bijective_mapπ₀.2 (SSet.π₀.mk z)
  induction d with
  | mk d =>
    rw [SSet.mapπ₀_mk] at hd
    obtain ⟨v, rfl⟩ := exists_classifyVertex (X := G.replacedStrings.level m) d
    obtain ⟨e, he⟩ :=
      (hη (Canon.SegalGamma.mk m, op (gridIndex a q))).bijective_mapπ₀.2 (SSet.π₀.mk v)
    induction e with
    | mk e =>
      rw [SSet.mapπ₀_mk] at he
      obtain ⟨x, rfl⟩ := G.exists_stringPoint e
      refine ⟨x, Eq.trans ?_ hd⟩
      rw [G.gridPoint_eq]
      exact π₀_mk_app_congr (S := G.gridSpace.obj (Canon.SegalGamma.mk m, op (gridIndex a q)))
        ((InjectiveReplacement.unit G.gridSpace).app _)
        (π₀_mk_classifyVertex_of_π₀ (X := G.replacedStrings.level m) (hX.gammaLevel _)
          (isSegalAlong_level h hX hη m) he)

/-- Strings joined by an isomorphism after a map of lengths give vertices in one component. -/
theorem π₀_mk_map_stringPoint {m a q b b' : ℕ} (θ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
    {u : G.cat m a q b} {v : G.cat m a q b'}
    (e : (restrictFunctor ((G.atSecond ⦋q⦌).column (Canon.SegalGamma.mk m) (op ⦋a⦌)) θ).obj u ≅
      v) :
    SSet.π₀.mk ((((G.stringSpace.level m).direction 2 (gridIndex a q)).map θ.op).app (op ⦋0⦌)
        (G.linePoint u)) = SSet.π₀.mk (G.linePoint v) :=
  (π₀_mk_eq_iff_nonempty_iso _ _).2 ⟨Core.isoMk (ComposableArrows.isoMk₀ e)⟩

/-- Isomorphic grids have points in one component. -/
theorem π₀_mk_gridPoint_eq_of_iso (h : ∀ q, (G.atSecond q).IsStringDiagram) {m a q : ℕ}
    {x y : G.cat m a q 0} (e : x ≅ y) :
    SSet.π₀.mk (G.gridPoint x) = SSet.π₀.mk (G.gridPoint y) := by
  have hX : IsInjectivelyFibrant G.replacedStrings :=
    InjectiveReplacement.isInjectivelyFibrant G.kanComplex_stringSpace
  have hη := InjectiveReplacement.isLevelwiseWeakEquivalence_unit G.stringSpace
  have : ∀ k, SSet.Quasicategory ((directionVertices 2 (G.replacedStrings.level m)).obj k) :=
    fun k ↦ quasicategory_directionVertices (isSegalAlong_level h hX hη m) k
  rw [G.gridPoint_eq, G.gridPoint_eq]
  refine π₀_mk_app_congr (S := G.gridSpace.obj (Canon.SegalGamma.mk m, op (gridIndex a q)))
    ((InjectiveReplacement.unit G.gridSpace).app _) (π₀_mk_classifyVertex_of_π₀
      (X := G.replacedStrings.level m) (hX.gammaLevel _) (isSegalAlong_level h hX hη m) ?_)
  exact π₀_mk_app_congr ((InjectiveReplacement.unit G.stringSpace).app _)
    ((π₀_mk_eq_iff_nonempty_iso _ _).2 ⟨Core.isoMk (ComposableArrows.isoMk₀ e)⟩)

/-- Grids joined by an invertible string have points in one component. -/
theorem π₀_mk_gridPoint_eq_of_isInvertibleString (h : ∀ q, (G.atSecond q).IsStringDiagram)
    {m a q : ℕ} {x y : G.cat m a q 0} {f : G.cat m a q 1}
    (hf : IsInvertibleString ((G.atSecond ⦋q⦌).column (Canon.SegalGamma.mk m) (op ⦋a⦌)) f)
    (ex : (restrictFunctor ((G.atSecond ⦋q⦌).column (Canon.SegalGamma.mk m) (op ⦋a⦌))
      (SimplexCategory.δ (1 : Fin 2))).obj f ≅ x)
    (ey : (restrictFunctor ((G.atSecond ⦋q⦌).column (Canon.SegalGamma.mk m) (op ⦋a⦌))
      (SimplexCategory.δ (0 : Fin 2))).obj f ≅ y) :
    SSet.π₀.mk (G.gridPoint x) = SSet.π₀.mk (G.gridPoint y) := by
  let C := (G.atSecond ⦋q⦌).column (Canon.SegalGamma.mk m) (op ⦋a⦌)
  let x' : G.cat m a q 0 := (restrictFunctor C (SimplexCategory.δ (1 : Fin 2))).obj f
  let y' : G.cat m a q 0 := (restrictFunctor C (SimplexCategory.δ (0 : Fin 2))).obj f
  refine (π₀_mk_gridPoint_eq_of_iso h (x := x) (y := x') ex.symm).trans
    (Eq.trans ?_ (π₀_mk_gridPoint_eq_of_iso h (x := y') (y := y) ey))
  have hX : IsInjectivelyFibrant G.replacedStrings :=
    InjectiveReplacement.isInjectivelyFibrant G.kanComplex_stringSpace
  have hη := InjectiveReplacement.isLevelwiseWeakEquivalence_unit G.stringSpace
  have : ∀ k, SSet.Quasicategory ((directionVertices 2 (G.replacedStrings.level m)).obj k) :=
    fun k ↦ quasicategory_directionVertices (isSegalAlong_level h hX hη m) k
  have hS := isSegalAlong_level h hX hη m
  rw [G.gridPoint_eq, G.gridPoint_eq]
  refine π₀_mk_app_congr (S := G.gridSpace.obj (Canon.SegalGamma.mk m, op (gridIndex a q)))
    ((InjectiveReplacement.unit G.gridSpace).app _) ?_
  let Z := (G.stringSpace.level m).direction 2 (gridIndex a q)
  let L := (G.replacedStrings.level m).direction 2 (gridIndex a q)
  let F : Z ⟶ L := Functor.whiskerLeft (directionFunctor 2 (gridIndex a q)).op
    ((Functor.curry.map (InjectiveReplacement.unit G.stringSpace)).app (Canon.SegalGamma.mk m))
  have hinv : SimplicialSpace.IsInvertibleEdge Z (G.linePoint f) := by
    obtain ⟨⟨s, z, ⟨es⟩, ⟨ez⟩⟩, t, z', ⟨et⟩, ⟨ez'⟩⟩ := hf
    exact ⟨⟨G.linePoint (b := 2) s, G.linePoint (b := 0) z, π₀_mk_map_stringPoint _ es,
      (π₀_mk_map_stringPoint _ ez).trans
        (π₀_mk_map_stringPoint (SimplexCategory.σ 0) (u := z) (Iso.refl _)).symm⟩,
      G.linePoint (b := 2) t, G.linePoint (b := 0) z', π₀_mk_map_stringPoint _ et,
      (π₀_mk_map_stringPoint _ ez').trans
        (π₀_mk_map_stringPoint (SimplexCategory.σ 0) (u := z') (Iso.refl _)).symm⟩
  have hend : ∀ (j : Fin 2),
      (L.δ j).app (op ⦋0⦌) ((F.app (op ⦋1⦌)).app (op ⦋0⦌) (G.linePoint f)) =
        stringsVertex (G.replacedPoint ((restrictFunctor C (SimplexCategory.δ j)).obj f)) :=
      fun j ↦ by
    refine (app_δ_vertex F j (G.linePoint f)).symm.trans ?_
    refine Eq.trans ?_ (app_stringsVertex
      ((Functor.curry.map (InjectiveReplacement.unit G.stringSpace)).app (Canon.SegalGamma.mk m))
      (G.stringPoint ((restrictFunctor C (SimplexCategory.δ j)).obj f)))
    exact congrArg ((F.app (op ⦋0⦌)).app (op ⦋0⦌))
      ((G.δ_linePoint j f).trans (G.map_directionSelf_stringPoint _).symm)
  exact π₀_mk_classifyVertex_eq (X := G.replacedStrings.level m)
    ((F.app (op ⦋1⦌)).app (op ⦋0⦌) (G.linePoint f))
    ((hS.isDiscretelyFibrant _).isEquivalenceEdge_of_isInvertibleEdge (hS.isSegalSpace _)
      (hinv.map F))
    (hend 1) (hend 0)

end GridDiagram

end BraidedDualizability.BrTensModel
