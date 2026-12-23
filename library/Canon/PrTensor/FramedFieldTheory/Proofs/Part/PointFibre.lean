/-
The space of arrows out of the image of the unit, read as pinned edges.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.MarkedCells
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.HigherCat.LoopGamma

/-!
# Points of objects as arrows out of the unit

For a diagram over Segal's category and an object `e` over `⟨0⟩` the point fibre at `⟨m⟩` is the
homotopy fibre of the source of the 1-morphisms of `A⟨m⟩` over the image of `e`; it is strictly
natural in `m` and lies over the objects by the targets. A vertex is a pinned edge from the image
of `e` to its target, and along a path this edge changes by an equivalence of the target.

## Main definitions and results

* `BraidedDualizability.FramedPart.pointFibre`, `pointTarget`.
* `BraidedDualizability.FramedPart.pointEdge`, `pointArr`: the pinned edge of a vertex.
* `mapPoint_pointEdge`: naturality.
* `exists_invertible_comp_pointArr`: invariance along paths.
* `isWeakEquivalence_pointFibre`: it is special.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace BraidedDualizability.FramedPart

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2))

/-- The 1-cells of all the values. -/
abbrev edgeSpaces : SegalGamma ⥤ SSet.{u} :=
  A ⋙ (evaluation _ _).obj (op ((cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌)))

/-- The marks of all the values. -/
abbrev vertexSpaces : SegalGamma ⥤ SSet.{u} :=
  A ⋙ (evaluation _ _).obj (op ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌)))

/-- An end of the 1-cells. -/
def endMap (i : Fin 2) : edgeSpaces A ⟶ vertexSpaces A where
  app m := (((A.obj m).cells 1).map (SimplexCategory.δ i).op).app (op ⦋0⦌)
  naturality _ _ φ := (congrArg (fun t => t.app (op ⦋0⦌))
    ((cellsMap 1 (A.map φ)).naturality (SimplexCategory.δ i).op)).symm

variable (e : (A.obj (0 : ℕ)).Obj)

/-- The image of the unit among the marks. -/
abbrev baseVertex (m : SegalGamma) : levelPoint ((A.obj m).cells 1) 0 :=
  levelObject (gammaBase A e m)

theorem mapPoint_baseVertex {m m' : SegalGamma} (φ : m ⟶ m') :
    mapPoint (cellsMap 1 (A.map φ)) (baseVertex A e m) = baseVertex A e m' :=
  (mapPoint_levelObject (A.map φ) _).trans
    (congrArg levelObject (objMap_map_gammaBase A e φ))

/-- The image of the unit as a natural point of the marks. -/
def baseMap : (Functor.const SegalGamma).obj (Δ[0] : SSet.{u}) ⟶ vertexSpaces A where
  app m := SSet.const (baseVertex A e m)
  naturality m m' φ := by
    refine Eq.trans ?_ (SSet.const_comp _ _).symm
    exact congrArg SSet.const (mapPoint_baseVertex A e φ).symm

/-- The 1-cells with a path from the source to the image of the unit. -/
def pointFibre : SegalGamma ⥤ SSet.{u} :=
  hoPullbackFunctor (endMap A 1) (baseMap A e)

/-- The target of the 1-cell. -/
def pointTarget : pointFibre A e ⟶ vertexSpaces A where
  app m := hoPullback.fst _ _ ≫ (endMap A 0).app m
  naturality m m' φ := by
    dsimp only [pointFibre, hoPullbackFunctor]
    rw [reassoc_of% hoPullback.map_fst, (endMap A 0).naturality φ, Category.assoc]

/-- The source of the 1-cell with its path, as a pin. -/
def startPinMap (m : SegalGamma) :
    (pointFibre A e).obj m ⟶ (pinned ((A.obj m).cells 1) _⦋0⦌) _⦋0⦌ :=
  hoPullback.map ((endMap A 1).app m)
    (vertexPower.lift (op ⦋0⦌) fun _ => (SSet.const (baseVertex A e m) :
      Δ[0] ⟶ (discreteSpace (levelPoint ((A.obj m).cells 1) 0)).obj (op ⦋0⦌)))
    (((vertexLeg ((A.obj m).cells 1)).app (op ⦋0⦌)).app (op ⦋0⦌)) rfl
    (const_comp_vertexLeg (baseVertex A e m))

variable {A e} {m : SegalGamma}

/-- The 1-cell of a vertex. -/
abbrev pointCell (z : ((pointFibre A e).obj m) _⦋0⦌) : levelPoint ((A.obj m).cells 1) 1 :=
  (hoPullback.fst _ _).app (op ⦋0⦌) z

/-- The target of a vertex. -/
abbrev pointEnd (z : ((pointFibre A e).obj m) _⦋0⦌) : levelPoint ((A.obj m).cells 1) 0 :=
  ((pointTarget A e).app m).app (op ⦋0⦌) z

theorem pointEnd_eq (z : ((pointFibre A e).obj m) _⦋0⦌) :
    pointEnd z = endOf (pointCell z) :=
  rfl

/-- The start pin of a vertex. -/
abbrev startPin (z : ((pointFibre A e).obj m) _⦋0⦌) : levelPoint (pinned ((A.obj m).cells 1)) 0 :=
  (startPinMap A e m).app (op ⦋0⦌) z

theorem mapPoint_pinnedι_startPin (z : ((pointFibre A e).obj m) _⦋0⦌) :
    mapPoint (pinnedι _) (startPin z) = startOf (pointCell z) :=
  congrArg (fun t => t.app (op ⦋0⦌) z) (hoPullback.map_fst (f := (endMap A 1).app m)
    (g := (baseMap A e).app m) _ _ _ rfl (const_comp_vertexLeg (baseVertex A e m)))

theorem markOf_startPin (z : ((pointFibre A e).obj m) _⦋0⦌) :
    markOf (pinnedMark _) (startPin z) = baseVertex A e m := by
  let D := (discreteSpace (levelPoint ((A.obj m).cells 1) 0)).obj (op ⦋0⦌)
  refine (congrArg (fun t => (vertexPower.π (op ⦋0⦌) D (0 : Fin 1)).app (op ⦋0⦌)
      (t.app (op ⦋0⦌) z)) (hoPullback.map_snd (f := (endMap A 1).app m)
    (g := (baseMap A e).app m) _ _ _ rfl (const_comp_vertexLeg (baseVertex A e m)))).trans ?_
  refine (congrArg (fun t : Δ[0] ⟶ D => t.app (op ⦋0⦌)
    ((hoPullback.snd ((endMap A 1).app m) ((baseMap A e).app m)).app (op ⦋0⦌) z))
      (vertexPower.lift_π (a := op ⦋0⦌) (fun _ => (SSet.const (baseVertex A e m) : Δ[0] ⟶ D))
        (0 : Fin 1))).trans ?_
  rfl

/-- The ends of an edge, as vertices. -/
theorem levelMap_ends {Y : SimplicialObject (SimplicialObject SSet.{u})} (x : levelPoint Y 1) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) x = startOf x ∧
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) x = endOf x :=
  ⟨congrArg (levelMap · x) (by decide), congrArg (levelMap · x) (by decide)⟩

theorem exists_pointEdge (z : ((pointFibre A e).obj m) _⦋0⦌) :
    ∃ p : levelPoint (pinned ((A.obj m).cells 1)) 1, mapPoint (pinnedι _) p = pointCell z ∧
      startOf p = startPin z ∧ endOf p = pinPoint (pointEnd z) := by
  obtain ⟨p, hp, hv⟩ := exists_pinned_point (pointCell z)
    ![startPin z, pinPoint (pointEnd z)] fun v => by
      fin_cases v
      · exact (mapPoint_pinnedι_startPin z).trans (levelMap_ends _).1.symm
      · exact (mapPoint_pinnedι_pinPoint _).trans (levelMap_ends (pointCell z)).2.symm
  exact ⟨p, hp, (levelMap_ends p).1.symm.trans (hv 0), (levelMap_ends p).2.symm.trans (hv 1)⟩

/-- The pinned edge of a vertex: the path at the source, the constant path at the target. -/
def pointEdge (z : ((pointFibre A e).obj m) _⦋0⦌) : levelPoint (pinned ((A.obj m).cells 1)) 1 :=
  (exists_pointEdge z).choose

theorem mapPoint_pinnedι_pointEdge (z : ((pointFibre A e).obj m) _⦋0⦌) :
    mapPoint (pinnedι _) (pointEdge z) = pointCell z :=
  (exists_pointEdge z).choose_spec.1

theorem startOf_pointEdge (z : ((pointFibre A e).obj m) _⦋0⦌) :
    startOf (pointEdge z) = startPin z :=
  (exists_pointEdge z).choose_spec.2.1

theorem endOf_pointEdge (z : ((pointFibre A e).obj m) _⦋0⦌) :
    endOf (pointEdge z) = pinPoint (pointEnd z) :=
  (exists_pointEdge z).choose_spec.2.2

theorem markOf_startOf_pointEdge (z : ((pointFibre A e).obj m) _⦋0⦌) :
    markOf (pinnedMark _) (startOf (pointEdge z)) = baseVertex A e m :=
  (congrArg (markOf _) (startOf_pointEdge z)).trans (markOf_startPin z)

theorem markOf_endOf_pointEdge (z : ((pointFibre A e).obj m) _⦋0⦌) :
    markOf (pinnedMark _) (endOf (pointEdge z)) = pointEnd z :=
  (congrArg (markOf _) (endOf_pointEdge z)).trans (markOf_pinPoint _)

/-- A pinned edge is determined by the cell and its two pins. -/
theorem pinned_edge_ext {Y : SimplicialObject (SimplicialObject SSet.{u})}
    {p q : levelPoint (pinned Y) 1} (h : mapPoint (pinnedι Y) p = mapPoint (pinnedι Y) q)
    (h₀ : startOf p = startOf q) (h₁ : endOf p = endOf q) : p = q :=
  pinned_point_ext h fun v => by
    fin_cases v
    · exact (levelMap_ends p).1.trans (h₀.trans (levelMap_ends q).1.symm)
    · exact (levelMap_ends p).2.trans (h₁.trans (levelMap_ends q).2.symm)

section Natural

/-- Two composites of maps of homotopy fibre products agree when their parts do. -/
theorem hoPullback_map_comp_eq {X Y Z X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ : SSet.{u}} {f : X ⟶ Z}
    {g : Y ⟶ Z} {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂} {f₃ : X₃ ⟶ Z₃}
    {g₃ : Y₃ ⟶ Z₃} {a : X ⟶ X₁} {b : Y ⟶ Y₁} {c : Z ⟶ Z₁} {h₁ : f ≫ c = a ≫ f₁}
    {k₁ : g ≫ c = b ≫ g₁} {a' : X₁ ⟶ X₃} {b' : Y₁ ⟶ Y₃} {c' : Z₁ ⟶ Z₃}
    {h₂ : f₁ ≫ c' = a' ≫ f₃} {k₂ : g₁ ≫ c' = b' ≫ g₃} {p : X ⟶ X₂} {q : Y ⟶ Y₂} {r : Z ⟶ Z₂}
    {h₃ : f ≫ r = p ≫ f₂} {k₃ : g ≫ r = q ≫ g₂} {p' : X₂ ⟶ X₃} {q' : Y₂ ⟶ Y₃} {r' : Z₂ ⟶ Z₃}
    {h₄ : f₂ ≫ r' = p' ≫ f₃} {k₄ : g₂ ≫ r' = q' ≫ g₃} (ea : a ≫ a' = p ≫ p')
    (eb : b ≫ b' = q ≫ q') (ec : c ≫ c' = r ≫ r') :
    hoPullback.map a b c h₁ k₁ ≫ hoPullback.map a' b' c' h₂ k₂ =
      hoPullback.map p q r h₃ k₃ ≫ hoPullback.map p' q' r' h₄ k₄ := by
  rw [hoPullback.map_comp, hoPullback.map_comp]
  congr 1

variable {m' : SegalGamma} (φ : m ⟶ m') (z : ((pointFibre A e).obj m) _⦋0⦌)

theorem pointCell_map :
    pointCell (((pointFibre A e).map φ).app (op ⦋0⦌) z) =
      mapPoint (cellsMap 1 (A.map φ)) (pointCell z) :=
  congrArg (fun t => t.app (op ⦋0⦌) z) (hoPullback.map_fst ((edgeSpaces A).map φ)
    (𝟙 (Δ[0] : SSet.{u})) ((vertexSpaces A).map φ) ((endMap A 1).naturality φ).symm
    ((baseMap A e).naturality φ).symm)

theorem pointEnd_map :
    pointEnd (((pointFibre A e).map φ).app (op ⦋0⦌) z) =
      mapPoint (cellsMap 1 (A.map φ)) (pointEnd z) :=
  congrArg (fun t => t.app (op ⦋0⦌) z) ((pointTarget A e).naturality φ)

theorem startPin_map :
    startPin (((pointFibre A e).map φ).app (op ⦋0⦌) z) =
      mapPoint (Bridge.pinnedMap (cellsMap 1 (A.map φ))) (startPin z) := by
  refine congrArg (fun t => t.app (op ⦋0⦌) z) (?_ : (pointFibre A e).map φ ≫ startPinMap A e m' =
    startPinMap A e m ≫ ((Bridge.pinnedMap (cellsMap 1 (A.map φ))).app (op ⦋0⦌)).app (op ⦋0⦌))
  dsimp only [pointFibre, hoPullbackFunctor, startPinMap, Bridge.pinnedMap, hoPullbackRows.map]
  let c := cellsMap 1 (A.map φ)
  refine hoPullback_map_comp_eq
    (h₄ := congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)) (vertexLeg_naturality c))
    (k₄ := congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)) (markLeg_naturality c)) ?_ ?_ ?_
  · exact (endMap A 1).naturality φ
  · refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc, Category.assoc, vertexPower.lift_π]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (vertexPower.map_π _ _).symm)
    rw [← Category.assoc, vertexPower.lift_π, SSet.const_comp]
    exact (SSet.comp_const _ _).trans (congrArg SSet.const (mapPoint_baseVertex A e φ).symm)
  · exact congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌))
      (vertexLeg_naturality (cellsMap 1 (A.map φ))).symm

/-- The pinned edge of an image is the image of the pinned edge. -/
theorem mapPoint_pointEdge :
    mapPoint (Bridge.pinnedMap (cellsMap 1 (A.map φ))) (pointEdge z) =
      pointEdge (((pointFibre A e).map φ).app (op ⦋0⦌) z) := by
  refine pinned_edge_ext ?_ ?_ ?_
  · refine (congrArg (fun k => ((k.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (pointEdge z))
      (pinnedMap_comp_pinnedι (cellsMap 1 (A.map φ)))).trans ?_
    refine Eq.trans ?_ ((mapPoint_pinnedι_pointEdge _).trans (pointCell_map φ z)).symm
    exact congrArg (mapPoint (cellsMap 1 (A.map φ))) (mapPoint_pinnedι_pointEdge z)
  · rw [startOf_pointEdge, startPin_map, startOf, levelMap_mapPoint, ← startOf, startOf_pointEdge]
  · rw [endOf_pointEdge, pointEnd_map, endOf, levelMap_mapPoint, ← endOf, endOf_pointEdge,
      mapPoint_pinnedMap_pinPoint]

end Natural

section Bicat

variable (h : IsNUpleSegal (A.obj m))

/-- The 1-morphism of a vertex. -/
abbrev pointArr (z : ((pointFibre A e).obj m) _⦋0⦌) :
    (⟨baseVertex A e m⟩ : levelHomotopyBicat h) ⟶ ⟨pointEnd z⟩ where
  edge := pointEdge z
  start_eq := markOf_startOf_pointEdge z
  end_eq := markOf_endOf_pointEdge z

include h in
theorem kanComplex_pointFibre : SSet.KanComplex ((pointFibre A e).obj m) := by
  let Y := (A.obj m).cells 1
  have := (isMarked_levelCells h).isPinned.segal 0
  have hrows : ∀ a, IsSegalSpace (Y.obj a) := fun a => h.isSegalSpace_cells_row (by omega) a
  have := (hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  have := (hrows (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact @kanComplex_hoPullback _ _ _ ((endMap A 1).app m) ((baseMap A e).app m)
    ‹SSet.KanComplex ((Y _⦋1⦌) _⦋0⦌)› this ‹SSet.KanComplex ((Y _⦋0⦌) _⦋0⦌)›

/-- **Along a path the 1-morphism changes by an equivalence of the target.** -/
theorem exists_invertible_comp_pointArr {z z' : ((pointFibre A e).obj m) _⦋0⦌}
    (hz : SSet.π₀.mk z = SSet.π₀.mk z') :
    ∃ u : (⟨pointEnd z'⟩ : levelHomotopyBicat h) ⟶ ⟨pointEnd z⟩, IsInvertible u ∧
      Nonempty (pointArr h z ≅ pointArr h z' ≫ u) := by
  let Y := (A.obj m).cells 1
  have hrows : ∀ a, IsSegalSpace (Y.obj a) := fun a => h.isSegalSpace_cells_row (by omega) a
  have hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b) := fun b =>
    h.isSegalSpace_cells_column one_pos (by omega) b
  have := kanComplex_pointFibre (e := e) h
  have := (hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  have := fibration_pinnedι_app hrows (op ⦋0⦌) (op ⦋0⦌)
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hz
  let T := ((pointTarget A e).app m).app (op ⦋1⦌) γ.edge
  have hT : ((Y _⦋0⦌) _⦋0⦌).δ 1 T = pointEnd z :=
    (SSet.δ_naturality_apply ((pointTarget A e).app m) 1 γ.edge).symm.trans
      (congrArg _ γ.src_eq)
  obtain ⟨l, hl₁, hl⟩ := Canon.exists_lift_edge (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌))
    (pinPoint (pointEnd z)) 1 T (hT.trans (mapPoint_pinnedι_pinPoint _).symm)
  let s : Δ[1] ⟶ (pointFibre A e).obj m := SSet.yonedaEquiv.symm γ.edge
  obtain ⟨φ, hφ, hv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (s ≫ hoPullback.fst ((endMap A 1).app m) ((baseMap A e).app m))
    (fun v : Fin 2 => ![s ≫ startPinMap A e m, SSet.yonedaEquiv.symm l] v) fun v => by
      have ev : ∀ i : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 - i) = SimplexCategory.δ i := by
        decide
      fin_cases v
      · refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (hoPullback.map_fst
          (f := (endMap A 1).app m) (g := (baseMap A e).app m) _ _ _ rfl
          (const_comp_vertexLeg (baseVertex A e m)))).trans ?_)
        exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => s ≫ hoPullback.fst _ _ ≫
          (Y.map θ.op).app (op ⦋0⦌)) (ev 1)).symm.trans (Category.assoc _ _ _).symm
      · refine SSet.yonedaEquiv.injective ?_
        refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ l)).trans
          (hl.trans ?_))
        refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
        refine Eq.trans ?_ (congrArg _ (SSet.yonedaEquiv_comp _ _).symm)
        refine Eq.trans ?_ (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => ((Y.map θ.op).app (op ⦋0⦌)).app (op ⦋1⦌)
          ((hoPullback.fst _ _).app (op ⦋1⦌) (SSet.yonedaEquiv s))) (ev 0)).symm
        exact (congrArg (fun x => ((Y.map (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋0⦌)).app
          (op ⦋1⦌) ((hoPullback.fst _ _).app (op ⦋1⦌) x)) (Equiv.apply_symm_apply _ _)).symm
  let η := SSet.yonedaEquiv φ
  have hι : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋1⦌) η =
      (hoPullback.fst _ _).app (op ⦋1⦌) γ.edge :=
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hφ)).trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))
  have hη₀ : (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2)).app (op ⦋1⦌) η =
      (startPinMap A e m).app (op ⦋1⦌) γ.edge :=
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hv 0))).trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))
  have hη₁ : (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2)).app (op ⦋1⦌) η = l :=
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hv 1))).trans
      (Equiv.apply_symm_apply _ _)
  let P (i : Fin 2) : levelPoint (pinned Y) 1 := ((pinned Y _⦋1⦌) _⦋0⦌).δ i η
  have hP : ∀ i, mapPoint (pinnedι Y) (P i) = pointCell (((pointFibre A e).obj m).δ i γ.edge) ∧
      startOf (P i) = startPin (((pointFibre A e).obj m).δ i γ.edge) ∧
      endOf (P i) = ((pinned Y _⦋0⦌) _⦋0⦌).δ i l := fun i =>
    ⟨(SSet.δ_naturality_apply (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) i η).trans
        ((congrArg _ hι).trans (SSet.δ_naturality_apply
          (hoPullback.fst ((endMap A 1).app m) ((baseMap A e).app m)) i γ.edge).symm),
      (levelMap_ends _).1.symm.trans
        ((SSet.δ_naturality_apply (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2)) i η).trans
          ((congrArg _ hη₀).trans
            (SSet.δ_naturality_apply (startPinMap A e m) i γ.edge).symm)),
      (levelMap_ends _).2.symm.trans
        ((SSet.δ_naturality_apply (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2)) i η).trans
          (congrArg _ hη₁))⟩
  obtain ⟨hc₁, hs₁, he₁⟩ := hP 1
  obtain ⟨hc₀, hs₀, he₀⟩ := hP 0
  rw [γ.src_eq] at hc₁ hs₁
  rw [γ.tgt_eq] at hc₀ hs₀
  have h₁ : P 1 = pointEdge z := pinned_edge_ext
    (hc₁.trans (mapPoint_pinnedι_pointEdge z).symm) (hs₁.trans (startOf_pointEdge z).symm)
    ((he₁.trans hl₁).trans (endOf_pointEdge z).symm)
  have hpath : SSet.π₀.mk (pointEdge z) = SSet.π₀.mk (P 0) :=
    (congrArg SSet.π₀.mk h₁).symm.trans (SSet.π₀.sound (SSet.Edge.mk η rfl rfl))
  have hm₁ : markOf (pinnedMark Y) (endOf (P 0)) = pointEnd z :=
    (IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hpath.symm)).trans
      (markOf_endOf_pointEdge z)
  let r : (⟨baseVertex A e m⟩ : levelHomotopyBicat h) ⟶ ⟨pointEnd z⟩ :=
    ⟨P 0, (congrArg (markOf _) hs₀).trans (markOf_startPin z'), hm₁⟩
  obtain ⟨i₁⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := (isMarked_levelCells h).isPinned.segal 1)
    (p := ⟨pointEdge z⟩) (q := ⟨P 0⟩) hpath
  have hLM : mapPoint (pinnedι Y) (P 0) = mapPoint (pinnedι Y) (pointEdge z') :=
    hc₀.trans (mapPoint_pinnedι_pointEdge z').symm
  have key : ∀ w : Fin 2, mapPoint (pinnedι Y)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ w) (P 0)) = mapPoint (pinnedι Y)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ w) (pointEdge z')) := fun w => by
    rw [← levelMap_mapPoint, ← levelMap_mapPoint, hLM]
  have hst : startOf (P 0) = startOf (pointEdge z') := hs₀.trans (startOf_pointEdge z').symm
  obtain ⟨p, -, -, -, hp, -⟩ := exists_equivalence_of_pins (hrows := hrows) (hcols := hcols)
    (a := ⟨baseVertex A e m⟩) (a' := ⟨baseVertex A e m⟩) (key 0)
    (((congrArg (markOf _) (levelMap_ends (P 0)).1)).trans r.start_eq)
    ((congrArg (markOf _) (levelMap_ends (pointEdge z')).1).trans (markOf_startOf_pointEdge z'))
  obtain ⟨k', k, ⟨i₃⟩, ⟨i₄⟩, -, hk⟩ := exists_equivalence_of_pins (hrows := hrows) (hcols := hcols)
    (a := ⟨pointEnd z⟩) (a' := ⟨pointEnd z'⟩) (key 1)
    (((congrArg (markOf _) (levelMap_ends (P 0)).2)).trans hm₁)
    ((congrArg (markOf _) (levelMap_ends (pointEdge z')).2).trans (markOf_endOf_pointEdge z'))
  obtain ⟨j⟩ := exists_conj_iso (hrows := hrows) (hcols := hcols) hLM
    (by decide : (0 : Fin 2) ≤ 1) hp hk (f := r) (f₀ := pointArr h z')
    (eqToHom (congrArg HoPoint.mk (edgeOf_self (P 0))))
    (eqToHom (congrArg HoPoint.mk (edgeOf_self (pointEdge z'))))
  have hpid : p.edge = levelMap (SimplexCategory.σ (0 : Fin 1))
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) (P 0)) := by
    obtain ⟨hp, hp₀, hp₁⟩ := hp
    refine pinned_edge_ext (hp.trans (levelMap_mapPoint _ _ _)) ?_ ?_
    · exact hp₀.trans ((IsPinned.levelMap_levelMap (by decide) _).trans
        (levelMap_const_self _)).symm
    · refine hp₁.trans (Eq.trans ?_ ((IsPinned.levelMap_levelMap (by decide) _).trans
        (levelMap_const_self _)).symm)
      exact (levelMap_ends (pointEdge z')).1.trans (hst.symm.trans (levelMap_ends (P 0)).1.symm)
  obtain ⟨ip⟩ := nonempty_iso_id_of_eq_degenerate hrows hcols p _ hpid
  exact ⟨k, ⟨k', ⟨i₄.symm⟩, ⟨i₃.symm⟩⟩, ⟨isoOfCell i₁ ≪≫ j ≪≫
    Bicategory.whiskerRightIso ip _ ≪≫ Bicategory.leftUnitor _⟩⟩

end Bicat

variable (A e) in
/-- The point fibre of a symmetric monoidal diagram is special. -/
theorem isWeakEquivalence_pointFibre (hA : IsSymmetricMonoidal A) (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (pointFibre A e).map (SegalGamma.segalMorphism m β)) := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) :=
    fun m K => (hA.1 m).1.kanComplex_obj 0 K.unop
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hpt : IsIso (Pi.lift fun _ : Fin m => 𝟙 (Δ[0] : SSet.{u})) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      Limits.Pi.hom_ext _ _ fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact @isWeakEquivalence_pi_lift_hoPullback_map _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun β : Fin m => ((endMap A 1).naturality (SegalGamma.segalMorphism m β)).symm)
    (fun β : Fin m => ((baseMap A e).naturality (SegalGamma.segalMorphism m β)).symm)
    (kA _ _) this (kA _ _) (fun _ => kA _ _) (fun _ => this) (fun _ => kA _ _) (hA.2 m _)
    (@isWeakEquivalence_of_isIso _ _ _ hpt) (hA.2 m _)

end BraidedDualizability.FramedPart

end
