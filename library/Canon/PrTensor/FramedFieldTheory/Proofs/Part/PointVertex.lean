/-
Vertices of the point fibre from 1-morphisms out of the unit.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointFibre

/-!
# Every 1-morphism out of the unit is a vertex of the point fibre

A pinned edge starting at the image of the unit gives a vertex of the point fibre with the same
cell and the same start pin. The two edges differ by the pins of their targets, so the given one
is the edge of the vertex followed by an equivalence.

## Main results

* `BraidedDualizability.FramedPart.exists_vertex_of_pin`: a vertex with given cell and start pin.
* `BraidedDualizability.FramedPart.exists_pointArr_comp_iso`: every 1-morphism out of the unit
  is the edge of a vertex followed by an equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {m : SegalGamma}

/-- A pinned vertex lies in the component of its mark. -/
theorem π₀_mk_mapPoint_pinnedι {Y : SimplicialObject (SimplicialObject SSet.{u})}
    [SSet.KanComplex ((Y _⦋0⦌) _⦋0⦌)] (y : levelPoint (pinned Y) 0) :
    SSet.π₀.mk (mapPoint (pinnedι Y) y) = SSet.π₀.mk (markOf (pinnedMark Y) y) := by
  have := π₀_mk_app_eq (vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌) _⦋0⦌) (0 : Fin 1))
    (π₀_fst_eq_π₀_snd (f := ((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌))
      (g := ((markLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌)) y)
  refine Eq.trans (congrArg SSet.π₀.mk (levelMap_const_self (mapPoint (pinnedι Y) y)).symm)
    (this.trans (congrArg SSet.π₀.mk ?_))
  refine (ConcreteCategory.congr_hom (congrArg (fun k => k.app (op ⦋0⦌))
    (vertexPower.map_π (a := op ⦋0⦌) ((pointsMap (Y _⦋0⦌)).app (op ⦋0⦌)) (0 : Fin 1)))
    ((hoPullback.snd _ _).app (op ⦋0⦌) y)).trans ?_
  show ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)
      ((discreteVertexMap id).app (op ⦋0⦌) (markOf (pinnedMark Y) y)) = _
  rw [discreteVertexMap_app_zero, SimplexCategory.const_eq_id, op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- A cell with a pin of its source marked by the image of the unit is a vertex of the point
fibre. -/
theorem exists_vertex_of_pin (c : levelPoint ((A.obj m).cells 1) 1)
    (s : levelPoint (pinned ((A.obj m).cells 1)) 0) (hs : mapPoint (pinnedι _) s = startOf c)
    (hm : markOf (pinnedMark _) s = baseVertex A e m) :
    ∃ z : ((pointFibre A e).obj m) _⦋0⦌, pointCell z = c ∧ startPin z = s := by
  let Y := (A.obj m).cells 1
  let B := (Y _⦋0⦌) _⦋0⦌
  let D := (discreteSpace (levelPoint Y 0)).obj (op ⦋0⦌)
  let proj := vertexPower.π (op ⦋0⦌) B (0 : Fin 1)
  let r : Δ[0] ⟶ pathSpace B :=
    SSet.const s ≫ pinsApp (op ⦋0⦌) (op ⦋0⦌) ≫ (ihom Δ[1]).map proj
  have hleg : ((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌) ≫ proj = 𝟙 B := by
    change ((Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)) = 𝟙 _
    rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
    rfl
  have hleg' : proj ≫ ((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌) = 𝟙 _ :=
    vertexPower.hom_ext fun v => by
      obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [Category.assoc, hleg, Category.comp_id, Category.id_comp]
  have hmark : SSet.const s ≫ marksApp (op ⦋0⦌) (op ⦋0⦌) ≫
      vertexPower.π (op ⦋0⦌) D (0 : Fin 1) = (SSet.const (baseVertex A e m) : Δ[0] ⟶ D) := by
    have h : (SSet.const s : Δ[0] ⟶ _) ≫ ((pinnedMark Y).app (op ⦋0⦌)) =
        (SSet.const (baseVertex A e m) : Δ[0] ⟶ D) :=
      (SSet.const_comp _ _).trans (congrArg SSet.const hm)
    exact h
  have hend : (endMap A 1).app m = (Y.map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋0⦌) := rfl
  have h₀ : SSet.const c ≫ (endMap A 1).app m = r ≫ pathSpace.ev _ 0 := by
    simp only [r, Category.assoc, pathSpace.map_ev, pinsApp_ev_zero_assoc]
    rw [hleg, Category.comp_id, hend]
    exact (SSet.const_comp _ _).trans
      ((congrArg SSet.const hs.symm).trans (SSet.const_comp _ _).symm)
  have h₁ : SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) ≫ (baseMap A e).app m =
      r ≫ pathSpace.ev _ 1 := by
    simp only [r, Category.assoc, pathSpace.map_ev, pinsApp_ev_one_assoc]
    have hπ : ((markLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌) ≫ proj =
        vertexPower.π (op ⦋0⦌) D (0 : Fin 1) ≫ (pointsMap (Y _⦋0⦌)).app (op ⦋0⦌) :=
      vertexPower.map_π _ _
    rw [hπ, reassoc_of% hmark, SSet.const_comp, SSet.const_comp]
    refine congrArg SSet.const (Eq.trans (b := baseVertex A e m) (const_app_vertex _ _) ?_)
    show baseVertex A e m = ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)
      ((discreteVertexMap id).app (op ⦋0⦌) (baseVertex A e m))
    rw [discreteVertexMap_app_zero, SimplexCategory.const_eq_id, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  let z := hoPullback.mk (f := (endMap A 1).app m) (g := (baseMap A e).app m) (SSet.const c)
    (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) r h₀ h₁
  refine ⟨SSet.yonedaEquiv z, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const c))
  · suffices h : z ≫ startPinMap A e m = SSet.const s from
      (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const s))
    refine pinned_hom_ext_components ?_ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (hoPullback.map_fst _ _ _ rfl
        (const_comp_vertexLeg (baseVertex A e m)))).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (hoPullback.mk_fst _ _ _ _ _)).trans ?_
      exact (SSet.const_comp _ _).trans
        ((congrArg SSet.const hs.symm).trans (SSet.const_comp _ _).symm) 
    · refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (hoPullback.map_snd _ _ _ rfl
        (const_comp_vertexLeg (baseVertex A e m)))).trans ?_)
      refine vertexPower.hom_ext fun v => ?_
      obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
      simp only [Category.assoc]
      rw [hmark]
      exact (congrArg (z ≫ ·) (SSet.comp_const
        (hoPullback.snd ((endMap A 1).app m) ((baseMap A e).app m)) _)).trans (SSet.comp_const _ _)
    · refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (hoPullback.map_path _ _ _ rfl
        (const_comp_vertexLeg (baseVertex A e m)))).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).trans ?_
      exact ((Category.assoc _ _ _).trans
          (congrArg (SSet.const s ≫ ·) (Category.assoc _ _ _))).trans
        (congrArg (fun t => SSet.const s ≫ pinsApp (op ⦋0⦌) (op ⦋0⦌) ≫ t)
          ((((ihom Δ[1]).map_comp _ _).symm.trans (congrArg (ihom Δ[1]).map hleg')).trans
            ((ihom Δ[1]).map_id _)) |>.trans (congrArg (SSet.const s ≫ ·) (Category.comp_id _)))

/-- **Every 1-morphism out of the unit is the edge of a vertex followed by an equivalence.** -/
theorem exists_pointArr_comp_iso (h : IsNUpleSegal (A.obj m))
    {x : levelHomotopyBicat h} (f : (⟨baseVertex A e m⟩ : levelHomotopyBicat h) ⟶ x) :
    ∃ (z : ((pointFibre A e).obj m) _⦋0⦌) (w : (⟨pointEnd z⟩ : levelHomotopyBicat h) ⟶ x),
      IsInvertible w ∧ Nonempty (f ≅ pointArr h z ≫ w) ∧
        SSet.π₀.mk (pointEnd z) = SSet.π₀.mk x.mark := by
  let Y := (A.obj m).cells 1
  have hrows : ∀ a, IsSegalSpace (Y.obj a) := fun a => h.isSegalSpace_cells_row (by omega) a
  have hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b) := fun b =>
    h.isSegalSpace_cells_column one_pos (by omega) b
  obtain ⟨z, hz, hs⟩ := exists_vertex_of_pin (e := e) (mapPoint (pinnedι Y) f.edge)
    (startOf f.edge) (levelMap_mapPoint _ _ _).symm f.start_eq
  have hc : mapPoint (pinnedι Y) f.edge = mapPoint (pinnedι Y) (pointEdge z) :=
    hz.symm.trans (mapPoint_pinnedι_pointEdge z).symm
  have key : ∀ v : Fin 2, mapPoint (pinnedι Y)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) f.edge) = mapPoint (pinnedι Y)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (pointEdge z)) := fun v => by
    rw [← levelMap_mapPoint, ← levelMap_mapPoint, hc]
  have hst : startOf f.edge = startOf (pointEdge z) := hs.symm.trans (startOf_pointEdge z).symm
  obtain ⟨p, -, -, -, hp, -⟩ := exists_equivalence_of_pins (hrows := hrows) (hcols := hcols)
    (a := ⟨baseVertex A e m⟩) (a' := ⟨baseVertex A e m⟩) (key 0)
    ((congrArg (markOf _) (levelMap_ends f.edge).1).trans f.start_eq)
    ((congrArg (markOf _) (levelMap_ends (pointEdge z)).1).trans (markOf_startOf_pointEdge z))
  obtain ⟨k', k, ⟨i₃⟩, ⟨i₄⟩, hk', hk⟩ := exists_equivalence_of_pins (hrows := hrows)
    (hcols := hcols) (a := x) (a' := ⟨pointEnd z⟩) (key 1)
    ((congrArg (markOf _) (levelMap_ends f.edge).2).trans f.end_eq)
    ((congrArg (markOf _) (levelMap_ends (pointEdge z)).2).trans (markOf_endOf_pointEdge z))
  obtain ⟨j⟩ := exists_conj_iso (hrows := hrows) (hcols := hcols) hc
    (by decide : (0 : Fin 2) ≤ 1) hp hk (f := f) (f₀ := pointArr h z)
    (eqToHom (congrArg HoPoint.mk (edgeOf_self f.edge)))
    (eqToHom (congrArg HoPoint.mk (edgeOf_self (pointEdge z))))
  have hpid : p.edge = levelMap (SimplexCategory.σ (0 : Fin 1))
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) f.edge) := by
    obtain ⟨hp, hp₀, hp₁⟩ := hp
    refine pinned_edge_ext (hp.trans (levelMap_mapPoint _ _ _)) ?_ ?_
    · exact hp₀.trans ((IsPinned.levelMap_levelMap (by decide) _).trans
        (levelMap_const_self _)).symm
    · refine hp₁.trans (Eq.trans ?_ ((IsPinned.levelMap_levelMap (by decide) _).trans
        (levelMap_const_self _)).symm)
      exact (levelMap_ends _).1.trans (hst.symm.trans (levelMap_ends _).1.symm)
  obtain ⟨ip⟩ := nonempty_iso_id_of_eq_degenerate hrows hcols p _ hpid
  refine ⟨z, k, ⟨k', ⟨i₄.symm⟩, ⟨i₃.symm⟩⟩,
    ⟨j ≪≫ Bicategory.whiskerRightIso ip _ ≪≫ Bicategory.leftUnitor _⟩, ?_⟩
  refine ((congrArg SSet.π₀.mk (markOf_endOf_pointEdge z)).symm.trans ?_).trans
    (congrArg SSet.π₀.mk f.end_eq)
  have := (hrows (op ⦋0⦌)).1 0
  rw [← π₀_mk_mapPoint_pinnedι, ← π₀_mk_mapPoint_pinnedι, endOf, endOf, ← levelMap_mapPoint,
    ← levelMap_mapPoint, hc]

end BraidedDualizability.FramedPart

end
