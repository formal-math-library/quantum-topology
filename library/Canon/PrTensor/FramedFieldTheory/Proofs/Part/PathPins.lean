/-
Pinned cells of spaces of paths.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointFibre
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Power

/-!
# Paths of pinned cells

A path of cells of a bisimplicial space, with paths of marks and paths of pins, is a pinned cell
of the power by `Δ[1]`, whose marks are the paths of marks and whose two ends are the pinned cells
of the ends. The constant paths are a section of both ends.

## Main definitions and results

* `BraidedDualizability.FramedPart.pathsEv`, `powerConst_pathsEv`.
* `BraidedDualizability.FramedPart.pathPin`: the pinned cell of a path of pinned cells.
* `imageAt_pathPin`, `marksOf_rowAt_pathPin`: its ends and its marks.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FramedPart

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- An end of the paths of a bisimplicial space. -/
def pathsEv (Y : SimplicialObject (SimplicialObject SSet.{u})) (i : Fin 2) :
    FFT.powerSpace Δ[1] Y ⟶ Y where
  app a :=
    { app b := pathSpace.ev ((Y.obj a).obj b) i
      naturality _ _ θ := pathSpace.map_ev ((Y.obj a).map θ) i }
  naturality _ _ θ := NatTrans.ext (funext fun b => pathSpace.map_ev ((Y.map θ).app b) i)

/-- Constant paths have their point at both ends. -/
theorem powerConst_pathsEv (i : Fin 2) : FFT.powerConst Δ[1] Y ≫ pathsEv Y i = 𝟙 Y :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => pathSpace.const_ev _ i))

/-- A constant path as a family of points. -/
theorem mapPoint_powerConst (x : levelPoint Y 0) :
    mapPoint (FFT.powerConst Δ[1] Y) x = FFT.familyPoint (SSet.const x : Δ[1] ⟶ _) := by
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (pathSpace.const_comp_const x))
  exact (congrArg ((pathSpace.const _).app (op ⦋0⦌)) (SSet.yonedaEquiv_const x).symm).trans
    (SSet.yonedaEquiv_comp _ _).symm

/-- An end of a family of paths, read as a path. -/
theorem ofHom_swapPath_ev {Z : SSet.{u}} (γ : Δ[1] ⟶ pathSpace Z) (i : Fin 2) :
    pathSpace.ofHom (FFT.swapPath γ ≫ pathSpace.ev Z i) = intervalVertex i ≫ γ := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.ofHom, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    whiskerLeft_intervalVertex, pathSpace.comp_ev, FFT.swapPath, MonoidalClosed.uncurry_curry,
    Category.assoc]
  refine congrArg (fst Δ[1] Δ[0] ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
  refine congrArg (· ≫ _) ?_
  ext : 1 <;> simp [pathSpace.incl]

variable {a b : ℕ}

/-- The degenerate cells on the marks. -/
abbrev markDegeneracy (Y : SimplicialObject (SimplicialObject SSet.{u})) (b : ℕ) :
    (Y _⦋0⦌) _⦋0⦌ ⟶ (Y _⦋0⦌) _⦋b⦌ :=
  (Y _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op

theorem markDegeneracy_zero : markDegeneracy Y 0 = 𝟙 _ := by
  rw [markDegeneracy, SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]

/-- The marks as degenerate cells, at a point. -/
theorem pointsMap_app_apply (Z : SimplicialObject SSet.{u}) (x : (Z _⦋0⦌) _⦋0⦌) :
    ((pointsMap Z).app (op ⦋b⦌)).app (op ⦋0⦌) x =
      (Z.map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) x :=
  congrArg ((Z.map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op).app (op ⦋0⦌))
    (discreteVertexMap_app_zero id x)

variable (c : Δ[1] ⟶ (Y _⦋a⦌) _⦋b⦌) (q : Fin (a + 1) → (Δ[1] ⟶ (Y _⦋0⦌) _⦋0⦌))
  (γ : Fin (a + 1) → (Δ[1] ⟶ pathSpace ((Y _⦋0⦌) _⦋b⦌)))
  (h₀ : ∀ v, c ≫ vertexApp Y (op ⦋a⦌) (op ⦋b⦌) v = γ v ≫ pathSpace.ev _ 0)
  (h₁ : ∀ v, q v ≫ markDegeneracy Y b = γ v ≫ pathSpace.ev _ 1)

/-- The marks of a path of pinned cells. -/
abbrev pathMarks : Δ[0] ⟶ (vertexPower.obj (op ⦋a⦌)).obj
    ((discreteSpace (levelPoint (FFT.powerSpace Δ[1] Y) 0)).obj (op ⦋b⦌)) :=
  vertexPower.lift _ fun v => SSet.const (FFT.familyPoint (q v))

/-- The paths of a path of pinned cells. -/
abbrev pathPaths : Δ[0] ⟶
    pathSpace ((vertexPower.obj (op ⦋a⦌)).obj (pathSpace ((Y _⦋0⦌) _⦋b⦌))) :=
  pathSpace.ofHom (vertexPower.lift _ fun v => FFT.swapPath (γ v))

theorem pathPaths_ev (t : Fin 2) :
    pathPaths γ ≫ pathSpace.ev _ t = vertexPower.lift _ fun v =>
      MonoidalClosed.curry (fst Δ[1] Δ[0] ≫ γ v ≫ pathSpace.ev _ t) := by
  refine vertexPower.hom_ext fun v => ?_
  rw [vertexPower.lift_π, ← FFT.swapPath_end, pathSpace.ofHom_ev, Category.assoc,
    vertexPower.lift_π]

/-- **The pinned cell of a path of pinned cells.** -/
def pathPin : ((pinned (FFT.powerSpace Δ[1] Y) _⦋a⦌) _⦋b⦌) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk
    (f := ((vertexLeg (FFT.powerSpace Δ[1] Y)).app (op ⦋a⦌)).app (op ⦋b⦌))
    (g := ((markLeg (FFT.powerSpace Δ[1] Y)).app (op ⦋a⦌)).app (op ⦋b⦌))
    (pathSpace.ofHom c) (pathMarks q) (pathPaths γ)
    (by
      refine Eq.trans (vertexPower.hom_ext fun v => ?_) (pathPaths_ev γ 0).symm
      refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
      rw [← h₀]
      refine Eq.trans ?_ (FFT.curry_fst_comp c (vertexApp Y (op ⦋a⦌) (op ⦋b⦌) v))
      exact congrArg (pathSpace.ofHom c ≫ ·) (vertexPower.lift_π _ _))
    (by
      refine Eq.trans (vertexPower.hom_ext fun v => ?_) (pathPaths_ev γ 1).symm
      refine Eq.trans ?_ (vertexPower.lift_π _ _).symm
      rw [← h₁]
      refine Eq.trans ((Category.assoc _ _ _).trans
        (congrArg (pathMarks q ≫ ·) (vertexPower.map_π _ _))) ?_
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (vertexPower.lift_π _ _))).trans ?_
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      refine (congrArg _ (SSet.yonedaEquiv_const _)).trans ((pointsMap_app_apply _ _).trans ?_)
      exact FFT.familyPoint_comp (q v) (markDegeneracy Y b)))

/-- **The ends of a path of pinned cells.** -/
theorem imageAt_pathPin (i : Fin 2) {P : ((pinned Y _⦋a⦌) _⦋b⦌) _⦋0⦌}
    (hc : SSet.const P ≫ ((pinnedι Y).app (op ⦋a⦌)).app (op ⦋b⦌) = intervalVertex i ≫ c)
    (hq : ∀ v, SSet.const P ≫ marksApp (op ⦋a⦌) (op ⦋b⦌) ≫ vertexPower.π (op ⦋a⦌) _ v =
      (SSet.const (X := Δ[0]) (SSet.yonedaEquiv (intervalVertex i ≫ q v) : levelPoint Y 0) :
        Δ[0] ⟶ (discreteSpace (levelPoint Y 0)).obj (op ⦋b⦌)))
    (hγ : ∀ v, SSet.const P ≫ pinsApp (op ⦋a⦌) (op ⦋b⦌) ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v) = intervalVertex i ≫ γ v) :
    imageAt (pinnedMap (pathsEv Y i)) (pathPin c q γ h₀ h₁) = P := by
  refine eq_of_const_eq ?_
  let φ := ((pinnedMap (pathsEv Y i)).app (op ⦋a⦌)).app (op ⦋b⦌)
  have hφ : (SSet.const (imageAt (pinnedMap (pathsEv Y i)) (pathPin c q γ h₀ h₁)) : Δ[0] ⟶ _) =
      SSet.const (pathPin c q γ h₀ h₁) ≫ φ := (SSet.const_comp _ _).symm
  refine hφ.trans ((congrArg (· ≫ φ) (eq_const_yonedaEquiv _).symm).trans ?_)
  have hv := congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋b⦌)) (vertexLeg_naturality (pathsEv Y i))
  have hm := congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋b⦌)) (markLeg_naturality (pathsEv Y i))
  refine pinned_hom_ext_components ?_ (vertexPower.hom_ext fun v => ?_)
    (pathSpace_power_hom_ext fun v => ?_)
  · refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _ hv hm)).trans ?_)
    refine (hoPullback.mk_fst_assoc _ _ _ _ _ _).trans (Eq.trans ?_ hc.symm)
    exact pathSpace.ofHom_ev c i
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (hq v)).symm
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (fun t => _ ≫ t) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hoPullback.map_snd _ _ _ hv hm)).trans (Category.assoc _ _ _)))).trans ?_
    refine (hoPullback.mk_snd_assoc _ _ _ _ _ _).trans ?_
    refine (congrArg (pathMarks q ≫ ·) (vertexPower.map_π _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (vertexPower.lift_π _ _)).trans ?_))
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (pathSpace.ofHom_ev (q v) i))
  · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (hγ v)).symm
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (fun t => _ ≫ t) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hoPullback.map_path _ _ _ hv hm)).trans (Category.assoc _ _ _)))).trans ?_
    refine (hoPullback.mk_path_assoc _ _ _ _ _ _).trans ?_
    refine (congrArg (pathPaths γ ≫ ·) ((ihom Δ[1]).map_comp _ _).symm).trans ?_
    refine (pathSpace.ofHom_map _ _).trans ((congrArg pathSpace.ofHom ?_).trans
      (ofHom_swapPath_ev (γ v) i))
    refine (congrArg (_ ≫ ·) (vertexPower.map_π _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (vertexPower.lift_π _ _))

/-- The marks of the rows of a path of pinned cells. -/
theorem marksOf_rowAt_pathPin (θ : ⦋0⦌ ⟶ ⦋b⦌) (v : Fin (a + 1)) :
    marksOf (rowAt θ (pathPin c q γ h₀ h₁)) v = FFT.familyPoint (q v) := by
  let W := FFT.powerSpace Δ[1] Y
  refine (congrFun (congrArg (fun t => t.app (op ⦋0⦌) (pathPin c q γ h₀ h₁))
    (((marksLeg W).app (op ⦋a⦌)).naturality θ.op)) v).trans ?_
  change (vertexPower.π (op ⦋a⦌) (discrete.obj (levelPoint W 0)) v).app (op ⦋0⦌)
    ((hoPullback.snd (((vertexLeg W).app (op ⦋a⦌)).app (op ⦋b⦌))
      (((markLeg W).app (op ⦋a⦌)).app (op ⦋b⦌))).app (op ⦋0⦌) _) = _
  refine (congrArg ((vertexPower.π (op ⦋a⦌) _ v).app (op ⦋0⦌))
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _)))).trans ?_
  exact FFT.π_app_yonedaEquiv_lift_const (op ⦋a⦌) (fun w => FFT.familyPoint (q w)) v

end BraidedDualizability.FramedPart

end
