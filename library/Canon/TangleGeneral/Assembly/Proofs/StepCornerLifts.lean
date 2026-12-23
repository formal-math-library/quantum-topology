import Canon.Lemmas.HigherCat.KanFibration
import Canon.TangleGeneral.Glued.Proofs.PathConfigurations
import Canon.TangleGeneral.Assembly.Proofs.StepCornerClasses
import Canon.TangleGeneral.Values.Proofs.Pointed.CornerGlue

/-!
# Reading configurations with paths by lifting the paths

Configurations with a path from their value read in a space over the values, along a fibration,
are read at the ends of the lifts of these paths.  The lifts are unique up to homotopy, so the
component of a reading is that of any lift.

## Main definitions

* `TangleGeneral.Values.sidesInBoundary j`: the cube over the sides of the square, in the boundary
  of the cell.

## Main results

* `TangleGeneral.Values.exists_cornerReading`: **configurations of a step with their caps are
  read as corners in the plane.**
* `TangleGeneral.Glued.fibration_pathLift`: paths lift along fibrations from a start.
* `TangleGeneral.Glued.exists_pathReading`: **configurations with paths and chosen fillers are
  read at the ends of lifted paths.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (lift snd)
open SSet.modelCategoryQuillen
open HigherCat (pathSpace)

noncomputable section

namespace TangleGeneral.Glued

variable {W M : SSet.{0}} (res : W ⟶ M)

/-- A path read along `res`, with its start. -/
abbrev pathLift : pathSpace W ⟶ pullback res (pathSpace.ev M 0) :=
  pullback.lift (pathSpace.ev W 0) ((ihom Δ[1]).map res) (pathSpace.map_ev res 0).symm

/-- **Paths lift along a fibration from a start.** -/
theorem fibration_pathLift [Fibration res] : Fibration (pathLift res) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  constructor
  intro a b sq
  let i₀ : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have : Mono i₀ := SSet.stdSimplex.isTerminalObj₀.mono_from _
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{0}) i₀ (Λ[m + 1, k].ι)
  have han := SSet.anodyneExtensions_pushoutObjObjι sq₁₂ (SSet.anodyneExtensions.horn_ι k)
  have hi : ∀ K : SSet.{0}, i₀ ▷ K = snd _ _ ≫ pathSpace.incl K 0 := fun K ↦ by
    ext : 1
    · rw [CartesianMonoidalCategory.whiskerRight_fst, pathSpace.incl, Category.assoc,
        CartesianMonoidalCategory.lift_fst, SSet.comp_const, SSet.comp_const]
    · simp [pathSpace.incl]
  have w₀ : a ≫ pathSpace.ev W 0 = Λ[m + 1, k].ι ≫ b ≫ pullback.fst _ _ := by
    simpa [pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) sq.w
  have w₁ : a ≫ (ihom Δ[1]).map res = Λ[m + 1, k].ι ≫ b ≫ pullback.snd _ _ := by
    simpa [pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) sq.w
  let top : sq₁₂.pt ⟶ W := sq₁₂.isPushout.desc (MonoidalClosed.uncurry a)
    (snd _ _ ≫ b ≫ pullback.fst _ _) (by
      change i₀ ▷ _ ≫ MonoidalClosed.uncurry a = (Δ[0] : SSet.{0}) ◁ Λ[m + 1, k].ι ≫ _
      rw [hi, Category.assoc, ← pathSpace.comp_ev, w₀,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc])
  have hinl : sq₁₂.inl ≫ top = MonoidalClosed.uncurry a := sq₁₂.isPushout.inl_desc _ _ _
  have hinr : sq₁₂.inr ≫ top = snd _ _ ≫ b ≫ pullback.fst _ _ :=
    sq₁₂.isPushout.inr_desc _ _ _
  have h₁ : sq₁₂.inl ≫ sq₁₂.ι = (Δ[1] : SSet.{0}) ◁ Λ[m + 1, k].ι := sq₁₂.inl_ι
  have h₂ : sq₁₂.inr ≫ sq₁₂.ι = i₀ ▷ (Δ[m + 1] : SSet.{0}) := sq₁₂.inr_ι
  have : HasLiftingProperty sq₁₂.ι res :=
    han res (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have sq' : CommSq top sq₁₂.ι res (MonoidalClosed.uncurry (b ≫ pullback.snd _ _)) := ⟨by
    refine sq₁₂.isPushout.hom_ext ?_ ?_
    · rw [reassoc_of% hinl, reassoc_of% h₁, ← MonoidalClosed.uncurry_natural_right,
        ← MonoidalClosed.uncurry_natural_left, w₁]
    · rw [reassoc_of% hinr, reassoc_of% h₂, hi, Category.assoc, ← pathSpace.comp_ev,
        Category.assoc, ← pullback.condition]⟩
  refine ⟨⟨{ l := MonoidalClosed.curry sq'.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← MonoidalClosed.curry_natural_left, ← h₁, Category.assoc, sq'.fac_left, hinl,
      MonoidalClosed.curry_uncurry]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
      have h := congrArg
        (lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 (Δ[m + 1] : SSet.{0})) ≫ ·)
        ((reassoc_of% hi) _ sq'.lift)
      simp only [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp] at h
      rw [← h, ← h₂, Category.assoc, sq'.fac_left, hinr, CartesianMonoidalCategory.lift_snd_assoc,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← MonoidalClosed.curry_natural_right, sq'.fac_right,
        MonoidalClosed.curry_uncurry]

/-- Lifting paths is a trivial fibration. -/
theorem rlp_pathLift [Fibration res] [SSet.KanComplex M] :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (pathLift res) := by
  have := fibration_pathLift res
  have := fibration_pathSpace_ev (M := M) 0
  have h : (MorphismProperty.monomorphisms SSet.{0}).rlp (pullback.fst res (pathSpace.ev M 0)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback res _).flip
      (rlp_monomorphisms_of_isWeakEquivalence (HigherCat.isWeakEquivalence_pathSpace_ev M 0))
  refine rlp_monomorphisms_of_isWeakEquivalence (HigherCat.IsWeakEquivalence.of_comp_right
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_rlp h)) ?_)
  rw [pullback.lift_fst]
  exact HigherCat.isWeakEquivalence_pathSpace_ev W 0

variable {Y₀ C : SSet.{0}} (β : Y₀ ⟶ M) (g : Y₀ ⟶ W) (hg : g ≫ res = β) (κ : C ⟶ M)

/-- The path of a configuration, with a start in `W` given by `g`. -/
abbrev pathStartIn : withPaths β ⟶ pullback res (pathSpace.ev M 0) :=
  pullback.map β _ res _ g (𝟙 _) (𝟙 _) (by simp [hg]) (by simp)

include hg in
/-- **Reading at lifted paths**: configurations with a path and a filler at its end are read as
fillers in `W`, in the component of the end of every lift of the path. -/
theorem exists_pathReading [Fibration res] [SSet.KanComplex M] :
    ∃ r : pullback (pathEndValue β) κ ⟶ pullback res κ,
      r ≫ pullback.snd res κ = pullback.snd _ κ ∧
      ∀ (e : (pullback (pathEndValue β) κ : SSet.{0}) _⦋0⦌) (y : (pathSpace W) _⦋0⦌)
        (z : (pullback res κ : SSet.{0}) _⦋0⦌),
        (pathLift res).app (op ⦋0⦌) y =
          (pullback.fst _ κ ≫ pathStartIn res β g hg).app (op ⦋0⦌) e →
        (pullback.fst res κ).app (op ⦋0⦌) z = (pathSpace.ev W 1).app (op ⦋0⦌) y →
        (pullback.snd res κ).app (op ⦋0⦌) z = (pullback.snd _ κ).app (op ⦋0⦌) e →
        SSet.π₀.mk (r.app (op ⦋0⦌) e) = SSet.π₀.mk z := by
  let χ := pullback.fst (pathEndValue β) κ ≫ pathStartIn res β g hg
  let q := pullback.snd (pathLift res) χ
  have hq : (MorphismProperty.monomorphisms SSet.{0}).rlp q :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ χ) (rlp_pathLift res)
  have := hq (initial.to (pullback (pathEndValue β) κ : SSet.{0}))
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (initial.to _) (initial.to _) q (𝟙 (pullback (pathEndValue β) κ)) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let glue : pullback (pathLift res) χ ⟶ pullback res κ :=
    pullback.lift (pullback.fst _ _ ≫ pathSpace.ev W 1) (q ≫ pullback.snd _ κ) (by
      have h := congrArg (· ≫ pullback.snd res _ ≫ pathSpace.ev M 1)
        (pullback.condition (f := pathLift res) (g := χ))
      simp only [χ, Category.assoc, pullback.lift_snd_assoc,
        pathSpace.map_ev, Category.id_comp] at h
      rw [Category.assoc, h, Category.assoc, ← pullback.condition])
  refine ⟨sq.lift ≫ glue, by rw [Category.assoc, pullback.lift_snd, sq.fac_right_assoc,
    Category.id_comp], fun e y z hy hz hz' ↦ ?_⟩
  obtain ⟨d, hd, hd'⟩ := Types.exists_of_isPullback
    ((IsPullback.of_hasPullback (pathLift res) χ).map ((evaluation _ _).obj (op ⦋0⦌))) y e hy
  simp only [evaluation_obj_map, evaluation_obj_obj] at hd hd'
  have hs : SSet.π₀.mk (sq.lift.app (op ⦋0⦌) e) = SSet.π₀.mk d := by
    refine (Canon.IsWeakEquivalence.of_rlp hq).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, sq.fac_right]
    exact congrArg SSet.π₀.mk hd'.symm
  have hglue : glue.app (op ⦋0⦌) d = z := by
    refine Types.ext_of_isPullback
      ((IsPullback.of_hasPullback res κ).map ((evaluation _ _).obj (op ⦋0⦌))) ?_ ?_
    · simp only [evaluation_obj_map]
      rw [← NatTrans.comp_app_apply, pullback.lift_fst, NatTrans.comp_app_apply, hd, hz]
    · simp only [evaluation_obj_map]
      rw [← NatTrans.comp_app_apply, pullback.lift_snd, NatTrans.comp_app_apply, hz']
      exact congrArg _ hd'
  rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk glue, hs, SSet.mapπ₀_mk, hglue]

end TangleGeneral.Glued

namespace TangleGeneral.Values

open HigherCat hiding cellIndex
open CobordismLow (Local.cornerBoundary Local.cornerBoundary_le Local.pairCorner)
open Canon (mapSpace)

/-- The cube over a part lies in the sides of the cube. -/
theorem cubeSides_mem_map {W : Local.Diagram 2} (S : Local.Sub W) (j : ℕ)
    {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj S.toDiagram).obj d).obj l) :
    (cubeSides j S).Mem ((((cube j).map S.ι).app d).app l z) := by
  induction j with
  | zero => exact z.2
  | succ j ih => exact Or.inr (ih z.2)

/-- The cube over the sides of the square, in the boundary of the cell. -/
def sidesInBoundary (j : ℕ) :
    (cube j).obj (faceTrace Local.cornerBoundary squareFace squareFace_mem).toDiagram ⟶
      HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2)) :=
  Local.Sub.lift ((cube j).map (faceTrace Local.cornerBoundary squareFace squareFace_mem).ι)
      (cubeSides j (faceTrace Local.cornerBoundary squareFace squareFace_mem))
      (cubeSides_mem_map _ j) ≫ @inv _ _ _ _ (squareBoundary j) (isIso_squareBoundary j)

/-- In the cell they are the sides. -/
theorem sidesInBoundary_ι (j : ℕ) :
    sidesInBoundary j ≫ HigherCat.representableBoundaryι _ = sidesInCell j := by
  have := isIso_squareBoundary j
  rw [sidesInBoundary, sidesInCell, Category.assoc, Iso.eq_comp_inv, Category.assoc,
    Category.assoc, show HigherCat.representableBoundaryι _ ≫ (squareCell j).hom =
      squareBoundary j ≫ (cubeSides j _).ι from rfl, IsIso.inv_hom_id_assoc]
  rfl

variable {j : ℕ} {Z : Local.Diagram (j + 2)} {Y : SSet.{0}}
  (β : Y ⟶ mapSpace (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) Z)
  (g : Y ⟶ mapSpace ((cube j).obj (shape Local.cornerBoundary).toDiagram) Z)
  (hg : g ≫ mapSpace.precomp ((cube j).map
      (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) Z =
    β ≫ mapSpace.precomp (sidesInBoundary j) Z)

/-- A configuration with a path, read on the sides of the square, as a start to lift from. -/
abbrev sidesStart : Glued.withPaths β ⟶ pullback
    (mapSpace.precomp ((cube j).map
      (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) Z) (pathSpace.ev _ 0) :=
  pullback.map β _ _ _ g ((ihom Δ[1]).map (mapSpace.precomp (sidesInBoundary j) Z))
    (mapSpace.precomp (sidesInBoundary j) Z) hg.symm (pathSpace.map_ev _ 0).symm

include hg in
/-- **Configurations with caps as corners in the plane**: the cap of a configuration with a path
and a lift of the path to the cube over the boundary of the corner glue to a corner, in the
component of the reading. -/
theorem exists_cornerReading (hZ : Canon.IsInjectivelyFibrant Z) :
    ∃ r : pullback (Glued.pathEndValue β)
        (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) ⟶
      mapSpace (shape Local.pairCorner).toDiagram (plane j Z),
      ∀ (e : (pullback (Glued.pathEndValue β)
          (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) : SSet.{0}) _⦋0⦌)
        (y : (pathSpace (mapSpace ((cube j).obj (shape Local.cornerBoundary).toDiagram) Z)) _⦋0⦌)
        (u : (mapSpace ((cube j).obj (shape Local.pairCorner).toDiagram) Z) _⦋0⦌),
        (Glued.pathLift (mapSpace.precomp ((cube j).map
            (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) Z)).app (op ⦋0⦌) y =
          (pullback.fst _ _ ≫ sidesStart β g hg).app (op ⦋0⦌) e →
        (mapSpace.precomp ((cube j).map (shapeMap Local.cornerBoundary_le)) Z).app (op ⦋0⦌) u =
          (pathSpace.ev _ 1).app (op ⦋0⦌) y →
        (mapSpace.precomp (cornerCell j) Z).app (op ⦋0⦌) u = (pullback.snd (Glued.pathEndValue β)
          (mapSpace.precomp (HigherCat.representableBoundaryι _) Z)).app (op ⦋0⦌) e →
        SSet.π₀.mk (r.app (op ⦋0⦌) e) = SSet.π₀.mk ((cubeMaps j _ Z).hom.app (op ⦋0⦌) u) := by
  let res := mapSpace.precomp ((cube j).map
    (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) Z
  let s := mapSpace.precomp (sidesInBoundary j) Z
  have : Fibration res := by
    have hm : Mono (faceTraceMap Local.cornerBoundary squareFace squareFace_mem) :=
      (NatTrans.mono_iff_mono_app _).2 fun d ↦ (NatTrans.mono_iff_mono_app _).2 fun l ↦
        (mono_iff_injective _).2 fun a a' e ↦
          Subtype.ext (squareFace_comp_injective _ _ (congrArg (fun q ↦ q.1) e))
    have := mono_cube_map j (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)
    exact Canon.mapSpace.fibration_precomp _ hZ
  have := Canon.mapSpace.kanComplex
    (X := (cube j).obj (faceTrace Local.cornerBoundary squareFace squareFace_mem).toDiagram) hZ
  obtain ⟨r₀, -, hr⟩ := Glued.exists_pathReading res (β ≫ s) g hg
    (mapSpace.precomp (sidesInCell j) Z)
  let W := Glued.withPaths β
  let m : W ⟶ Glued.withPaths (β ≫ s) :=
    pullback.map β _ _ _ (𝟙 _) ((ihom Δ[1]).map s) s (by simp) (pathSpace.map_ev s 0).symm
  let m' : pullback (Glued.pathEndValue β)
      (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) ⟶
      pullback (Glued.pathEndValue (β ≫ s)) (mapSpace.precomp (sidesInCell j) Z) :=
    pullback.map _ _ _ _ m (𝟙 _) s (by
      simp only [Glued.pathEndValue, m, pullback.map, Category.assoc, pullback.lift_snd_assoc,
        pathSpace.map_ev])
      (by rw [Category.id_comp, ← sidesInBoundary_ι, Canon.mapSpace.precomp_comp])
  refine ⟨m' ≫ r₀ ≫ (isPullback_cubeCorner j Z).isoPullback.inv ≫ (cubeMaps j _ Z).hom,
    fun e y u hy hu hu' ↦ ?_⟩
  let z := (isPullback_cubeCorner j Z).isoPullback.hom.app (op ⦋0⦌) u
  have hstart : m' ≫ pullback.fst _ _ ≫ Glued.pathStartIn res (β ≫ s) g hg =
      pullback.fst _ _ ≫ sidesStart β g hg := by
    simp only [m', pullback.map, pullback.lift_fst_assoc, Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [sidesStart, Glued.pathStartIn, pullback.map, m, Category.assoc, pullback.lift_fst]
      erw [pullback.lift_fst_assoc, pullback.lift_fst]
      rw [Category.comp_id]
    · simp only [sidesStart, Glued.pathStartIn, pullback.map, m, Category.assoc, pullback.lift_snd]
      erw [pullback.lift_snd_assoc, pullback.lift_snd]
      rw [Category.comp_id]
  have h := hr (m'.app (op ⦋0⦌) e) y z (hy.trans ?_) ?_ ?_
  · rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, ← SSet.mapπ₀_mk
      ((isPullback_cubeCorner j Z).isoPullback.inv ≫ (cubeMaps j _ Z).hom), h, SSet.mapπ₀_mk,
      NatTrans.comp_app_apply, ← NatTrans.comp_app_apply _
        (isPullback_cubeCorner j Z).isoPullback.inv, Iso.hom_inv_id]
    rfl
  · rw [← NatTrans.comp_app_apply m', hstart]
  · rw [← NatTrans.comp_app_apply, IsPullback.isoPullback_hom_fst, hu]
  · rw [← NatTrans.comp_app_apply, IsPullback.isoPullback_hom_snd, hu', ← NatTrans.comp_app_apply]
    have h : m' ≫ pullback.snd (Glued.pathEndValue (β ≫ s)) (mapSpace.precomp (sidesInCell j) Z) =
        pullback.snd (Glued.pathEndValue β)
          (mapSpace.precomp (HigherCat.representableBoundaryι _) Z) :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    rw [h]

end TangleGeneral.Values

end
