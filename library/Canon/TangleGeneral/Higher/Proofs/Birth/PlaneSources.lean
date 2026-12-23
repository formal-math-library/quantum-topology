import Canon.TangleGeneral.Higher.Proofs.Birth.Chain
import Canon.TangleGeneral.Higher.Proofs.Birth.LocalLevels
import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelGraph
import Canon.TangleGeneral.Higher.Proofs.Meets.TurnLift
import Canon.TangleGeneral.Higher.Proofs.Pairs.StartEnd

/-!
# Parameters of a meet from sources over fields of planes

Natural fields of planes over the data of families, with labels whose tangent planes lie over them,
give turns of caps: the turns of the labels onto these planes taken horizontally.  They start at the
complements of the orthogonal projections onto the planes, so smoothly, and when the planes are
those of frames of a meet they lift naturally to parameters of the meet.

## Main definitions

* `TangleGeneral.Higher.PlaneSources S r`: natural fields of planes with labels over them.
* `TangleGeneral.Higher.PlaneSources.turns`: **their turns of caps.**
* `TangleGeneral.Higher.PlaneSources.InMeet`: the planes are those of frames of a meet.
* `TangleGeneral.Higher.PlaneSources.frames`: **the parameters of the families.**

## Main results

* `TangleGeneral.Higher.PlaneSources.range_startDir_frames`: they start at the planes.
* `TangleGeneral.Higher.PlaneSources.plane_frames`: their planes are the turns.
* `TangleGeneral.Higher.PlaneSources.frames_congr`: **they see the paths and the planes alone.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle HigherCat
open TangleGeneral.Labels (baseMap PathSpace pathStart)
open TangleGeneral.Continuous
open scoped ContDiff InnerProductSpace unitInterval

noncomputable section

namespace TangleGeneral.Higher

universe u

variable {k n : ℕ}

/-- **The starting frame spans the plane whose horizontal copy the starting plane is.** -/
theorem range_startDir_of_plane_zero (f : CapFrames k n)
    {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hP : ∀ u, P (P u) = P u)
    (h : ((CapFrames.plane f).1 0).1 = 1 - rangeStarProjection (flatProjection P)) :
    LinearMap.range (startDir f).toLinearMap = LinearMap.range P.toLinearMap := by
  have hF := isIdempotentElem_flatProjection (k := k) (n := n) hP
  have hker : ∀ u, u ∈ LinearMap.range ((euclidVectorL (k + (n + 1))).comp (f.1 0)).toLinearMap ↔
      flatProjection P u = u := fun u ↦ by
    rw [← Submodule.orthogonal_orthogonal
        (LinearMap.range ((euclidVectorL (k + (n + 1))).comp (f.1 0)).toLinearMap),
      ← toSubmodule_normalPlaneOf (f.2.1 0), ← CapFrames.plane_apply,
      mem_orthogonal_toSubmodule_iff, h, sub_apply, one_apply_eq_self, sub_eq_zero]
    constructor
    · intro e
      conv_rhs => rw [e]
      conv_lhs => rw [e]
      exact DFunLike.congr_fun (mul_rangeStarProjection hF) u
    · intro e
      conv_rhs => rw [← e]
      exact e.symm.trans (DFunLike.congr_fun (rangeStarProjection_mul_self hF) u).symm
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    have e := (hker (euclidVectorL _ (f.1 0 w))).1 ⟨w, rfl⟩
    simp only [flatProjection, ContinuousLinearMap.comp_apply,
      horizontal_boxCoords_euclidVectorL] at e
    exact ⟨horizontal k n (f.1 0 w),
      (horizontal_horizontalIncl _).symm.trans
        (congrArg (horizontal k n) (euclidVectorL_injective _ e))⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨τ, hτ⟩ := (hker (euclidVectorL _ (horizontalIncl k n (P w)))).2 (by
      simp [flatProjection, horizontal_boxCoords_euclidVectorL, hP])
    exact ⟨τ, (congrArg (horizontal k n) (euclidVectorL_injective _ hτ)).trans
      (horizontal_horizontalIncl _)⟩

/-- **Natural fields of planes with labels whose tangent planes lie over them**: the data from
which the turns onto the planes are read. -/
structure PlaneSources {X : SSet.{0}} (S : SimplexData.{u} X) (r : Fin (k + n)) where
  /-- The planes. -/
  plane : ∀ {L}, S.Data L →
    (Fin (L.unop.len + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)
  /-- The labels. -/
  label : ∀ {L}, S.Data L →
    C(ExtSimplex L.unop.len, PathSpace (markProj (baseMap 0 k (n + 1)) (Mark k n)))
  /-- The planes form fields. -/
  isPlaneField : ∀ {L} (D : S.Data L), IsPlaneField (plane D)
  /-- The tangent planes of the labels lie over them. -/
  isSource : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len), IsSourcePlane (plane D s.1) r
    (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)) (label D s))
  /-- The paths and the planes depend on the simplices alone. -/
  congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len, (label D s).1.2 = (label D' s).1.2 ∧
      LinearMap.range (plane D s.1).toLinearMap = LinearMap.range (plane D' s.1).toLinearMap
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    (label (S.comap f D) s).1.2 = (label D (ExtSimplex.map f.unop.toOrderHom s)).1.2 ∧
      LinearMap.range (plane (S.comap f D) s.1).toLinearMap =
        LinearMap.range (plane D (ExtSimplex.map f.unop.toOrderHom s).1).toLinearMap

namespace PlaneSources

variable {X : SSet.{0}} {S : SimplexData.{u} X} {r : Fin (k + n)} (P : PlaneSources S r)
  {L : SimplexCategoryᵒᵖ} (D : S.Data L)

/-- **The turn of the label at a parameter onto the plane there.** -/
def turn (s : ExtSimplex L.unop.len) : PlanePath k (n + 1) :=
  flatTurn r (P.plane D s.1) (P.label D s) (P.isSource D s).axis_ne
    ((P.isSource D s).planeAxis_ne ((P.isPlaneField D).idem s))

variable {P D} in
/-- It depends on the path and the plane alone. -/
theorem turn_congr {Y : SSet.{0}} {T : SimplexData.{u} Y} {P' : PlaneSources T r}
    {L' : SimplexCategoryᵒᵖ} {D' : T.Data L'}
    {s : ExtSimplex L.unop.len} {s' : ExtSimplex L'.unop.len}
    (hz : (P.label D s).1.2 = (P'.label D' s').1.2)
    (hP : LinearMap.range (P.plane D s.1).toLinearMap =
      LinearMap.range (P'.plane D' s'.1).toLinearMap) :
    P.turn D s = P'.turn D' s' :=
  flatTurn_congr ((P.isPlaneField D).idem s) ((P'.isPlaneField D').idem s') hP hz

/-- It starts at the complement of the horizontal plane. -/
theorem turn_zero (s : ExtSimplex L.unop.len) :
    (P.turn D s 0).1 = 1 - rangeStarProjection (flatProjection (P.plane D s.1)) :=
  flatTurn_zero ((P.isPlaneField D).idem s) ((P.isPlaneField D).finrank_range s) (P.isSource D s)

/-- The vertical lies in its starting plane. -/
theorem verticalVector_mem_turn (s : ExtSimplex L.unop.len) :
    verticalVector k n ∈ (P.turn D s 0).toSubmodule := by
  have hF := isIdempotentElem_flatProjection (k := k) (n := n) ((P.isPlaneField D).idem s)
  refine ⟨verticalVector k n, ?_⟩
  show (P.turn D s 0).1 _ = _
  rw [turn_zero, sub_apply, one_apply_eq_self, sub_eq_self]
  refine ext_inner_left ℝ fun y ↦ ?_
  have hsymm : ∀ u v : SheetSpace k n,
      ⟪rangeStarProjection (flatProjection (P.plane D s.1)) u, v⟫_ℝ =
        ⟪u, rangeStarProjection (flatProjection (P.plane D s.1)) v⟫_ℝ :=
    (isStarProjection_rangeStarProjection hF).isSelfAdjoint.isSymmetric
  rw [← hsymm y, inner_zero_right,
    ← DFunLike.congr_fun (mul_rangeStarProjection hF) y]
  simp [flatProjection, inner_verticalVector, euclidVectorL_inr, horizontalIncl]

/-- **The turns as turns of caps**, continuously. -/
def turns : C(ExtSimplex L.unop.len, CapTurn k n) :=
  ⟨fun s ↦ ⟨P.turn D s, P.verticalVector_mem_turn D s, flatTurn_one⟩, by
    refine (ContinuousMap.continuous_of_continuous_uncurry _ ?_).subtype_mk _
    refine continuous_pushPlane ?_ (continuous_eval.comp (((continuous_snd.comp
        (continuous_subtype_val.comp (P.label D).continuous)).comp continuous_fst).prodMk
          continuous_snd))
      fun x v _ ↦ (isShearMap_flatPath (P.isSource D x.1).axis_ne
        ((P.isSource D x.1).planeAxis_ne ((P.isPlaneField D).idem x.1)) x.2).eq_zero
    exact continuous_flatPath (A := fun s : ExtSimplex L.unop.len ↦ P.plane D s.1)
      (q := fun s ↦ pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)) (P.label D s))
      ((pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n))).continuous.comp
        (P.label D).continuous)
      ((P.isPlaneField D).contDiff.continuous.comp continuous_subtype_val)
      (fun s ↦ (P.isSource D s).apply_vertical) (fun s ↦ (P.isSource D s).axis_ne)
      (fun s ↦ (P.isPlaneField D).idem s)
      fun s ↦ (P.isSource D s).planeAxis_ne ((P.isPlaneField D).idem s)⟩

/-- They depend on the simplices alone. -/
theorem turns_congr {D D' : S.Data L} (h : S.toSimplex D = S.toSimplex D') :
    P.turns D = P.turns D' :=
  ContinuousMap.ext fun s ↦ Subtype.ext (turn_congr (P.congr h s).1 (P.congr h s).2)

/-- **They commute with maps of vertices.** -/
theorem turns_natural {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (s : ExtSimplex L'.unop.len) :
    P.turns (S.comap f D) s = P.turns D (ExtSimplex.map f.unop.toOrderHom s) :=
  Subtype.ext (turn_congr (P.natural f D s).1 (P.natural f D s).2)

end PlaneSources

namespace PlaneSources

variable {m : ℕ} {ι : Type*} {X : SSet.{0}} {S : SimplexData.{u} X} {r : Fin (k + (m + 1))}

/-- **The planes are those of frames of a meet.** -/
def InMeet (P : PlaneSources S r) (p : Fin (m + 2))
    (g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ) : Prop :=
  ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
    ∃ E ∈ meetFrames p g,
      LinearMap.range E.toLinearMap = LinearMap.range (P.plane D s.1).toLinearMap

variable {p : Fin (m + 2)} {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (P : PlaneSources S r) (hmeet : P.InMeet p g) {L : SimplexCategoryᵒᵖ}

include hmeet in
/-- **The turns start at planes of the meet.** -/
theorem turns_mem (D : S.Data L) (s : ExtSimplex L.unop.len) :
    startDir (CapTurn.frames (P.turns D s)) ∈ meetFrames p g := by
  obtain ⟨E, hE, hrange⟩ := hmeet D s
  set f := CapTurn.frames (P.turns D s)
  have hf : LinearMap.range (startDir f).toLinearMap = LinearMap.range E.toLinearMap := by
    refine (range_startDir_of_plane_zero f ((P.isPlaneField D).idem s) ?_).trans hrange.symm
    rw [CapTurn.plane_frames]
    exact P.turn_zero D s
  have hinjE : Function.Injective E := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.finrank_eq_zero (R := ℝ)).1 ?_)
    have := LinearMap.finrank_range_add_finrank_ker E.toLinearMap
    rw [hrange, (P.isPlaneField D).finrank_range, Module.finrank_fin_fun] at this
    omega
  have hinj : Function.Injective (startDir f) :=
    injective_of_horizontalIncl (horizontalIncl_comp_startDir f ▸ f.2.1 0)
  have e : startDir f = E.comp ((leftInverse E).comp (startDir f)) :=
    ContinuousLinearMap.ext fun w ↦ by
      obtain ⟨u, hu⟩ := hf.le (LinearMap.mem_range_self (startDir f).toLinearMap w)
      simp only [ContinuousLinearMap.comp_apply]
      rw [show startDir f w = E u from hu.symm, leftInverse_apply hinjE]
  rw [e, mem_meetFrames_comp_iff fun a b hab ↦ hinj (by
    rw [e]
    exact congrArg E hab)]
  exact hE

/-- **They start smoothly.** -/
theorem isSmooth_turns (D : S.Data L) :
    ExtSimplex.IsSmooth fun s : ExtSimplex L.unop.len ↦ ((P.turns D s).1 0).1 :=
  isSmooth_of_contDiffAt fun s₀ ↦
    ⟨fun w ↦ 1 - rangeStarProjection (flatProjection (P.plane D w)),
      contDiffAt_const.sub ((contDiffAt_rangeStarProjection (isIdempotentElem_flatProjection
          ((P.isPlaneField D).idem s₀))).comp
        (g := rangeStarProjection) s₀.1 (contDiff_const.clm_comp (contDiff_const.clm_comp
          ((P.isPlaneField D).contDiff.clm_comp contDiff_const))).contDiffAt),
      Filter.Eventually.of_forall fun s ↦ (P.turn_zero D s).symm⟩

/-- The turns as turns of the meet, naturally in the families. -/
def meetTurns : X ⟶ (meetTurnSet p g : SSet.{0}) where
  app L := ↾fun x ↦ ⟨(⟨fun s ↦ ⟨_, P.turns_mem hmeet (S.choose x) s⟩,
      (P.turns (S.choose x)).continuous.subtype_mk _⟩ :
      C(ExtSimplex L.unop.len,
        {γ : CapTurn k (m + 1) // startDir (CapTurn.frames γ) ∈ meetFrames p g})),
    P.isSmooth_turns (S.choose x)⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| ContinuousMap.ext
    fun s ↦ Subtype.ext ((congrArg (fun γ ↦ γ s) (P.turns_congr (show S.toSimplex
      (S.choose (X.map f x)) = S.toSimplex (S.comap f (S.choose x)) by
        rw [S.toSimplex_comap, S.toSimplex_choose, S.toSimplex_choose]))).trans
      (P.turns_natural (S.choose x) f s))

/-- **The parameters of the families**: the natural lifts of the turns. -/
def frames : X ⟶ (meetFrameSet p g : SSet.{0}) :=
  P.meetTurns hmeet ≫ meetTurnLift p g

variable (D : S.Data L) (s : ExtSimplex L.unop.len)

/-- The frames of data at a parameter. -/
abbrev frame : CapFrames k (m + 1) :=
  (smoothPoint ((P.frames hmeet).app L (S.toSimplex D)) s).1

/-- **Their planes are the turns.** -/
theorem plane_frames (τ : I) : (CapFrames.plane (P.frame hmeet D s)).1 τ = P.turn D s τ :=
  (congrArg (fun γ ↦ γ.1 τ)
    (plane_meetTurnLift ((P.meetTurns hmeet).app L (S.toSimplex D)) s)).trans
      (congrArg (fun γ : C(_, CapTurn k (m + 1)) ↦ (γ s).1 τ)
        (P.turns_congr (S.toSimplex_choose _)))

/-- **They start at the planes.** -/
theorem range_startDir_frames :
    LinearMap.range (startDir (P.frame hmeet D s)).toLinearMap =
      LinearMap.range (P.plane D s.1).toLinearMap :=
  range_startDir_of_plane_zero _ ((P.isPlaneField D).idem s)
    ((congrArg Subtype.val (P.plane_frames hmeet D s 0)).trans (P.turn_zero D s))

/-- **The parameters depend on the turns alone**, so on the paths and the planes. -/
theorem frames_congr {r' : Fin (k + (m + 1))} (P' : PlaneSources S r') (hmeet' : P'.InMeet p g)
    (e : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
      P.turn D s = P'.turn D s) :
    P.frames hmeet = P'.frames hmeet' :=
  congrArg (fun φ ↦ φ ≫ meetTurnLift p g) (NatTrans.ext (funext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| ContinuousMap.ext fun s ↦
      Subtype.ext <| Subtype.ext <| e (S.choose x) s))

end PlaneSources

end TangleGeneral.Higher

end
