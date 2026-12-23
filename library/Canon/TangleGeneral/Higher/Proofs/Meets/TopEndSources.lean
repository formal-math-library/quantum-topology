import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndMark
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndParameters
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkMove
import Canon.TangleGeneral.Higher.Proofs.Meets.TopZoomedEnd

/-!
# The signs of the sources at the ends at the top axis

At the end of graphs at the top axis the marks of the sources are known on lifts of the planes
along slopes.  Read on horizontal vectors through these lifts their covectors are independent on
the turns, so they give the parameters of the meet their sign, which is then that of the sources
on the lifts of the frames.

## Main definitions

* `TangleGeneral.Higher.liftCovectors`: covectors read through lifts along a slope.
* `TangleGeneral.Higher.GraphChoice.endMarks`: those of the sources of graphs.

## Main results

* `TangleGeneral.Higher.StraightFrame.IsEndMark.exists_velocity_zoomed`: independent covectors at
  zoomed ends.
* `TangleGeneral.Higher.GraphChoice.isSigned_endMarks`: **they have natural signs.**
* `TangleGeneral.Higher.GraphChoice.chirality_mul_det_sourceMark_pos`: **the sources have the sign
  of the parameters** on the lifts of the frames.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Matrix Set Function HigherBord
  HigherTangle CobordismGeneral
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Generation (chirality)
open TangleGeneral.Continuous

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {ax : Fin (k + (n + 1))} {a : ℝ} {w : Mark k (n + 1)}

/-- **The covectors read on horizontal vectors through their lifts along a slope.** -/
def liftCovectors (ax : Fin (k + (n + 1))) (a : ℝ) (w : Mark k (n + 1)) : Mark k (n + 1) :=
  (fun b ↦ horizontalIncl k (n + 1) (w.1 b ᵥ* slopeLift ax a), w.2)

/-- On horizontal vectors they are the covectors on the lifts. -/
theorem liftCovectors_dotProduct (b : Fin (n + 2)) (x : Fin (k + (n + 1)) → ℝ) :
    (liftCovectors ax a w).1 b ⬝ᵥ horizontalIncl k (n + 1) x =
      w.1 b ⬝ᵥ slopeLift ax a *ᵥ x := by
  rw [liftCovectors, horizontalIncl_dotProduct, horizontal_horizontalIncl, dotProduct_mulVec]

section Velocity

variable (f : CapFrames k (n + 1)) {V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)}
  (hV : ∀ τ, V τ = slopeLift ax a *ᵥ horizontal k (n + 1) (V τ))
include hV

/-- On velocities along the slope their values are those of the covectors. -/
theorem covectorValues_liftCovectors :
    covectorValues (liftCovectors ax a w)
        ((horizontalIncl k (n + 1)).comp ((horizontal k (n + 1)).comp V)) =
      covectorValues w V := by
  ext b i
  exact (liftCovectors_dotProduct b _).trans (congrArg (w.1 b ⬝ᵥ ·) (hV _).symm)

/-- **They are independent on turns** starting in the plane of velocities on which the covectors
are independent. -/
theorem covectorDet_liftCovectors_ne_zero
    (hrange : ∀ x, ∃ τ, horizontal k (n + 1) (V τ) = startDir f x)
    (hdet : (covectorValues w V).det ≠ 0) :
    covectorDet (liftCovectors ax a w, CapFrames.plane f) ≠ 0 := by
  set M := Matrix.of fun b i ↦ (liftCovectors ax a w).1 b ⬝ᵥ f.1 0 (Pi.single i 1)
  have hM : M.det ≠ 0 := fun h ↦ by
    obtain ⟨u, hu, hu₀⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    obtain ⟨τ, hτ⟩ := hrange u
    have hinj : Injective (startDir f) :=
      injective_of_horizontalIncl (horizontalIncl_comp_startDir f ▸ f.2.1 0)
    refine hdet (Matrix.exists_mulVec_eq_zero_iff.1
      ⟨τ, fun h₀ ↦ hu (hinj ?_), funext fun b ↦ ?_⟩)
    · rw [← hτ, h₀, map_zero, map_zero, map_zero]
    · rw [← covectorValues_liftCovectors hV, covectorValues_mulVec]
      refine Eq.trans ?_ (congrFun hu₀ b)
      refine Eq.trans ?_ (covectorValues_mulVec (liftCovectors ax a w) (f.1 0) u b).symm
      rw [← horizontalIncl_comp_startDir f]
      simp [hτ]
  intro h
  have := (CapFrames.covectorDet_plane_mul_pos_iff (liftCovectors ax a w) f M.det).2
    (mul_self_pos.2 hM)
  simp [h] at this

end Velocity

/-- **At a zoomed end the covectors of the mark are independent on velocities along its slope over
the plane.** -/
theorem StraightFrame.IsEndMark.exists_velocity_zoomed {l : ℕ} {ι : Type*} [Fintype ι]
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
    {F : StraightFrame k (n + 1) (n + 1) l}
    {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {a₀ a₁ : ℝ}
    {e : Fin (n + 1 + 1) → ℝ} {w' : Mark k (n + 1)} {s : ExtSimplex l}
    (hw : F.IsEndMark ax s.1 R g a₀ e w) (h : IsStraightFrame R F)
    {c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1 + 1)) → ℝ} (hc : ∀ u r, 0 < c u r)
    (ha₁ : a₁ * c s.1 ax.castSucc = a₀ * c s.1 (Fin.last (k + (n + 1))))
    (hcov : w'.1 = (w.scale (c s.1)).1)
    {P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hidem : ∀ u, P (P u) = P u)
    (hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) = n + 2)
    (hP : ∀ y, P y = y → zoomedPlane (fun v ↦ (c v)⁻¹) F.plane s.1 y = y) :
    ∃ V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ),
      (∀ τ, V τ = slopeLift ax a₁ *ᵥ horizontal k (n + 1) (V τ)) ∧
      (∀ y, P y = y → ∃ τ, horizontal k (n + 1) (V τ) = y) ∧
        (covectorValues w' V).det ≠ 0 := by
  let E : Coord (n + 2) ≃ₗ[ℝ] LinearMap.range P.toLinearMap :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hrank, Module.finrank_fin_fun])
  let T : Coord (n + 2) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
    LinearMap.toContinuousLinearMap ((Submodule.subtype _).comp E.toLinearMap)
  have hmem : ∀ τ, P (T τ) = T τ := fun τ ↦ by
    obtain ⟨u, hu⟩ := (E τ).2
    show P (E τ).1 = (E τ).1
    rw [← hu]
    exact hidem u
  have hhor : ∀ x, horizontal k (n + 1) (slopeLift ax a₁ *ᵥ x) = x := fun x ↦ by
    rw [slopeLift_mulVec, map_add, map_smul, horizontal_horizontalIncl, horizontal_lastUnit,
      smul_zero, add_zero]
  refine ⟨(LinearMap.toContinuousLinearMap (slopeLift ax a₁).mulVecLin).comp T,
    fun τ ↦ congrArg (slopeLift ax a₁ *ᵥ ·) (hhor _).symm,
    fun y hy ↦ ⟨E.symm ⟨y, y, hy⟩, ?_⟩,
    (hw.isUnit_det_covectorValues_zoomed h hc ha₁ hcov (fun τ τ' e ↦ E.injective (Subtype.ext e))
      fun τ ↦ hP _ (hmem τ)).ne_zero⟩
  exact (hhor _).trans (congrArg Subtype.val (E.apply_symm_apply _))

namespace GraphChoice

variable {m : ℕ} {ι : Type*} {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet.{0})} {r : Fin (k + (m + 1))} (G : GraphChoice S r)
  (a : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ))

/-- **The covectors of the sources read through the lifts along given slopes.** -/
def endMarks {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    C(ExtSimplex L.unop.len, Mark k (m + 1)) :=
  ⟨fun s ↦ liftCovectors r (a D s) (G.sourceMark D s), by
    refine (continuous_pi fun b ↦ (horizontalIncl k (m + 1)).continuous.comp ?_).prodMk
      (G.continuous_sourceMark D).snd
    refine continuous_pi fun j ↦ ?_
    simp only [vecMul, dotProduct, slopeLift]
    refine continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp ((continuous_apply b).comp
      (G.continuous_sourceMark D).fst)).mul ?_
    refine Fin.lastCases (n := k + (m + 1)) ?_ (fun i ↦ ?_) i
    · simp only [Fin.snoc_last]
      split_ifs
      exacts [(a D).continuous, continuous_const]
    · simp only [Fin.snoc_castSucc]
      exact continuous_const⟩

variable {G a}
  (ha : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → ∀ s, a D s = a D' s)
  (hanat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) s,
    a (S.comap f D) s = a D (ExtSimplex.map f.unop.toOrderHom s))

include ha hanat in
/-- **They have natural signs on the turns** where the covectors of the sources are independent on
velocities along the slopes over the planes. -/
theorem isSigned_endMarks
    (hdet : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      ∃ V : Coord (m + 2) →L[ℝ] (Fin (k + (m + 2)) → ℝ),
        (∀ τ, V τ = slopeLift r (a D s) *ᵥ horizontal k (m + 1) (V τ)) ∧
        (∀ y, G.plane (fun _ ↦ 1) D s.1 y = y → ∃ τ, horizontal k (m + 1) (V τ) = y) ∧
          (covectorValues (G.sourceMark D s) V).det ≠ 0) :
    G.planeSources.IsSigned (G.endMarks a) where
  det_ne_zero D s := by
    obtain ⟨V, hV, hrange, hd⟩ := hdet D s
    set f := CapTurn.frames (G.planeSources.turns D s)
    have hidem := (G.isPlaneField (fun _ ↦ 1) D).idem s
    have hf : LinearMap.range (startDir f).toLinearMap =
        LinearMap.range (G.plane (fun _ ↦ 1) D s.1).toLinearMap :=
      range_startDir_of_plane_zero f hidem (by
        rw [CapTurn.plane_frames]
        exact G.planeSources.turn_zero D s)
    have h := covectorDet_liftCovectors_ne_zero (ax := r) f hV (fun x ↦ hrange _ ?_) hd
    · rwa [CapTurn.plane_frames] at h
    · obtain ⟨u, hu⟩ := hf.le (LinearMap.mem_range_self (startDir f).toLinearMap x)
      change G.plane (fun _ ↦ 1) D s.1 u = startDir f x at hu
      rw [← hu, hidem]
  mark_congr {L D D'} e s := by
    obtain ⟨_, hs, hp⟩ := G.congr (fun _ ↦ 1) e
    exact congrArg₂ (liftCovectors r) (ha e s) (congrArg (fun z ↦ z.1.1.2)
      (sourceLabel_congr (ho := G.point_mem (fun _ ↦ 1) D)
        (ho' := G.point_mem (fun _ ↦ 1) D') _ _ hs (hp s).1))
  mark_natural f D s := by
    obtain ⟨_, hs, hp⟩ := G.natural f (fun _ ↦ 1) D
    exact congrArg₂ (liftCovectors r) (hanat f D s) (congrArg (fun z ↦ z.1.1.2)
      (sourceLabel_spatial (ho := G.point_mem (fun _ ↦ 1) D)
        (ho₁ := G.point_mem (fun _ ↦ 1) (S.comap f D)) _ _ f.unop.toOrderHom hs (hp s).1))

variable {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  (hP : G.planeSources.IsSigned (G.endMarks a)) (hmeet : G.EndsInMeet (Fin.last (m + 1)) g)

/-- **The covectors of the sources have the sign of the parameters** on the lifts of the frames
along the slopes. -/
theorem chirality_mul_det_sourceMark_pos {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (s : ExtSimplex L.unop.len) :
    0 < chirality (show Bool from ((G.planeSources.parameters hP hmeet).app L
        (S.toSimplex D)).2) *
      (Matrix.of fun c i ↦ (G.sourceMark D s).1 c ⬝ᵥ slopeLift r (a D s) *ᵥ
        startDir (G.planeSources.frame hmeet D s) (Pi.single i 1)).det :=
  (G.planeSources.sign_parameters_pos hP hmeet D s).trans_eq
    (congrArg (fun M ↦ _ * Matrix.det M) (Matrix.ext fun c _ ↦ liftCovectors_dotProduct c _))

end GraphChoice

end TangleGeneral.Higher

end
