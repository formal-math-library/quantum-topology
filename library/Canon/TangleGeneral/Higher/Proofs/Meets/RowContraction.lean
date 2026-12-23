import Canon.TangleGeneral.Higher.Proofs.Birth.Param
import Canon.TangleGeneral.Higher.Proofs.Pairs.Shear

/-!
# Contracting the detour of moved sheared frames

A path of invertible maps of the horizontal coordinates, which multiply the vectors without rows
and at the end carry the sheared plane of a frame onto the rows back to its plane, puts a detour
before a path of frames: out to the sheared plane and back.  All planes of the detour are onto the
rows with the same vectors without rows, so they contract linearly to the plane of the frame.  So
taking planes of the paths with the detour is homotopic to taking planes.

## Main definitions

* `TangleGeneral.Higher.DetourMove p V`: moves along paths of frames.
* `TangleGeneral.Higher.DetourMove.contractedPath`: the detour contracted to a stage.
* `TangleGeneral.Higher.DetourMove.detourPath`: **the paths with the detour.**

## Main results

* `TangleGeneral.Higher.DetourMove.exists_eq_comp_contractedMove`: the end is in the plane.
* `TangleGeneral.Higher.DetourMove.homotopic_plane_detourPath`: **the detour contracts.**
-/

open Function HigherBord
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- A frame with range in the plane of an injective one is its composite with a change of
basis. -/
theorem exists_eq_comp_of_forall_mem_range {a b : ℕ}
    {E D : (Fin a → ℝ) →L[ℝ] (Fin b → ℝ)} (hE : Injective E) (hD : Injective D)
    (h : ∀ v, ∃ w, E v = D w) :
    ∃ C : (Fin a → ℝ) →L[ℝ] (Fin a → ℝ), Injective C ∧ E = D.comp C := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap
    (LinearMap.ker_eq_bot.2 hD)
  let C := (LinearMap.toContinuousLinearMap g).comp E
  have hC : E = D.comp C := ContinuousLinearMap.ext fun v ↦ by
    obtain ⟨w, hw⟩ := h v
    show E v = D (g (E v))
    rw [hw]
    exact congrArg D (DFunLike.congr_fun hg w).symm
  exact ⟨C, Injective.of_comp (f := D) (by rw [← ContinuousLinearMap.coe_comp, ← hC]; exact hE),
    hC⟩

/-- Frames which differ by a change of basis span the same plane. -/
theorem normalPlaneOf_comp_eq {a b : ℕ} {L : (Fin b → ℝ) →L[ℝ] Fin (a + b) → ℝ}
    {C : (Fin b → ℝ) →L[ℝ] (Fin b → ℝ)} (hL : Injective L) (hC : Injective C)
    (hLC : Injective (L.comp C)) : normalPlaneOf hLC = normalPlaneOf hL := by
  have hs : Surjective C := LinearMap.injective_iff_surjective (f := C.toLinearMap).1 hC
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (normalPlaneOf hLC).2.1
    (normalPlaneOf hL).2.1).2 ?_)
  show (normalPlaneOf hLC).toSubmodule = (normalPlaneOf hL).toSubmodule
  rw [toSubmodule_normalPlaneOf, toSubmodule_normalPlaneOf]
  refine congrArg Submodule.orthogonal (le_antisymm ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    exact ⟨C v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := hs v
    exact ⟨w, rfl⟩

variable {p : Fin (n + 2)} {V : Set ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))}

/-- A path of frames from the set, as one from planes onto the rows. -/
def overRows (hV : V ⊆ {L | IsOntoRows p L}) :
    C({f : CapFrames k (n + 1) // startDir f ∈ V}, RowFrames k (n + 1) p) :=
  ⟨fun f ↦ ⟨f.1, hV f.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- **Moves of the horizontal coordinates along paths of frames**: invertible maps which start at
the identity and multiply the vectors without rows. -/
structure DetourMove (p : Fin (n + 2))
    (V : Set ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) where
  /-- The maps. -/
  map : C({f : CapFrames k (n + 1) // startDir f ∈ V} × I,
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
  /-- They start at the identity. -/
  apply_zero : ∀ f, map (f, 0) = 1
  /-- They are injective. -/
  injective : ∀ q, Injective (map q)
  /-- They multiply the vectors without rows. -/
  map_of_rows : ∀ q z, readRows p z = 0 → ∃ c : ℝ, map q z = c • z

namespace DetourMove

variable (G : DetourMove p V) (hV : V ⊆ {L | IsOntoRows p L})
  (f : {f : CapFrames k (n + 1) // startDir f ∈ V})

/-- **The moves return**: at the end the sheared plane of a start lies in its plane. -/
def Returns : Prop :=
  ∀ (f : {f : CapFrames k (n + 1) // startDir f ∈ V}) (v : Fin (n + 2) → ℝ),
    ∃ w, G.map (f, 1) (startDir f.1 v + shearOf p (startDir f.1) v) = startDir f.1 w

/-- The sheared start. -/
def sheared : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  startDir f.1 + shearOf p (startDir f.1)

/-- The moved sheared start in the plane of the start: the lift of its rows, and the moved
coordinates without rows. -/
def planarMove (τ : I) : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (startDir f.1).comp ((rowLift p (startDir f.1)).comp
      ((readRows p).comp ((G.map (f, τ)).comp (sheared (p := p) f)))) +
    (G.map (f, τ)).comp ((offRowPart p).comp (sheared (p := p) f))

/-- **The contracted move at a stage**. -/
def contractedMove (u : ℝ) (τ : I) : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (1 - u) • (G.map (f, τ)).comp (sheared (p := p) f) + u • G.planarMove f τ

include hV in
/-- The part of the sheared start without rows comes from the plane of the start. -/
theorem exists_offRowPart_sheared (v : Fin (n + 2) → ℝ) :
    ∃ w, readRows p (startDir f.1 w) = 0 ∧
      offRowPart p (sheared (p := p) f v) = startDir f.1 w ∧
      w = v - rowLift p (startDir f.1) (readRows p (startDir f.1 v)) := by
  set D := startDir f.1
  set w := v - rowLift p D (readRows p (D v)) with hw
  have h0 : readRows p (D w) = 0 := by
    rw [hw, map_sub, map_sub,
      readRows_rowLift (hV f.2) (fun a ha ↦ readRows_of_not_hasRow ha _), sub_self]
  refine ⟨w, h0, funext fun r ↦ ?_, rfl⟩
  by_cases hr : IsRow p r
  · have := congrFun h0 (rowCoord p r)
    rw [readRows_rowCoord hr] at this
    simp [offRowPart_apply, hr, this]
  · simp [sheared, D, hw, shearOf, offRowPart_apply, hr, sub_eq_add_neg]

/-- Vectors without rows are their own part without rows. -/
theorem offRowPart_of_readRows {z : Fin (k + (n + 1)) → ℝ} (hz : readRows p z = 0) :
    offRowPart p z = z := funext fun r ↦ by
  by_cases hr : IsRow p r
  · have h := congrFun hz (rowCoord p r)
    rw [readRows_rowCoord hr] at h
    simpa [offRowPart_apply, hr] using h.symm
  · simp [offRowPart_apply, hr]

include hV in
/-- The contracted move has the rows of the moved sheared start. -/
theorem readRows_contractedMove (u : ℝ) (τ : I) (v : Fin (n + 2) → ℝ) :
    readRows p (G.contractedMove f u τ v) =
      readRows p (G.map (f, τ) (sheared (p := p) f v)) := by
  obtain ⟨w, hw, hw', -⟩ := exists_offRowPart_sheared hV f v
  obtain ⟨c, hc⟩ := G.map_of_rows (f, τ) _ hw
  have e₁ := readRows_rowLift (hV f.2)
    (fun a ha ↦ readRows_of_not_hasRow (p := p) ha (G.map (f, τ) (sheared (p := p) f v)))
  simp only [contractedMove, planarMove, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    map_add, map_smul, e₁, hw', hc, hw, smul_zero, add_zero]
  rw [← add_smul, sub_add_cancel, one_smul]

include hV in
/-- **The contracted moves are injective.** -/
theorem injective_contractedMove (u : ℝ) (τ : I) : Injective (G.contractedMove f u τ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hrow : readRows p (G.map (f, τ) (sheared (p := p) f v)) = 0 := by
    rw [← G.readRows_contractedMove hV f u τ v, hv, map_zero]
  obtain ⟨c, hc⟩ := G.map_of_rows (f, τ) _ hrow
  -- the sheared vector has no rows
  have hs : readRows p (sheared (p := p) f v) = 0 := by
    set y := sheared (p := p) f v
    set z := G.map (f, τ) y with hz
    by_cases hc0 : c = 0
    · have : z = 0 := G.injective (f, τ) (by rw [hc, hc0, zero_smul, map_zero])
      have hy : y = 0 := G.injective (f, τ) (by rw [← hz, this, map_zero])
      rw [hy, map_zero]
    · have hy : z = c • y := G.injective (f, τ) (by rw [hc, map_smul])
      have := hrow
      rw [hy, map_smul] at this
      exact (smul_eq_zero.1 this).resolve_left hc0
  have hoff := offRowPart_of_readRows hs
  have hzero : G.map (f, τ) (sheared (p := p) f v) = 0 := by
    have e := hv
    simp only [contractedMove, planarMove, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      hrow, map_zero, zero_add, hoff] at e
    rwa [← add_smul, sub_add_cancel, one_smul] at e
  have h := G.injective (f, τ) (a₂ := 0) (by rw [hzero, map_zero])
  have hi : Injective (sheared (p := p) f) := by
    have := injective_add_smul_shearOf (p := p) (D := startDir f.1)
      (injective_of_horizontalIncl (horizontalIncl_comp_startDir f.1 ▸ f.1.2.1 0)) 1
    rwa [one_smul] at this
  exact hi (h.trans (map_zero _).symm)

include hV in
/-- At the start it is the start with less of the shear. -/
theorem contractedMove_zero (u : ℝ) :
    G.contractedMove f u 0 = startDir f.1 + (1 - u) • shearOf p (startDir f.1) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨w, -, hw', hw⟩ := exists_offRowPart_sheared hV f v
  simp only [contractedMove, planarMove, G.apply_zero, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, one_apply_eq_self, hw']
  rw [show readRows p (sheared (p := p) f v) = readRows p (startDir f.1 v) by
    simp [sheared, readRows_shearOf], ← map_add, hw, add_sub_cancel]
  simp only [sheared, add_apply]
  module

include hV in
/-- **Its planar moves lie in the plane of the start.** -/
theorem exists_planarMove_eq (τ : I) (v : Fin (n + 2) → ℝ) :
    ∃ w, G.planarMove f τ v = startDir f.1 w := by
  obtain ⟨w, hw, hw', -⟩ := exists_offRowPart_sheared hV f v
  obtain ⟨c, hc⟩ := G.map_of_rows (f, τ) _ hw
  exact ⟨rowLift p (startDir f.1) (readRows p (G.map (f, τ) (sheared (p := p) f v))) + c • w,
    by simp only [planarMove, add_apply, ContinuousLinearMap.comp_apply, hw', hc, map_add,
      map_smul]⟩

include hV in
/-- At the end every stage lies in it. -/
theorem exists_eq_comp_contractedMove (hG : G.Returns) (u : ℝ) :
    ∃ C : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ), Injective C ∧
      G.contractedMove f u 1 = (startDir f.1).comp C := by
  refine exists_eq_comp_of_forall_mem_range (G.injective_contractedMove hV f u 1)
    (injective_of_horizontalIncl (horizontalIncl_comp_startDir f.1 ▸ f.1.2.1 0)) fun v ↦ ?_
  obtain ⟨w, hw⟩ := hG f v
  obtain ⟨w', hw'⟩ := G.exists_planarMove_eq hV f 1 v
  refine ⟨(1 - u) • w + u • w', ?_⟩
  simp only [contractedMove, add_apply, smul_apply, ContinuousLinearMap.comp_apply, sheared, hw,
    hw', map_add, map_smul]

open StartChange (backTime onwardTime)

/-- **The detour contracted to a stage**, before the path. -/
def contractedDetour (q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1 + 1)) → ℝ) :=
  ((rowShear p).restarted (unitInterval.symm q.1.1, overRows hV q.1.2)).1.1 (onwardTime 1 q.2) +
    (horizontalIncl k (n + 1)).comp (G.contractedMove q.1.2 (q.1.1 : ℝ) (backTime 1 q.2) -
      (rowShear p).start (unitInterval.symm q.1.1, overRows hV q.1.2))

/-- It is the contracted move, then the path. -/
theorem contractedDetour_eq (a t : I) :
    G.contractedDetour hV ((a, f), t) = if 2 * (t : ℝ) ≤ 1 then
      (horizontalIncl k (n + 1)).comp (G.contractedMove f (a : ℝ) (backTime 1 t)) else
      ((rowShear p).restarted (unitInterval.symm a, overRows hV f)).1.1 (onwardTime 1 t) := by
  split_ifs with h
  · have e : onwardTime 1 t = 0 :=
      Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
        (by simp only [Set.Icc.coe_one]; linarith) (by norm_num))
    simp only [contractedDetour, e]
    rw [← (rowShear p).startDir_restarted (unitInterval.symm a, overRows hV f),
      ← horizontalIncl_comp_startDir, ← ContinuousLinearMap.comp_add, add_sub_cancel]
  · have e : backTime 1 t = 0 :=
      Set.projIcc_of_le_left _ (by simp only [Set.Icc.coe_one]; linarith [not_le.1 h])
    simp only [contractedDetour, e, G.contractedMove_zero hV]
    show _ + (horizontalIncl k (n + 1)).comp (_ - (startDir f.1 +
      ((unitInterval.symm a : I) : ℝ) • shearOf p (startDir f.1))) = _
    rw [unitInterval.coe_symm_eq, sub_self, ContinuousLinearMap.comp_zero, add_zero]

/-- Without contraction it is the move back to the sheared start, then the sheared path. -/
theorem contractedDetour_zero (t : I) :
    G.contractedDetour hV ((0, f), t) =
      ((rowShear p).restarted (1, overRows hV f)).1.1 (onwardTime 1 t) +
        (horizontalIncl k (n + 1)).comp
          ((G.map (f, backTime 1 t) - 1).comp (sheared (p := p) f)) := by
  have hs : (rowShear p).start (1, overRows hV f) = sheared (p := p) f := by
    show startDir f.1 + ((1 : I) : ℝ) • shearOf p (startDir f.1) = _
    rw [Set.Icc.coe_one, one_smul]
    rfl
  unfold contractedDetour
  simp only [unitInterval.symm_zero, hs, contractedMove, Set.Icc.coe_zero, sub_zero, one_smul,
    zero_smul, add_zero, ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]

include hV in
/-- The sheared starts depend continuously on the paths. -/
theorem continuous_sheared :
    Continuous fun f : {f : CapFrames k (n + 1) // startDir f ∈ V} ↦ sheared (p := p) f := by
  have hD : Continuous fun f : {f : CapFrames k (n + 1) // startDir f ∈ V} ↦ startDir f.1 :=
    startDir.continuous.comp continuous_subtype_val
  have hS : Continuous fun f : {f : CapFrames k (n + 1) // startDir f ∈ V} ↦
      shearOf p (startDir f.1) := by
    refine Continuous.congr ((continuous_shearOf_startDir p).comp (overRows hV).continuous)
      fun f ↦ ?_
    rfl
  unfold sheared
  exact hD.add hS

include hV in
/-- The lifts of the rows do. -/
theorem continuous_rowLift_startDir :
    Continuous fun f : {f : CapFrames k (n + 1) // startDir f ∈ V} ↦
      rowLift p (startDir f.1) := by
  have hD : Continuous fun f : {f : CapFrames k (n + 1) // startDir f ∈ V} ↦ startDir f.1 :=
    startDir.continuous.comp continuous_subtype_val
  have hP : Continuous fun f : {f : CapFrames k (n + 1) // startDir f ∈ V} ↦
      pairing ((readRows p).comp (startDir f.1)) :=
    contDiff_pairing.continuous.comp (continuous_const.clm_comp hD)
  have hQ : Continuous fun f : {f : CapFrames k (n + 1) // startDir f ∈ V} ↦
      pairRowGram p (startDir f.1) :=
    ((continuous_const.clm_comp hD).clm_comp hP).add continuous_const
  refine continuous_iff_continuousAt.2 fun f ↦ hP.continuousAt.clm_comp
    (ContinuousAt.comp (g := Ring.inverse) ?_ hQ.continuousAt)
  obtain ⟨u, hu⟩ := isUnit_pairRowGram (p := p) (hV f.2)
  rw [← hu]
  exact NormedRing.inverse_continuousAt u

include hV in
/-- The planar moves move continuously. -/
theorem continuous_planarMove :
    Continuous fun q : {f : CapFrames k (n + 1) // startDir f ∈ V} × I ↦
      G.planarMove q.1 q.2 := by
  have hD : Continuous fun q : {f : CapFrames k (n + 1) // startDir f ∈ V} × I ↦
      startDir q.1.1 :=
    startDir.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hl : Continuous fun q : {f : CapFrames k (n + 1) // startDir f ∈ V} × I ↦
      rowLift p (startDir q.1.1) := (continuous_rowLift_startDir hV).comp continuous_fst
  have hs : Continuous fun q : {f : CapFrames k (n + 1) // startDir f ∈ V} × I ↦
      sheared (p := p) q.1 :=
    Continuous.comp (g := fun f : {f : CapFrames k (n + 1) // startDir f ∈ V} ↦ sheared (p := p) f)
      (continuous_sheared hV) continuous_fst
  exact (hD.clm_comp (hl.clm_comp (continuous_const.clm_comp (G.map.continuous.clm_comp hs)))).add
    (G.map.continuous.clm_comp (continuous_const.clm_comp hs))

include hV in
/-- The contracted moves move continuously. -/
theorem continuous_contractedMove :
    Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      G.contractedMove q.1.2 (q.1.1 : ℝ) q.2 := by
  have ha : Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      (q.1.1 : ℝ) := continuous_subtype_val.comp continuous_fst.fst
  have hp : Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      (q.1.2, q.2) := continuous_fst.snd.prodMk continuous_snd
  have hG : Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      G.map (q.1.2, q.2) := G.map.continuous.comp hp
  have hs : Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      sheared (p := p) q.1.2 :=
    Continuous.comp (g := fun f : {f : CapFrames k (n + 1) // startDir f ∈ V} ↦ sheared (p := p) f)
      (continuous_sheared hV) continuous_fst.snd
  have hM : Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      G.planarMove q.1.2 q.2 :=
    ((G.continuous_planarMove hV).comp hp).congr fun q ↦ by simp only [Function.comp_apply]
  unfold contractedMove
  exact Continuous.add (Continuous.smul (continuous_const.sub ha) (hG.clm_comp hs))
    (Continuous.smul ha hM)

include hV in
/-- They move continuously. -/
theorem continuous_contractedDetour : Continuous (G.contractedDetour hV) := by
  have hy : Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      (unitInterval.symm q.1.1, overRows hV q.1.2) :=
    (unitInterval.continuous_symm.comp continuous_fst.fst).prodMk
      ((overRows hV).continuous.comp continuous_fst.snd)
  have hS : Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      (rowShear p).start (unitInterval.symm q.1.1, overRows hV q.1.2) :=
    (rowShear p).start.continuous.comp hy
  have hR : Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      ((rowShear p).restarted (unitInterval.symm q.1.1, overRows hV q.1.2)).1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      ((rowShear p).restarted.continuous.comp hy))
  have ho : Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      onwardTime 1 q.2 := continuous_projIcc.comp (by fun_prop)
  have hb : Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      (q.1, backTime 1 q.2) :=
    continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))
  have hC : Continuous fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      G.contractedMove q.1.2 (q.1.1 : ℝ) (backTime 1 q.2) :=
    Continuous.comp (g := fun q : (I × {f : CapFrames k (n + 1) // startDir f ∈ V}) × I ↦
      G.contractedMove q.1.2 (q.1.1 : ℝ) q.2) (G.continuous_contractedMove hV) hb
  exact (hR.eval ho).add (continuous_const.clm_comp (hC.sub hS))

/-- They are paths of frames of a cap. -/
theorem contractedDetour_spec (a : I) :
    (∀ t, Injective (G.contractedDetour hV ((a, f), t))) ∧
      (∀ v, G.contractedDetour hV ((a, f), 0) v (Fin.last (k + (n + 1))) = 0) ∧
      G.contractedDetour hV ((a, f), 1) = lastFrame k (n + 1) := by
  refine ⟨fun t ↦ ?_, fun v ↦ ?_, ?_⟩
  · rw [contractedDetour_eq]
    split_ifs
    · have hi : Injective (horizontalIncl k (n + 1)) :=
        LeftInverse.injective (g := horizontal k (n + 1)) horizontal_horizontalIncl
      exact hi.comp (G.injective_contractedMove hV f _ _)
    · exact ((rowShear p).restarted _).1.2.1 _
  · rw [contractedDetour_eq, if_pos (by simp)]
    exact horizontalIncl_last _
  · rw [contractedDetour_eq, if_neg (by norm_num), show onwardTime 1 1 = 1 from
      Set.projIcc_of_right_le _ (by norm_num)]
    exact ((rowShear p).restarted _).1.2.2.2

/-- The paths of the contraction. -/
def contractedPath : C(I × {f : CapFrames k (n + 1) // startDir f ∈ V}, CapFrames k (n + 1)) :=
  let P := ContinuousMap.curry ⟨G.contractedDetour hV, G.continuous_contractedDetour hV⟩
  ⟨fun q ↦ ⟨P q, G.contractedDetour_spec hV q.2 q.1⟩, P.continuous.subtype_mk _⟩

/-- Their values. -/
theorem contractedPath_apply (q : I × {f : CapFrames k (n + 1) // startDir f ∈ V}) (t : I) :
    (G.contractedPath hV q).1 t = G.contractedDetour hV (q, t) :=
  ContinuousMap.curry_apply _ q t

variable (hinv : ∀ L (C : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)), Injective C →
  (L.comp C ∈ V ↔ L ∈ V))

include hinv in
/-- They start in the set. -/
theorem startDir_contractedPath (hG : G.Returns)
    (q : I × {f : CapFrames k (n + 1) // startDir f ∈ V}) :
    startDir (G.contractedPath hV q) ∈ V := by
  obtain ⟨C, hC, hCe⟩ := G.exists_eq_comp_contractedMove hV q.2 hG (q.1 : ℝ)
  have e : startDir (G.contractedPath hV q) = G.contractedMove q.2 (q.1 : ℝ) 1 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    show horizontal k (n + 1) (G.contractedDetour hV (q, 0) v) = _
    rw [show q = (q.1, q.2) from rfl, contractedDetour_eq, if_pos (by simp),
      show backTime 1 0 = 1 by simp [backTime]]
    exact horizontal_horizontalIncl _
  rw [e, hCe, hinv _ _ hC]
  exact q.2.2

/-- **The paths with the detour.** -/
def detourPath (hG : G.Returns) : C({f : CapFrames k (n + 1) // startDir f ∈ V},
    {f : CapFrames k (n + 1) // startDir f ∈ V}) :=
  ⟨fun f ↦ ⟨G.contractedPath hV (0, f), G.startDir_contractedPath hV hinv hG (0, f)⟩,
    ((G.contractedPath hV).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- Waiting at the start, then the path. -/
def delayedPath : C(I × {f : CapFrames k (n + 1) // startDir f ∈ V},
    C(I, (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1 + 1)) → ℝ))) :=
  ContinuousMap.curry ⟨fun q ↦ q.1.2.1.1 (onwardTime q.1.1 q.2),
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst.snd)).eval
      (continuous_projIcc.comp (Continuous.div (by fun_prop) (by fun_prop) fun q ↦
        ne_of_gt (by linarith [q.1.1.2.2])))⟩

/-- It starts at the start. -/
theorem delayedPath_zero (q : I × {f : CapFrames k (n + 1) // startDir f ∈ V}) :
    delayedPath q 0 = q.2.1.1 0 :=
  congrArg q.2.1.1 (Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
    (by simp only [Set.Icc.coe_zero]; linarith [q.1.2.1]) (by linarith [q.1.2.2])))

/-- It is a path of frames of a cap. -/
theorem delayedPath_spec (q : I × {f : CapFrames k (n + 1) // startDir f ∈ V}) :
    (∀ s, Injective (delayedPath q s)) ∧
      (∀ v, delayedPath q 0 v (Fin.last (k + (n + 1))) = 0) ∧
      delayedPath q 1 = lastFrame k (n + 1) := by
  refine ⟨fun s ↦ q.2.1.2.1 _, fun v ↦ ?_, ?_⟩
  · rw [delayedPath_zero]
    exact q.2.1.2.2.1 v
  · show q.2.1.1 (onwardTime q.1 1) = _
    rw [show onwardTime q.1 1 = 1 from Set.projIcc_of_right_le _
      ((one_le_div (by linarith [q.1.2.2])).2 (by simp))]
    exact q.2.1.2.2.2

/-- Its start is in the set. -/
theorem startDir_delayedPath (q : I × {f : CapFrames k (n + 1) // startDir f ∈ V}) :
    startDir ⟨delayedPath q, delayedPath_spec q⟩ ∈ V := by
  have h : startDir ⟨delayedPath q, delayedPath_spec q⟩ = startDir q.2.1 :=
    congrArg (fun e ↦ (horizontal k (n + 1)).comp e) (delayedPath_zero q)
  rw [h]
  exact q.2.2

/-- The delayed paths, from the set. -/
def delayed : C(I × {f : CapFrames k (n + 1) // startDir f ∈ V},
    {f : CapFrames k (n + 1) // startDir f ∈ V}) :=
  ⟨fun q ↦ ⟨⟨delayedPath q, delayedPath_spec q⟩, startDir_delayedPath q⟩,
    (delayedPath.continuous.subtype_mk delayedPath_spec).subtype_mk startDir_delayedPath⟩

/-- **The detour contracts**: the planes of the paths with it are homotopic to those of the
paths. -/
theorem homotopic_plane_detourPath (hG : G.Returns) :
    ((planeEquivOn hinv).toFun.comp (G.detourPath hV hinv hG)).Homotopic
      (planeEquivOn hinv).toFun := by
  refine (ContinuousMap.Homotopic.trans (g := (planeEquivOn hinv).toFun.comp
    ((delayed (V := V)).comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _))))
      ⟨{ toContinuousMap := (planeEquivOn hinv).toFun.comp
          ⟨fun q ↦ ⟨G.contractedPath hV q, G.startDir_contractedPath hV hinv hG q⟩,
            (G.contractedPath hV).continuous.subtype_mk _⟩
         map_zero_left := fun _ ↦ rfl
         map_one_left := fun f ↦ ?_ }⟩ ⟨ContinuousMap.Homotopy.symm
      { toContinuousMap := (planeEquivOn hinv).toFun.comp delayed
        map_zero_left := fun f ↦ ?_
        map_one_left := fun _ ↦ rfl }⟩)
  · refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun t ↦ ?_))
    show normalPlaneOf ((G.contractedPath hV (1, f)).2.1 t) =
      normalPlaneOf ((delayed (1, f)).1.2.1 t)
    have he : (G.contractedPath hV (1, f)).1 t = G.contractedDetour hV ((1, f), t) := rfl
    rw [contractedDetour_eq] at he
    split_ifs at he with ht
    · obtain ⟨C, hC, hCe⟩ := exists_eq_comp_of_forall_mem_range
        (E := G.contractedMove f 1 (backTime 1 t)) (G.injective_contractedMove hV f 1 _)
        (injective_of_horizontalIncl (horizontalIncl_comp_startDir f.1 ▸ f.1.2.1 0)) fun v ↦ by
          obtain ⟨w, hw⟩ := G.exists_planarMove_eq hV f (backTime 1 t) v
          exact ⟨w, by simp [contractedMove, hw]⟩
      have hd : (delayed (1, f)).1.1 t = f.1.1 0 := congrArg f.1.1
        (Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
          (by simp only [Set.Icc.coe_one]; linarith) (by norm_num)))
      have he' : (G.contractedPath hV (1, f)).1 t = ((delayed (1, f)).1.1 t).comp C := by
        rw [he, hd, Set.Icc.coe_one, hCe, ← ContinuousLinearMap.comp_assoc,
          horizontalIncl_comp_startDir]
      exact (normalPlaneOf_congr he').trans (normalPlaneOf_comp_eq ((delayed (1, f)).1.2.1 t) hC
        (((delayed (1, f)).1.2.1 t).comp hC))
    · refine normalPlaneOf_congr (he.trans ?_)
      rw [unitInterval.symm_one, (rowShear p).restarted_zero]
      rfl
  · show (planeEquivOn hinv).toFun (delayed (0, f)) = (planeEquivOn hinv).toFun f
    refine congrArg _ (Subtype.ext (Subtype.ext (ContinuousMap.ext fun t ↦ ?_)))
    show f.1.1 (onwardTime 0 t) = f.1.1 t
    simp [onwardTime]

end DetourMove

end TangleGeneral.Higher

end
