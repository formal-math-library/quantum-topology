import Canon.TangleGeneral.Higher.Proofs.Birth.Param
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The parameters of the pairs of a meet of slope classes

Over a plane onto the rows the negative directions and the kernel of a birth in a meet of slope
classes are framed dually to its framing rows: the slope of each matrix then pairs positively with
the coordinates of this framing.  For a fixed plane these dual framings form an open convex cone,
and the planes which have one form an open set, not seen by changes of basis, within the planes
onto the rows.  So the paths from these planes are the parameters of a meet, with a dual framing
which is smooth in the starting frame.  At the top axis the first framing row has no time, and
only the others are paired.

## Main definitions

* `TangleGeneral.Higher.IsMeetDual p g D L`: dual framings of the meet at a frame.
* `TangleGeneral.Higher.meetFrames p g`: the frames which have one.
* `TangleGeneral.Higher.meetFrameSet p g`, `meetInclusion p g`: the parameters and their map to the
  parameters over the rows.

## Main results

* `TangleGeneral.Higher.convex_setOf_isMeetDual`: dual framings at a frame are convex.
* `TangleGeneral.Higher.isOpen_meetFrames`, `mem_meetFrames_comp_iff`: openness and invariance.
* `TangleGeneral.Higher.exists_contDiffOn_isMeetDual`: **a smooth dual framing.**
-/

open CategoryTheory HigherBord HigherCat Set Filter Matrix
open TangleGeneral.Generation (smoothPart)
open scoped Topology ContDiff Manifold

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*}

/-- The number of framing rows with horizontal times: at the top axis the first row has none. -/
abbrev rowCount (p : Fin (n + 2)) : ℕ :=
  min ((p : ℕ) + 1) (n + 1)

/-- Its formula. -/
theorem rowCount_eq (p : Fin (n + 2)) : rowCount p = min ((p : ℕ) + 1) (n + 1) :=
  rfl

/-- Below the top axis every row up to the axis has a time. -/
theorem rowCount_of_le {p : Fin (n + 2)} (hp : (p : ℕ) ≤ n) : rowCount p = p + 1 :=
  min_eq_left (Nat.succ_le_succ hp)

/-- The horizontal time of a framing row up to the axis: the last times, the last one last. -/
def slopeRow (p : Fin (n + 2)) (a : Fin (rowCount p)) : Fin (k + (n + 1)) :=
  Fin.natAdd k ⟨n + 1 + a - rowCount p, by have := rowCount_eq p; have := a.isLt; omega⟩

/-- The coordinate from the axis backwards which a row reads. -/
def rowIndex (p : Fin (n + 2)) (a : Fin (rowCount p)) : Fin (n + 2) :=
  ⟨a + ((p : ℕ) + 1 - rowCount p), by have := rowCount_eq p; have := a.isLt; omega⟩

/-- These are the coordinates with rows. -/
theorem hasRow_rowIndex (p : Fin (n + 2)) (a : Fin (rowCount p)) : HasRow p (rowIndex p a) :=
  ⟨Fin.le_def.2 (show (a : ℕ) + _ ≤ p by have := rowCount_eq p; have := a.isLt; omega),
    show (p : ℕ) + 1 ≤ n + 1 + ((a : ℕ) + _) by have := rowCount_eq p; omega⟩

/-- Every coordinate with a row is one of them. -/
theorem exists_rowIndex_eq {p b : Fin (n + 2)} (h : HasRow p b) : ∃ a, rowIndex p a = b :=
  ⟨⟨b - ((p : ℕ) + 1 - rowCount p), by
      have := rowCount_eq p; have := Fin.le_def.1 h.1; have := h.2; omega⟩,
    Fin.ext (show (b : ℕ) - _ + _ = b by have := rowCount_eq p; have := h.2; omega)⟩

/-- The row of a coordinate up to the axis, the first row at one without time. -/
def rowAt (p : Fin (n + 2)) (a : Fin ((p : ℕ) + 1)) : Fin (rowCount p) :=
  ⟨a - ((p : ℕ) + 1 - rowCount p), by have := rowCount_eq p; have := a.isLt; omega⟩

/-- The rows are read at their times. -/
theorem readRows_rowIndex (p : Fin (n + 2)) (a : Fin (rowCount p))
    (x : Fin (k + (n + 1)) → ℝ) : readRows p x (rowIndex p a) = x (slopeRow p a) :=
  readRows_apply (hasRow_rowIndex p a) x _ (by
    show k + (n + 1 + a - rowCount p) + (p + 1) = k + (n + 1) + (a + ((p : ℕ) + 1 - rowCount p))
    have := rowCount_eq p; have := a.isLt; omega)

/-- The pairing of the slope of a matrix with the coordinates of a dual framing. -/
def meetPairing (p : Fin (n + 2)) (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) (z : Fin (rowCount p) → ℝ) : ℝ :=
  ∑ a, (g *ᵥ D (L z)) (slopeRow p a) * z a

/-- **A dual framing of a meet at a frame**: the slope of every matrix pairs positively with its
coordinates. -/
def IsMeetDual (p : Fin (n + 2)) (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) : Prop :=
  ∀ i, ∀ z, z ≠ 0 → 0 < meetPairing p (g i) D L z

/-- **The frames of a meet**: those onto the rows with a dual framing. -/
def meetFrames (p : Fin (n + 2)) (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) :
    Set ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :=
  {D | IsOntoRows p D ∧ ∃ L, IsMeetDual p g D L}

variable {p : Fin (n + 2)} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}

/-- **The dual framings at a frame are convex.** -/
theorem convex_setOf_isMeetDual (p : Fin (n + 2))
    (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    Convex ℝ {L | IsMeetDual p g D L} := by
  intro L hL L' hL' a b ha hb hab i z hz
  have e : meetPairing p (g i) D (a • L + b • L') z =
      a * meetPairing p (g i) D L z + b * meetPairing p (g i) D L' z := by
    simp only [meetPairing, _root_.add_apply, _root_.smul_apply, map_add, map_smul, mulVec_add,
      mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [e]
  exact (convex_Ioi (0 : ℝ)) (hL i z hz) (hL' i z hz) ha hb hab

/-- The frames with a given dual framing form an open set. -/
theorem isOpen_setOf_isMeetDual [Finite ι] (p : Fin (n + 2))
    (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) :
    IsOpen {D | IsMeetDual p g D L} := by
  have e : {D | IsMeetDual p g D L} =
      ⋂ i, {D | ∀ z ∈ Metric.sphere (0 : Fin (rowCount p) → ℝ) 1,
        0 < meetPairing p (g i) D L z} := by
    ext D
    simp only [IsMeetDual, Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ⟨fun h z hz ↦ h z (ne_zero_of_mem_unit_sphere ⟨z, hz⟩),
      fun h z hz ↦ ?_⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h' := h (‖z‖⁻¹ • z) (by simp [norm_smul, hn.ne'])
    have hsq : meetPairing p (g i) D L (‖z‖⁻¹ • z) =
        (‖z‖⁻¹ * ‖z‖⁻¹) * meetPairing p (g i) D L z := by
      simp only [meetPairing, map_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsq] at h'
    exact pos_of_mul_pos_right h' (mul_self_nonneg _)
  rw [e]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iff_mem_nhds.2 fun D₀ hD₀ ↦ ?_
  refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    (P := fun D z ↦ 0 < meetPairing p (g i) D L z) fun z hz ↦ ?_
  have hc : Continuous fun q : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) ×
      (Fin (rowCount p) → ℝ) ↦ meetPairing p (g i) q.1 L q.2 := by
    unfold meetPairing
    refine continuous_finsetSum _ fun a _ ↦ ?_
    exact ((continuous_apply _).comp (continuous_const.matrix_mulVec
      (continuous_fst.clm_apply (L.continuous.comp continuous_snd)))).mul
        ((continuous_apply a).comp continuous_snd)
  exact (isOpen_lt continuous_const hc).mem_nhds (hD₀ z hz)

/-- **The frames of a meet form an open set.** -/
theorem isOpen_meetFrames [Finite ι] (p : Fin (n + 2))
    (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) : IsOpen (meetFrames p g) := by
  have e : meetFrames p g = {D | IsOntoRows p D} ∩ ⋃ L, {D | IsMeetDual p g D L} := by
    ext D
    simp [meetFrames]
  rw [e]
  exact (isOpen_setOf_isOntoRows p).inter (isOpen_iUnion fun L ↦ isOpen_setOf_isMeetDual p g L)

/-- Dual framings follow changes of basis. -/
theorem IsMeetDual.of_comp {C : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
    (h : IsMeetDual p g (D.comp C) L) : IsMeetDual p g D (C.comp L) :=
  h

/-- **The frames of a meet do not depend on the basis of their planes.** -/
theorem mem_meetFrames_comp_iff {C : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
    (hC : Function.Injective C) : D.comp C ∈ meetFrames p g ↔ D ∈ meetFrames p g := by
  refine and_congr (isOntoRows_comp_iff hC)
    ⟨fun ⟨L, hL⟩ ↦ ⟨C.comp L, hL⟩, fun ⟨L, hL⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ : IsUnit C := ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hC, (LinearMap.injective_iff_surjective (f := C.toLinearMap)).1 hC⟩
  refine ⟨(↑u⁻¹ : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)).comp L, fun i z hz ↦ ?_⟩
  refine (hL i z hz).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
  have e : C ((↑u⁻¹ : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) (L z)) = L z :=
    DFunLike.congr_fun (show C * ↑u⁻¹ = 1 by rw [← hu, Units.mul_inv]) (L z)
  simp [e]

/-- **The meet has a dual framing which is smooth in the frame.** -/
theorem exists_contDiffOn_isMeetDual [Finite ι] (p : Fin (n + 2))
    (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) :
    ∃ L : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) →
        (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ),
      ContDiffOn ℝ ∞ L (meetFrames p g) ∧ ∀ D ∈ meetFrames p g, IsMeetDual p g D (L D) := by
  classical
  let U : TopologicalSpace.Opens ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :=
    ⟨meetFrames p g, isOpen_meetFrames p g⟩
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hloc : ∀ x : U, ∃ c, ∀ᶠ y in 𝓝 x, c ∈ {L | IsMeetDual p g y.1 L} := fun x ↦ by
    obtain ⟨L, hL⟩ := x.2.2
    exact ⟨L, ((isOpen_setOf_isMeetDual p g L).preimage continuous_subtype_val).mem_nhds hL⟩
  obtain ⟨s, hs⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    𝓘(ℝ, (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) (n := (⊤ : ℕ∞))
    (fun x : U ↦ convex_setOf_isMeetDual p g x.1) hloc
  refine ⟨fun D ↦ if h : D ∈ meetFrames p g then s ⟨D, h⟩ else 0, fun D hD ↦ ?_,
    fun D hD ↦ by simp only [dif_pos hD]; exact hs ⟨D, hD⟩⟩
  refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.1 ?_)
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨D, hD⟩)).1 ?_
  refine s.contMDiff.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  exact dif_pos x.2

variable (p g) in
/-- **The parameters of a meet**: families of paths of frames from the frames of the meet, with
smooth starting frames. -/
abbrev meetFrameSet :
    SSet.Subcomplex (ContinuousMap.yonedaPresheaf extSimplexTop
      {f : CapFrames k (n + 1) // startDir f ∈ meetFrames p g} : SSet.{0}) :=
  smoothPart (startDirOn (k := k) (meetFrames p g))

variable (p g) in
/-- The parameters of a meet form a Kan complex. -/
instance kanComplex_meetFrameSet [Finite ι] :
    SSet.KanComplex (meetFrameSet p g : SSet.{0}) :=
  (hasSmoothing_startDirOn (isOpen_meetFrames p g)).kanComplex_smoothPart

variable (p g) in
/-- **The parameters of a meet lie over the rows.** -/
def meetInclusion : (meetFrameSet p g : SSet.{0}) ⟶ (rowFrameSet k (n + 1) p : SSet.{0}) where
  app L := ↾fun x ↦
    ⟨((⟨fun f ↦ ⟨f.1, f.2.1⟩, continuous_subtype_val.subtype_mk _⟩ :
        C({f : CapFrames k (n + 1) // startDir f ∈ meetFrames p g}, RowFrames k (n + 1) p)).comp
          (show C(ExtSimplex L.unop.len, _) from x.1) :
      C(ExtSimplex L.unop.len, RowFrames k (n + 1) p)), x.2⟩
  naturality _ _ _ := rfl

variable (p g) in
/-- **Taking planes of paths from the frames of a meet is a homotopy equivalence.** -/
def meetPlaneEquiv :
    ContinuousMap.HomotopyEquiv {f : CapFrames k (n + 1) // startDir f ∈ meetFrames p g}
      {γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈ meetFrames p g} :=
  planeEquivOn fun _ _ hC ↦ mem_meetFrames_comp_iff hC

end TangleGeneral.Higher
