/-
Tests for the embeddings of planes given by configurations of little disks.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Composition
import Canon.FactorizationHomology.Coefficient
import Canon.Published2.DiscEmbeddings.LittleDisks

/-!
# Tests for little disks as embeddings of planes

In the disk chart the planes are embedded as round disks; two disks side by side embed two planes.
The disk that fills the unit disk gives the identity, compositions of little disks give composites,
and a half turn is not given by little disks.
-/

namespace Published2.DiscEmbeddings.LittleDisksSanity

open FactorizationHomology.Disk2Op Metric OpenPartialHomeomorph Operad Set

variable {k : ℕ} (c : LittleDiskConfig (EuclideanSpace ℝ (Fin 2)) k)

/-- With the plane seen as the open unit disk, the `i`-th plane is embedded by `z ↦ r z + b`. -/
theorem univUnitBall_map (i : Fin k) (p : EuclideanSpace ℝ (Fin 2)) :
    univUnitBall ((ofLittleDisks c).map i p) =
      (c.1 i).radius • univUnitBall p + (c.1 i).centre :=
  univUnitBall.right_inv (littleDisk_mem_ball (c.1 i) p)

/-- In the unit disk the image of the `i`-th plane is the open disk of radius `r` about `b`. -/
theorem image_range_map (i : Fin k) :
    univUnitBall '' range ((ofLittleDisks c).map i) = ball (c.1 i).centre (c.1 i).radius := by
  ext z
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [univUnitBall_map]
    exact radius_smul_add_centre_mem _ (univUnitBall_mem_ball p)
  · intro hz
    have hr := (c.1 i).radius_pos
    have hw : (c.1 i).radius⁻¹ • (z - (c.1 i).centre) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_one₀ hr]
      exact mem_ball_iff_norm.1 hz
    refine ⟨_, ⟨univUnitBall.symm ((c.1 i).radius⁻¹ • (z - (c.1 i).centre)), rfl⟩, ?_⟩
    rw [univUnitBall_map, univUnitBall.right_inv hw, smul_inv_smul₀ hr.ne', sub_add_cancel]

/-- Two disks of radius `1 / 4`, one about the origin and one on its right. -/
noncomputable def twoDisks : LittleDiskConfig (EuclideanSpace ℝ (Fin 2)) 2 :=
  let D (i : Fin 2) : LittleDisk (EuclideanSpace ℝ (Fin 2)) :=
    { radius := 1 / 4
      centre := EuclideanSpace.single 0 (3 / 4 * (i : ℝ))
      radius_pos := by norm_num
      radius_add_norm_le := by fin_cases i <;> norm_num
      radius_eq_one := fun h => (not_subsingleton _ h).elim }
  have hD : (D 0).Apart (D 1) := by
    rw [LittleDisk.apart_iff, show (D 0).centre = 0 by simp [D], zero_sub, norm_neg]
    norm_num [D]
  ⟨D, fun r s h => by
    fin_cases r <;> fin_cases s
    · exact absurd rfl h
    · exact hD
    · exact hD.symm
    · exact absurd rfl h⟩

/-- The two disks give an embedding of two planes: the first plane fills the disk about the origin,
the second one the disk about the point `(3 / 4, 0)`. -/
theorem image_range_map_twoDisks :
    univUnitBall '' range ((ofLittleDisks twoDisks).map 0) = ball 0 (1 / 4) ∧
      univUnitBall '' range ((ofLittleDisks twoDisks).map 1) =
        ball (EuclideanSpace.single 0 (3 / 4)) (1 / 4) := by
  constructor <;> rw [image_range_map] <;> simp [twoDisks, (PiLp.single_eq_zero_iff 2 _).2]

/-- The single disk that fills the unit disk gives the identity of the plane. -/
theorem ofLittleDisks_eq_refl (c : LittleDiskConfig (EuclideanSpace ℝ (Fin 2)) 1)
    (hr : (c.1 0).radius = 1) (hb : (c.1 0).centre = 0) : ofLittleDisks c = .refl 1 := by
  refine PlanesEmbedding.ext' (Subsingleton.elim _ _) (funext fun i => funext fun p => ?_)
  obtain rfl := Subsingleton.elim 0 i
  refine univUnitBall.injOn (mem_univ _) (mem_univ _) ((univUnitBall_map c 0 p).trans ?_)
  rw [hr, hb, one_smul, add_zero]
  rfl

/-- Putting the little disks of `d i` into the `i`-th disk of `c`, for all `i`, corresponds to
composing the embeddings. -/
theorem map_comp (js : Fin k → ℕ) (d : ∀ i, LittleDiskConfig (EuclideanSpace ℝ (Fin 2)) (js i))
    (i : Fin k) (l : Fin (js i)) :
    (ofLittleDisks (c.comp js d)).map (finSigmaFinEquiv ⟨i, l⟩) =
      (ofLittleDisks c).map i ∘ (ofLittleDisks (d i)).map l := by
  have h : (c.comp js d).1 (finSigmaFinEquiv ⟨i, l⟩) = (c.1 i).comp ((d i).1 l) :=
    congrArg (fun s : Σ i, Fin (js i) => (c.1 s.1).comp ((d s.1).1 s.2))
      (finSigmaFinEquiv.symm_apply_apply ⟨i, l⟩)
  funext p
  refine univUnitBall.injOn (mem_univ _) (mem_univ _) ((univUnitBall_map _ _ p).trans ?_)
  rw [Function.comp_apply, univUnitBall_map, univUnitBall_map, h]
  simp [LittleDisk.comp, smul_add, mul_smul, add_assoc]

/-- A configuration is determined by the embedding that it gives. -/
theorem injective_ofLittleDisks :
    Function.Injective (ofLittleDisks : LittleDiskConfig (EuclideanSpace ℝ (Fin 2)) k → _) := by
  intro c c' h
  refine Subtype.ext (funext fun i => ?_)
  have h1 : ∀ p : EuclideanSpace ℝ (Fin 2), (c.1 i).radius • univUnitBall p + (c.1 i).centre =
      (c'.1 i).radius • univUnitBall p + (c'.1 i).centre := fun p => by
    rw [← univUnitBall_map, h, univUnitBall_map]
  have h2 : (c.1 i).centre = (c'.1 i).centre := by simpa using h1 0
  obtain ⟨p, hp⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  have h3 : univUnitBall p ≠ 0 := fun h => hp (univUnitBall.injOn (mem_univ p) (mem_univ 0)
    (h.trans univUnitBall_apply_zero.symm))
  exact LittleDisk.ext (smul_left_injective ℝ h3 (by simpa [h2] using h1 p)) h2

/-- A failure. The half turn of the plane is not given by a little disk, as these do not turn. -/
theorem turn_notMem_range : turn 1 Real.pi ∉ range
    (ofLittleDisks : LittleDiskConfig (EuclideanSpace ℝ (Fin 2)) 1 → _) := by
  rintro ⟨c, hc⟩
  have h1 : ∀ p : EuclideanSpace ℝ (Fin 2),
      univUnitBall (-p) = (c.1 0).radius • univUnitBall p + (c.1 0).centre := fun p => by
    rw [← univUnitBall_map, hc]
    congr 1
    ext i
    fin_cases i <;> simp [turn, FactorizationHomology.PlaneMap.rot]
  have h2 : (c.1 0).centre = 0 := by simpa using (h1 0).symm
  obtain ⟨p, hp⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  have h3 : univUnitBall p ≠ 0 := fun h => hp (univUnitBall.injOn (mem_univ p) (mem_univ 0)
    (h.trans univUnitBall_apply_zero.symm))
  have h4 : (-1 : ℝ) • univUnitBall p = (c.1 0).radius • univUnitBall p := by
    simpa [h2, univUnitBall_apply] using h1 p
  linarith [(c.1 0).radius_pos, smul_left_injective ℝ h3 h4]

end Published2.DiscEmbeddings.LittleDisksSanity
