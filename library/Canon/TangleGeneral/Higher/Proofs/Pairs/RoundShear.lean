import Canon.TangleGeneral.Higher.Proofs.Cap.RoundComponents
import Canon.TangleGeneral.Higher.Proofs.Pairs.ConnectedLifts

/-!
# Round starts are fixed by the shear onto the first row

A round start contains the axis of the last horizontal coordinate and is orthonormal, so it is
onto the first row and its shear vanishes: the sheared family of a path with a round start has
again this start, and lies in the component of the path.  So every component of the families of
frames has a sheared family with a round start.

## Main results

* `TangleGeneral.Values.shearOf_eq_zero_of_isRoundStart`: **round starts are not sheared.**
* `TangleGeneral.Values.exists_isRoundStart_shearedFrames_mk_eq`: **every component has a sheared
  family with a round start.**
-/

open CategoryTheory Opposite Simplicial HigherBord HigherCat
open TangleGeneral.Higher

noncomputable section

namespace TangleGeneral.Values

variable {c m : ℕ} {f : CapFrames (c + 1) (m + 1)}
  {e : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2))}

/-- A round start contains the axis of the last horizontal coordinate. -/
theorem exists_startDir_eq_single_last (he : IsRoundStart f e) :
    ∃ τ, startDir f τ = Pi.single (Fin.last (c + 1 + m)) 1 := by
  refine ⟨(e.symm (EuclideanSpace.single (Fin.last (m + 1)) 1)).ofLp,
    euclidVectorL_injective _ ?_⟩
  rw [he, WithLp.toLp_ofLp, e.apply_symm_apply, radiusEmbed_single]
  have h : radiusIndex c (m + 1) (Fin.last (m + 1)) = Sum.inr (Fin.last (c + 1 + m)) :=
    congrArg Sum.inr (Fin.ext (show c + (m + 1) = c + 1 + m by omega))
  rw [h]
  ext (i | i)
  · exact i.elim0
  · simp [euclidVectorL, PiLp.single_apply, Pi.single_apply]

/-- The first row is the last horizontal coordinate. -/
theorem readRows_zero_apply (x : Fin (c + 1 + (m + 1)) → ℝ) (a : Fin (m + 2)) :
    readRows (0 : Fin (m + 2)) x a = if a = 0 then x (Fin.last (c + 1 + m)) else 0 := by
  split_ifs with h
  · subst h
    refine readRows_apply ⟨le_rfl, by simp⟩ x _ ?_
    simp
    omega
  · exact readRows_of_not_hasRow (fun ha => h (Fin.le_zero_iff.1 ha.1)) x

/-- **A round start is onto the first row.** -/
theorem isOntoRows_zero_of_isRoundStart (he : IsRoundStart f e) :
    IsOntoRows (0 : Fin (m + 2)) (startDir f) := fun w => by
  obtain ⟨τ, hτ⟩ := exists_startDir_eq_single_last he
  refine ⟨w 0 • τ, fun a ha => ?_⟩
  obtain rfl : a = 0 := Fin.le_zero_iff.1 ha.1
  rw [readRows_zero_apply, if_pos rfl, map_smul, hτ]
  simp

/-- **Round starts are not sheared.** -/
theorem shearOf_eq_zero_of_isRoundStart (he : IsRoundStart f e) :
    shearOf (0 : Fin (m + 2)) (startDir f) = 0 := by
  obtain ⟨τ, hτ⟩ := exists_startDir_eq_single_last he
  have hlast : ∀ v, startDir f v (Fin.last (c + 1 + m)) = ∑ i, v i * τ i := fun v => by
    rw [← sum_startDir_mul he v τ, hτ]
    refine Eq.symm ((Fintype.sum_eq_single (Fin.last (c + 1 + m)) fun b hb => ?_).trans ?_)
    · simp [Pi.single_eq_of_ne hb]
    · simp
  have hpair : ∀ z, pairing ((readRows (0 : Fin (m + 2))).comp (startDir f)) z = z 0 • τ :=
    fun z => funext fun j => by
      simp only [pairing, ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
        smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
        readRows_zero_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (0 : Fin (m + 2)) (fun b _ hb => by simp [hb]) (by simp),
        if_pos rfl, hlast]
      simp [Pi.single_apply, mul_comm]
  have hoff : ∀ z, offRowPart (0 : Fin (m + 2))
      (startDir f (pairing ((readRows (0 : Fin (m + 2))).comp (startDir f)) z)) = 0 :=
    fun z => funext fun r => by
      rw [hpair, map_smul, hτ, map_smul, Pi.smul_apply, Pi.zero_apply, offRowPart,
        ContinuousLinearMap.pi_apply]
      split_ifs with h
      · exact smul_zero (z 0)
      · have hr : r ≠ Fin.last (c + 1 + m) := fun hr =>
          h (by subst hr; exact ⟨by simp, by simp; omega⟩)
        simp [Pi.single_eq_of_ne hr]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [shearOf, rowLift, neg_apply, ContinuousLinearMap.comp_apply, zero_apply]
  rw [hoff, neg_zero]

/-- **Every component of the families of frames has a sheared family with a round start.** -/
theorem exists_isRoundStart_shearedFrames_mk_eq
    (t : (smoothFrameSet (c + 1) (m + 1) : SSet.{0}) _⦋0⦌) :
    ∃ r : (rowFrameSet (c + 1) (m + 1) (0 : Fin (m + 2)) : SSet.{0}) _⦋0⦌,
      SSet.π₀.mk ((shearedFrames (0 : Fin (m + 2))).app (op ⦋0⦌) r) = SSet.π₀.mk t ∧
        ∃ e, IsRoundStart (smoothPoint ((shearedFrames (0 : Fin (m + 2))).app (op ⦋0⦌) r)
          ⟨Pi.single 0 1, by simp⟩) e := by
  obtain ⟨t₀, ht, e, he⟩ := exists_isRoundStart_mk_eq t
  let F : C(ExtSimplex 0, CapFrames (c + 1) (m + 1)) := smoothPoint t₀
  have hrow : ∀ s, IsOntoRows (0 : Fin (m + 2)) (startDir (F s)) := fun s => by
    rw [Subsingleton.elim s ⟨Pi.single 0 1, by simp⟩]
    exact isOntoRows_zero_of_isRoundStart he
  let r : (rowFrameSet (c + 1) (m + 1) (0 : Fin (m + 2)) : SSet.{0}) _⦋0⦌ :=
    ⟨(⟨fun s => ⟨F s, hrow s⟩, F.continuous.subtype_mk _⟩ :
      C(ExtSimplex 0, RowFrames (c + 1) (m + 1) (0 : Fin (m + 2)))), t₀.2⟩
  refine ⟨r, ?_, e, fun τ => ?_⟩
  · have h : Canon.IsHomotopic (rowShear (k := c + 1) (0 : Fin (m + 2))).map (𝟙 _) :=
      congrArg Bridge.toMappingComponent (rowShear (k := c + 1) (0 : Fin (m + 2))).mk_map
    have h' : Canon.IsHomotopic (shearedFrames (k := c + 1) (0 : Fin (m + 2)))
        (rowFrameIncl (c + 1) m 0) :=
      (h.postcomp (rowFrameIncl (c + 1) m 0)).trans (.of_eq (Category.id_comp _))
    exact (h'.π₀_mk_eq r).trans ht
  · show euclidVectorL _ (startDir (smoothPoint
      ((rowShear (0 : Fin (m + 2))).map.app _ r) _).1 τ) = _
    rw [(rowShear (0 : Fin (m + 2))).startDir_map]
    show euclidVectorL _ ((startDir (F _) + (1 : ℝ) • shearOf (0 : Fin (m + 2))
      (startDir (F _))) τ) = _
    rw [shearOf_eq_zero_of_isRoundStart he, smul_zero, add_zero]
    exact he τ

end TangleGeneral.Values

end
