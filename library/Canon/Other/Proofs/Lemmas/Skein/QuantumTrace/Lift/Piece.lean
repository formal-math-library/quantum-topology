import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Arc

/-!
# Lifted segments as arcs in the pieces

A lifted segment of a tangle admissible at the cuts meets the boundary of its piece transversally
and with upward framing, and its framing is nowhere tangent. Two segments that meet at a cut lift to
different points over it.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : Tangle S.punctured} {ι : Type*}
  {b : ι → LevelBand S.punctured} (hK : IsBreaks (cutBreaks G T)) {j : Segment (cutBreaks G T)}
  {k : Fin G.numPieces} {a : ℝ → FramedPoint (G.piece k).punctured}
  (has : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ a (Icc 0 1))
  (ha : ∀ u ∈ Icc (0 : ℝ) 1, G.framedProj k (a u) = T.strands j.strand (j.time u))
include hK has ha

/-- The velocity of a lifted segment projects to that of the strand, scaled by its length. -/
theorem mfderiv_lift_velocity {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    mfderiv thickeningModel thickeningModel (G.thickProj k) (a u).proj
        (arcVelocity (fun s => (a s).proj) u) =
      (j.stop - j.start) • (show EuclideanSpace ℝ (Fin 2) × ℝ from mfderivWithin 𝓘(ℝ)
        thickeningModel (fun t => (T.strands j.strand t).proj) (times j.strand) (j.time u)
        (1 : ℝ)) := by
  have hu' := (uniqueDiffOn_Icc zero_lt_one u hu).uniqueMDiffWithinAt
  have hmaps : MapsTo j.time (Icc 0 1) (times j.strand) := fun s hs =>
    j.Icc_subset_times hK (j.time_mem_Icc hK hs)
  have hq : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun s => (a s).proj) (Icc 0 1) u :=
    ((Bundle.contMDiff_proj (IB := thickeningModel) (n := ∞)
      (TangentSpace thickeningModel : (G.piece k).punctured × ℝ → Type _)).comp_contMDiffOn has
        u hu).mdifferentiableWithinAt (by simp)
  have hd : HasDerivAt j.time (j.stop - j.start) u := by
    exact (((hasDerivAt_id' u).const_mul (j.stop - j.start)).const_add j.start).congr_deriv
      (mul_one _)
  have hc : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun t => (T.strands j.strand t).proj)
      (times j.strand) (j.time u) :=
    (contMDiffOn_strand_proj _ _ (hmaps hu)).mdifferentiableWithinAt (by simp)
  have h1 := mfderiv_comp_mfderivWithin u
    (((G.proj_contMDiff k).prodMap contMDiff_id).mdifferentiableAt (n := ∞) (by simp) :
      MDifferentiableAt thickeningModel thickeningModel (G.thickProj k) (a u).proj) hq hu'
  have h2 := mfderivWithin_comp u hc
    hd.differentiableAt.differentiableWithinAt.mdifferentiableWithinAt
    hmaps hu'
  have heq : mfderivWithin 𝓘(ℝ) thickeningModel (G.thickProj k ∘ fun s => (a s).proj) (Icc 0 1) u =
      mfderivWithin 𝓘(ℝ) thickeningModel ((fun t => (T.strands j.strand t).proj) ∘ j.time)
        (Icc 0 1) u :=
    mfderivWithin_congr (fun s hs => congrArg (fun p : FramedPoint S.punctured => p.proj) (ha s hs))
      (congrArg (fun p : FramedPoint S.punctured => p.proj) (ha u hu))
  refine Eq.trans ?_ (((DFunLike.congr_fun h1 (1 : ℝ)).symm.trans
    (DFunLike.congr_fun heq (1 : ℝ))).trans ((DFunLike.congr_fun h2 (1 : ℝ)).trans ?_))
  · rfl
  · show mfderivWithin 𝓘(ℝ) thickeningModel (fun t => (T.strands j.strand t).proj)
      (times j.strand) (j.time u) (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) j.time (Icc 0 1) u (1 : ℝ)) = _
    rw [mfderivWithin_eq_fderivWithin]
    erw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one u hu)]
    refine Eq.trans (congrArg _ ?_) (ContinuousLinearMap.map_smul _ (j.stop - j.start) (1 : ℝ))
    show (1 : ℝ) * (j.stop - j.start) = (j.stop - j.start) * 1
    ring

/-- The velocity on the surface of a lifted segment is that of the strand, scaled. -/
theorem mfderiv_proj_lift_velocity {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) (a u).proj.1 (arcVelocity (fun s => (a s).proj) u).1 =
      (j.stop - j.start) • strandVelocity T j.strand (j.time u) := by
  have h := mfderiv_lift_velocity hK has ha hu
  rw [G.mfderiv_thickProj k (a u).proj] at h
  have h1 := congrArg Prod.fst h
  refine Eq.trans h1 ?_
  show (j.stop - j.start) • _ = _
  congr 1
  exact fst_mfderivWithin ((contMDiffOn_strand_proj _ _ (j.Icc_subset_times hK
    (j.time_mem_Icc hK hu))).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_times (j.Icc_subset_times hK (j.time_mem_Icc hK hu)))

/-- The framing of a lifted segment is nowhere tangent. -/
theorem lift_independent {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![arcVelocity (fun s => (a s).proj) u, (a u).vector] := by
  set t := j.time u
  have ht := j.Icc_subset_times hK (j.time_mem_Icc hK hu)
  have hbase : LinearIndependent ℝ ![(show EuclideanSpace ℝ (Fin 2) × ℝ from mfderivWithin 𝓘(ℝ)
      thickeningModel (fun t => (T.strands j.strand t).proj) (times j.strand) t (1 : ℝ)),
      (T.strands j.strand t).vector] := by
    revert ht
    rcases j.strand with i | i <;> intro ht
    · show LinearIndependent ℝ ![mfderivWithin 𝓘(ℝ) thickeningModel
        (fun s => (T.loop i s).proj) univ t (1 : ℝ), _]
      rw [mfderivWithin_univ]
      exact T.isTangleBand.loops.independent i t
    · exact T.isTangleBand.independent i t ht
  have h := mfderiv_lift_velocity hK has ha hu
  have hv : mfderiv thickeningModel thickeningModel (G.thickProj k) (a u).proj (a u).2 =
      (T.strands j.strand t).vector :=
    congrArg FramedPoint.vector (ha u hu)
  have hd : j.stop - j.start ≠ 0 := sub_ne_zero.2 (j.stop_spec hK).2.1.ne'
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have := congrArg (mfderiv thickeningModel thickeningModel (G.thickProj k) (a u).proj) hxy
  erw [map_add, map_smul, map_smul, map_zero, h, hv, smul_smul] at this
  obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hbase _ _ this
  exact ⟨(mul_eq_zero.1 hx).resolve_right hd, hy⟩

variable (hb : Pairwise (Disjoint on fun e => (b e).range))
  (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
  (hT : IsAdmissible b (fun _ => 0) T.strands) {u : ℝ}
include hb hcuts hT

/-- At its ends a lifted segment is transverse to the boundary of the piece. -/
theorem lift_transverse (hu : u = 0 ∨ u = 1) :
    (arcVelocity (fun s => (a s).proj) u).1 0 ≠ 0 := fun h0 => by
  have hu01 : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp
  have ht := j.Icc_subset_times hK (j.time_mem_Icc hK hu01)
  have hv := mfderiv_proj_lift_velocity hK has ha hu01
  have hbd := (lift_interior_boundary hcuts hK j hu01 (ha u hu01)).2 hu
  have hp : G.proj k (a u).proj.1 = strandPos T j.strand (j.time u) :=
    congrArg (fun p : FramedPoint S.punctured => p.proj.1) (ha u hu01)
  have hd : j.stop - j.start ≠ 0 := sub_ne_zero.2 (j.stop_spec hK).2.1.ne'
  by_cases hcut : strandPos T j.strand (j.time u) ∈ G.offCut
  · have hS : (𝓡∂ 2).IsBoundaryPoint (G.proj k (a u).proj.1) :=
      SurfaceGluing.isBoundaryPoint_proj hbd (hp ▸ hcut)
    have hz := mfderiv_apply_zero_of_isBoundaryPoint
      ((G.proj_contMDiff k).mdifferentiableAt (by simp)) hbd hS _ h0
    rw [hp] at hS
    erw [hv] at hz
    replace hz : (j.stop - j.start) * strandVelocity T j.strand (j.time u) 0 = 0 := hz
    have h := (mul_eq_zero.1 hz).resolve_left hd
    revert hS h ht
    generalize j.time u = t
    rcases j.strand with i | i <;> intro ht hS h
    · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (T.isTangleBand.loop_interior i t) hS
    · obtain ⟨e, rfl⟩ : ∃ e, endTime e = t := T.mem_endTimes_of_boundary i ht hS
      refine T.isTangleBand.transverse i e (Eq.trans ?_ h)
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        (fst_mfderivWithin ((contMDiffOn_strand_proj (.inr i) _ (endTime_mem e)
          ).mdifferentiableWithinAt (by simp)) (uniqueMDiffWithinAt_times (c := .inr i)
            (endTime_mem e)))
  · refine SurfaceGluing.apply_zero_ne_zero hb hcuts hbd (hp ▸ hcut) (fun e he => ?_) h0
    rw [hp] at he
    rw [hv]
    intro hz
    erw [map_smul, smul_eq_zero] at hz
    have hne := mfderiv_level_strandVelocity_ne_zero hcuts hT ht hcut e he
    revert hz
    rw [hp]
    exact fun hz => hz.elim hd hne

omit has in
/-- At its ends a lifted segment is framed vertically upwards. -/
theorem lift_vertical (hu : u = 0 ∨ u = 1) : ∃ c > (0 : ℝ), (a u).vector = (0, c) := by
  have hu01 : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp
  have ht := j.Icc_subset_times hK (j.time_mem_Icc hK hu01)
  obtain ⟨c, hc, hv⟩ : ∃ c > (0 : ℝ), (T.strands j.strand (j.time u)).vector = (0, c) := by
    by_cases hcut : strandPos T j.strand (j.time u) ∈ G.offCut
    · have hS := SurfaceGluing.isBoundaryPoint_proj
        ((lift_interior_boundary hcuts hK j hu01 (ha u hu01)).2 hu)
        (show G.proj k (a u).proj.1 ∈ G.offCut by
          rw [show G.proj k (a u).proj.1 = strandPos T j.strand (j.time u) from
            congrArg (fun p : FramedPoint S.punctured => p.proj.1) (ha u hu01)]
          exact hcut)
      rw [show G.proj k (a u).proj.1 = strandPos T j.strand (j.time u) from
        congrArg (fun p : FramedPoint S.punctured => p.proj.1) (ha u hu01)] at hS
      revert hS ht
      generalize j.time u = t
      rcases j.strand with i | i <;> intro ht hS
      · exact absurd hS (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (T.isTangleBand.loop_interior i t))
      · obtain ⟨e, rfl⟩ : ∃ e, endTime e = t := T.mem_endTimes_of_boundary i ht hS
        exact T.isTangleBand.vertical i e
    · obtain ⟨e, he, -⟩ := SurfaceGluing.exists_band_of_notMem_offCut hb hcuts hcut
      exact (hT e).upright _ _ ht he
  refine ⟨c, hc, ?_⟩
  have he : a u = ⟨(a u).proj, ((0 : EuclideanSpace ℝ (Fin 2)), c)⟩ := by
    refine G.framedProj_injective_at rfl ((ha u hu01).trans ?_)
    rw [G.framedProj_vertical]
    exact Bundle.TotalSpace.ext (congrArg (fun p : FramedPoint S.punctured => p.proj)
      (ha u hu01)).symm (heq_of_eq hv)
  exact congrArg FramedPoint.vector he

/-- A segment that stops at a cut does not lift to the same point as one that starts there. -/
theorem lift_ne_of_meet {j' : Segment (cutBreaks G T)} {a' : ℝ → FramedPoint (G.piece k).punctured}
    (has' : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ a' (Icc 0 1))
    (ha' : ∀ u ∈ Icc (0 : ℝ) 1, G.framedProj k (a' u) = T.strands j'.strand (j'.time u))
    (h : SameTime j.strand (j.time 1) j'.strand (j'.time 0)) :
    (a 1).proj.1 ≠ (a' 0).proj.1 := fun he => by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hb1 := (lift_interior_boundary hcuts hK j h1 (ha 1 h1)).2 (.inr rfl)
  have hd := (j.stop_spec hK).2.1
  have hd' := (j'.stop_spec hK).2.1
  have hv := mfderiv_proj_lift_velocity hK has ha h1
  have hv' := mfderiv_proj_lift_velocity hK has' ha' h0
  rw [strandVelocity_eq_of_sameTime h, ← he] at hv'
  set v := (arcVelocity (fun s => (a s).proj) 1).1
  set v' := (arcVelocity (fun s => (a' s).proj) 0).1
  have hlin : (j'.stop - j'.start) • v = (j.stop - j.start) • v' := by
    refine (G.proj_orientation k (a 1).proj.1).bijective.injective ?_
    erw [map_smul, map_smul, hv, hv', smul_smul, smul_smul, mul_comm]
  have hq : ∀ {g : ℝ → FramedPoint (G.piece k).punctured} {s : ℝ},
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ g (Icc 0 1) → s = 0 ∨ s = 1 →
      (𝓡∂ 2).IsBoundaryPoint (g s).proj.1 →
      (s = 0 → 0 ≤ (arcVelocity (fun r => (g r).proj) s).1 0) ∧
        (s = 1 → (arcVelocity (fun r => (g r).proj) s).1 0 ≤ 0) := by
    intro g s hg hs hgb
    have hs01 : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
    have hp := ((Bundle.contMDiff_proj (IB := thickeningModel) (n := ∞)
      (TangentSpace thickeningModel : (G.piece k).punctured × ℝ → Type _)).comp_contMDiffOn hg
        s hs01).mdifferentiableWithinAt (by simp)
    have hf := fst_mfderivWithin hp (uniqueDiffOn_Icc zero_lt_one s hs01).uniqueMDiffWithinAt
    have hsign := SurfaceGluing.velocity_sign (g := fun r => (g r).proj.1) hs
      (mdifferentiableAt_fst.comp_mdifferentiableWithinAt s hp) hgb
    rw [show (arcVelocity (fun r => (g r).proj) s).1 = _ from hf]
    exact hsign
  have s1 := (hq has (.inr rfl) hb1).2 rfl
  have s2 := (hq has' (.inl rfl) (he ▸ hb1)).1 rfl
  have s3 := lift_transverse hK has ha hb hcuts hT (.inr rfl)
  have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hlin
  simp only [PiLp.smul_apply, smul_eq_mul] at this
  nlinarith [mul_nonneg (sub_pos.2 hd).le s2,
    mul_neg_of_pos_of_neg (sub_pos.2 hd') (lt_of_le_of_ne s1 s3)]

end Canon.Skein

end
