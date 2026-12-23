import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Realisation.Strands
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint

/-!
# Strands run from a spot

Every spot starts one directed strand, which ends at the other end of that strand; the strand
followed backwards starts there. Where a directed strand ends at a glued spot it runs smoothly into
the one starting at the glued spot.

## Main results

* `Canon.IdealTriangulation.StrandChords.eventually_along_join`
* `Canon.IdealTriangulation.StrandChords.eq_of_along_eq`
-/

noncomputable section

open Set Filter Function TopologicalSpace
open scoped Manifold Topology ContDiff

namespace Canon.IdealTriangulation.StrandChords

open Skein TriangleGluing

variable {S : MarkedSurface} {T : IdealTriangulation S} {c : Fin T.numFaces × Fin 3 → ℕ}
  (C : T.StrandChords c)

/-- The time on a strand of the time from one of its ends. -/
def timeFrom (b : Bool) (u : ℝ) : ℝ := cond b (1 - u) u

/-- The point at a time on the strand that starts at a spot. -/
def along (q : Spot c) (u : ℝ) : S.punctured :=
  C.point ((strandEndEquiv c).symm q).1 (timeFrom ((strandEndEquiv c).symm q).2 u)

/-- The height at a time on the strand that starts at a spot. -/
def alongHeight (lev : Spot c → ℝ) (q : Spot c) (u : ℝ) : ℝ :=
  strandHeight lev ((strandEndEquiv c).symm q).1 (timeFrom ((strandEndEquiv c).symm q).2 u)

/-- The band at a spot, in the punctured surface. -/
def bandPt (q : Spot c) (z : ℝ × ℝ) : S.punctured :=
  open scoped Classical in
  if h : (C.band q.1).toFun z ∈ S.punctured then ⟨_, h⟩ else C.spotPt q

/-- The strand from an end is the strand. -/
lemma along_strandEnd (k : Strand c) (b : Bool) (u : ℝ) :
    C.along (strandEnd c (k, b)) u = C.point k (timeFrom b u) := by
  rw [along, show strandEnd c (k, b) = strandEndEquiv c (k, b) from rfl, Equiv.symm_apply_apply]

omit C in
/-- The height from an end is the height of the strand. -/
lemma alongHeight_strandEnd (lev : Spot c → ℝ) (k : Strand c) (b : Bool) (u : ℝ) :
    alongHeight lev (strandEnd c (k, b)) u = strandHeight lev k (timeFrom b u) := by
  rw [alongHeight, show strandEnd c (k, b) = strandEndEquiv c (k, b) from rfl,
    Equiv.symm_apply_apply]

omit C in
/-- The time from the other end is the time backwards. -/
lemma timeFrom_not (b : Bool) (u : ℝ) : timeFrom (!b) u = timeFrom b (1 - u) := by
  cases b <;> simp [timeFrom]

/-- The strand from the other end is the strand backwards. -/
lemma along_otherEnd (q : Spot c) (u : ℝ) : C.along (otherEnd c q) u = C.along q (1 - u) := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  rw [otherEnd_strandEnd, C.along_strandEnd, C.along_strandEnd, timeFrom_not]

omit C in
/-- The height from the other end is the height backwards. -/
lemma alongHeight_otherEnd (lev : Spot c → ℝ) (q : Spot c) (u : ℝ) :
    alongHeight lev (otherEnd c q) u = alongHeight lev q (1 - u) := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  rw [otherEnd_strandEnd, alongHeight_strandEnd, alongHeight_strandEnd, timeFrom_not]

omit C in
/-- Times from an end stay in the unit interval. -/
lemma timeFrom_mem (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    timeFrom b u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := hu
  cases b
  · exact ⟨h₀, h₁⟩
  · constructor <;> simp only [timeFrom, cond_true] <;> linarith

/-- A strand starts at its spot. -/
lemma along_zero (q : Spot c) : C.along q 0 = C.spotPt q := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  rw [C.along_strandEnd, ← C.point_endTime]
  cases b <;> simp [timeFrom, endTime]

/-- A strand stops at the other end. -/
lemma along_one (q : Spot c) : C.along q 1 = C.spotPt (otherEnd c q) := by
  rw [← C.along_zero, C.along_otherEnd, sub_zero]

/-- The directed strands are smooth. -/
lemma contMDiffOn_along (q : Spot c) : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (C.along q) (Icc 0 1) := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  have hs : ContDiff ℝ ∞ (timeFrom b) := by
    cases b
    exacts [contDiff_id, contDiff_const.sub contDiff_id]
  exact ((C.contMDiffOn_point k).comp hs.contMDiff.contMDiffOn
    (fun u hu => timeFrom_mem b hu)).congr fun u _ => C.along_strandEnd k b u

/-- The directed strands are immersed. -/
lemma shadowVelocity_along_ne_zero (q : Spot c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    shadowVelocity (C.along q) u ≠ 0 := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  rw [show C.along (strandEnd c (k, b)) = C.point k ∘ timeFrom b from
    funext fun v => C.along_strandEnd k b v]
  intro h0
  refine C.shadowVelocity_point_ne_zero k (timeFrom_mem b hu) ?_
  have hd := ((C.contMDiffOn_point k) _ (timeFrom_mem b hu)).mdifferentiableWithinAt
    (n := ∞) (by simp)
  have ht : HasDerivWithinAt (timeFrom b) (cond b (-1) 1) (Icc 0 1) u := by
    cases b
    exacts [hasDerivWithinAt_id u _, (hasDerivWithinAt_id u _).const_sub 1]
  have hc := hd.hasMFDerivWithinAt.comp u ht.hasFDerivWithinAt.hasMFDerivWithinAt
    fun v hv => timeFrom_mem b hv
  rw [shadowVelocity, hc.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one u hu))] at h0
  set D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (C.point k) (Icc 0 1) (timeFrom b u)
  have h1 : D ((cond b (-1) 1 : ℝ) • (1 : ℝ)) = 0 := by
    refine Eq.trans (congrArg D ?_) h0
    exact ((smul_eq_mul _ _).trans (mul_comm _ _)).trans (smul_eq_mul (1 : ℝ) _).symm
  rw [map_smul, smul_eq_zero] at h1
  exact h1.resolve_left (by cases b <;> norm_num)

omit C in
/-- The height along a directed strand is smooth. -/
lemma contDiff_alongHeight (lev : Spot c → ℝ) (q : Spot c) :
    ContDiff ℝ ∞ (alongHeight lev q) := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  have hb : ContDiff ℝ ∞ (timeFrom b) := by
    cases b
    exacts [contDiff_id, contDiff_const.sub contDiff_id]
  rw [show alongHeight lev (strandEnd c (k, b)) = strandHeight lev k ∘ timeFrom b from
    funext (alongHeight_strandEnd lev k b)]
  exact (contDiff_strandHeight lev k).comp hb

omit C in
/-- The height along a directed strand stays between its ends. -/
lemma alongHeight_mem {lev : Spot c → ℝ} (h : ∀ q, lev q ∈ Ioo (0 : ℝ) 1) (q : Spot c) (u : ℝ) :
    alongHeight lev q u ∈ Ioo (0 : ℝ) 1 :=
  strandHeight_mem h _ _

omit C in
/-- Near its start a directed strand has the height of its spot. -/
lemma eventually_alongHeight_start (lev : Spot c → ℝ) (q : Spot c) :
    ∀ᶠ u in 𝓝 (0 : ℝ), alongHeight lev q u = lev q := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  have ht : Tendsto (timeFrom b) (𝓝 0) (𝓝 (endTime b)) := by
    cases b
    · exact tendsto_id
    · exact (continuous_const.sub continuous_id).tendsto' _ _ (by simp [endTime])
  filter_upwards [ht.eventually (eventually_strandHeight lev k b)] with u hu
  rw [alongHeight_strandEnd, hu]

omit C in
/-- Near its stop a directed strand has the height of the other spot. -/
lemma eventually_alongHeight_stop (lev : Spot c → ℝ) (q : Spot c) :
    ∀ᶠ u in 𝓝 (1 : ℝ), alongHeight lev q u = lev (otherEnd c q) := by
  filter_upwards [((continuous_const.sub continuous_id).tendsto' (1 : ℝ) 0 (sub_self 1)
    ).eventually (eventually_alongHeight_start lev (otherEnd c q))] with u hu
  simpa [alongHeight_otherEnd] using hu

/-- Near its start a directed strand follows the band at its spot. -/
lemma eventually_along_start (q : Spot c) : ∀ᶠ u in 𝓝[≥] (0 : ℝ),
    (C.along q u : S.carrier) = (C.band q.1).toFun (spotPos c q, C.speed * u) := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  cases b
  · filter_upwards [C.eventually_point_start k] with u hu
    rw [C.along_strandEnd]
    exact hu
  · have ht : Tendsto (fun u : ℝ => 1 - u) (𝓝[≥] 0) (𝓝[≤] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu => ?_⟩
      · exact ((continuous_const.sub continuous_id).tendsto' _ _ (sub_zero 1)).mono_left
          nhdsWithin_le_nhds
      · simpa using hu
    filter_upwards [ht.eventually (C.eventually_point_stop k)] with u hu
    rw [C.along_strandEnd]
    refine hu.trans ?_
    rw [sub_sub_cancel]
    rfl

/-- Near its stop a directed strand follows the band at the other spot. -/
lemma eventually_along_stop (q : Spot c) : ∀ᶠ u in 𝓝[≤] (1 : ℝ), (C.along q u : S.carrier) =
    (C.band (otherEnd c q).1).toFun (spotPos c (otherEnd c q), C.speed * (1 - u)) := by
  have ht : Tendsto (fun u : ℝ => 1 - u) (𝓝[≤] 1) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu => ?_⟩
    · exact ((continuous_const.sub continuous_id).tendsto' _ _ (sub_self 1)).mono_left
        nhdsWithin_le_nhds
    · exact sub_nonneg.2 (mem_Iic.1 hu)
  filter_upwards [ht.eventually (C.eventually_along_start (otherEnd c q))] with u hu
  rwa [C.along_otherEnd, sub_sub_cancel] at hu

/-- Off the marked points the band in the punctured surface lies over the band. -/
lemma coe_bandPt_of_mem (q : Spot c) {z : ℝ × ℝ} (hz : (C.band q.1).toFun z ∈ S.punctured) :
    (C.bandPt q z : S.carrier) = (C.band q.1).toFun z := by
  rw [bandPt, dif_pos hz]

/-- The band at a spot in the punctured surface lies over the band. -/
lemma coe_bandPt (q : Spot c) {z : ℝ × ℝ} (hz : 0 ≤ z.2) :
    (C.bandPt q z : S.carrier) = (C.band q.1).toFun z :=
  C.coe_bandPt_of_mem q ((C.band q.1).notMem_marked hz)

/-- The band at a glued spot in the punctured surface is smooth along its fibre. -/
lemma contMDiffAt_bandPt {q : Spot c} (h : T.gluing.glueSide q.1 ≠ q.1) :
    ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ (fun u => C.bandPt q (spotPos c q, C.speed * u)) 0 := by
  obtain ⟨A, hA, -⟩ := C.band_glue q.1 h
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ 0).1 ?_
  have hval : ∀ z, (C.bandPt q z : S.carrier) = A.toFun z := fun z =>
    (C.coe_bandPt_of_mem q (hA.symm ▸ A.notMem_marked z)).trans (congrFun hA z)
  exact ((A.contMDiff _).comp 0 (contDiff_const.prodMk
    (contDiff_const.mul contDiff_id)).contMDiff.contMDiffAt).congr_of_eventuallyEq
    (Eventually.of_forall fun u => hval _)

/-- The band at a spot in the punctured surface is smooth on the closed upper half plane. -/
lemma contMDiffOn_bandPt (q : Spot c) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (C.bandPt q) {z | 0 ≤ z.2} := fun z hz =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
    (((C.band q.1).contMDiffOn z hz).congr (fun _ hw => C.coe_bandPt q hw) (C.coe_bandPt q hz))

/-- The band at a spot in the punctured surface is immersed. -/
lemma injective_mfderivWithin_bandPt (q : Spot c) {z : ℝ × ℝ} (hz : 0 ≤ z.2) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (C.bandPt q) {z | 0 ≤ z.2} z) := by
  intro v w hvw
  refine (C.band q.1).injective_mfderivWithin z hz ?_
  have hd := ((C.contMDiffOn_bandPt q z hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hv := ((contMDiff_subtype_val (U := S.punctured) (n := ∞)).mdifferentiable (by simp)
    (C.bandPt q z)).hasMFDerivAt.comp_hasMFDerivWithinAt _ hd
  have hv' := hv.congr_of_eventuallyEq (f₁ := (C.band q.1).toFun)
    (eventually_nhdsWithin_of_forall fun _ hw => (C.coe_bandPt q hw).symm)
    (C.coe_bandPt q hz).symm
  rw [hv'.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (by rw [show {z : ℝ × ℝ | 0 ≤ z.2} = univ ×ˢ Ici (0 : ℝ) by ext; simp]
        exact uniqueDiffWithinAt_univ.prod (uniqueDiffOn_Ici 0 _ hz)))]
  exact congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) Subtype.val (C.bandPt q z)) hvw

/-- Where a strand stops at a glued spot it follows the band of the glued spot on. -/
lemma eventually_along_join (hc : T.gluing.IsCornerData fun k => (c k : ℤ)) (q : Spot c)
    (h : T.gluing.glueSide (otherEnd c q).1 ≠ (otherEnd c q).1) : ∀ᶠ u in 𝓝[≤] (1 : ℝ),
    C.along q u = C.bandPt (glueSpot hc (otherEnd c q))
      (spotPos c (glueSpot hc (otherEnd c q)), C.speed * (u - 1)) := by
  set p := otherEnd c q
  obtain ⟨A, hA, hA'⟩ := C.band_glue p.1 h
  filter_upwards [C.eventually_along_stop q] with u hu
  refine Subtype.ext ?_
  have hval : ∀ z, (C.band (glueSpot hc p).1).toFun z = A.toFun (-z) := fun z => by
    rw [glueSpot_fst, hA']
  rw [C.coe_bandPt_of_mem _ ((hval _).symm ▸ A.notMem_marked _), hu, hA, hval,
    spotPos_glueSpot hc h]
  simp only [Prod.neg_mk, neg_neg]
  congr 2
  ring

/-- Directed strands meet only as one strand or at glued ends. -/
theorem eq_of_along_eq (hc : T.gluing.IsCornerData fun k => (c k : ℤ)) {q q' : Spot c} {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (e : C.along q u = C.along q' v) :
    q = q' ∧ u = v ∨ q' = otherEnd c q ∧ v = 1 - u ∨
      ∃ b b', u = endTime b ∧ v = endTime b' ∧
        cond b' (otherEnd c q') q' = glueSpot hc (cond b (otherEnd c q) q) := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (bijective_strandEnd c).2 q
  obtain ⟨⟨k', b'⟩, rfl⟩ := (bijective_strandEnd c).2 q'
  rw [C.along_strandEnd, C.along_strandEnd] at e
  rcases C.eq_of_point_eq hc (timeFrom_mem b hu) (timeFrom_mem b' hv) e with
    ⟨rfl, h⟩ | ⟨d, d', hd, hd', hg⟩
  · cases b <;> cases b' <;> simp only [timeFrom, cond_false, cond_true] at h
    · exact .inl ⟨rfl, h⟩
    · exact .inr (.inl ⟨(otherEnd_strandEnd c k false).symm, by linarith⟩)
    · exact .inr (.inl ⟨(otherEnd_strandEnd c k true).symm, h.symm⟩)
    · exact .inl ⟨rfl, by linarith⟩
  · have key : ∀ (k : Strand c) (b d : Bool) (w : ℝ), timeFrom b w = endTime d →
        w = endTime (xor b d) ∧
          cond (xor b d) (otherEnd c (strandEnd c (k, b))) (strandEnd c (k, b)) =
            strandEnd c (k, d) := by
      intro k b d w hw
      rw [otherEnd_strandEnd]
      cases b <;> cases d <;> simp [timeFrom, endTime] at hw ⊢ <;> linarith
    obtain ⟨hu', hs⟩ := key k b d u hd
    obtain ⟨hv', hs'⟩ := key k' b' d' v hd'
    exact .inr (.inr ⟨_, _, hu', hv', by rw [hs, hs', hg]⟩)

end Canon.IdealTriangulation.StrandChords

end
