import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndReorder
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.BackPiece
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ShadowIsotopy
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Transverse
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.Pieces
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.Transversality

/-!
# Diagrams transverse to the edges

Every diagram is made transverse to the edges by a motion fixed near the boundary. A diagram all
whose strands cross the interior edges transversally has only finitely many crossings with them. Its heights can be changed, keeping those of the ends, so that they differ at
different crossings. Then it is admissible at bands along the edges, so it has inverse images in
the pieces of a cutting along them.

## Main results

* `Canon.IdealTriangulation.IsTransverseTangle.isAdmissible`
* `Canon.IdealTriangulation.IsTransverseTangle.exists_heights`
* `Canon.IdealTriangulation.exists_family_isTransverseTangle`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

namespace Skein.Tangle.Heights

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- New heights do not spoil an embedded diagram. -/
lemma isEmbeddedDiagram_tangle (H : T.Heights) (hT : T.IsEmbeddedDiagram) :
    (H.tangle hT.isVertical).IsEmbeddedDiagram :=
  ⟨(H.isVertical_tangle _).loop, (H.isVertical_tangle _).arc, hT.2.2⟩

end Skein.Tangle.Heights

namespace IdealTriangulation

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S} {α : Tangle S.punctured}

namespace IsTransverseTangle

variable (h : T.IsTransverseTangle α) (β : T.EdgeBands)
include h

/-- At a crossing the level of the band changes at a nonzero rate along the strand. -/
lemma exists_hasDerivAt_level {d : T.InteriorEdge} {c : Fin α.numLoops ⊕ Fin α.numArcs} {t : ℝ}
    (ht : t ∈ times c) (hx : strandPos α c t ∈ (β.levelBand d).strip 0 0) :
    ∃ v ≠ (0 : ℝ), HasDerivAt (fun u => (β.levelBand d).level (strandPos α c u)) v t := by
  set B := β.band d
  have hin : t ∈ innerTimes c := α.isTangle_strands.mem_innerTimes ht
    ((β.levelBand d).isInteriorPoint ((β.levelBand d).strip_subset_range 0 0 hx))
  have hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) 1 (fun u => (strandPos α c u : S.carrier)) t :=
    ((contMDiff_subtype_val (n := ∞)).contMDiffAt.comp t ((contMDiffOn_strandPos c).contMDiffAt
      (mem_of_superset ((isOpen_innerTimes c).mem_nhds hin) (innerTimes_subset_times c)))).of_le
      (by simp)
  have hmem' : (strandPos α c t : S.carrier) ∈ (T.edge d.1).inner := by
    rw [β.strip_levelBand] at hx
    exact hx
  have hmem : (strandPos α c t : S.carrier) ∈ range B.toFun := β.inner_subset_range d hmem'
  have hT := h c t ht d.1 d.2 hmem'
  rw [← β.side_eq d] at hT
  obtain ⟨-, hne⟩ := (B.crossesTransversally_iff hγ hmem).1 hT
  have hB : DifferentiableAt ℝ (B.coord ∘ fun u => (strandPos α c u : S.carrier)) t :=
    ((((B.contMDiffAt_coord hmem).of_le (by simp)).comp t hγ).contDiffAt).differentiableAt
      (by simp)
  refine ⟨_, hne, (hasFDerivAt_snd.comp_hasDerivAt t hB.hasDerivAt).congr_of_eventuallyEq ?_⟩
  filter_upwards [hγ.continuousAt.eventually_mem
    (B.isOpenEmbedding.isOpen_range.mem_nhds hmem)] with u ⟨z, hz⟩
  show _ = (B.coord (strandPos α c u : S.carrier)).2
  rw [← hz, B.coord_toFun, show strandPos α c u = (β.levelBand d).toFun z.swap from
    Subtype.ext (hz.symm.trans rfl), LevelBand.level_toFun]
  rfl

/-- The strands cross each interior edge only finitely often in the unit interval. -/
lemma finite_crossings (d : T.InteriorEdge) (c : Fin α.numLoops ⊕ Fin α.numArcs) :
    {t ∈ Icc (0 : ℝ) 1 | strandPos α c t ∈ (β.levelBand d).strip 0 0}.Finite := by
  have hI : Icc (0 : ℝ) 1 ⊆ times c := by
    cases c
    exacts [subset_univ _, subset_rfl]
  refine IsCompact.finite (isCompact_Icc.of_isClosed_subset
    (((contMDiffOn_strandPos c).continuousOn.mono hI).preimage_isClosed_of_isClosed isClosed_Icc
      ((β.levelBand d).isClosed_strip 0 0)) fun t ht => ht.1)
    (isDiscrete_iff_nhdsNE.2 fun t ⟨ht, hx⟩ => ?_)
  obtain ⟨v, hv, hd⟩ := h.exists_hasDerivAt_level β (hI ht) hx
  rw [← disjoint_iff, disjoint_principal_right]
  filter_upwards [hd.eventually_ne hv (c := 0)] with u hu hu'
  obtain ⟨q, ⟨hq, -⟩, hqe⟩ := hu'.2
  exact hu (by rw [← hqe, LevelBand.level_toFun]; exact le_antisymm hq.2 hq.1)

/-- An embedded diagram with different heights at different crossings is admissible at bands
along the edges. -/
theorem isAdmissible (hd : α.IsEmbeddedDiagram)
    (hh : ∀ c c', ∀ s ∈ times c, ∀ s' ∈ times c', ∀ d d' : T.InteriorEdge,
      strandPos α c s ∈ (β.levelBand d).strip 0 0 →
      strandPos α c' s' ∈ (β.levelBand d').strip 0 0 →
      (α.strands c s).proj.2 = (α.strands c' s').proj.2 → SameTime c s c' s') :
    IsAdmissible β.levelBand (fun _ => 0) α.strands := fun d =>
  { transverse := fun c t ht hx => by
      have hr := (β.levelBand d).strip_subset_range 0 0 hx
      obtain ⟨v, hv, hd'⟩ := h.exists_hasDerivAt_level β ht hx
      have hc := (((β.levelBand d).contDiffAt_coords_comp (α.isTangle_strands.contMDiffAt
        (α.isTangle_strands.mem_innerTimes ht ((β.levelBand d).isInteriorPoint hr)))
          hr).fst.differentiableAt (by simp)).hasDerivAt
      intro h0
      refine hv (hd'.deriv.symm.trans ?_)
      exact (hasFDerivAt_fst.comp_hasDerivAt t hc).deriv.trans h0
    upright := fun c t ht _ => by
      cases c
      exacts [hd.1 _ t, hd.2.1 _ t ht]
    heights := fun c c' s hs s' hs' hx hx' he => hh c c' s hs s' hs' d d hx hx' he }

/-- An embedded diagram gets heights, with the old ones at the ends, that make it admissible at
bands along the edges. -/
theorem exists_heights (hd : α.IsEmbeddedDiagram) :
    ∃ H : α.Heights,
      (∀ p : α.End, H.arcHeight p.1 (endTime p.2) = (α.endPoint p).height) ∧
      IsAdmissible β.levelBand (fun _ => 0) (H.tangle hd.isVertical).strands := by
  classical
  set C : Fin α.numLoops ⊕ Fin α.numArcs → Set ℝ := fun c =>
    {t ∈ Icc (0 : ℝ) 1 | ∃ d, strandPos α c t ∈ (β.levelBand d).strip 0 0}
  have hC : ∀ c, (C c).Finite := fun c =>
    (finite_iUnion fun d => h.finite_crossings β d c).subset
      fun t ⟨ht, d, hx⟩ => mem_iUnion.2 ⟨d, ht, hx⟩
  have hinner : ∀ i, C (.inr i) ⊆ Ioo 0 1 := fun i t ⟨ht, d, hx⟩ =>
    α.isTangle_strands.mem_innerTimes (c := .inr i) ht
      ((β.levelBand d).isInteriorPoint ((β.levelBand d).strip_subset_range 0 0 hx))
  choose s hs using fun l => exists_shift_injOn_sin
    (((hC (.inl l)).inter_of_right (Ico 0 1)).countable) inter_subset_left
  let u : α.End → Ioo (0 : ℝ) 1 := fun p =>
    ⟨(α.endPoint p).height, α.isTangleBand.arc_height p.1 _ (endTime_mem p.2)⟩
  -- a margin below the heights of the ends and around the crossing times
  obtain ⟨m, ⟨⟨hm0, hm2⟩, hmu⟩, hmt⟩ : ∃ m, ((m ∈ Ioo (0 : ℝ) (1 / 2)) ∧
      ∀ p, m < u p ∧ m < 1 - u p) ∧ ∀ i, ∀ t ∈ C (.inr i), m < t ∧ m < 1 - t :=
    (((eventually_of_mem (Ioo_mem_nhdsGT (by norm_num)) fun _ hx => hx).and
      (eventually_all.2 fun p => nhdsWithin_le_nhds
        ((eventually_lt_nhds (u p).2.1).and (eventually_lt_nhds (sub_pos.2 (u p).2.2))))).and
      (eventually_all.2 fun i => (hC (.inr i)).eventually_all.2 fun t ht => nhdsWithin_le_nhds
        ((eventually_lt_nhds (hinner i ht).1).and
          (eventually_lt_nhds (sub_pos.2 (hinner i ht).2))))).exists (f := 𝓝[>] (0 : ℝ))
  set P : Set (Fin α.numArcs × ℝ) := ⋃ i, Prod.mk i '' C (.inr i)
  have hP : P.Finite := finite_iUnion fun i => (hC _).image _
  let a : Fin α.numArcs × ℝ → ℝ := fun p => α.affineHeight u p.1 p.2
  let q : Fin α.numArcs × ℝ → ℝ := fun p => (p.1 : ℝ) + p.2 / 2
  obtain ⟨ε, ⟨hε0, hε1⟩, hε⟩ := ((Ioo_infinite (div_pos hm0
    (show (0 : ℝ) < α.numArcs + 1 by positivity))).sdiff
      ((hP.prod hP).image fun z => (a z.2 - a z.1) / (q z.1 - q z.2))).nonempty
  rw [lt_div_iff₀ (by positivity)] at hε1
  let φ : ℝ → ℝ := fun t => plateau (1 / 2 - m) (1 / 2) (t - 1 / 2)
  have hφ : ∀ t, φ t ∈ Icc (0 : ℝ) 1 := fun t => plateau_mem_Icc _ _ _
  have hφe : ∀ b, φ (endTime b) = 0 := fun b =>
    plateau_eq_zero (by linarith) (le_abs.2 (by cases b <;> norm_num [endTime]))
  let A : Fin α.numArcs → ℝ → ℝ := fun i t => a (i, t) + ε * φ t * q (i, t)
  let B : Fin α.numLoops → ℝ → ℝ := fun l t =>
    m * (((l : ℝ) + 1 / 2 + Real.sin (2 * Real.pi * (t + s l)) / 4) / α.numLoops)
  have hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, m < A i t ∧ A i t < 1 := fun i t ht => by
    have hi : (i : ℝ) + 1 ≤ α.numArcs := by exact_mod_cast i.isLt
    have hq : 0 ≤ q (i, t) ∧ q (i, t) ≤ α.numArcs :=
      ⟨add_nonneg (Nat.cast_nonneg _) (by linarith [ht.1]), by show _ + _ ≤ _; linarith [ht.2]⟩
    have ha : m < a (i, t) ∧ m < 1 - a (i, t) :=
      ⟨convex_Ioi m (hmu (i, false)).1 (hmu (i, true)).1 (sub_nonneg.2 ht.2) ht.1 (by ring),
        lt_sub_comm.1 (convex_Iio (1 - m) (lt_sub_comm.1 (hmu (i, false)).2)
          (lt_sub_comm.1 (hmu (i, true)).2) (sub_nonneg.2 ht.2) ht.1 (by ring) :
            a (i, t) < 1 - m)⟩
    have h1 : 0 ≤ ε * φ t * q (i, t) ∧ ε * φ t * q (i, t) < m := by
      refine ⟨mul_nonneg (mul_nonneg hε0.le (hφ t).1) hq.1, lt_of_le_of_lt ?_ hε1⟩
      calc ε * φ t * q (i, t) ≤ ε * 1 * α.numArcs :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hφ t).2 hε0.le) hq.2 hq.1 (by positivity)
        _ ≤ ε * (α.numArcs + 1) := by nlinarith
    constructor <;> simp only [A] <;> linarith
  have hband : ∀ (l : Fin α.numLoops) t,
      (l : ℝ) + 1 / 4 ≤ (l : ℝ) + 1 / 2 + Real.sin (2 * Real.pi * (t + s l)) / 4 ∧
      (l : ℝ) + 1 / 2 + Real.sin (2 * Real.pi * (t + s l)) / 4 ≤ (l : ℝ) + 3 / 4 := fun l t =>
    ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * (t + s l))],
      by linarith [Real.sin_le_one (2 * Real.pi * (t + s l))]⟩
  have hB : ∀ l t, 0 < B l t ∧ B l t < m := fun l t => by
    obtain ⟨h1, h2⟩ := hband l t
    have hn : (l : ℝ) + 1 ≤ α.numLoops := by exact_mod_cast l.isLt
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    refine ⟨mul_pos hm0 (div_pos (by linarith) (by linarith)),
      mul_lt_of_lt_one_right hm0 ((div_lt_one (by linarith)).2 (by linarith))⟩
  have hBp : ∀ l, Periodic (B l) 1 := fun l t => by
    simp only [B]
    rw [show 2 * Real.pi * (t + 1 + s l) = 2 * Real.pi * (t + s l) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  have hAe : ∀ p : α.End, A p.1 (endTime p.2) = (α.endPoint p).height := fun p => by
    show α.affineHeight u p.1 (endTime p.2) + ε * φ (endTime p.2) * _ = _
    rw [hφe p.2, mul_zero, zero_mul, add_zero, Tangle.affineHeight_endTime]
  let H : α.Heights :=
    { loopHeight := B
      loopLength := fun _ _ => 1
      arcHeight := A
      arcLength := fun _ _ => 1
      contDiff_loopHeight := fun l => contDiff_const.mul ((contDiff_const.add
        ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).div_const
          4)).div_const _)
      contDiff_loopLength := fun _ => contDiff_const
      contDiffOn_arcHeight := fun i => by
        show ContDiffOn ℝ ∞ (fun t => α.affineHeight u i t +
          ε * plateau (1 / 2 - m) (1 / 2) (t - 1 / 2) * ((i : ℝ) + t / 2)) (Icc 0 1)
        exact ((Tangle.contDiff_affineHeight u i).add
          ((contDiff_const.mul ((contDiff_plateau _ _).comp (contDiff_id.sub contDiff_const))).mul
            (contDiff_const.add (contDiff_id.div_const 2)))).contDiffOn
      contDiffOn_arcLength := fun _ => contDiffOn_const
      periodic_loopHeight := hBp
      periodic_loopLength := fun _ _ => rfl
      loopHeight_mem := fun l t => ⟨(hB l t).1, (hB l t).2.trans (by linarith)⟩
      arcHeight_mem := fun i t ht => ⟨hm0.trans (hA i t ht).1, (hA i t ht).2⟩
      loopLength_pos := fun _ _ => one_pos
      arcLength_pos := fun _ _ _ => one_pos
      mul_pos := hd.mul_pos_of_ends _ fun p p' _ hlt => by
        simp only [Tangle.endParam, Sum.elim_inr, hAe]
        exact hlt }
  have hpos : ∀ c t, strandPos (H.tangle hd.isVertical) c t = strandPos α c t := fun c t => by
    cases c <;> rfl
  refine ⟨H, hAe, isAdmissible (fun c t ht e hi => ?_) β (H.isEmbeddedDiagram_tangle hd) ?_⟩
  · rw [show (H.tangle hd.isVertical).strandShadow c = α.strandShadow c from
      funext fun u => congrArg Subtype.val (hpos c u)]
    exact h c t ht e hi
  intro c c' t ht t' ht' d d' hx hx' he
  rw [hpos] at hx hx'
  have hloop : ∀ l t, ((H.tangle hd.isVertical).strands (.inl l) t).proj.2 = B l t := fun l t => by
    show (1 - 1 : ℝ) * _ + 1 * B l t = _
    ring
  have harc : ∀ i t, ((H.tangle hd.isVertical).strands (.inr i) t).proj.2 = A i t := fun i t => by
    show (1 - 1 : ℝ) * _ + 1 * A i t = _
    ring
  rcases c with l | i <;> rcases c' with l' | i'
  · have e : B l t = B l' t' :=
      (hloop l t).symm.trans (he.trans (hloop l' t'))
    have h0 : (0 : ℝ) < α.numLoops := by exact_mod_cast Fin.pos l
    have e' := (div_left_inj' h0.ne').1 (mul_left_cancel₀ hm0.ne' e)
    obtain rfl : l = l' := by
      obtain ⟨h1, h2⟩ := hband l t
      obtain ⟨h3, h4⟩ := hband l' t'
      have k1 : (l : ℝ) < ((l' + 1 : ℕ) : ℝ) := by push_cast; linarith
      have k2 : (l' : ℝ) < ((l + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := Nat.cast_lt.1 k1
      have := Nat.cast_lt.1 k2
      exact Fin.ext (by omega)
    have hfr : ∀ {v : ℝ} {d}, strandPos α (.inl l) v ∈ (β.levelBand d).strip 0 0 →
        Int.fract v ∈ Ico (0 : ℝ) 1 ∩ C (.inl l) := fun {v d} hv => by
      refine ⟨⟨Int.fract_nonneg v, Int.fract_lt_one v⟩,
        ⟨Int.fract_nonneg v, (Int.fract_lt_one v).le⟩, d, ?_⟩
      rwa [show strandPos α (.inl l) (Int.fract v) = strandPos α (.inl l) v from
        congrArg (fun w : FramedPoint S.punctured => w.proj.1) (by
          show α.loop l _ = α.loop l _
          rw [← Int.self_sub_floor]
          simpa using (α.isTangleBand.loops.periodic l).sub_int_mul_eq (x := v) ⌊v⌋)]
    have hsin : ∀ v, Real.sin (2 * Real.pi * (Int.fract v + s l)) =
        Real.sin (2 * Real.pi * (v + s l)) := fun v => by
      rw [show 2 * Real.pi * (Int.fract v + s l) = 2 * Real.pi * (v + s l) -
        (⌊v⌋ : ℝ) * (2 * Real.pi) by rw [← Int.self_sub_floor]; ring, Real.sin_sub_int_mul_two_pi]
    have hk := hs l (hfr hx) (hfr hx') (by simp only [hsin]; linarith)
    refine ⟨rfl, ⌊t'⌋ - ⌊t⌋, ?_, fun h' => by simp at h'⟩
    push_cast
    linarith [Int.floor_add_fract t, Int.floor_add_fract t']
  · have e : B l t = A i' t' :=
      (hloop l t).symm.trans (he.trans (harc i' t'))
    linarith [(hB l t).2, (hA i' t' ht').1]
  · have e : A i t = B l' t' :=
      (harc i t).symm.trans (he.trans (hloop l' t'))
    linarith [(hB l' t').2, (hA i t ht).1]
  · have e : A i t = A i' t' :=
      (harc i t).symm.trans (he.trans (harc i' t'))
    have hmem : ∀ {j v d}, v ∈ Icc (0 : ℝ) 1 →
        strandPos α (.inr j) v ∈ (β.levelBand d).strip 0 0 →
        (j, v) ∈ P ∧ v ∈ Ioo (0 : ℝ) 1 ∧ A j v = a (j, v) + ε * q (j, v) := fun {j v d} hv hw => by
      have hv' : v ∈ C (.inr j) := ⟨hv, d, hw⟩
      refine ⟨mem_iUnion.2 ⟨j, v, hv', rfl⟩, hinner j hv', ?_⟩
      have hb := hmt j v hv'
      simp only [A, φ]
      rw [plateau_eq_one (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩), mul_one]
    obtain ⟨hp, hv, hAv⟩ := hmem ht hx
    obtain ⟨hp', hv', hAv'⟩ := hmem ht' hx'
    rw [hAv, hAv'] at e
    by_cases hq : q (i, t) = q (i', t')
    · simp only [q] at hq
      obtain rfl : i = i' := by
        have k1 : (i : ℝ) < ((i' + 1 : ℕ) : ℝ) := by push_cast; linarith [hv.1, hv'.2]
        have k2 : (i' : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith [hv'.1, hv.2]
        have := Nat.cast_lt.1 k1
        have := Nat.cast_lt.1 k2
        exact Fin.ext (by omega)
      obtain rfl : t = t' := by linarith
      exact .refl _ _
    · refine absurd ?_ hε
      exact ⟨((i, t), (i', t')), ⟨hp, hp'⟩, by
        rw [div_eq_iff (sub_ne_zero.2 hq)]; linear_combination -e⟩

end IsTransverseTangle

variable (T) (α)

/-- Every tangle is made transverse to the edges by a motion that is the identity near the
boundary. -/
theorem exists_family_isTransverseTangle :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y) ∧
      T.IsTransverseTangle (Tangle.map α (Φ 1)) := by
  have hI : ∀ c : Fin α.numLoops ⊕ Fin α.numArcs, Icc (0 : ℝ) 1 ⊆ times c := by
    rintro (l | i)
    exacts [subset_univ _, subset_rfl]
  obtain ⟨Φ, hs, h0, hb, ht⟩ := T.exists_family_transverse (γ := fun c => strandPos α c)
    (K := fun _ => Icc 0 1) (W := innerTimes) (fun _ => isCompact_Icc)
    (fun c => (contMDiffOn_strandPos c).continuousOn.mono (hI c)) isOpen_innerTimes
    (fun c => (contMDiffOn_strandPos c).mono (innerTimes_subset_times c))
    fun c t ht hi => α.isTangle_strands.mem_innerTimes (hI c ht)
      ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 hi)
  refine ⟨Φ, hs, h0, hb, fun c t htc e hi hm => ?_⟩
  rcases c with l | i
  swap
  · exact ht (.inr i) t htc e hi hm
  set g : ℝ → S.carrier := (Tangle.map α (Φ 1)).strandShadow (.inl l)
  have hg : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ g := fun u => contMDiffAt_strandShadow (c := .inl l) trivial
  have hp : Periodic g 1 := fun u => congrArg
    (fun p : FramedPoint S.punctured => (p.proj.1 : S.carrier))
    ((Tangle.map α (Φ 1)).isTangleBand.loops.periodic l u)
  have hfr : t = Int.fract t + (⌊t⌋ : ℤ) := (Int.fract_add_floor t).symm
  have he : g = g ∘ fun u => u + (⌊t⌋ : ℤ) := funext fun u => by
    simpa using ((hp.int_mul ⌊t⌋) u).symm
  have hgt : g t = g (Int.fract t) := by
    conv_lhs => rw [hfr]
    exact (congrFun he _).symm
  have hv : (curveVelocity (𝓡∂ 2) g t : EuclideanSpace ℝ (Fin 2)) =
      curveVelocity (𝓡∂ 2) g (Int.fract t) := by
    conv_rhs => rw [he, curveVelocity_comp (h := fun u : ℝ => u + (⌊t⌋ : ℤ))
      ((hg _).mdifferentiableAt (by simp)) (by fun_prop)]
    rw [deriv_add_const, deriv_id'', one_smul, ← hfr]
  obtain ⟨s, hs', hse, hli⟩ := ht (.inl l) (Int.fract t)
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ e hi (by
      show g (Int.fract t) ∈ _
      rw [← hgt]
      exact hm)
  exact ⟨s, hs', hse.trans hgt.symm, hv ▸ hli⟩

end IdealTriangulation

end Canon

end
