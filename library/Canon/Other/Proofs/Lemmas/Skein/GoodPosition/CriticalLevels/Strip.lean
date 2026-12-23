import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlideAdmissible
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.ZeroLevel

/-!
# Changes of strands inside a strip

New coordinates of the points of strands over a closed strip of a band, equal to the old ones near
its two sides and outside it, give new strands. These form a tangle when the coordinates stay in
the strip, do not meet and are framed transversally. If this holds for all mixtures of the old and
the new coordinates, the value at a line off the strip does not change.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {γ δ : Strands F n m}

/-- Smooth strands that do not meet, are framed transversally and stay those of a tangle near the
ends of the arcs are the strands of a tangle. -/
lemma IsTangle.of_eq_near_ends (hT : IsTangle γ)
    (hsmooth : ∀ k, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (δ k) (times k))
    (hper : ∀ i, Function.Periodic (δ (.inl i)) 1)
    (hinj : ∀ k k', ∀ s ∈ times k, ∀ s' ∈ times k', (δ k s).proj = (δ k' s').proj →
      SameTime k s k' s')
    (hheight : ∀ k, ∀ s ∈ times k, (δ k s).proj.2 ∈ Ioo (0 : ℝ) 1)
    (hint : ∀ k, ∀ s ∈ innerTimes k, (𝓡∂ 2).IsInteriorPoint (δ k s).proj.1)
    (hindep : ∀ k, ∀ s ∈ innerTimes k, LinearIndependent ℝ
      ![curveVelocity thickeningModel (fun u => (δ k u).proj) s, (δ k s).2])
    (hend : ∀ i t, ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] endTime t, δ (.inr i) u = γ (.inr i) u) :
    IsTangle δ := by
  have heq : ∀ i t, δ (.inr i) (endTime t) = γ (.inr i) (endTime t) := fun i t =>
    (hend i t).self_of_nhdsWithin (endTime_mem t)
  have hvel : ∀ i t, arcVelocity (fun u => (δ (.inr i) u).proj) (endTime t) =
      arcVelocity (fun u => (γ (.inr i) u).proj) (endTime t) := fun i t => by
    have hev : (fun u => (δ (.inr i) u).proj) =ᶠ[𝓝[Icc (0 : ℝ) 1] endTime t]
        fun u => (γ (.inr i) u).proj := (hend i t).mono fun u hu => congrArg TotalSpace.proj hu
    unfold arcVelocity
    rw [hev.mfderivWithin_eq_of_mem (endTime_mem t)]
    rfl
  refine ⟨⟨fun i => contMDiffOn_univ.1 (hsmooth (.inl i)), hper, fun i i' s t e => ?_,
    fun i t => hindep (.inl i) t trivial⟩,
    fun i => hsmooth (.inr i), fun i i' s hs t ht e => ?_, fun i i' s t ht e => ?_,
    fun i t => hheight (.inl i) t trivial, fun i t ht => hheight (.inr i) t ht,
    fun i t => hint (.inl i) t trivial, fun i t ht => hint (.inr i) t ht,
    fun i t => by rw [heq i t]; exact hT.end_boundary i t,
    fun i t => by rw [hvel i t]; exact hT.transverse i t,
    fun i t ht => ?_, fun i t => by rw [heq i t]; exact hT.vertical i t,
    fun p q hpq h => ?_⟩
  · obtain ⟨h, k, hk, -⟩ := hinj (.inl i) (.inl i') s trivial t trivial e
    exact ⟨Sum.inl_injective h, k, hk⟩
  · obtain ⟨h, k, hk, hk'⟩ := hinj (.inr i) (.inr i') s hs t ht e
    exact ⟨Sum.inr_injective h, by simp [hk, hk' rfl]⟩
  · exact absurd (hinj (.inl i) (.inr i') s trivial t ht e).1 (by simp)
  · by_cases hi : t ∈ Ioo (0 : ℝ) 1
    · rw [arcVelocity, mfderivWithin_of_mem_nhds (Icc_mem_nhds hi.1 hi.2)]
      exact hindep (.inr i) t hi
    · obtain ⟨u, rfl⟩ : ∃ u, t = endTime u := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩, absurd h hi]
      show LinearIndependent ℝ ![_, (δ (.inr i) (endTime u)).vector]
      rw [hvel i u, heq i u]
      exact IsTangleBand.independent hT i _ (endTime_mem u)
  · rw [heq p.1 p.2, heq q.1 q.2] at h ⊢
    exact hT.heights_ne p q hpq h

/-- The ends of arcs lie over no band. -/
lemma IsTangle.end_notMem_range (hT : IsTangle γ) (b : LevelBand F) (i : Fin m) (t : Bool) :
    (γ (.inr i) (endTime t)).proj.1 ∉ b.range := fun hr =>
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (b.isInteriorPoint hr) (hT.end_boundary i t)

/-- The base points of a strand are continuous on its times. -/
lemma IsTangle.continuousWithinAt_base (hT : IsTangle γ) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ times k) : ContinuousWithinAt (fun u => (γ k u).proj.1) (times k) s := by
  refine continuous_fst.continuousAt.comp_continuousWithinAt
    ((FiberBundle.continuous_proj _ _).continuousAt.comp_continuousWithinAt ?_)
  rcases k with i | i
  · exact (hT.loops.smooth i).continuous.continuousWithinAt
  · exact (hT.smooth i s hs).continuousWithinAt

open scoped Classical in
/-- The strands with the coordinates `h` at their points over the strip. -/
def stripStrands (b : LevelBand F) (a c : ℝ) (h : Fin n ⊕ Fin m → ℝ → (ℝ × ℂ) × (ℝ × ℂ))
    (γ : Strands F n m) : Strands F n m :=
  fun k s => if (γ k s).proj.1 ∈ b.strip a c then b.point (h k s) else γ k s

/-- The coordinates part way from those of the strands to `h`. -/
def mixCoords (b : LevelBand F) (γ : Strands F n m)
    (h : Fin n ⊕ Fin m → ℝ → (ℝ × ℂ) × (ℝ × ℂ)) (l : ℝ) :
    Fin n ⊕ Fin m → ℝ → (ℝ × ℂ) × (ℝ × ℂ) :=
  fun k s => (1 - l) • b.coords (γ k s) + l • h k s

/-- Coordinates that may be put on strands over a strip. -/
structure IsStripData (b : LevelBand F) (a c : ℝ) (γ : Strands F n m)
    (h : Fin n ⊕ Fin m → ℝ → (ℝ × ℂ) × (ℝ × ℂ)) : Prop where
  contDiffAt : ∀ k, ∀ s ∈ innerTimes k, (γ k s).proj.1 ∈ b.range → ContDiffAt ℝ ∞ (h k) s
  eq_coords : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.range → (γ k s).proj.1 ∉ b.strip a c →
    h k s = b.coords (γ k s)
  periodic : ∀ i, Function.Periodic (h (.inl i)) 1
  level_mem : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.strip a c → (h k s).1.1 ∈ Icc a c
  height_mem : ∀ k, ∀ s ∈ times k, (γ k s).proj.1 ∈ b.strip a c → (h k s).1.2.im ∈ Ioo (0 : ℝ) 1
  injective : ∀ k k', ∀ s ∈ times k, ∀ s' ∈ times k', (γ k s).proj.1 ∈ b.strip a c →
    (γ k' s').proj.1 ∈ b.strip a c → (h k s).1 = (h k' s').1 → SameTime k s k' s'
  independent : ∀ k, ∀ s ∈ innerTimes k, (γ k s).proj.1 ∈ b.strip a c →
    LinearIndependent ℝ ![deriv (fun u => (h k u).1) s, (h k s).2]

variable {b : LevelBand F} {a c : ℝ} {h : Fin n ⊕ Fin m → ℝ → (ℝ × ℂ) × (ℝ × ℂ)}
  {k : Fin n ⊕ Fin m} {s : ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- At the fraction one the mixture is the new coordinates. -/
lemma mixCoords_one : mixCoords b γ h 1 = h := by
  funext k s
  simp [mixCoords]

/-- At the fraction zero the strands stay. -/
lemma stripStrands_mixCoords_zero : stripStrands b a c (mixCoords b γ h 0) γ = γ := by
  funext k s
  unfold stripStrands
  split_ifs with hm
  · simpa [mixCoords] using b.point_coords (b.strip_subset_range _ _ hm)
  · rfl

namespace IsStripData

variable (H : IsStripData b a c γ h)
include H

/-- Over the band the new points have the new coordinates. -/
lemma eq_point (hs : s ∈ times k) (hr : (γ k s).proj.1 ∈ b.range) :
    stripStrands b a c h γ k s = b.point (h k s) := by
  by_cases hm : (γ k s).proj.1 ∈ b.strip a c
  · rw [stripStrands, if_pos hm]
  · rw [stripStrands, if_neg hm, H.eq_coords k s hs hr hm, b.point_coords hr]

/-- The coordinates of a new point over the band. -/
lemma coords_eq (hs : s ∈ times k) (hr : (γ k s).proj.1 ∈ b.range) :
    b.coords (stripStrands b a c h γ k s) = h k s := by
  rw [H.eq_point hs hr, b.coords_point]

omit [IsManifold (𝓡∂ 2) ∞ F] H in
/-- Off the strip a point stays. -/
lemma eq_self (hm : (γ k s).proj.1 ∉ b.strip a c) : stripStrands b a c h γ k s = γ k s := by
  rw [stripStrands, if_neg hm]

/-- A new point is over the band exactly when the old one is. -/
lemma mem_range_iff (hs : s ∈ times k) :
    (stripStrands b a c h γ k s).proj.1 ∈ b.range ↔ (γ k s).proj.1 ∈ b.range := by
  by_cases hr : (γ k s).proj.1 ∈ b.range
  · rw [H.eq_point hs hr]
    exact iff_of_true ⟨_, rfl⟩ hr
  · rw [eq_self fun hm => hr (b.strip_subset_range _ _ hm)]

/-- A new point lies in a strip exactly when its new level does. -/
lemma mem_strip_iff {u v : ℝ} (hs : s ∈ times k) :
    (stripStrands b a c h γ k s).proj.1 ∈ b.strip u v ↔
      (γ k s).proj.1 ∈ b.range ∧ (h k s).1.1 ∈ Icc u v := by
  rw [b.mem_strip, H.mem_range_iff hs]
  refine and_congr_right fun hr => ?_
  rw [← H.coords_eq hs hr]
  rfl

/-- A new point lies in the strip exactly when the old one does. -/
lemma mem_strip_self_iff (hs : s ∈ times k) :
    (stripStrands b a c h γ k s).proj.1 ∈ b.strip a c ↔ (γ k s).proj.1 ∈ b.strip a c := by
  rw [H.mem_strip_iff hs]
  refine ⟨fun ⟨hr, hl⟩ => ?_, fun hm => ⟨b.strip_subset_range _ _ hm, H.level_mem k s hs hm⟩⟩
  by_contra hm
  rw [H.eq_coords k s hs hr hm] at hl
  exact hm (b.mem_strip.2 ⟨hr, hl⟩)

variable (hT : IsTangle γ)
include hT

omit H in
/-- Near a time off the strip a strand stays. -/
lemma eventually_eq_self (hs : s ∈ times k) (hm : (γ k s).proj.1 ∉ b.strip a c) :
    ∀ᶠ u in 𝓝[times k] s, stripStrands b a c h γ k u = γ k u :=
  mem_of_superset ((hT.continuousWithinAt_base hs).preimage_mem_nhdsWithin
    ((b.isClosed_strip a c).isOpen_compl.mem_nhds hm)) fun _ hu => eq_self hu

/-- Near a time over the band the new points have the new coordinates. -/
lemma eventually_eq_point (hs : s ∈ innerTimes k) (hr : (γ k s).proj.1 ∈ b.range) :
    ∀ᶠ u in 𝓝 s, u ∈ innerTimes k ∧ (γ k u).proj.1 ∈ b.range ∧
      stripStrands b a c h γ k u = b.point (h k u) := by
  have hc : ContinuousAt (fun u => (γ k u).proj.1) s :=
    (hT.continuousWithinAt_base (innerTimes_subset_times k hs)).continuousAt
      (mem_of_superset ((isOpen_innerTimes k).mem_nhds hs) (innerTimes_subset_times k))
  filter_upwards [(isOpen_innerTimes k).mem_nhds hs,
    hc.eventually_mem (b.isOpen_range.mem_nhds hr)] with u hu hur
  exact ⟨hu, hur, H.eq_point (innerTimes_subset_times k hu) hur⟩

/-- The velocity of a new strand in the coordinates. -/
lemma coordVelocity_eq (hs : s ∈ innerTimes k) (hr : (γ k s).proj.1 ∈ b.range) :
    coordVelocity b (stripStrands b a c h γ k) s = deriv (fun u => (h k u).1) s :=
  EventuallyEq.deriv_eq ((H.eventually_eq_point hT hs hr).mono fun u hu => by
    simp only [hu.2.2, b.coords_point])

/-- The new strands are smooth. -/
lemma contMDiffOn : ∀ k, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
    (stripStrands b a c h γ k) (times k) := by
  intro k s hs
  by_cases hr : (γ k s).proj.1 ∈ b.range
  · have hi := hT.mem_innerTimes hs (b.isInteriorPoint hr)
    refine ((b.contMDiff_point.contMDiffAt.comp s
      (H.contDiffAt k s hi hr).contMDiffAt).congr_of_eventuallyEq
        ((H.eventually_eq_point hT hi hr).mono fun u hu => hu.2.2)).contMDiffWithinAt
  · have hm : (γ k s).proj.1 ∉ b.strip a c := fun hm => hr (b.strip_subset_range _ _ hm)
    refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ (eventually_eq_self hT hs hm) (eq_self hm)
    rcases k with i | i
    · exact (hT.loops.smooth i).contMDiffAt.contMDiffWithinAt
    · exact hT.smooth i s hs

/-- **The new strands form a tangle.** -/
theorem isTangle : IsTangle (stripStrands b a c h γ) := by
  refine hT.of_eq_near_ends (H.contMDiffOn hT) (fun i s => ?_) ?_ (fun k s hs => ?_)
    (fun k s hs => ?_) (fun k s hs => ?_) fun i t => ?_
  · have hp : γ (.inl i) (s + 1) = γ (.inl i) s := hT.loops.periodic i s
    show stripStrands b a c h γ (.inl i) (s + 1) = stripStrands b a c h γ (.inl i) s
    unfold stripStrands
    rw [hp, H.periodic i s]
  · intro k k' s hs s' hs' e
    by_cases hm : (γ k s).proj.1 ∈ b.strip a c
    · have hm' := (H.mem_strip_self_iff hs').1 (e ▸ (H.mem_strip_self_iff hs).2 hm)
      refine H.injective k k' s hs s' hs' hm hm' ?_
      rw [← H.coords_eq hs (b.strip_subset_range _ _ hm),
        ← H.coords_eq hs' (b.strip_subset_range _ _ hm')]
      exact congrArg b.thickInv e
    · have hm' : (γ k' s').proj.1 ∉ b.strip a c := fun hm' =>
        hm ((H.mem_strip_self_iff hs).1 (e ▸ (H.mem_strip_self_iff hs').2 hm'))
      rw [eq_self hm, eq_self hm'] at e
      exact hT.sameTime_of_proj_eq hs hs' e
  · by_cases hm : (γ k s).proj.1 ∈ b.strip a c
    · rw [H.eq_point hs (b.strip_subset_range _ _ hm), b.proj_point]
      exact H.height_mem k s hs hm
    · rw [eq_self hm]
      exact hT.height_mem hs
  · by_cases hr : (γ k s).proj.1 ∈ b.range
    · exact b.isInteriorPoint ((H.mem_range_iff (innerTimes_subset_times k hs)).2 hr)
    · rw [eq_self fun hm => hr (b.strip_subset_range _ _ hm)]
      rcases k with i | i
      exacts [hT.loop_interior i s, hT.arc_interior i s hs]
  · have hst := innerTimes_subset_times k hs
    by_cases hm : (γ k s).proj.1 ∈ b.strip a c
    · have hr := b.strip_subset_range _ _ hm
      have hsm : ContMDiffAt 𝓘(ℝ) thickeningModel.tangent ∞ (stripStrands b a c h γ k) s :=
        (H.contMDiffOn hT k).contMDiffAt
          (mem_of_superset ((isOpen_innerTimes k).mem_nhds hs) (innerTimes_subset_times k))
      refine (b.linearIndependent_curve_iff hsm ((H.mem_range_iff hst).2 hr)).1 ?_
      rw [show deriv (fun u => (b.coords (stripStrands b a c h γ k u)).1) s = _ from
        H.coordVelocity_eq hT hs hr, H.coords_eq hst hr]
      exact H.independent k s hs hm
    · have hev : ∀ᶠ u in 𝓝 s, stripStrands b a c h γ k u = γ k u := by
        have := eventually_eq_self (h := h) hT hst hm
        rwa [nhdsWithin_eq_nhds.2 (mem_of_superset ((isOpen_innerTimes k).mem_nhds hs)
          (innerTimes_subset_times k))] at this
      have he : curveVelocity thickeningModel (fun u => (stripStrands b a c h γ k u).proj) s =
          curveVelocity thickeningModel (fun u => (γ k u).proj) s := by
        unfold curveVelocity
        rw [(show (fun u => (stripStrands b a c h γ k u).proj) =ᶠ[𝓝 s] _ from
          hev.mono fun u hu => congrArg TotalSpace.proj hu).mfderiv_eq]
        rfl
      rw [he]
      show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
        ![curveVelocity thickeningModel (fun u => (γ k u).proj) s,
          (stripStrands b a c h γ k s).vector]
      rw [eq_self hm]
      exact hT.independent hs
  · exact eventually_eq_self hT (k := .inr i) (endTime_mem t) fun hm =>
      hT.end_notMem_range b i t (b.strip_subset_range _ _ hm)

/-- Admissibility at a line that avoids the strip is kept. -/
theorem isAdmissibleAt {b' : LevelBand F} {r : ℝ} (hA : IsAdmissibleAt b' r γ)
    (hd : Disjoint (b'.strip r r) (b.strip a c)) :
    IsAdmissibleAt b' r (stripStrands b a c h γ) := by
  have key : ∀ k, ∀ s ∈ times k, (stripStrands b a c h γ k s).proj.1 ∈ b'.strip r r →
      (γ k s).proj.1 ∉ b.strip a c ∧ stripStrands b a c h γ k s = γ k s := fun k s hs hm =>
    have hn : (γ k s).proj.1 ∉ b.strip a c := fun hn =>
      hd.notMem_of_mem_left hm ((H.mem_strip_self_iff hs).2 hn)
    ⟨hn, eq_self hn⟩
  refine ⟨fun k s hs hm => ?_, fun k s hs hm => ?_, fun k k' s hs s' hs' hm hm' e => ?_⟩
  · obtain ⟨hn, he⟩ := key k s hs hm
    rw [he] at hm
    have hi := hT.mem_innerTimes hs (b'.isInteriorPoint (b'.strip_subset_range _ _ hm))
    have hev := eventually_eq_self (h := h) hT hs hn
    rw [nhdsWithin_eq_nhds.2 (mem_of_superset ((isOpen_innerTimes k).mem_nhds hi)
      (innerTimes_subset_times k))] at hev
    unfold coordVelocity
    rw [(show (fun u => (b'.coords (stripStrands b a c h γ k u)).1) =ᶠ[𝓝 s] _ from
      hev.mono fun u hu => congrArg (fun p => (b'.coords p).1) hu).deriv_eq]
    exact hA.transverse k s hs hm
  · obtain ⟨-, he⟩ := key k s hs hm
    rw [he] at hm ⊢
    exact hA.upright k s hs hm
  · obtain ⟨-, he⟩ := key k s hs hm
    obtain ⟨-, he'⟩ := key k' s' hs' hm'
    rw [he] at hm e
    rw [he'] at hm' e
    exact hA.heights k k' s hs s' hs' hm hm' e

end IsStripData

variable {ι : Type*} {B : ι → LevelBand F} {r : ι → ℝ}

/-- **Steps of changes in a strip**: if all mixtures may be put on the strands and are admissible
at the levels, the new tangle differs by an admissible step. -/
theorem isAdmissibleStep_strip (hT : IsTangle γ)
    (hH : ∀ l ∈ Icc (0 : ℝ) 1, IsStripData b a c γ (mixCoords b γ h l))
    (hadm : ∀ l ∈ Icc (0 : ℝ) 1, IsAdmissible B r (stripStrands b a c (mixCoords b γ h l) γ))
    (h' : IsStripData b a c γ h) (σ : Fin m × Bool → ℤˣ) :
    StatedTangle.IsAdmissibleStep B r (.ofStrands γ hT σ)
      (.ofStrands (stripStrands b a c h γ) (h'.isTangle hT) σ) := by
  set τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ x, τ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => false,
    fun k q => stripStrands b a c (mixCoords b γ h (τ q.1)) γ k q.2, fun k => ?_, fun x => ?_,
    fun x => ?_, fun k s _ => ?_, fun k s _ => ?_,
    fun i u => congrArg (fun u => σ (i, u)) (Bool.false_xor u)⟩
  · change ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun q : ℝ × ℝ => stripStrands b a c (mixCoords b γ h (τ q.1)) γ k q.2) (univ ×ˢ times k)
    rintro ⟨x, s⟩ ⟨-, hs⟩
    by_cases hr : (γ k s).proj.1 ∈ b.range
    · have hi := hT.mem_innerTimes hs (b.isInteriorPoint hr)
      have hco : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => mixCoords b γ h (τ q.1) k q.2) (x, s) := by
        have hτ' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => τ q.1) (x, s) :=
          (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt
        exact ((contDiffAt_const.sub hτ').smul ((b.contDiffAt_coords_comp (hT.contMDiffAt hi) hr
          ).comp (f := fun q : ℝ × ℝ => q.2) (x, s) contDiffAt_snd)).add
          (hτ'.smul ((h'.contDiffAt k s hi hr).comp (f := fun q : ℝ × ℝ => q.2) (x, s)
            contDiffAt_snd))
      refine ((b.contMDiff_point.contMDiffAt.comp (x, s) hco.contMDiffAt).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
      filter_upwards [(continuous_snd.tendsto (x, s)).eventually
        (h'.eventually_eq_point hT hi hr)] with q hq
      exact (hH _ (hτ q.1)).eq_point (innerTimes_subset_times k hq.1) hq.2.1
    · have hm : (γ k s).proj.1 ∉ b.strip a c := fun hm => hr (b.strip_subset_range _ _ hm)
      refine (hT.contMDiffOn_family k (x, s) ⟨trivial, hs⟩).congr_of_eventuallyEq ?_
        (IsStripData.eq_self hm)
      have hc : ContinuousWithinAt (fun q : ℝ × ℝ => (γ k q.2).proj.1) (univ ×ˢ times k) (x, s) :=
        (hT.continuousWithinAt_base hs).comp continuous_snd.continuousWithinAt fun q hq => hq.2
      exact mem_of_superset (hc.preimage_mem_nhdsWithin
        ((b.isClosed_strip a c).isOpen_compl.mem_nhds hm)) fun q hq => IsStripData.eq_self hq
  · dsimp only
    exact (hH _ (hτ x)).isTangle hT
  · dsimp only
    exact hadm _ (hτ x)
  · refine Eq.trans ?_ (congrFun (congrFun (StatedTangle.strands_ofStrands _ _ σ) k) s).symm
    simp [τ, Real.smoothTransition.zero, stripStrands_mixCoords_zero]
  · refine (congrFun (congrFun (StatedTangle.strands_ofStrands _ _ σ) _) _).trans ?_
    rcases k with i | i <;>
      simp [τ, turnTime, Real.smoothTransition.one, mixCoords_one] <;> rfl

/-- The levels zero, except `y` at the band `e`. -/
def lineLevels [DecidableEq ι] (e : ι) (y : ℝ) : ι → ℝ := update (fun _ => 0) e y

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Admissibility at the levels zero except `y` at `e`, band by band. -/
lemma isAdmissible_lineLevels [DecidableEq ι] {e : ι} {y : ℝ} :
    IsAdmissible B (lineLevels e y) γ ↔
      (∀ i ≠ e, IsAdmissibleAt (B i) 0 γ) ∧ IsAdmissibleAt (B e) y γ := by
  refine ⟨fun h => ⟨fun i hi => ?_, ?_⟩, fun h i => ?_⟩
  · simpa [lineLevels, hi] using h i
  · simpa [lineLevels] using h e
  · by_cases hi : i = e
    · subst hi; simpa [lineLevels] using h.2
    · simpa [lineLevels, hi] using h.1 i hi

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A line of another band, or at a level outside an interval, misses the strip of the
interval. -/
lemma disjoint_line_strip [DecidableEq ι] (hb : Pairwise (Disjoint on fun e => (B e).range))
    {e : ι} {a c y : ℝ} (hy : y ∉ Icc a c) (i : ι) :
    Disjoint ((B i).strip (lineLevels e y i) (lineLevels e y i)) ((B e).strip a c) := by
  by_cases hi : i = e
  · subst hi
    refine disjoint_left.2 fun x hx hx' => hy ?_
    have h₁ := ((B i).mem_strip.1 hx).2
    simp only [lineLevels, update_self] at h₁
    exact le_antisymm h₁.1 h₁.2 ▸ ((B i).mem_strip.1 hx').2
  · exact Disjoint.mono ((B i).strip_subset_range _ _) ((B e).strip_subset_range _ _) (hb hi)

variable [Finite ι] [DecidableEq ι] {V : Type*} {hb : Pairwise (Disjoint on fun e => (B e).range)}
  {v : StatedTangle F → V}

variable (hb) in
/-- The value of strands at the level `y` of the band `e` and the zero levels of the others. -/
def lineValue (v : StatedTangle F → V) (e : ι) (y : ℝ) {γ : Strands F n m} (hT : IsTangle γ)
    (σ : Fin m × Bool → ℤˣ) : V :=
  levelValue hb v (lineLevels e y) (.ofStrands γ hT σ)

/-- **Changes in a strip keep the values at lines off it.** -/
theorem lineValue_strip (hP : IsStepInvariant B v) {e : ι} {y : ℝ} (hy : y ∉ Icc a c)
    (hT : IsTangle γ) (hH : ∀ l ∈ Icc (0 : ℝ) 1, IsStripData (B e) a c γ (mixCoords (B e) γ h l))
    (hA : IsAdmissible B (lineLevels e y) γ) (h' : IsStripData (B e) a c γ h)
    (σ : Fin m × Bool → ℤˣ) :
    lineValue hb v e y hT σ = lineValue hb v e y (h'.isTangle hT) σ :=
  levelValue_eq_of_step hP (isAdmissibleStep_strip hT hH
    (fun l hl i => (hH l hl).isAdmissibleAt hT (hA i) (disjoint_line_strip hb hy i)) h' σ)

end Canon.Skein
