import Canon.Other.Proofs.Lemmas.Skein.Stated.ReversedCap
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Family
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SharedPoints

/-!
# Moving a tangle along a track

If in an open set a tangle runs along one track, read by a smooth coordinate, then a family of
tracks in that set that differs from it only over a closed part moves the tangle: every framed
point over the open set goes to the point of the family with the same coordinate. The stages are
tangles with the same signed ends and form an isotopy.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The band property is kept by a regular change of parameter within sets. -/
lemma IsBandWithinAt.comp_within {P : ℝ → FramedPoint F} {h : ℝ → ℝ} {D J : Set ℝ} {t : ℝ}
    (hP : IsBandWithinAt P D (h t)) (hh : ContDiffWithinAt ℝ ∞ h J t)
    (hd : derivWithin h J t ≠ 0) (hm : MapsTo h J D) : IsBandWithinAt (P ∘ h) J t := by
  obtain ⟨v, hv, hi⟩ := hP.2
  have hh' : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) h J t
      (ContinuousLinearMap.toSpanSingleton ℝ (derivWithin h J t)) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      (hh.differentiableWithinAt (by simp)).hasDerivWithinAt.hasFDerivWithinAt
  refine ⟨hP.1.comp t (contMDiffWithinAt_iff_contDiffWithinAt.2 hh) hm,
    v.comp (ContinuousLinearMap.toSpanSingleton ℝ (derivWithin h J t)),
    HasMFDerivWithinAt.comp (g := fun u => (P u).proj) t hv hh' hm, ?_⟩
  have h2 := hi.units_smul ![Units.mk0 _ hd, 1]
  refine Eq.mp (congrArg (fun w => LinearIndependent ℝ w) ?_) h2
  funext j
  fin_cases j
  · show derivWithin h J t • v 1 = v (ContinuousLinearMap.toSpanSingleton ℝ (derivWithin h J t) 1)
    rw [← map_smul, ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul, mul_one]
  · simp

open Classical in
/-- The motion of framed points that sends a point over `U` to the point of the track `b s` with
the parameter read by `g` and leaves the other points. -/
def trackMove (U : Set (F × ℝ)) (g : F × ℝ → ℝ) (b : ℝ × ℝ → FramedPoint F) (s : ℝ)
    (p : FramedPoint F) : FramedPoint F :=
  if p.proj ∈ U then b (s, g p.proj) else p

/-- In the open set `U` the tangle runs along the track `a` over the parameters in `D`, which the
coordinate `g` reads off. -/
structure IsTrack (T : Tangle F) (U : Set (F × ℝ)) (g : F × ℝ → ℝ) (D : Set ℝ)
    (a : ℝ → FramedPoint F) : Prop where
  isOpen : IsOpen U
  smooth_coord : ∀ x ∈ U, ContMDiffAt thickeningModel 𝓘(ℝ) ∞ g x
  smooth : ∀ σ ∈ D, ContMDiffWithinAt 𝓘(ℝ) thickeningModel.tangent ∞ a D σ
  mem : ∀ σ ∈ D, a σ ∈ T.support ∧ (a σ).proj ∈ U ∧ g (a σ).proj = σ
  cases : ∀ p ∈ T.support, p.proj ∈ U → g p.proj ∈ D ∧ p = a (g p.proj)

/-- A family of tracks in `U` that agrees with `a` outside a closed part of `U`, and keeps the
points over the boundary. -/
structure IsTrackFamily (U : Set (F × ℝ)) (D : Set ℝ) (a : ℝ → FramedPoint F)
    (b : ℝ × ℝ → FramedPoint F) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ b (univ ×ˢ D)
  fixed : ∃ C, IsClosed C ∧ C ⊆ U ∧ ∀ s, ∀ σ ∈ D, (a σ).proj ∉ C → b (s, σ) = a σ
  mem : ∀ s, ∀ σ ∈ D, (b (s, σ)).proj ∈ U
  height : ∀ s, ∀ σ ∈ D, (b (s, σ)).height ∈ Ioo (0 : ℝ) 1
  injOn : ∀ s, InjOn (fun σ => (b (s, σ)).proj) D
  band : ∀ s, ∀ σ ∈ D, IsBandWithinAt (fun u => b (s, u)) D σ
  interior : ∀ s, ∀ σ ∈ D, (𝓡∂ 2).IsInteriorPoint (a σ).proj.1 →
    (𝓡∂ 2).IsInteriorPoint (b (s, σ)).proj.1
  boundary : ∀ s, ∀ σ ∈ D, (𝓡∂ 2).IsBoundaryPoint (a σ).proj.1 →
    (∀ᶠ u in 𝓝[D] σ, (b (s, u)).proj = (a u).proj) ∧ ∃ l > (0 : ℝ), (b (s, σ)).vector = (0, l)

namespace IsTrack

variable {T : Tangle F} {U : Set (F × ℝ)} {g : F × ℝ → ℝ} {D : Set ℝ} {a : ℝ → FramedPoint F}
  {b : ℝ × ℝ → FramedPoint F} (hT : IsTrack T U g D a) (hb : IsTrackFamily U D a b)
include hT hb

omit hb in
/-- A point of the track goes to the point of the family with the same parameter. -/
lemma trackMove_track (s : ℝ) {σ : ℝ} (hσ : σ ∈ D) : trackMove U g b s (a σ) = b (s, σ) := by
  rw [trackMove, if_pos (hT.mem σ hσ).2.1, (hT.mem σ hσ).2.2]

omit hb in
/-- Outside the closed part nothing moves. -/
lemma trackMove_eq_self {C : Set (F × ℝ)}
    (hC : ∀ s, ∀ σ ∈ D, (a σ).proj ∉ C → b (s, σ) = a σ) (s : ℝ) {p : FramedPoint F}
    (hp : p ∈ T.support) (hpC : p.proj ∉ C) : trackMove U g b s p = p := by
  by_cases hU : p.proj ∈ U
  · obtain ⟨hD, e⟩ := hT.cases p hp hU
    rw [e] at hpC
    rw [trackMove, if_pos hU, hC s _ hD hpC, ← e]
  · exact if_neg hU

/-- Along a strand near a time, either nothing moves or the strand runs on the track. -/
lemma dichotomy {γ : ℝ → FramedPoint F} {J : Set ℝ} {t : ℝ}
    (hγ : ContMDiffWithinAt 𝓘(ℝ) thickeningModel.tangent ∞ γ J t) (hm : MapsTo γ J T.support) :
    (∀ᶠ u in 𝓝[J] t, ∀ s, trackMove U g b s (γ u) = γ u) ∨
      (γ t).proj ∈ U ∧ ContDiffWithinAt ℝ ∞ (fun u => g (γ u).proj) J t ∧
        ∀ᶠ u in 𝓝[J] t, g (γ u).proj ∈ D ∧ γ u = a (g (γ u).proj) ∧
          ∀ s, trackMove U g b s (γ u) = b (s, g (γ u).proj) := by
  obtain ⟨C, hCc, hCU, hC⟩ := hb.fixed
  have hp : ContMDiffWithinAt 𝓘(ℝ) thickeningModel ∞ (fun u => (γ u).proj) J t :=
    (Bundle.contMDiff_proj _).contMDiffAt.comp_contMDiffWithinAt t hγ
  by_cases hmem : (γ t).proj ∈ C
  · refine .inr ⟨hCU hmem, contMDiffWithinAt_iff_contDiffWithinAt.1
      ((hT.smooth_coord _ (hCU hmem)).comp_contMDiffWithinAt t hp), ?_⟩
    filter_upwards [hp.continuousWithinAt.preimage_mem_nhdsWithin
      (hT.isOpen.mem_nhds (hCU hmem)), self_mem_nhdsWithin] with u hu huJ
    exact ⟨(hT.cases _ (hm huJ) hu).1, (hT.cases _ (hm huJ) hu).2, fun s => if_pos hu⟩
  · left
    filter_upwards [hp.continuousWithinAt.preimage_mem_nhdsWithin
      (hCc.isOpen_compl.mem_nhds hmem), self_mem_nhdsWithin] with u hu huJ
    exact fun s => hT.trackMove_eq_self hC s (hm huJ) hu

/-- A moved strand is a band. -/
lemma isBand_trackMove (s : ℝ) {γ : ℝ → FramedPoint F} {J : Set ℝ} {t : ℝ}
    (hγ : IsBandWithinAt γ J t) (hm : MapsTo γ J T.support) (ht : t ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J t) :
    IsBandWithinAt (fun u => trackMove U g b s (γ u)) J t := by
  rcases hT.dichotomy hb hγ.1 hm with h | ⟨-, hh, hev⟩
  · exact hγ.congr (h.mono fun u hu => hu s) (h.self_of_nhdsWithin ht s)
  obtain ⟨S, hS, hS'⟩ := hev.exists_mem
  have htS : t ∈ S := mem_of_mem_nhdsWithin ht hS
  have hJS : J ∩ S ∈ 𝓝[J] t := inter_mem self_mem_nhdsWithin hS
  set h : ℝ → ℝ := fun u => g (γ u).proj
  have hh' : ContDiffWithinAt ℝ ∞ h (J ∩ S) t := hh.mono inter_subset_left
  have hmD : MapsTo h (J ∩ S) D := fun u hu => (hS' u hu.2).1
  have hne : derivWithin h (J ∩ S) t ≠ 0 := by
    intro e
    obtain ⟨v, hv, hi⟩ := hγ.2
    have hd : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) h (J ∩ S) t
        (ContinuousLinearMap.toSpanSingleton ℝ (derivWithin h (J ∩ S) t)) :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
        (hh'.differentiableWithinAt (by simp)).hasDerivWithinAt.hasFDerivWithinAt
    have ha : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun u => (a u).proj) D (h t) :=
      ((Bundle.contMDiff_proj _).contMDiffAt.comp_contMDiffWithinAt (h t)
        (hT.smooth _ (hS' t htS).1)).mdifferentiableWithinAt (by simp)
    have hc := (HasMFDerivWithinAt.comp (g := fun u => (a u).proj) t ha.hasMFDerivWithinAt hd
      hmD).congr_of_eventuallyEq (f₁ := fun u => (γ u).proj)
      (eventually_of_mem self_mem_nhdsWithin fun u hu =>
        congrArg (fun z : FramedPoint F => z.proj) (hS' u hu.2).2.1)
      (congrArg (fun z : FramedPoint F => z.proj) (hS' t htS).2.1)
    refine hi.ne_zero 0 ?_
    show v 1 = 0
    rw [(uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hJ.inter' hS)).eq
      (hv.mono inter_subset_left) hc]
    refine (congrArg _ (?_ : (ContinuousLinearMap.toSpanSingleton ℝ
      (derivWithin h (J ∩ S) t)) (1 : ℝ) = 0)).trans
      (map_zero (mfderivWithin 𝓘(ℝ) thickeningModel (fun u => (a u).proj) D (h t)))
    simp [e]
  have hcomp := (hb.band s _ (hS' t htS).1).comp_within (h := h) hh' hne hmD
  exact (hcomp.mono_of_mem_nhdsWithin hJS).congr (hev.mono fun u hu => hu.2.2 s)
    ((hS' t htS).2.2 s)

omit hb in
/-- A family over the points of the track moves the vectors alone. -/
lemma proj_trackMove {s : ℝ} (h : ∀ σ ∈ D, (b (s, σ)).proj = (a σ).proj) {p : FramedPoint F}
    (hp : p ∈ T.support) : (trackMove U g b s p).proj = p.proj := by
  by_cases hU : p.proj ∈ U
  · obtain ⟨hD, e⟩ := hT.cases p hp hU
    rw [trackMove, if_pos hU, h _ hD, ← e]
  · rw [trackMove, if_neg hU]

/-- Different points of the tangle go over different points. -/
lemma trackMove_injOn (s : ℝ) {p q : FramedPoint F} (hp : p ∈ T.support) (hq : q ∈ T.support)
    (e : (trackMove U g b s p).proj = (trackMove U g b s q).proj) : p.proj = q.proj := by
  simp only [trackMove] at e
  by_cases hu : p.proj ∈ U <;> by_cases hv : q.proj ∈ U <;>
    simp only [hu, hv, if_true, if_false] at e
  · obtain ⟨hp', ep⟩ := hT.cases p hp hu
    obtain ⟨hq', eq⟩ := hT.cases q hq hv
    rw [ep, eq, hb.injOn s hp' hq' e]
  · exact absurd (e ▸ hb.mem s _ (hT.cases p hp hu).1) hv
  · exact absurd (e.symm ▸ hb.mem s _ (hT.cases q hq hv).1) hu
  · exact e

/-- The moved strands form a tangle. -/
theorem isTangle_trackMove (s : ℝ) :
    IsTangle fun c t => trackMove U g b s (T.strands c t) := by
  have hs := T.isTangle_strands
  have hsup : ∀ c, MapsTo (T.strands c) (times c) T.support := fun c t ht =>
    T.mem_support_iff_strands.2 ⟨c, t, ht, rfl⟩
  have hband : ∀ c, ∀ t ∈ times c, IsBandWithinAt (T.strands c) (times c) t := by
    rintro (i | i) t ht
    exacts [T.isBandWithinAt_loop i t, T.isBandWithinAt_arc i ht]
  refine IsTangle.of_band hs (fun c t ht => hT.isBand_trackMove hb s (hband c t ht) (hsup c) ht ?_)
    (fun i t => congrArg (trackMove U g b s) (T.isTangleBand.loops.periodic i t))
    (fun c c' t ht t' ht' e => hs.sameTime_of_proj_eq ht ht'
      (hT.trackMove_injOn hb s (hsup c ht) (hsup c' ht') e))
    (fun c t ht => ?_) (fun c t ht => ?_) (fun i e => ?_) (fun i e => ?_)
  · rcases c with i | i
    exacts [uniqueDiffWithinAt_univ, uniqueDiffOn_Icc zero_lt_one t ht]
  · by_cases hu : (T.strands c t).proj ∈ U
    · rw [trackMove, if_pos hu]
      exact hb.height s _ (hT.cases _ (hsup c ht) hu).1
    · rw [trackMove, if_neg hu]
      exact hs.height_mem ht
  · have hi : (𝓡∂ 2).IsInteriorPoint (T.strands c t).proj.1 := by
      rcases c with i | i
      exacts [T.isTangleBand.loop_interior i t, T.isTangleBand.arc_interior i t ht]
    by_cases hu : (T.strands c t).proj ∈ U
    · obtain ⟨hD, e⟩ := hT.cases _ (hsup c (innerTimes_subset_times c ht)) hu
      rw [trackMove, if_pos hu]
      exact hb.interior s _ hD (by rwa [← e])
    · rw [trackMove, if_neg hu]
      exact hi
  · have ht := endTime_mem e
    have hend := T.isTangleBand.end_boundary i e
    rcases hT.dichotomy hb ((hband (.inr i) _ ht).1) (hsup (.inr i)) with h | ⟨-, hh, hev⟩
    · exact h.mono fun u hu => congrArg (fun z : FramedPoint F => z.proj) (hu s)
    obtain ⟨hD, he, -⟩ := hev.self_of_nhdsWithin ht
    have hlim : Tendsto (fun u => g (T.arc i u).proj) (𝓝[Icc 0 1] endTime e)
        (𝓝[D] g (T.arc i (endTime e)).proj) :=
      tendsto_nhdsWithin_iff.2 ⟨hh.continuousWithinAt, hev.mono fun u hu => hu.1⟩
    have hbd := (hb.boundary s _ hD
      ((congrArg (fun z : FramedPoint F => (𝓡∂ 2).IsBoundaryPoint z.proj.1) he).mp hend)).1
    filter_upwards [hlim.eventually hbd, hev] with u hu hu'
    show (trackMove U g b s (T.arc i u)).proj = (T.arc i u).proj
    rw [show trackMove U g b s (T.arc i u) = _ from hu'.2.2 s]
    exact hu.trans (congrArg (fun z : FramedPoint F => z.proj) hu'.2.1).symm
  · have ht := endTime_mem e
    have hend := T.isTangleBand.end_boundary i e
    show ∃ l > (0 : ℝ), (trackMove U g b s (T.arc i (endTime e))).vector = (0, l)
    by_cases hu : (T.arc i (endTime e)).proj ∈ U
    · obtain ⟨hD, he⟩ := hT.cases _ (hsup (.inr i) ht) hu
      rw [trackMove, if_pos hu]
      exact (hb.boundary s _ hD
        ((congrArg (fun z : FramedPoint F => (𝓡∂ 2).IsBoundaryPoint z.proj.1) he).mp hend)).2
    · rw [trackMove, if_neg hu]
      exact T.isTangleBand.vertical i e

end IsTrack

namespace IsTrack

variable {T : StatedTangle F} {U : Set (F × ℝ)} {g : F × ℝ → ℝ} {D : Set ℝ}
  {a : ℝ → FramedPoint F} {b : ℝ × ℝ → FramedPoint F} (hT : IsTrack T.toTangle U g D a)
  (hb : IsTrackFamily U D a b)
include hT hb

/-- The tangle moved to a stage of the family. -/
def moved (s : ℝ) : StatedTangle F :=
  .ofStrands (fun c t => trackMove U g b s (T.strands c t)) (hT.isTangle_trackMove hb s) T.state

/-- The framed points of the moved tangle. -/
theorem support_moved (s : ℝ) : (hT.moved hb s).support =
    {p ∈ T.support | p.proj ∉ U} ∪ (fun σ => b (s, σ)) '' D := by
  ext x
  rw [Tangle.mem_support_iff_strands]
  constructor
  · rintro ⟨c, t, ht, rfl⟩
    have hp : T.strands c t ∈ T.support := T.mem_support_iff_strands.2 ⟨c, t, ht, rfl⟩
    rw [show (hT.moved hb s).strands = fun c t => trackMove U g b s (T.strands c t) from
      StatedTangle.strands_ofStrands _ _ _]
    by_cases hu : (T.strands c t).proj ∈ U
    · exact .inr ⟨_, (hT.cases _ hp hu).1, (if_pos hu).symm⟩
    · exact .inl ⟨by simpa [trackMove, hu] using hp, by simp [trackMove, hu]⟩
  · rintro (⟨hx, hu⟩ | ⟨σ, hσ, rfl⟩)
    · obtain ⟨c, t, ht, rfl⟩ := T.mem_support_iff_strands.1 hx
      exact ⟨c, t, ht, by
        rw [show (hT.moved hb s).strands = fun c t => trackMove U g b s (T.strands c t) from
          StatedTangle.strands_ofStrands _ _ _]; exact if_neg hu⟩
    · obtain ⟨c, t, ht, e⟩ := T.mem_support_iff_strands.1 (hT.mem σ hσ).1
      exact ⟨c, t, ht, by
        rw [show (hT.moved hb s).strands = fun c t => trackMove U g b s (T.strands c t) from
          StatedTangle.strands_ofStrands _ _ _]
        show trackMove U g b s (T.strands c t) = _
        rw [e, hT.trackMove_track s hσ]⟩

/-- Moving keeps the signed ends. -/
theorem statedEnds_moved (s : ℝ) : (hT.moved hb s).statedEnds = T.statedEnds := by
  refine congrArg range (funext fun p : T.End => Prod.ext ?_ rfl)
  show (trackMove U g b s (T.endPoint p)).proj = (T.endPoint p).proj
  by_cases hu : (T.endPoint p).proj ∈ U
  · obtain ⟨hD, he⟩ := hT.cases _ (T.endPoint_mem_support p) hu
    have hend := T.isTangleBand.end_boundary p.1 p.2
    rw [trackMove, if_pos hu]
    refine ((hb.boundary s _ hD ((congrArg (fun z : FramedPoint F =>
      (𝓡∂ 2).IsBoundaryPoint z.proj.1) he).mp hend)).1.self_of_nhdsWithin hD).trans ?_
    rw [← he]
  · rw [trackMove, if_neg hu]

/-- Moved strands depend smoothly on the stage and the time. -/
theorem contMDiffOn_trackMove (c : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun p : ℝ × ℝ => trackMove U g b p.1 (T.strands c p.2)) (univ ×ˢ times c) := by
  rintro ⟨s, t⟩ ⟨-, ht⟩
  have hm : MapsTo (T.strands c) (times c) T.support := fun u hu =>
    T.mem_support_iff_strands.2 ⟨c, u, hu, rfl⟩
  have hγ : ContMDiffWithinAt 𝓘(ℝ) thickeningModel.tangent ∞ (T.strands c) (times c) t := by
    rcases c with i | i
    exacts [(T.isBandWithinAt_loop i t).1, (T.isBandWithinAt_arc i ht).1]
  have hsnd : Tendsto Prod.snd (𝓝[univ ×ˢ times c] (s, t)) (𝓝[times c] t) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp.2
  rcases hT.dichotomy hb hγ hm with h | ⟨-, hh, hev⟩
  · exact (hγ.comp (s, t) (contDiff_snd (𝕜 := ℝ)).contMDiff.contMDiffAt.contMDiffWithinAt
      fun p hp => hp.2).congr_of_eventuallyEq ((hsnd.eventually h).mono fun p hp => hp p.1)
      (h.self_of_nhdsWithin ht s)
  obtain ⟨S, hS, hS'⟩ := hev.exists_mem
  have htS : t ∈ S := mem_of_mem_nhdsWithin ht hS
  have hc : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => (p.1, g (T.strands c p.2).proj))
      (univ ×ˢ (times c ∩ S)) (s, t) :=
    contDiffWithinAt_fst.prodMk (ContDiffWithinAt.comp (g := fun u => g (T.strands c u).proj)
      (f := Prod.snd) (s, t) (hh.mono inter_subset_left) contDiffWithinAt_snd
      fun p hp => hp.2)
  have hcomp := (hb.smooth (s, g (T.strands c t).proj) ⟨trivial, (hS' t htS).1⟩).comp (s, t)
    (contMDiffWithinAt_iff_contDiffWithinAt.2 hc) fun p hp =>
      (⟨trivial, (hS' _ hp.2.2).1⟩ : (p.1, g (T.strands c p.2).proj) ∈ univ ×ˢ D)
  refine (hcomp.mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq
    ((hsnd.eventually hev).mono fun p hp => hp.2.2 p.1) ((hS' t htS).2.2 s)
  filter_upwards [self_mem_nhdsWithin, hsnd hS] with p hp hp'
  exact ⟨trivial, hp.2, hp'⟩

/-- The stages of a family are isotopic. -/
theorem isIsotopic_moved : (hT.moved hb 0).IsIsotopic (hT.moved hb 1) :=
  StatedTangle.isIsotopic_ofStrands_stages T.state
    (fun c p => trackMove U g b p.1 (T.strands c p.2)) (hT.contMDiffOn_trackMove hb)
    (hT.isTangle_trackMove hb)

/-- A stage that is the track gives back the tangle up to isotopy. -/
theorem moved_isIsotopic_self [T2Space F] {s : ℝ} (h : ∀ σ ∈ D, b (s, σ) = a σ) :
    (hT.moved hb s).IsIsotopic T := by
  refine StatedTangle.isIsotopic_of_statedEnds_eq ?_ (hT.statedEnds_moved hb s)
  rw [hT.support_moved hb s]
  ext x
  constructor
  · rintro (⟨hx, -⟩ | ⟨σ, hσ, rfl⟩)
    · exact hx
    · show b (s, σ) ∈ T.support
      rw [h σ hσ]; exact (hT.mem σ hσ).1
  · intro hx
    by_cases hu : x.proj ∈ U
    · obtain ⟨hD, e⟩ := hT.cases x hx hu
      exact .inr ⟨_, hD, (h _ hD).trans e.symm⟩
    · exact .inl ⟨hx, hu⟩

end IsTrack

end Canon.Skein

end
