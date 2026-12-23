import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.PositiveFrame
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Tube

/-!
# A map given on an open set, extended along a framed closed curve

An orientation preserving map of three-manifolds, used on an open set, and a framed closed curve
of the target that is the image of one of the source over that set, have a common extension: a
map near the set and the source curve that agrees with the given one on the set and carries the
framed curve to the framed curve. Tubes about the two curves give it.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
  [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]

omit [TopologicalSpace P] in
/-- A map that preserves orientations carries positive frames to positive frames. -/
lemma isPositiveFrame_triple_map {hE' : finrank ℝ E' = 3} {hE : finrank ℝ E = 3}
    {o' : Orientation ℝ E' (Fin (finrank ℝ E'))} {o : Orientation ℝ E (Fin (finrank ℝ E))}
    {A : E' →ₗ[ℝ] E} (hA : PreservesOrientation A o' o) {u v w : E'}
    (h : IsPositiveFrame o' (triple hE' u v w)) :
    IsPositiveFrame o (triple hE (A u) (A v) (A w)) := by
  obtain ⟨hc, hiff⟩ := hA
  refine Eq.mp (congrArg (IsPositiveFrame o) (funext fun i => ?_)) ((hiff _).1 h)
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = i := ⟨Fin.cast hE i, by simp⟩
  fin_cases j <;> simp [frameMap, triple]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [J.Boundaryless]
  [T2Space P]

/-- **Extension along a band.** An orientation preserving map `F` and a band `b` that agrees with
the image of the band `a` on a neighbourhood of the parameters at which `a` meets the closure of
the open set `W` have a common extension near `W` and `a`. -/
theorem exists_extension_along_band (hE' : finrank ℝ E' = 3) (hE : finrank ℝ E = 3)
    {o' : ManifoldOrientation J P} {o : ManifoldOrientation I M}
    {a : ℝ → TangentBundle J P} (ha : IsFramedLinkBand fun _ : Fin 1 => a)
    {b : ℝ → TangentBundle I M} (hb : IsFramedLinkBand fun _ : Fin 1 => b)
    {F : P → M} (hF : ContMDiff J I ∞ F) (hFo : IsOrientationPreserving o' o F)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβper : Periodic β 1) (hβ01 : ∀ t, β t ∈ Icc (0 : ℝ) 1)
    {Θ : Set ℝ} (hΘ : IsOpen Θ) (hβΘ : tsupport β ⊆ Θ)
    (hab : ∀ t ∈ Θ, tangentMap J I F (a t) = b t) {W : Set P} (hW : IsOpen W)
    (hWβ : ∀ t, (a t).proj ∈ closure W → ∀ᶠ u in 𝓝 t, β u = 1) :
    ∃ (Φ : P → M) (O : Set P), IsOpen O ∧ W ⊆ O ∧ (∀ t, (a t).proj ∈ O) ∧
      ContMDiffOn J I ∞ Φ O ∧ EqOn Φ F W ∧ (∀ t, tangentMap J I Φ (a t) = b t) ∧
      ∀ x ∈ W ∪ range fun t => (a t).proj, PreservesOrientationAt o' o Φ x := by
  obtain ⟨Ts, hTs, hTper, hTmid, hTd, ε, hε, hTpos, hTinj⟩ :=
    exists_tubes hE' o' ⟨1, fun _ => a, ha⟩
  set T := Ts 0
  have hT : ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) J ∞ T := hTs 0
  have hT0 : ∀ t, T (t, 0) = (a t).proj := hTmid 0
  have hTd0 : ∀ t, differential 𝓘(ℝ, Fin 2 → ℝ) J (fun w => T (t, w)) 0 ![1, 0] =
      ((a t).2 : E') := hTd 0
  -- the transported tube over the parameters where the bands agree
  set θ : ℝ × (Fin 2 → ℝ) → M := fun z => F (T z) with hθdef
  have hθ : ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ∞ θ := hF.comp hT
  have hslice : ∀ t (v : Fin 2 → ℝ), differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => θ (t, w)) 0 v =
      differential J I F (a t).proj
        (differential 𝓘(ℝ, Fin 2 → ℝ) J (fun w => T (t, w)) 0 v) := by
    intro t v
    have h := mfderiv_comp (g := F) (f := fun w : Fin 2 → ℝ => T (t, w)) (0 : Fin 2 → ℝ)
      (hF.mdifferentiableAt (by simp))
      ((hT.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp))
    rw [hT0] at h
    exact DFunLike.congr_fun h v
  have hvel : ∀ t ∈ Θ, curveVelocity I (fun u => (b u).proj) t =
      differential J I F (a t).proj (curveVelocity J (fun u => (a u).proj) t) := by
    intro t ht
    have he : (fun u => (b u).proj) =ᶠ[𝓝 t] F ∘ fun u => (a u).proj := by
      filter_upwards [hΘ.mem_nhds ht] with u hu
      exact (congrArg TotalSpace.proj (hab u hu)).symm
    show mfderiv 𝓘(ℝ) I _ t (1 : ℝ) = _
    rw [he.mfderiv_eq, mfderiv_comp t (hF.mdifferentiableAt (by simp))
      ((ha.contMDiff_proj 0).mdifferentiableAt (by simp))]
    rfl
  obtain ⟨ψ, hψ, hψper, hψ0, hψd, hψpos, η, hη, hψθ⟩ := exists_tube hE o (hb.smooth 0)
    (hb.periodic 0) (hb.independent 0) hβ hβper hβ01 (Θ := Prod.fst ⁻¹' Θ)
    (hΘ.preimage continuous_fst) (fun t ht => hβΘ ht) hθ.contMDiffOn
    (fun t w => congrArg F (hTper 0 t w))
    (fun t ht => (congrArg F (hT0 t)).trans (congrArg TotalSpace.proj (hab t ht)))
    (fun t ht => by
      rw [hslice, hTd0, ← hab t (hβΘ ht)]
      rfl)
    fun t ht => by
      have h := (hTpos 0 t 0 (by simp [hε.le])).1
      rw [tubeFrame_middle hE' (hTs 0), hTd, show (fun u => Ts 0 (u, 0)) =
        fun u => (a u).proj from funext hT0, show Ts 0 (t, 0) = (a t).proj from hT0 t] at h
      have h' := isPositiveFrame_triple_map (hE := hE) (hFo (a t).proj) h
      rw [hvel t (hβΘ ht), hslice, ← hab t (hβΘ ht)]
      exact h'
  -- a radius on which the tube meets the open set only where the maps agree
  have hk : ∀ t w (k : ℤ), T (t + k, w) = T (t, w) := fun t w k => by
    simpa using (show Periodic (fun t => T (t, w)) 1 from fun t => hTper 0 t w).int_mul k t
  have hψk : ∀ t w (k : ℤ), ψ (t + k, w) = ψ (t, w) := fun t w k => by
    simpa using (show Periodic (fun t => ψ (t, w)) 1 from fun t => hψper t w).int_mul k t
  have hev : ∀ᶠ w in 𝓝 (0 : Fin 2 → ℝ), ∀ t ∈ Icc (0 : ℝ) 1, T (t, w) ∈ W → β t = 1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    by_cases h : (a t).proj ∈ closure W
    · exact ((continuous_snd.tendsto _).eventually (hWβ t h)).mono fun z hz _ => hz
    · have hc : Continuous fun z : (Fin 2 → ℝ) × ℝ => T (z.2, z.1) :=
        hT.continuous.comp (by fun_prop)
      filter_upwards [hc.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds
        (show T (t, 0) ∈ (closure W)ᶜ by rw [hT0]; exact h))] with z hz hzW
      exact absurd (subset_closure hzW) hz
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.eventually_nhds_iff.1 hev
  set r := min r₀ (min ε η) with hr
  have hrpos : 0 < r := lt_min hr₀ (lt_min hε hη)
  have hrε : ∀ {w : Fin 2 → ℝ}, ‖w‖ < r → ‖w‖ ≤ ε := fun h =>
    (h.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hagree : ∀ t w, ‖w‖ < r → T (t, w) ∈ W → ψ (t, w) = F (T (t, w)) := by
    intro t w hw hW'
    refine hψθ t w (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))) ?_
    have he : T (Int.fract t, w) = T (t, w) := by
      rw [← hk (Int.fract t) w ⌊t⌋, Int.fract_add_floor]
    have h := hr₀' (show dist w 0 < r₀ by
      rw [dist_zero_right]; exact hw.trans_le (min_le_left _ _))
      (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ (he ▸ hW')
    have hp := hβper.int_mul ⌊t⌋ (Int.fract t)
    simp only [mul_one, Int.fract_add_floor] at hp
    rw [hp, h]
  -- the extension
  set U : Set (ℝ × (Fin 2 → ℝ)) := {z | ‖z.2‖ < r} with hUdef
  classical
  set Φ : P → M := fun x => if x ∈ W then F x else ψ (invFunOn T U x) with hΦdef
  have hΦT : ∀ z ∈ U, Φ (T z) = ψ z := by
    rintro ⟨t, w⟩ hz
    by_cases hW' : T (t, w) ∈ W
    · exact (if_pos hW').trans (hagree t w hz hW').symm
    · have hex : ∃ z' ∈ U, T z' = T (t, w) := ⟨_, hz, rfl⟩
      have hmem := invFunOn_mem hex
      have heq := invFunOn_eq hex
      rw [hΦdef]
      dsimp only
      rw [if_neg hW']
      obtain ⟨⟨t', w'⟩, hz'⟩ : ∃ z', invFunOn T U (T (t, w)) = z' := ⟨_, rfl⟩
      rw [hz'] at hmem heq ⊢
      obtain ⟨-, rfl, k, rfl⟩ := hTinj 0 0 t' t w' w (hrε hmem) (hrε hz) heq
      exact (hψk t' w' k).symm
  have hUopen : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have hloc : ∀ z ∈ U, ∃ g : P → ℝ × (Fin 2 → ℝ), T '' U ∈ 𝓝 (T z) ∧
      ContMDiffAt J 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) ∞ g (T z) ∧ Φ =ᶠ[𝓝 (T z)] ψ ∘ g := by
    rintro ⟨t, w⟩ hz
    set U₀ : Set (ℝ × (Fin 2 → ℝ)) := U ∩ Prod.fst ⁻¹' Ioo (t - 1 / 2) (t + 1 / 2)
    have hU₀ : IsOpen U₀ := hUopen.inter (isOpen_Ioo.preimage continuous_fst)
    have hmem : (t, w) ∈ U₀ := ⟨hz, by constructor <;> linarith⟩
    have hinj : InjOn T U₀ := by
      rintro ⟨u, x⟩ ⟨hx, hu⟩ ⟨u', x'⟩ ⟨hx', hu'⟩ h
      obtain ⟨-, rfl, k, rfl⟩ := hTinj 0 0 u u' x x' (hrε hx) (hrε hx') h
      have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hu.2, hu'.1]
      have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hu.1, hu'.2]
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      obtain rfl : k = 0 := by omega
      simp
    have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) J T (t, w)) := by
      have hi := (hTpos 0 t w (hrε hz)).2
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (show finrank ℝ (ℝ × (Fin 2 → ℝ)) = finrank ℝ E' by simp [hE'])).1 hi⟩
    obtain ⟨h1, h2⟩ := map_nhds_and_contMDiffAt_invFunOn hU₀ hT.contMDiffOn hinj hmem hbij
    refine ⟨invFunOn T U₀, ?_, h2, ?_⟩
    · rw [← h1]
      exact image_mem_map (hUopen.mem_nhds hz)
    · rw [← h1, EventuallyEq, eventually_map]
      filter_upwards [hU₀.mem_nhds hmem] with z' hz'
      rw [hΦT z' hz'.1, Function.comp_apply, hinj.leftInvOn_invFunOn hz']
  have hO : IsOpen (T '' U) := isOpen_iff_mem_nhds.2 fun x ⟨z, hz, hx⟩ => by
    obtain ⟨g, hg, -⟩ := hloc z hz
    exact hx ▸ hg
  have hU0 : ∀ t : ℝ, ((t, 0) : ℝ × (Fin 2 → ℝ)) ∈ U := fun t => by simpa [hUdef] using hrpos
  have hΦW : ∀ x ∈ W, Φ =ᶠ[𝓝 x] F := fun x hx => by
    filter_upwards [hW.mem_nhds hx] with y hy using if_pos hy
  have hΦs : ∀ z ∈ U, ContMDiffAt J I ∞ Φ (T z) := fun z hz => by
    obtain ⟨g, -, hg, he⟩ := hloc z hz
    exact ((hψ _).comp (T z) hg).congr_of_eventuallyEq he
  -- the differential along the middle
  have hchain : ∀ t v, differential J I Φ (a t).proj
      (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) J T (t, 0) v) =
      differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ψ (t, 0) v := by
    intro t v
    have h := mfderiv_comp (g := Φ) (t, (0 : Fin 2 → ℝ))
        ((hΦs _ (hU0 t)).mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp))
    have he : Φ ∘ T =ᶠ[𝓝 (t, 0)] ψ := by
      filter_upwards [hUopen.mem_nhds (hU0 t)] with z hz using hΦT z hz
    rw [he.mfderiv_eq, hT0] at h
    exact (DFunLike.congr_fun h v).symm
  have hTv := fun t v => differential_member_middle
    (G := fun z : (ℝ × ℝ) × (Fin 2 → ℝ) => T (z.1.2, z.2))
    (hT.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contMDiff) 0 t v
  have hψv := fun t v => differential_member_middle
    (G := fun z : (ℝ × ℝ) × (Fin 2 → ℝ) => ψ (z.1.2, z.2))
    (hψ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contMDiff) 0 t v
  refine ⟨Φ, W ∪ T '' U, hW.union hO, subset_union_left,
    fun t => Or.inr ⟨(t, 0), hU0 t, hT0 t⟩, ?_, fun x hx => if_pos hx, fun t => ?_, ?_⟩
  · rintro x (hx | ⟨z, hz, rfl⟩)
    · exact ((hF x).congr_of_eventuallyEq (hΦW x hx)).contMDiffWithinAt
    · exact (hΦs z hz).contMDiffWithinAt
  · have hp : Φ (a t).proj = (b t).proj := by rw [← hT0, hΦT _ (hU0 t), hψ0]
    refine TotalSpace.ext hp (heq_of_eq ?_)
    show differential J I Φ (a t).proj ((a t).2 : E') = ((b t).2 : E)
    have h := hchain t ((0 : ℝ), ![1, 0])
    rw [hTv t ((0 : ℝ), ![1, 0]), hψv t ((0 : ℝ), ![1, 0])] at h
    simp only [zero_smul] at h
    rw [zero_add, zero_add, hTd0, hψd] at h
    exact h
  · rintro x (hx | ⟨t, rfl⟩)
    · exact PreservesOrientationAt.congr (hFo x) (hΦW x hx)
    · have h₀ := (hTpos 0 t 0 (by simp [hε.le])).1
      have h₁ : IsPositiveFrame (o.orient (b t).proj) (tubeFrame (I := I) hE ψ (t, 0)) := by
        rw [tubeFrame_middle hE hψ, hψd, show (fun u => ψ (u, 0)) = fun u => (b u).proj from
          funext hψ0]
        exact hψpos t
      rw [hTmid] at h₀
      show PreservesOrientation _ _ (o.orient (Φ (a t).proj))
      rw [← hT0, hΦT _ (hU0 t), hψ0]
      refine Plumbing.preservesOrientation_of_triple _ h₀ (hE := hE) ?_
      unfold tubeFrame at h₁
      simpa only [ContinuousLinearMap.coe_coe, ← hchain] using h₁

end Canon.Skein

end
