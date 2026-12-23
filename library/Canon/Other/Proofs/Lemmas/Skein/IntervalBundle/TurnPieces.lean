import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.HalfTurns
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.LocalReparam
import Canon.Other.Proofs.Lemmas.Topology.PeriodTiles
import Mathlib.Analysis.Calculus.Darboux

/-!
# Half turns as a sum over pieces

A path of framed points inside a link runs along one component, monotonically in its parameter.
So if finitely many paths make up the framed points of a link and meet only at their ends, the
half turns of the link are the sum of the turnings of the paths.
-/

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff Topology Real

namespace Canon

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] [T2Space M]

/-- A path of framed points inside a link is a component in a parameter that is continuous, and
smooth and regular between the ends. -/
theorem FramedLink.exists_pathLift (L : FramedLink J M) {P : ℝ → TangentBundle J M} {T : ℝ}
    (hT : 0 < T) (hP : ∀ t ∈ Icc 0 T, IsBandAt P t) (hsub : P '' Icc 0 T ⊆ L.support) :
    ∃ (j : Fin L.numComponents) (u : ℝ → ℝ), ContinuousOn u (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, L.band j (u t) = P t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ u t ∧ P =ᶠ[𝓝 t] L.band j ∘ u) ∧
      ((∀ t ∈ Ioo 0 T, 0 < deriv u t) ∨ ∀ t ∈ Ioo 0 T, deriv u t < 0) := by
  let c : ℝ → M := fun t => (P (projIcc 0 T hT.le t)).proj
  have hc : Continuous c := by
    have h : ContinuousOn (fun t => (P t).proj) (Icc 0 T) := fun t ht =>
      (((Bundle.contMDiff_proj (IB := J) (n := ∞) (TangentSpace J : M → Type _))
          _).continuousAt.comp
        (hP t ht).smooth.continuousAt).continuousWithinAt
    exact h.comp_continuous (by fun_prop) fun t => (projIcc 0 T hT.le t).2
  have hcI : ∀ t ∈ Icc 0 T, c t = (P t).proj := fun t ht => by simp only [c, projIcc_of_mem _ ht]
  have hmem : ∀ t, c t ∈ L.image := fun t =>
    ⟨_, hsub (mem_image_of_mem P (projIcc 0 T hT.le t).2), rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, range c ⊆ range (L.curve j) := by
    obtain ⟨j, s, hs⟩ := mem_image.1 (hmem 0)
    refine ⟨j, ?_⟩
    rw [← L.connectedComponentIn_image j s]
    exact (isConnected_range hc).isPreconnected.subset_connectedComponentIn ⟨0, hs.symm⟩
      (range_subset_iff.2 hmem)
  have hper : Periodic (L.curve j) 1 := L.periodic_curve j
  set G : AddCircle (1 : ℝ) → M := hper.lift
  have hGc : Continuous G := (L.continuous_curve j).quotient_liftOn' _
  have hGi : Injective G := fun a b => by
    induction a using QuotientAddGroup.induction_on with
    | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      intro hab
      obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective j j a b hab
      exact (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
        ⟨k, by rw [hk, zsmul_one]; ring⟩))
  have hf : ∀ t, ∃ q, G q = c t := fun t => by
    obtain ⟨w, hw⟩ := hj ⟨t, rfl⟩
    exact ⟨(w : AddCircle (1 : ℝ)), hw⟩
  choose f hf using hf
  have hfc : Continuous f := (hGc.isClosedEmbedding hGi).isEmbedding.continuous_iff.2
    (by rw [show G ∘ f = c from funext hf]; exact hc)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨u, ⟨-, hu⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨f, hfc⟩ 0 a ha
  have hcu : ∀ t, L.curve j (u t) = c t := fun t => by
    rw [← hf t, show f t = ((u t : ℝ) : AddCircle (1 : ℝ)) from (congrFun hu t).symm]
    rfl
  have hband : ∀ t ∈ Icc 0 T, L.band j (u t) = P t := fun t ht =>
    (L.eq_band_of_mem_support (hsub (mem_image_of_mem P ht))
      ((hcI t ht).symm.trans (hcu t).symm)).symm
  have hloc : ∀ t ∈ Ioo 0 T,
      (DifferentiableAt ℝ u t ∧ P =ᶠ[𝓝 t] L.band j ∘ u) ∧ deriv u t ≠ 0 := fun t ht => by
    have hev : ∀ᶠ x in 𝓝 t, x ∈ Icc 0 T := Icc_mem_nhds ht.1 ht.2
    have hb := hP t (Ioo_subset_Icc_self ht)
    suffices h : DifferentiableAt ℝ u t ∧ deriv u t ≠ 0 from
      ⟨⟨h.1, hev.mono fun x hx => (hband x hx).symm⟩, h.2⟩
    obtain ⟨i, v, hv, hv', he⟩ := L.exists_local_reparam (c := fun x => (P x).proj) (t := t)
      (((Bundle.contMDiff_proj (IB := J) (TangentSpace J : M → Type _)) _).comp t hb.smooth)
      (hb.independent.ne_zero (0 : Fin 2)) (hev.mono fun x hx => hcI x hx ▸ hmem x)
    have hk : ∀ᶠ x in 𝓝 t, ∃ k : ℤ, v x = u x + k := by
      filter_upwards [he, hev] with x hx hxI
      exact (L.isFramedLinkBand.injective j i (u x) (v x)
        ((hcu x).trans ((hcI x hxI).trans hx.symm))).2
    obtain ⟨k, hk0⟩ := hk.self_of_nhds
    have heq : u =ᶠ[𝓝 t] fun x => v x - k := by
      have hd : ContinuousAt (fun x => v x - u x) t := hv.continuousAt.sub u.continuous.continuousAt
      filter_upwards [hk, hd.eventually_mem (Metric.ball_mem_nhds _ one_pos)] with x ⟨m, hm⟩ hx
      rw [Metric.mem_ball, Real.dist_eq, hm, hk0] at hx
      have : |(m : ℝ) - k| < ((1 : ℤ) : ℝ) := by push_cast; simpa using hx
      have hmk : |m - k| < 1 := by exact_mod_cast this
      obtain rfl : m = k := sub_eq_zero.1 (Int.abs_lt_one_iff.1 hmk)
      linarith
    refine ⟨((hv.differentiableAt (by simp)).sub_const _).congr_of_eventuallyEq heq, ?_⟩
    rw [heq.deriv_eq, deriv_sub_const]
    exact hv'
  refine ⟨j, u, u.continuous.continuousOn, hband, fun t ht => (hloc t ht).1, ?_⟩
  exact (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo 0 T)
    (fun t ht => (hloc t ht).1.1.hasDerivAt.hasDerivWithinAt) fun t ht => (hloc t ht).2).symm

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] {o : ManifoldOrientation J M}
  {p : M → F} {w : TurnForms o} {L : FramedLink J M} (hp : IsLineFibred I J p)
include hp

omit [T2Space M] in
/-- The angle along a component with immersed shadow is continuous. -/
lemma continuous_bandTurn_band {j : Fin L.numComponents}
    (h : ∀ t, L.shadowVelocity I p j t ≠ 0) : Continuous (bandTurn I w p (L.band j)) :=
  continuous_iff_continuousAt.2 fun t => (continuousOn_bandTurn hp (a := t - 1) (b := t + 1)
    fun u _ => isShadowBandAt_band hp.contMDiff (h u)).continuousAt
    (by rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith))

/-- A path inside a link turns as much as the interval of the component that it covers. -/
lemma exists_framingTurn_eq_band {P : ℝ → TangentBundle J M} {T : ℝ} (hT : 0 < T)
    (him : ∀ i t, L.shadowVelocity I p i t ≠ 0) (hP : ∀ t ∈ Icc 0 T, IsShadowBandAt I p P t)
    (hsub : P '' Icc 0 T ⊆ L.support) :
    ∃ (j : Fin L.numComponents) (u : ℝ → ℝ) (a b : ℝ), a < b ∧ u '' Icc 0 T = Icc a b ∧
      (∀ x ∈ Ioo a b, ∃ t ∈ Ioo 0 T, u t = x) ∧ (∀ t ∈ Icc 0 T, L.band j (u t) = P t) ∧
      framingTurn I w p P 0 T = framingTurn I w p (L.band j) a b := by
  obtain ⟨j, u, hu, hband, hloc, hsign⟩ := L.exists_pathLift hT (fun t ht => (hP t ht).band) hsub
  have hint : interior (Icc (0 : ℝ) T) = Ioo 0 T := interior_Icc
  have hcl : Icc (0 : ℝ) T ⊆ closure (Ioo 0 T) := (closure_Ioo hT.ne).symm.subset
  have hg := continuous_bandTurn_band (w := w) hp (him j)
  have hPc : ContinuousOn (bandTurn I w p P) (Icc 0 T) := by
    simpa [uIcc_of_le hT.le] using continuousOn_bandTurn (w := w) hp (a := 0) (b := T)
      (by simpa [uIcc_of_le hT.le] using hP)
  rcases hsign with hd | hd
  · have hmono : StrictMonoOn u (Icc 0 T) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 T) hu (by rwa [hint])
    have himg : u '' Icc 0 T = Icc (u 0) (u T) :=
      ((hmono.monotoneOn.mapsTo_Icc).image_subset).antisymm (intermediate_value_Icc hT.le hu)
    refine ⟨j, u, u 0, u T, hmono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT, himg,
      fun x hx => intermediate_value_Ioo hT.le hu hx, hband, ?_⟩
    refine (angleChange_congr (g' := bandTurn I w p (L.band j) ∘ u) ?_).trans
      (angleChange_comp (by rwa [uIcc_of_le hT.le]) ?_ hg.continuousOn)
    · rw [uIcc_of_le hT.le]
      refine Set.EqOn.of_subset_closure (fun t ht => ?_) hPc
        (hg.comp_continuousOn hu) Ioo_subset_Icc_self hcl
      exact (bandTurn_congr (hloc t ht).2).trans
        (bandTurn_comp (L.isFramedLinkBand.isBandAt j _) (hloc t ht).1 (hd t ht))
    · rw [uIcc_of_le hT.le]
      exact fun t ht => Icc_subset_uIcc (himg.subset (mem_image_of_mem u ht))
  · have hanti : StrictAntiOn u (Icc 0 T) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 T) hu (by rwa [hint])
    have himg : u '' Icc 0 T = Icc (u T) (u 0) :=
      ((hanti.antitoneOn.mapsTo_Icc).image_subset).antisymm (intermediate_value_Icc' hT.le hu)
    refine ⟨j, u, u T, u 0, hanti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT, himg,
      fun x hx => intermediate_value_Ioo' hT.le hu hx, hband, ?_⟩
    have hmaps : MapsTo u (uIcc 0 T) (uIcc (u 0) (u T)) := by
      rw [uIcc_of_le hT.le]
      exact fun t ht => Icc_subset_uIcc' (himg.subset (mem_image_of_mem u ht))
    refine (angleChange_congr (g' := fun t => (bandTurn I w p (L.band j) (u t))⁻¹) ?_).trans ?_
    · rw [uIcc_of_le hT.le]
      refine Set.EqOn.of_subset_closure (fun t ht => ?_) hPc
        (hg.comp_continuousOn hu).inv Ioo_subset_Icc_self hcl
      exact (bandTurn_congr (hloc t ht).2).trans
        (bandTurn_comp_of_neg (L.isFramedLinkBand.isBandAt j _) (hloc t ht).1 (hd t ht))
    · rw [angleChange_inv (g := fun t => bandTurn I w p (L.band j) (u t))
          (hg.comp_continuousOn (by rwa [uIcc_of_le hT.le])),
        show angleChange (fun t => bandTurn I w p (L.band j) (u t)) 0 T = _ from
          angleChange_comp (g := bandTurn I w p (L.band j)) (by rwa [uIcc_of_le hT.le]) hmaps
            hg.continuousOn]
      exact (angleChange_symm hg.continuousOn).symm

/-- **Half turns by pieces.** Paths that make up the framed points of a link and have no point
under an inner time of one and a time of another turn in total as much as the link. -/
theorem halfTurns_eq_sum_pieces {ι : Type*} [Fintype ι] {P : ι → ℝ → TangentBundle J M}
    {T : ι → ℝ} (him : ∀ i t, L.shadowVelocity I p i t ≠ 0) (hT : ∀ i, 0 < T i)
    (hP : ∀ i, ∀ t ∈ Icc 0 (T i), IsShadowBandAt I p (P i) t)
    (hsupp : L.support = ⋃ i, P i '' Icc 0 (T i))
    (hinj : ∀ i k, ∀ s ∈ Ioo 0 (T i), ∀ t ∈ Icc 0 (T k), (P i s).proj = (P k t).proj →
      i = k ∧ s = t) :
    (halfTurns I w p L : ℝ) = ∑ i, framingTurn I w p (P i) 0 (T i) := by
  classical
  choose j u a₀ b₀ hlt himg hin hband hturn using fun i =>
      exists_framingTurn_eq_band (w := w) hp (hT i)
    him (hP i) (hsupp ▸ subset_iUnion (fun i => P i '' Icc 0 (T i)) i)
  set a : ι → ℝ := fun i => Int.fract (a₀ i) with ha
  set b : ι → ℝ := fun i => a i + (b₀ i - a₀ i) with hb
  have hshift : ∀ i, a i = a₀ i - ⌊a₀ i⌋ ∧ b i = b₀ i - ⌊a₀ i⌋ := fun i =>
    ⟨rfl, by simp only [hb, ha, Int.fract]; ring⟩
  have hcur : ∀ i x, L.curve (j i) (x + ⌊a₀ i⌋) = L.curve (j i) x := fun i x => by
    simpa using (L.periodic_curve (j i)).int_mul ⌊a₀ i⌋ x
  -- times over the tiles
  have hclosed : ∀ i, ∀ x ∈ Icc (a i) (b i), ∃ t ∈ Icc 0 (T i), u i t = x + ⌊a₀ i⌋ := fun i x hx =>
    (himg i).symm.subset
      ⟨by linarith [hx.1, (hshift i).1], by linarith [hx.2, (hshift i).2]⟩
  have hopen : ∀ i, ∀ x ∈ Ioo (a i) (b i), ∃ t ∈ Ioo 0 (T i), u i t = x + ⌊a₀ i⌋ := fun i x hx =>
    hin i _ ⟨by linarith [hx.1, (hshift i).1], by linarith [hx.2, (hshift i).2]⟩
  have hpt : ∀ i x, ∀ t ∈ Icc 0 (T i), u i t = x + ⌊a₀ i⌋ →
      (P i t).proj = L.curve (j i) x := fun i x t ht e => by
    rw [← hband i t ht, e]
    exact hcur i x
  have hturn' : ∀ i, framingTurn I w p (P i) 0 (T i) =
      framingTurn I w p (L.band (j i)) (a i) (b i) := fun i => by
    have hg := continuous_bandTurn_band (w := w) hp (him (j i))
    have h := angleChange_comp_add (a := a i) (b := b i) hg (⌊a₀ i⌋ : ℝ)
    rw [show a i + (⌊a₀ i⌋ : ℝ) = a₀ i by linarith [(hshift i).1],
      show b i + (⌊a₀ i⌋ : ℝ) = b₀ i by linarith [(hshift i).2]] at h
    rw [hturn i]
    refine h.symm.trans (angleChange_congr fun t _ => ?_)
    simpa using (periodic_bandTurn (I := I) (w := w) (p := p) (j i)).int_mul ⌊a₀ i⌋ t
  have hcomp : ∀ l : Fin L.numComponents,
      ∑ i ∈ Finset.univ.filter (fun i => j i = l), framingTurn I w p (P i) 0 (T i) =
        framingTurn I w p (L.band l) 0 1 := by
    intro l
    have hg := continuous_bandTurn_band (w := w) hp (him l)
    obtain ⟨θ, hθ, hθg⟩ := exists_continuous_circleExp_lift hg
    have hval : ∀ s t, framingTurn I w p (L.band l) s t = (θ t - θ s) / (2 * π) := fun s t =>
      angleChange_eq hθ.continuousOn fun x _ => hθg x
    have hperiod : ∀ t, θ (t + 1) = θ t + (θ 1 - θ 0) := fun t => by
      have h := angleChange_periodic hg (periodic_bandTurn l) t
      rw [show angleChange (bandTurn I w p (L.band l)) t (t + 1) = _ from hval t (t + 1),
        show angleChange (bandTurn I w p (L.band l)) 0 1 = _ from hval 0 1,
        div_left_inj' (by positivity)] at h
      linarith
    rw [hval, ← PeriodTiles.sum_sub_eq (ι := {i // j i = l}) (a := fun i => a i.1)
      (b := fun i => b i.1) hperiod]
    · rw [Finset.sum_div, ← Finset.sum_subtype (Finset.univ.filter fun i => j i = l) (by simp)
        (fun i => (θ (b i) - θ (a i)) / (2 * π))]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hturn' i, (Finset.mem_filter.1 hi).2, hval]
    · exact fun i => by linarith [hlt i.1, (hshift i.1).1, (hshift i.1).2]
    · exact fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · intro x
      have hx : L.band l x ∈ ⋃ i, P i '' Icc 0 (T i) :=
        hsupp ▸ mem_iUnion.2 ⟨l, x, rfl⟩
      obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hx
      rw [← hband i t ht] at e
      obtain ⟨hl, k, hk⟩ := L.isFramedLinkBand.injective (j i) l (u i t) x
        (congrArg TotalSpace.proj e)
      have hy : u i t ∈ Icc (a₀ i) (b₀ i) := (himg i).subset (mem_image_of_mem _ ht)
      exact ⟨⟨i, hl⟩, ⌊a₀ i⌋ + k, by push_cast; linarith [hy.1, (hshift i).1],
        by push_cast; linarith [hy.2, (hshift i).2]⟩
    · rintro ⟨i, hi⟩ ⟨m, hm⟩ k x hx hx'
      obtain ⟨s, hs, e⟩ := hopen i x hx
      obtain ⟨t, ht, e'⟩ := hclosed m (x - k) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      have hc : L.curve l (x - k) = L.curve l x := by
        simpa using (L.periodic_curve l).sub_int_mul_eq (x := x) k
      obtain ⟨rfl, rfl⟩ := hinj i m s hs t ht (by
        rw [hpt i x s (Ioo_subset_Icc_self hs) e, hpt m _ t ht e', hi, hm, hc])
      refine ⟨rfl, ?_⟩
      have h0 : (k : ℝ) = 0 := by linarith
      exact_mod_cast h0
  calc (halfTurns I w p L : ℝ) = ∑ l, framingTurn I w p (L.band l) 0 1 := by
        rw [halfTurns, Int.cast_sum]
        exact Finset.sum_congr rfl fun l _ => framingTurn_band_eq_round hp (him l)
    _ = ∑ l, ∑ i ∈ Finset.univ.filter (fun i => j i = l), framingTurn I w p (P i) 0 (T i) :=
        Finset.sum_congr rfl fun l _ => (hcomp l).symm
    _ = ∑ i, framingTurn I w p (P i) 0 (T i) := Finset.sum_fiberwise _ j _

end Skein

end Canon
