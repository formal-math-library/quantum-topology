import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Pairing
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Ribbon graphs in an open piece

A ribbon graph inside an open subset has the pieces of the image of a graph of that open
submanifold. The squares of the coupons are given on the whole plane, so they are first composed
with a map of the plane that is the identity near the square and stays near it.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

/-- A smooth map of the line that is the identity near the unit interval and stays near it. -/
lemma exists_smooth_clamp {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ x ∈ Icc (0 : ℝ) 1, σ =ᶠ[𝓝 x] id) ∧
      ∀ x, σ x ∈ Icc (-ε) (1 + ε) := by
  let χ : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 + ε / 2, 1 / 2 + ε, by linarith, by linarith⟩
  refine ⟨fun x => χ x * x + (1 - χ x) * (1 / 2),
    (χ.contDiff.mul contDiff_id).add ((contDiff_const.sub χ.contDiff).mul contDiff_const),
    fun x hx => ?_, fun x => ?_⟩
  · have hb : x ∈ Metric.ball (1 / 2 : ℝ) χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      show -(1 / 2 + ε / 2) < x - 1 / 2 ∧ x - 1 / 2 < 1 / 2 + ε / 2
      constructor <;> linarith [hx.1, hx.2]
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hb] with y hy
    simp only [Pi.one_apply] at hy
    simp [hy]
  · rcases eq_or_ne (χ x) 0 with h | h
    · simp only [h, mem_Icc]; constructor <;> linarith
    · have hs : x ∈ Metric.ball (1 / 2 : ℝ) χ.rOut := χ.support_eq ▸ h
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      change -(1 / 2 + ε) < x - 1 / 2 ∧ x - 1 / 2 < 1 / 2 + ε at hs
      have h0 := χ.nonneg' x
      have h1 := χ.le_one (x := x)
      have := mul_le_mul_of_nonneg_left (show x - 1 / 2 ≤ 1 / 2 + ε by linarith) h0
      have := mul_le_mul_of_nonneg_left (show -(1 / 2 + ε) ≤ x - 1 / 2 by linarith) h0
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 / 2 + ε by linarith)
      constructor <;> linarith

/-- A smooth map of the plane that is the identity near the unit square and maps the plane into a
given neighbourhood of the square. -/
lemma exists_square_clamp {O : Set (ℝ × ℝ)} (hO : IsOpen O) (h : Icc (0 : ℝ × ℝ) 1 ⊆ O) :
    ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ (∀ p ∈ Icc (0 : ℝ × ℝ) 1, ρ =ᶠ[𝓝 p] id) ∧
      ∀ p, ρ p ∈ O := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hO h
  obtain ⟨σ, hσ, hid, hrange⟩ := exists_smooth_clamp (half_pos hδ)
  refine ⟨fun p => (σ p.1, σ p.2),
    (hσ.comp contDiff_fst).prodMk (hσ.comp contDiff_snd), fun p hp => ?_,
    fun p => hsub (Metric.mem_thickening_iff.2 ?_)⟩
  · have h1 := (hid p.1 ⟨hp.1.1, hp.2.1⟩).comp_tendsto (continuous_fst.tendsto p)
    have h2 := (hid p.2 ⟨hp.1.2, hp.2.2⟩).comp_tendsto (continuous_snd.tendsto p)
    filter_upwards [h1, h2] with q hq1 hq2 using Prod.ext hq1 hq2
  · have hc : ∀ x : ℝ, dist (σ x) (max 0 (min 1 (σ x))) < δ := fun x => by
      obtain ⟨hl, hr⟩ := hrange x
      rw [Real.dist_eq, abs_lt]
      rcases le_total (σ x) 0 with h | h <;> rcases le_total (σ x) 1 with h' | h' <;>
        constructor <;> simp [h, h'] <;> linarith
    exact ⟨(max 0 (min 1 (σ p.1)), max 0 (min 1 (σ p.2))),
      ⟨⟨le_max_left _ _, le_max_left _ _⟩,
        ⟨max_le zero_le_one (min_le_left _ _), max_le zero_le_one (min_le_left _ _)⟩⟩,
      max_lt (hc p.1) (hc p.2)⟩

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A ribbon graph inside an open subset has the pieces of the image of a graph of that open
submanifold, with as many free ends. -/
theorem EmbeddedRibbonGraph.exists_map_val (U : TopologicalSpace.Opens M)
    (T : EmbeddedRibbonGraph κ Coupon I M) (h : T.image ⊆ U) :
    ∃ T' : EmbeddedRibbonGraph κ Coupon I U, T'.numEnds = T.numEnds ∧
      (T'.map contMDiff_subtype_val Subtype.val_injective
        (injective_mfderiv_opens_val_of_isManifold U)).HasPieces T T.loop T.edge T.coupon := by
  rcases isEmpty_or_nonempty U with hU | hU
  · have hl : IsEmpty (Fin T.numLoops) :=
      ⟨fun i => hU.elim ⟨_, h (T.loop_mem_image i 0)⟩⟩
    have he : IsEmpty (Fin T.numEdges) :=
      ⟨fun i => hU.elim ⟨_, h (T.edge_mem_image i (left_mem_Icc.2 zero_le_one))⟩⟩
    have hc : IsEmpty (Fin T.numCoupons) :=
      ⟨fun i => hU.elim ⟨_, h (T.coupon_mem_image i (left_mem_Icc.2 zero_le_one))⟩⟩
    have hn : IsEmpty (Fin T.numEnds) := ⟨fun e =>
      isEmptyElim (T.endpoint.symm (.inr e)).1⟩
    refine ⟨(ClosedEmbeddedRibbonGraph.empty κ Coupon I U).1, ?_, Equiv.equivOfIsEmpty _ (Fin 0),
      Equiv.equivOfIsEmpty _ (Fin 0), Equiv.equivOfIsEmpty _ (Fin 0), isEmptyElim, isEmptyElim,
      isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
    rcases Nat.eq_zero_or_pos T.numEnds with h0 | h0
    exacts [h0.symm, (hn.false ⟨0, h0⟩).elim]
  set ι : U → M := Subtype.val
  have hι : ∀ x, Injective (mfderiv I I ι x) := injective_mfderiv_opens_val_of_isManifold U
  set r : M → U := invFun ι
  have hrval : ∀ x : U, r x = x := leftInverse_invFun Subtype.val_injective
  have hback : ∀ x ∈ U, ι (r x) = x := fun x hx => congrArg ι (hrval ⟨x, hx⟩)
  have hrs : ContMDiffOn I I ∞ r U := fun x hx => by
    refine ContMDiffAt.contMDiffWithinAt ((contMDiffAt_subtype_iff (x := ⟨x, hx⟩)).1 ?_)
    rw [show (fun y : U => r y) = id from funext hrval]
    exact contMDiffAt_id
  have hmap : ∀ p : TangentBundle I M, p.proj ∈ U →
      tangentMap I I ι (tangentMap I I r p) = p := fun p hp => by
    have h1 : MDifferentiableAt I I r p.proj :=
      ((hrs p.proj hp).contMDiffAt (U.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I I ι (r p.proj) :=
      contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _
    rw [← tangentMap_comp_at p h2 h1]
    have he : ι ∘ r =ᶠ[nhds p.proj] id :=
      Filter.eventually_of_mem (U.isOpen.mem_nhds hp) fun y hy => hback y hy
    rw [tangentMap, he.mfderiv_eq, he.self_of_nhds, mfderiv_id]
    rfl
  have hon : ContMDiffOn I.tangent I.tangent ∞ (tangentMap I I r)
      (Bundle.TotalSpace.proj ⁻¹' (U : Set M)) :=
    (hrs.contMDiffOn_tangentMapWithin le_rfl U.isOpen.uniqueMDiffOn).congr fun p hp =>
      (tangentMapWithin_eq_tangentMap (U.isOpen.uniqueMDiffWithinAt hp)
        (((hrs p.proj hp).contMDiffAt (U.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))).symm
  -- the squares, pushed near the unit square
  choose ρ hρ hρid hρU using fun c => exists_square_clamp
    (U.isOpen.preimage (T.smooth_coupon c).continuous) fun p hp => h (T.coupon_mem_image c hp)
  set sq : Fin T.numCoupons → ℝ × ℝ → U := fun c => r ∘ T.coupon c ∘ ρ c
  have hsq : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (sq c) := fun c =>
    hrs.comp_contMDiff ((T.smooth_coupon c).comp (hρ c).contMDiff) (hρU c)
  have hsqval : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ι (sq c p) = T.coupon c p := fun c p hp =>
    (hback _ (hρU c p)).trans (congrArg (T.coupon c) (hρid c p hp).self_of_nhds)
  have hsqd : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ w,
      differential I I ι (sq c p) (differential 𝓘(ℝ, ℝ × ℝ) I (sq c) p w) =
        differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c) p w := fun c p hp w => by
    have he : ι ∘ sq c =ᶠ[𝓝 p] T.coupon c := by
      filter_upwards [hρid c p hp] with q hq
      exact (hback _ (hρU c q)).trans (congrArg (T.coupon c) hq)
    have hc := mfderiv_comp p (contMDiff_subtype_val.mdifferentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) _) ((hsq c).mdifferentiableAt (by simp))
    have hw := DFunLike.congr_fun (hc.symm.trans he.mfderiv_eq) w
    exact hw
  -- the strands
  have hedgeU : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.edge i t).proj ∈ U := fun i t ht =>
    h (T.edge_mem_image i ht)
  have hloop : (fun i t => tangentMap I I ι (tangentMap I I r (T.loop i t))) = T.loop :=
    funext fun i => funext fun t => hmap _ (h (T.loop_mem_image i t))
  have hedge : ∀ i, ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t => tangentMap I I r (T.edge i t))
      (Icc 0 1) := fun i => hon.comp (T.smooth_edge i) (hedgeU i)
  have hedged : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      differential I I ι (r (T.edge i t).proj)
        (mfderivWithin 𝓘(ℝ) I (fun u => (tangentMap I I r (T.edge i u)).proj) (Icc 0 1) t
          (1 : ℝ)) =
        mfderivWithin 𝓘(ℝ) I (fun u => (T.edge i u).proj) (Icc 0 1) t (1 : ℝ) := by
    intro i t ht
    have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht)
    have hd : MDifferentiableWithinAt 𝓘(ℝ) I (fun u => (tangentMap I I r (T.edge i u)).proj)
        (Icc 0 1) t :=
      (((Bundle.contMDiff_proj (IB := I) (TangentSpace I : U → Type _)).comp_contMDiffOn
        (hedge i)) t ht).mdifferentiableWithinAt (by simp)
    have hc := mfderiv_comp_mfderivWithin t (contMDiff_subtype_val.mdifferentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) _) hd hu
    have he : mfderivWithin 𝓘(ℝ) I (ι ∘ fun u => (tangentMap I I r (T.edge i u)).proj) (Icc 0 1)
        t = mfderivWithin 𝓘(ℝ) I (fun u => (T.edge i u).proj) (Icc 0 1) t :=
      mfderivWithin_congr (fun u hu => hback _ (hedgeU i u hu)) (hback _ (hedgeU i t ht))
    exact DFunLike.congr_fun (hc.symm.trans he) (1 : ℝ)
  have hframe : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      differential I I ι (r (T.edge i t).proj) (tangentMap I I r (T.edge i t)).2 =
        (T.edge i t).2 := fun i t ht => by
    have := congr_arg_heq (fun p : TangentBundle I M => p.2) (hmap _ (hedgeU i t ht))
    exact eq_of_heq this
  refine ⟨{
    numLoops := T.numLoops
    numEdges := T.numEdges
    numCoupons := T.numCoupons
    numEnds := T.numEnds
    loop := fun i t => tangentMap I I r (T.loop i t)
    edge := fun i t => tangentMap I I r (T.edge i t)
    coupon := sq
    loopColour := T.loopColour
    edgeColour := T.edgeColour
    label := T.label
    endpoint := T.endpoint
    isFramedLinkBand := .of_map (fun i => hon.comp_contMDiff (T.isFramedLinkBand.smooth i)
        fun t => h (T.loop_mem_image i t))
      contMDiff_subtype_val Subtype.val_injective hι (by rw [hloop]; exact T.isFramedLinkBand)
    smooth_edge := hedge
    independent_edge := fun i t ht => by
      refine LinearIndependent.of_comp (differential I I ι (r (T.edge i t).proj)).toLinearMap ?_
      have he : (differential I I ι (r (T.edge i t).proj)).toLinearMap ∘
          ![(mfderivWithin 𝓘(ℝ) I (fun u => (tangentMap I I r (T.edge i u)).proj) (Icc 0 1) t
              (1 : ℝ) : E), (tangentMap I I r (T.edge i t)).2] =
          ![(mfderivWithin 𝓘(ℝ) I (fun u => (T.edge i u).proj) (Icc 0 1) t (1 : ℝ) : E),
            (T.edge i t).2] := by
        funext j
        fin_cases j
        exacts [hedged i t ht, hframe i t ht]
      exact he.symm ▸ T.independent_edge i t ht
    smooth_coupon := hsq
    immersed_coupon := fun c p hp a b hab => T.immersed_coupon c p hp (by
      rw [← hsqd c p hp, ← hsqd c p hp, hab])
    injOn_edge := fun p hp q hq e => T.injOn_edge hp hq
      ((hback _ (hedgeU _ _ hp)).symm.trans ((congrArg ι e).trans (hback _ (hedgeU _ _ hq))))
    injOn_coupon := fun p hp q hq e => T.injOn_coupon hp hq
      ((hsqval _ _ hp).symm.trans ((congrArg ι e).trans (hsqval _ _ hq)))
    loop_ne_edge := fun i j s t ht e => T.loop_ne_edge i j s t ht
      ((hback _ (h (T.loop_mem_image i s))).symm.trans
        ((congrArg ι e).trans (hback _ (hedgeU _ _ ht))))
    loop_notMem_coupon := fun i s c ⟨p, hp, e⟩ => T.loop_notMem_coupon i s c ⟨p, hp,
      (hsqval _ _ hp).symm.trans ((congrArg ι e).trans (hback _ (h (T.loop_mem_image i s))))⟩
    edge_notMem_coupon := fun i t ht c ⟨p, hp, e⟩ => T.edge_notMem_coupon i t ht c ⟨p, hp,
      (hsqval _ _ hp).symm.trans
        ((congrArg ι e).trans (hback _ (hedgeU i t (Ioo_subset_Icc_self ht))))⟩
    end_notMem_coupon := fun i b e he c ⟨p, hp, e'⟩ => T.end_notMem_coupon i b e he c ⟨p, hp,
      (hsqval _ _ hp).symm.trans ((congrArg ι e').trans
        (hback _ (hedgeU i _ (by fin_cases b <;> simp))))⟩
    attached := fun i b c p hp => by
      obtain ⟨hκ, hdir, hat, a, e, hsgn, hae, hv, hfr⟩ := T.attached i b c p hp
      have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
      have hq : (T.label c).portPoint p ∈ Icc (0 : ℝ × ℝ) 1 := by
        have hle : ∀ {n : ℕ} (j : Fin n), ((j : ℕ) + 1 : ℝ) / (n + 1) ≤ 1 := fun {n} j =>
          (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_le_succ j.2.le)
        rcases p with j | j <;> simp only [CouponLabel.portPoint, Sum.elim_inl, Sum.elim_inr] <;>
          exact ⟨⟨by positivity, by simp⟩, ⟨hle j, by simp⟩⟩
      have hpt : (tangentMap I I r (T.edge i ((b : ℕ) : ℝ))).proj =
          sq c ((T.label c).portPoint p) := Subtype.val_injective
        ((hback _ (hedgeU i _ hb)).trans (hat.trans (hsqval c _ hq).symm))
      have hd := hι (r (T.edge i ((b : ℕ) : ℝ)).proj)
      refine ⟨hκ, hdir, hpt, a, e, hsgn, hae, hd ?_, hd ?_⟩
      · refine (hedged i _ hb).trans (hv.trans ?_)
        rw [← hsqd c _ hq, ← hpt]
        exact (map_smul _ _ _).symm
      · refine (hframe i _ hb).trans (hfr.trans ?_)
        rw [← hsqd c _ hq, ← hpt]
        exact (map_smul _ _ _).symm },
    rfl, Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => congrFun (congrFun hloop i) t, fun i t ht => hmap _ (hedgeU i t ht),
    fun c p hp => hsqval c p hp⟩

/-- A closed ribbon graph inside an open subset has the pieces of the image of a closed graph of
that open submanifold. -/
theorem ClosedEmbeddedRibbonGraph.exists_map_val (U : TopologicalSpace.Opens M)
    (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (h : T.1.image ⊆ U) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I U,
      (T'.map contMDiff_subtype_val Subtype.val_injective
        (injective_mfderiv_opens_val_of_isManifold U)).1.HasPieces T.1 T.1.loop T.1.edge
          T.1.coupon := by
  obtain ⟨T', hn, hT'⟩ := T.1.exists_map_val U h
  exact ⟨⟨T', hn.trans T.2⟩, hT'⟩

end Canon

end
