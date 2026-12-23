import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Splice
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Turning
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Window

/-!
# Placing windows for given numbers of turns

A tangle with immersed shadow and transversal, finitely many double points has the vertically
framed tangle along the same curves. For given numbers of turns of its components there are
windows on it, away from the double points, in each of which a transverse field is the first
coordinate direction up to a sign, the signs adding up to the numbers on each component. One turn
in each window is then one angle with these numbers of turns.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

open LineKink (Space axis framed windowCoord oneTurn turned)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

namespace Tangle

/-- The vertical framing of length `δ` along the curves of a tangle. -/
def vertStrands (T : Tangle F) (δ : ℝ) : Strands F T.numLoops T.numArcs := fun k t =>
  vertPoint (T.compPath k t).proj.1 (T.compPath k t).height δ

/-- The vertical framing along an immersed shadow is a tangle. -/
theorem HasImmersedShadow.isTangle_vertStrands (hT : T.HasImmersedShadow) {δ : ℝ} (hδ : 0 < δ) :
    IsTangle (T.vertStrands δ) := by
  refine T.isTangle_strands.of_band (fun k t ht => ?_) (fun i t => ?_)
    (fun k k' t ht t' ht' e => T.isTangle_strands.sameTime_of_proj_eq ht ht' e)
    (fun k t ht => T.isTangle_strands.height_mem ht) (fun k t ht => ?_)
    (fun i b => Filter.EventuallyEq.rfl) fun i b => ⟨δ, hδ, rfl⟩
  · have hc := T.contMDiffOn_compCurve k t ht
    refine ⟨contMDiffWithinAt_vertPoint (contMDiff_fst.contMDiffAt.comp_contMDiffWithinAt t hc)
      (contMDiff_snd.contMDiffAt.comp_contMDiffWithinAt t hc) contMDiffWithinAt_const, _,
      (hc.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt, ?_⟩
    show LinearIndependent ℝ ![T.compVelocity k t, ((0 : EuclideanSpace ℝ (Fin 2)), δ)]
    refine LinearIndependent.pair_iff.2 fun a b e => ?_
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp [hT.compVelocity_fst_ne_zero ht] at e1
    simp [e1, hδ.ne'] at e2
    exact ⟨e1, e2⟩
  · have hp : T.compPath (.inl i) (t + 1) = T.compPath (.inl i) t :=
      T.isTangleBand.loops.periodic i t
    simp [vertStrands, hp]
  · rcases k with i | i
    exacts [T.isTangleBand.loop_interior i t, T.isTangleBand.arc_interior i t ht]

/-- The vertically framed tangle along the curves of a tangle with immersed shadow. -/
abbrev HasImmersedShadow.verticalized (hT : T.HasImmersedShadow) {δ : ℝ} (hδ : 0 < δ) : Tangle F :=
  ⟨T.numLoops, T.numArcs, fun i => T.vertStrands δ (.inl i), fun i => T.vertStrands δ (.inr i),
    hT.isTangle_vertStrands hδ⟩

/-- The strands of the vertically framed tangle. -/
lemma HasImmersedShadow.compPath_verticalized (hT : T.HasImmersedShadow) {δ : ℝ} (hδ : 0 < δ)
    (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    (hT.verticalized hδ).compPath k = T.vertStrands δ k := by
  cases k <;> rfl

/-- The vertically framed tangle has vertical framing. -/
lemma HasImmersedShadow.isVertical_verticalized (hT : T.HasImmersedShadow) {δ : ℝ} (hδ : 0 < δ) :
    (hT.verticalized hδ).IsVertical :=
  ⟨fun _ _ => ⟨δ, hδ, rfl⟩, fun _ _ _ => ⟨δ, hδ, rfl⟩⟩

/-- The vertically framed tangle has the same points. -/
lemma HasImmersedShadow.image_verticalized (hT : T.HasImmersedShadow) {δ : ℝ} (hδ : 0 < δ) :
    (hT.verticalized hδ).image = T.image := by
  ext y
  rw [mem_image_iff_componentImage, mem_image_iff_componentImage]
  constructor <;> rintro ⟨i | i, h⟩
  exacts [⟨.inl i, h⟩, ⟨.inr i, h⟩, ⟨.inl i, h⟩, ⟨.inr i, h⟩]

/-- Transversality at a point depends only on the points of a tangle. -/
lemma IsTransverseAt.of_image_eq {T' : Tangle F} {x : F} (h : T.IsTransverseAt x)
    (e : T'.image = T.image) : T'.IsTransverseAt x := by
  refine ⟨h.interior, by rw [e]; exact h.noTriple, fun y hy z hz hne ey ez => ?_⟩
  obtain ⟨c, d, hc, hd, hi⟩ := h.independent y (e ▸ hy) z (e ▸ hz) hne ey ez
  exact ⟨c, d, ⟨hc.smooth, hc.zero, hc.eventually_mem.mono fun u hu => e.symm ▸ hu⟩,
    ⟨hd.smooth, hd.zero, hd.eventually_mem.mono fun u hu => e.symm ▸ hu⟩, hi⟩

/-- The vertically framed tangle is regular if the double points are finitely many and
transversal. -/
lemma HasImmersedShadow.isRegular_verticalized (hT : T.HasImmersedShadow)
    (hfin : T.shadowCrossings.Finite) (htr : ∀ x ∈ T.shadowCrossings, T.IsTransverseAt x)
    {δ : ℝ} (hδ : 0 < δ) : (hT.verticalized hδ).IsRegular := by
  have e : (hT.verticalized hδ).shadowCrossings = T.shadowCrossings := by
    simp only [shadowCrossings, hT.image_verticalized hδ]
  exact ⟨hT.isVertical_verticalized hδ, e ▸ hfin, fun x hx =>
    (htr x (e ▸ hx)).of_image_eq (hT.image_verticalized hδ)⟩

/-- Each component is over a crossing at finitely many times of `Ioo 0 1`. -/
lemma finite_crossingTimes (hfin : T.shadowCrossings.Finite)
    (htr : ∀ x ∈ T.shadowCrossings, T.IsTransverseAt x) (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    {t | t ∈ Ioo (0 : ℝ) 1 ∧ (T.compPath k t).proj.1 ∈ T.shadowCrossings}.Finite := by
  have hfib : ∀ x ∈ T.shadowCrossings, {y | y ∈ T.image ∧ y.1 = x}.Finite := fun x hx => by
    obtain ⟨y, hy, z, hz, hne, ey, ez⟩ := id hx
    refine ((finite_singleton z).insert y).subset fun w hw => ?_
    rcases (htr x hx).noTriple w hw.1 y hy z hz hw.2 ey ez with e | e | e
    exacts [.inl e, .inr e, absurd e hne]
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, t ∈ times k := fun t ht => by
    rcases k with i | i
    exacts [trivial, Ioo_subset_Icc_self ht]
  refine Finite.of_finite_image (f := fun t => (T.compPath k t).proj)
    ((hfin.biUnion hfib).subset ?_) fun t ht t' ht' e => ?_
  · rintro _ ⟨t, ⟨ht, hx⟩, rfl⟩
    refine mem_biUnion hx ⟨mem_image_iff_componentImage.2 ⟨k, ?_⟩, rfl⟩
    rcases k with i | i
    exacts [mem_range_self t, mem_image_of_mem _ (hmem t ht)]
  · obtain ⟨-, m, hm, -⟩ :=
      T.isTangle_strands.sameTime_of_proj_eq (hmem t ht.1) (hmem t' ht'.1) e
    have h1 : (((-1) : ℤ) : ℝ) < m := by push_cast; linarith [ht.1.2, ht'.1.1]
    have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.1.1, ht'.1.2]
    obtain rfl : m = 0 := by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega
    simpa using hm.symm

variable [T2Space F] {ν : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- For numbers of turns of the components there is a system of windows on the vertically framed
tangle with signs that add up to them, the field times the sign being, up to scale, the first
coordinate vector along each window. The windows avoid a given closed set that meets only
components without turns. -/
theorem HasImmersedShadow.exists_windows (hT : T.HasImmersedShadow)
    (hfin : T.shadowCrossings.Finite) (htr : ∀ x ∈ T.shadowCrossings, T.IsTransverseAt x)
    (hν : ∀ k, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨(T.compPath k t).proj, (ν k t, (0 : ℝ))⟩ : FramedPoint F)) (times k))
    (hli : ∀ k, ∀ t ∈ times k, LinearIndependent ℝ ![(T.compVelocity k t).1, ν k t])
    (n : Fin T.numLoops ⊕ Fin T.numArcs → ℤ) {V : Set F} (hV : IsClosed V)
    (hnV : ∀ k, ∀ t ∈ times k, (T.compPath k t).proj.1 ∈ V → n k = 0) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (comp : Fin N → Fin T.numLoops ⊕ Fin T.numArcs) (s : Fin N → ℤ)
      (time : Fin N → ℝ) (χ : Fin N → EuclideanSpace ℝ (Fin 2) → F) (h : Fin N → ℝ → ℝ),
      IsWindowSystem (hT.verticalized hδ) comp time χ h δ ∧ (∀ a, s a = 1 ∨ s a = -1) ∧
      (∀ k, ∑ a ∈ Finset.univ.filter (comp · = k), s a = n k) ∧
      (∀ a, Disjoint (range (χ a)) V) ∧
      ∀ a, ∀ u : ℝ, |u| ≤ 1 → mfderiv (𝓡 2) (𝓡∂ 2) (χ a) !₂[0, u]
        (EuclideanSpace.single 0 1) = (δ * s a) • ν (comp a) (time a + δ * u) := by
  classical
  have hinf : ∀ k, {t | t ∈ Ioo (0 : ℝ) 1 ∧
      (T.compPath k t).proj.1 ∉ T.shadowCrossings}.Infinite := fun k => by
    refine ((Ioo_infinite zero_lt_one).sdiff (finite_crossingTimes hfin htr k)).mono ?_
    exact fun t ht => ⟨ht.1, fun hx => ht.2 ⟨ht.1, hx⟩⟩
  let e := (Fintype.equivFin (Σ k, Fin (n k).natAbs)).symm
  let comp : Fin _ → Fin T.numLoops ⊕ Fin T.numArcs := fun a => (e a).1
  let g : (Σ k, Fin (n k).natAbs) → ℝ := fun p => (hinf p.1).natEmbedding _ p.2
  let time : Fin _ → ℝ := fun a => g (e a)
  have hg : ∀ p q, p.1 = q.1 → g p = g q → p = q := by
    rintro ⟨k, i⟩ ⟨k', j⟩ (rfl : k = k') hgg
    exact Sigma.ext rfl (heq_of_eq (Fin.ext
      (((hinf k).natEmbedding _).injective (Subtype.ext hgg))))
  have htime : ∀ a, time a ∈ Ioo (0 : ℝ) 1 ∧
      (T.compPath (comp a) (time a)).proj.1 ∉ T.shadowCrossings :=
    fun a => ((hinf (comp a)).natEmbedding _ (e a).2).2
  have hmem : ∀ a, time a ∈ times (comp a) := fun a => by
    rcases comp a with i | i
    exacts [trivial, Ioo_subset_Icc_self (htime a).1]
  let s : Fin _ → ℤ := fun a => Int.sign (n (comp a))
  have hn0 : ∀ a, n (comp a) ≠ 0 := fun a h0 => by
    have := (e a).2.isLt
    simp [comp] at h0
    omega
  have hs : ∀ a, s a = 1 ∨ s a = -1 := fun a => by
    rcases lt_or_gt_of_ne (hn0 a) with h | h
    exacts [.inr (Int.sign_eq_neg_one_of_neg h), .inl (Int.sign_eq_one_of_pos h)]
  let pt : Fin _ → F := fun a => (T.compPath (comp a) (time a)).proj.1
  have hpt : Injective pt := fun a b hab => by
    have himg : ∀ a, (T.compPath (comp a) (time a)).proj ∈ T.image := fun a => by
      refine mem_image_iff_componentImage.2 ⟨comp a, ?_⟩
      have := hmem a
      revert this
      generalize comp a = k
      intro ht
      rcases k with i | i
      exacts [mem_range_self _, mem_image_of_mem _ ht]
    have he : (T.compPath (comp a) (time a)).proj = (T.compPath (comp b) (time b)).proj := by
      by_contra hne
      exact (htime a).2 ⟨_, himg a, _, himg b, hne, rfl, hab.symm⟩
    obtain ⟨hk, m, hm, -⟩ := T.isTangle_strands.sameTime_of_proj_eq (hmem a) (hmem b) he
    have h1 : (((-1) : ℤ) : ℝ) < m := by push_cast; linarith [(htime a).1.2, (htime b).1.1]
    have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [(htime a).1.1, (htime b).1.2]
    obtain rfl : m = 0 := by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega
    exact e.injective (hg _ _ hk (by simpa using hm.symm))
  obtain ⟨U, hU, hUd⟩ := (Set.finite_range pt).t2_separation
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a, time a ∈ Ioo δ (1 - δ) ∧
      (∀ x : ℝ, |x| < 3 → time a + δ * x ∈ Ioo (0 : ℝ) 1 ∧
        (T.compPath (comp a) (time a + δ * x)).height ∈ Ioo δ (1 - δ)) ∧
      ∃ χ, IsPlaneChartMap χ ∧ range χ ⊆ U (pt a) ∩ Vᶜ ∧
        (∀ u : ℝ, |u| ≤ 1 → χ !₂[0, u] = (T.compPath (comp a) (time a + δ * u)).proj.1 ∧
          mfderiv (𝓡 2) (𝓡∂ 2) χ !₂[0, u] (EuclideanSpace.single 0 1) =
            (δ * s a) • ν (comp a) (time a + δ * u)) ∧
        ∀ k', ∀ t ∈ times k', (T.compPath k' t).proj.1 ∈ χ '' (planePoint '' modelBox) →
          k' = comp a ∧ ∃ m : ℤ, |t - time a - m| < δ := by
    refine eventually_all.2 fun a => ?_
    obtain ⟨ha0, ha1⟩ := (htime a).1
    have hnear : ∀ᶠ u in 𝓝 (time a), u ∈ Ioo (0 : ℝ) 1 ∧
        (T.compPath (comp a) u).height ∈ Ioo ((T.compPath (comp a) (time a)).height / 2)
          (((T.compPath (comp a) (time a)).height + 1) / 2) := by
      have h0 := T.isTangle_strands.height_mem (hmem a)
      change (T.compPath (comp a) (time a)).height ∈ _ at h0
      have hc : ContinuousAt (fun u => (T.compPath (comp a) u).height) (time a) := by
        refine (continuous_snd.comp_continuousOn
          (T.contMDiffOn_compCurve (comp a)).continuousOn).continuousAt ?_
        rcases comp a with i | i
        exacts [univ_mem, Icc_mem_nhds ha0 ha1]
      exact Filter.Eventually.and (Ioo_mem_nhds ha0 ha1) (hc.preimage_mem_nhds
        (Ioo_mem_nhds (by linarith [h0.1]) (by linarith [h0.2])))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    have h0 := T.isTangle_strands.height_mem (hmem a)
    change (T.compPath (comp a) (time a)).height ∈ _ at h0
    have hσ : (s a : ℝ) ≠ 0 := by rcases hs a with h | h <;> simp [h]
    filter_upwards [exists_windowChart hν hli (htime a).1 (htime a).2
      (((hU (pt a)).2.inter hV.isOpen_compl).mem_nhds
        ⟨(hU (pt a)).1, fun h => hn0 a (hnV _ _ (hmem a) h)⟩) hσ,
      Ioo_mem_nhdsGT (show (0 : ℝ) < min (min (1 / 4) (η / 3)) (min (min (time a) (1 - time a))
        (min ((T.compPath (comp a) (time a)).height / 2)
          ((1 - (T.compPath (comp a) (time a)).height) / 2))) by
        refine lt_min (lt_min (by norm_num) (by linarith))
          (lt_min (lt_min ha0 (by linarith)) (lt_min ?_ ?_)) <;> linarith [h0.1, h0.2])]
      with δ hχ hδ
    obtain ⟨hδ0, hδ'⟩ := hδ
    simp only [lt_min_iff] at hδ'
    obtain ⟨⟨d1, d2⟩, ⟨d3, d4⟩, d5, d6⟩ := hδ'
    refine ⟨⟨d3, by linarith⟩, fun x hx => ?_, hχ⟩
    have hd : dist (time a + δ * x) (time a) < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ0]
      nlinarith [abs_nonneg x]
    obtain ⟨hu, hh⟩ := hball hd
    exact ⟨hu, by linarith [hh.1], by linarith [hh.2]⟩
  obtain ⟨δ, ⟨hδ, hlt⟩, hall⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) hev).exists
  choose htm hx χ hχ hrange haxis honly using hall
  have hx1 : ∀ x, |Torus.squash x| < 3 := Torus.squash_abs_lt
  let h : Fin _ → ℝ → ℝ := fun a x =>
    (T.compPath (comp a) (time a + δ * Torus.squash x)).height
  refine ⟨δ, hδ, _, comp, s, time, χ, h,
    ⟨hδ, hlt, htm, hχ, fun a => ?_, fun a p hp => ?_, fun a u hu => ?_, fun a k t ht hk => ?_,
      fun a b hab => ?_⟩, hs, fun k => ?_,
    fun a => disjoint_left.2 fun x hx => (hrange a hx).2,
    fun a u hu => (haxis a u hu).2⟩
  · have hcurve : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (h a) := by
      refine (contMDiff_snd.comp_contMDiffOn (T.contMDiffOn_compCurve (comp a))).comp_contMDiff
        (contDiff_const.add (contDiff_const.mul Torus.contDiff_squash)).contMDiff fun x => ?_
      have := (hx a _ (hx1 x)).1
      rcases comp a with i | i
      exacts [trivial, Ioo_subset_Icc_self this]
    exact hcurve.contDiff
  · have h1 : |p 1| < 1 := hp 1
    obtain ⟨h2, h3⟩ := abs_lt.1 (hp 2)
    obtain ⟨h4, h5⟩ := (hx a (p 1) (by linarith)).2
    show h a (p 1) + δ * p 2 ∈ Ioo (0 : ℝ) 1
    simp only [h, Torus.squash_eq_self h1.le]
    constructor <;> nlinarith
  · rw [hT.compPath_verticalized hδ, vertStrands, (haxis a u hu).1]
    simp only [h, Torus.squash_eq_self hu]
  · rw [hT.compPath_verticalized hδ] at hk
    exact honly a k t ht hk
  · refine (hUd (mem_range_self a) (mem_range_self b) fun e => hab (hpt e)).mono ?_ ?_ <;>
      exact (image_subset_range _ _).trans ((hrange _).trans inter_subset_left)
  · have hcard : (Finset.univ.filter (comp · = k)).card = (n k).natAbs := by
      rw [← Fintype.card_subtype, ← Fintype.card_fin (n k).natAbs]
      exact Fintype.card_congr ((e.subtypeEquiv fun a => Iff.rfl).trans
        (Equiv.sigmaSubtype k))
    rw [Finset.sum_congr rfl fun a ha => show s a = Int.sign (n k) by
      simp only [s, (Finset.mem_filter.1 ha).2], Finset.sum_const, hcard, nsmul_eq_mul,
      mul_comm, Int.sign_mul_natAbs]

end Tangle

variable {N : ℕ} {comp : Fin N → Fin T.numLoops ⊕ Fin T.numArcs} {s : Fin N → ℤ}
  {time : Fin N → ℝ} {δ : ℝ}

/-- The angle that makes a signed turn in each window of a component. -/
def windowAngle (comp : Fin N → Fin T.numLoops ⊕ Fin T.numArcs) (s : Fin N → ℤ) (time : Fin N → ℝ)
    (δ : ℝ) (k : Fin T.numLoops ⊕ Fin T.numArcs) (t : ℝ) : ℝ :=
  ∑ a ∈ Finset.univ.filter (comp · = k), (s a : ℝ) * turnAngle (time a) δ t

/-- The window angle makes the numbers of turns. -/
lemma isAngle_windowAngle (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    IsAngle (windowAngle comp s time δ k) (∑ a ∈ Finset.univ.filter (comp · = k), s a) := by
  refine ⟨ContDiff.sum fun a _ => contDiff_const.mul (isAngle_turnAngle hδ hδ4).1, fun t => ?_⟩
  simp only [windowAngle, (isAngle_turnAngle hδ hδ4).2 t, mul_add, Finset.sum_add_distrib]
  push_cast
  rw [Finset.sum_mul]
  simp

/-- Where every window of a component is far, the window angle is a multiple of `2π`. -/
lemma exists_windowAngle_eq {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (S : Finset (Fin N)) (hS : ∀ a ∈ S, comp a = k → 1 / 2 ≤ |windowCoord (time a) δ t|) :
    ∃ j : ℤ, ∑ a ∈ S.filter (comp · = k), (s a : ℝ) * turnAngle (time a) δ t = j * (2 * π) := by
  choose! j hj using fun a (ha : a ∈ S.filter (comp · = k)) => exists_turnAngle_eq
    (hS a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2)
  refine ⟨∑ a ∈ S.filter (comp · = k), s a * j a, ?_⟩
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha => by rw [hj a ha]; ring

variable {χ : Fin N → EuclideanSpace ℝ (Fin 2) → F} {h : Fin N → ℝ → ℝ}
  {ν : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- One turn in each window is the turn by the window angle. -/
theorem splicedStrand_turned_eq (hT : T.HasImmersedShadow) (hδ : 0 < δ)
    (W : IsWindowSystem (hT.verticalized hδ) comp time χ h δ) (hs : ∀ a, s a = 1 ∨ s a = -1)
    (hχ : ∀ a, ∀ u : ℝ, |u| ≤ 1 → mfderiv (𝓡 2) (𝓡∂ 2) (χ a) !₂[0, u]
      (EuclideanSpace.single 0 1) = (δ * s a) • ν (comp a) (time a + δ * u))
    (hper : ∀ i t, ν (.inl i) (t + 1) = ν (.inl i) t) {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ times k) :
    splicedStrand (hT.verticalized hδ) comp time χ h δ turned k (0, t) =
      turnPoint (T.compPath k t).proj (ν k t) δ (windowAngle comp s time δ k t) := by
  classical
  have hstrand : ∀ k, (hT.verticalized hδ).strands k = T.vertStrands δ k := fun k => by
    cases k <;> rfl
  by_cases hw : ∃ a, comp a = k ∧ |windowCoord (time a) δ t| < 1
  · obtain ⟨a, rfl, ha⟩ := hw
    set u := windowCoord (time a) δ t with hu
    obtain ⟨m, hm⟩ := (abs_windowCoord_lt_one_iff W.pos W.lt_half).1 ha
    have hum : time a + δ * u = t - m := by
      rw [hu, windowCoord_eq_of_abs_lt W.lt_half hm, mul_div_cancel₀ _ W.pos.ne']
      ring
    have hνu : ν (comp a) (time a + δ * u) = ν (comp a) t := by
      rw [hum]
      rcases hc : comp a with i | i
      · simpa using (show Function.Periodic (ν (.inl i)) 1 from hper i).sub_int_mul_eq (x := t) m
      · rw [W.eq_zero_of_near (hc ▸ ht) hm]; simp
    have hax := W.strands_eq_axis ht ha
    rw [hstrand] at hax
    rw [W.splicedStrand_of_window ht ha]
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · exact (congrArg Bundle.TotalSpace.proj hax).symm
    · obtain ⟨j, hj⟩ := exists_windowAngle_eq (comp := comp) (s := s) (time := time) (δ := δ)
        (k := comp a) (t := t)
        ((Finset.univ : Finset (Fin N)).erase a) fun b hb hbk => by
          by_contra hlt
          exact (Finset.mem_erase.1 hb).1
            (W.window_unique (t := t) ht hbk (by linarith [not_le.1 hlt]) rfl ha)
      have he : (Finset.univ.filter (comp · = comp a)).erase a =
          (Finset.univ.erase a).filter (comp · = comp a) := by
        ext b; simp
      have hang : windowAngle comp s time δ (comp a) t =
          (s a : ℝ) * oneTurn u + (j + s a * round (t - time a) : ℤ) * (2 * π) := by
        rw [windowAngle, ← Finset.add_sum_erase (a := a) _ _ (by simp), he, hj, turnAngle]
        push_cast
        ring
      refine (mfderiv_windowMap_apply (W.chart a) (W.smooth a) _ _).trans ?_
      have h2 : planePoint (LineKink.twistFrame (oneTurn u)) =
          Real.sin (oneTurn u) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [planePoint, LineKink.twistFrame]
      simp only [turned, LineKink.retwist, Real.smoothTransition.zero, sub_zero, one_mul,
        zero_mul, add_zero, ← hu, h2]
      show _ = ((δ * Real.sin _) • ν (comp a) t, δ * Real.cos _)
      rw [hang, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      refine Prod.ext ?_ ?_
      · refine ((mfderiv (𝓡 2) (𝓡∂ 2) (χ a) !₂[0, u]).map_smul _ _).trans ?_
        rw [hχ a u ha.le, hνu]
        show Real.sin (oneTurn u) • (show EuclideanSpace ℝ (Fin 2) from (δ * s a) • ν (comp a) t) =
          (δ * Real.sin ((s a : ℝ) * oneTurn u)) • ν (comp a) t
        rw [smul_smul]
        congr 1
        rcases hs a with h | h <;> simp [h, mul_comm]
      · rcases hs a with h | h <;> simp [LineKink.twistFrame, h]
  · obtain ⟨j, hj⟩ := exists_windowAngle_eq (comp := comp) (s := s) (time := time) (δ := δ)
      (k := k) (t := t)
      (Finset.univ : Finset (Fin N)) fun a _ ha => by
        linarith [not_lt.1 fun h' => hw ⟨a, ha, h'⟩]
    rw [show splicedStrand (hT.verticalized hδ) comp time χ h δ turned k (0, t) =
      (hT.verticalized hδ).strands k t from dif_neg hw, hstrand]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show ((0 : EuclideanSpace ℝ (Fin 2)), δ) =
      ((δ * Real.sin (windowAngle comp s time δ k t)) • ν k t,
        δ * Real.cos (windowAngle comp s time δ k t))
    rw [windowAngle, hj, show (j : ℝ) * (2 * π) = 0 + j * (2 * π) by ring,
      Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    simp

end Canon.Skein

end
