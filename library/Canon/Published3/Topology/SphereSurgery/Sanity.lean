import Canon.Lemmas.Links3.Topology.SphereSurgery
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold.Surgery.TwoLines
import Canon.Manifold.Surgery
import Canon.Published3.Topology.SphereSurgery
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Tests for surgery along 2-spheres
-/

namespace Published3.SphereSurgerySanity

open Metric Set Topology Manifold
open scoped ContDiff

/-- Example: surgery on the cylinder `S² × ℝ` along the sphere `S² × {0}` gives two copies of
`ℝ³`, here the product of `ℝ³` with the 0-sphere `{1, -1}`. The half `S² × [1, ∞)` of the
cylinder is the part of the first copy outside the unit ball. -/
theorem isSphereSurgery_cylinder :
    IsSphereSurgery {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ | p.2 = 0}
      (EuclideanSpace ℝ (Fin 3) × sphere (0 : ℝ) 1) := by
  have hcl : IsClosed (id '' {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ |
      p.2 ∈ Icc (-1 : ℝ) 1}) := by
    rw [image_id]
    exact isClosed_Icc.preimage continuous_snd
  have hcut := isCutAlong_of_isOpenEmbedding IsOpenEmbedding.id hcl
  have hfr := frontier_compl_image IsOpenEmbedding.id hcl
  simp only [image_id] at hcut hfr
  set X := {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ | p.2 ∈ Ioo (-1 : ℝ) 1}ᶜ with hXdef
  have hX : ∀ p : X, 1 ≤ |p.1.2| := fun p => by
    by_contra! h
    exact p.2 (abs_lt.1 h)
  have hX0 : ∀ p : X, |p.1.2| ≠ 0 := fun p => (zero_lt_one.trans_le (hX p)).ne'
  have hnorm : ∀ p : X, ‖|p.1.2| • (p.1.1 : EuclideanSpace ℝ (Fin 3))‖ = |p.1.2| := fun p => by
    rw [norm_smul, Real.norm_eq_abs, abs_abs, norm_eq_of_mem_sphere, mul_one]
  let j : X → EuclideanSpace ℝ (Fin 3) × sphere (0 : ℝ) 1 := fun p =>
    (|p.1.2| • (p.1.1 : EuclideanSpace ℝ (Fin 3)),
      ⟨p.1.2 / |p.1.2|, by simp [div_self (hX0 p)]⟩)
  have hjc : Continuous j := by
    refine .prodMk (by fun_prop) (.subtype_mk (.div (by fun_prop) (by fun_prop) hX0) _)
  have hjinj : Function.Injective j := by
    intro p q h
    have h1 : |p.1.2| = |q.1.2| := by rw [← hnorm p, ← hnorm q]; exact congrArg (‖·.1‖) h
    have h2 : p.1.2 / |p.1.2| = q.1.2 / |q.1.2| := congrArg (fun z => (z.2 : ℝ)) h
    have h3 : |p.1.2| • (p.1.1 : EuclideanSpace ℝ (Fin 3)) = |q.1.2| • (q.1.1 : _) :=
      congrArg Prod.fst h
    rw [h1] at h2 h3
    exact Subtype.ext (Prod.ext (Subtype.ext (smul_right_injective _ (hX0 q) h3))
      (by simpa [div_left_inj' (hX0 q)] using h2))
  have hXcl : IsClosedEmbedding (Subtype.val : X → _) :=
    (isOpen_Ioo.preimage continuous_snd).isClosed_compl.isClosedEmbedding_subtypeVal
  have hjproper : IsProperMap j := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hjc, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
    have hcomp : IsCompact ((univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ
        closedBall (0 : ℝ) R) := isCompact_univ.prod (isCompact_closedBall _ _)
    refine (hXcl.isCompact_preimage hcomp).of_isClosed_subset (hK.isClosed.preimage hjc) ?_
    intro p hp
    refine ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩
    rw [Real.norm_eq_abs, ← hnorm p]
    exact hR _ ⟨j p, hp, rfl⟩
  let b : Fin 2 × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3) × sphere (0 : ℝ) 1 := fun p =>
    (p.2, ![⟨1, by simp⟩, ⟨-1, by simp⟩] p.1)
  have hbc : Continuous b := .prodMk (by fun_prop)
    ((continuous_of_discreteTopology (f := ![_, _])).comp continuous_fst)
  have hbinj : Function.Injective b := by
    rintro ⟨k, v⟩ ⟨l, w⟩ h
    obtain rfl : v = w := Subtype.ext (congrArg Prod.fst h)
    have h2 := congrArg (fun z => (z.2 : ℝ)) h
    fin_cases k <;> fin_cases l <;> first | rfl | (exfalso; simp [b] at h2; linarith)
  have hjr : ∀ z, z ∈ range j ↔ 1 ≤ ‖z.1‖ := by
    rintro ⟨v, u⟩
    constructor
    · rintro ⟨p, hp⟩
      rw [← hp, hnorm]
      exact hX p
    · intro hv
      have hv0 : ‖v‖ ≠ 0 := (zero_lt_one.trans_le hv).ne'
      have hu : |(u : ℝ)| = 1 := norm_eq_of_mem_sphere u
      have habs : |(u : ℝ) * ‖v‖| = ‖v‖ := by rw [abs_mul, hu, one_mul, abs_norm]
      refine ⟨⟨(⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0]⟩, u * ‖v‖), fun h => ?_⟩, ?_⟩
      · exact absurd (habs ▸ abs_lt.2 h) hv.not_gt
      · refine Prod.ext ?_ (Subtype.ext ?_)
        · change |(u : ℝ) * ‖v‖| • ‖v‖⁻¹ • v = v
          rw [habs, smul_inv_smul₀ hv0]
        · change (u : ℝ) * ‖v‖ / |(u : ℝ) * ‖v‖| = u
          rw [habs, mul_div_cancel_right₀ _ hv0]
  have hbr : ∀ z, z ∈ range b ↔ ‖z.1‖ ≤ 1 := by
    rintro ⟨v, u⟩
    constructor
    · rintro ⟨p, hp⟩
      rw [← hp]
      exact mem_closedBall_zero_iff.1 p.2.2
    · intro hv
      have hu : |(u : ℝ)| = 1 := norm_eq_of_mem_sphere u
      rcases (abs_eq zero_le_one).1 hu with hu | hu
      · exact ⟨(0, ⟨v, mem_closedBall_zero_iff.2 hv⟩), Prod.ext rfl (Subtype.ext hu.symm)⟩
      · exact ⟨(1, ⟨v, mem_closedBall_zero_iff.2 hv⟩), Prod.ext rfl (Subtype.ext hu.symm)⟩
  refine ⟨X, 2, j, b, hcut, .of_continuous_injective_isClosedMap hjc hjinj hjproper.isClosedMap,
    hbc.isClosedEmbedding hbinj, ?_, ?_, ?_⟩
  · exact eq_univ_of_forall fun z => (le_total 1 ‖z.1‖).imp (hjr z).2 (hbr z).2
  · ext z
    rw [mem_inter_iff, hjr, hbr]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, rfl⟩ := (hbr z).2 h2
      exact ⟨p, h2.antisymm h1, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hp : ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1).ge,
        (hp : ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1).le⟩
  · ext z
    rw [mem_inter_iff, hjr, hbr, hfr]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, rfl⟩ := (hjr z).2 h1
      exact ⟨p, (hnorm p).symm.trans (h2.antisymm h1), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have h := (hnorm p).trans hp
      exact ⟨h.ge, h.le⟩

/-- The smooth case: surgery on an oriented 3-manifold along a framed 2-sphere, as in the library's
`Manifold.FramedSphere.IsSurgery`, is surgery along the 2-sphere that is the core of the framed
sphere. -/
theorem isSphereSurgery_core {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
    (S : FramedSphere.Embedding o 2 1) (h : S.IsSurgery o') : IsSphereSurgery S.core N := by
  obtain ⟨i, B, ⟨g, hginj, hgsm, hgbij, hB, hgS⟩, hiloc, hiinj, -, hicore⟩ := h
  obtain ⟨F, hFsm, hFS, hFo⟩ := S.exists_extension'
  let l : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) := ((EuclideanSpace.equiv (Fin 1) ℝ).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm.toHomeomorph
  have hl : ∀ t, l t = t • EuclideanSpace.single 0 1 := fun t => by
    ext m
    simp [l, Subsingleton.elim m 0]
  have hub : ∀ {k : ℕ} (v : EuclideanSpace ℝ (Fin k)),
      ‖(Homeomorph.unitBall v : EuclideanSpace ℝ (Fin k))‖ < 1 := fun v =>
    mem_ball_zero_iff.1 (Homeomorph.unitBall v).2
  -- the bicollar of the core
  let a : (Unit × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 1) :=
    Prod.map Prod.snd fun t => Homeomorph.unitBall (l t)
  have ha : IsOpenEmbedding a := (Homeomorph.punitProd _).isOpenEmbedding.prodMap
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp (l.trans Homeomorph.unitBall).isOpenEmbedding)
  have hFa : ∀ p, F (a p) = S.toFun ((a p).1, ⟨(a p).2, mem_closedBall_zero_iff.2 (hub _).le⟩) :=
    fun p => hFS ((a p).1, ⟨(a p).2, mem_closedBall_zero_iff.2 (hub _).le⟩)
  have hC : IsOpenEmbedding (F ∘ a) := by
    refine .of_continuous_injective_isOpenMap (hFsm.continuous.comp ha.continuous)
      (fun p q hpq => ?_) (.of_nhds_le fun p => ?_)
    · have h := S.injective' ((hFa p).symm.trans (hpq.trans (hFa q)))
      have h' := Prod.ext_iff.1 h
      have h2 : (a p).2 = (a q).2 :=
        congrArg (fun z : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 => z.1) h'.2
      exact ha.injective (Prod.ext h'.1 h2)
    · have h := ((hFo ((a p).1,
        ⟨(a p).2, mem_closedBall_zero_iff.2 (hub _).le⟩)).isLocalDiffeomorphAt
        (BoundarylessManifold.isInteriorPoint' _) (.of_forall fun y => hFsm y)).map_nhds_eq'
      rw [← Filter.map_map, ha.map_nhds_eq]
      exact h.ge
  have hcl : IsClosed ((F ∘ a) '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
    have h : {p : (Unit × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} =
        univ ×ˢ Icc (-1) 1 := by
      ext
      simp
    rw [h]
    exact ((isCompact_univ.prod isCompact_Icc).image hC.continuous).isClosed
  -- the two balls of the handle
  let s : Bool → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun e =>
    cond e sphereZeroPos sphereZeroNeg
  have hs : ∀ e, (s e : EuclideanSpace ℝ (Fin 1)) =
      cond e (1 : ℝ) (-1) • EuclideanSpace.single 0 1 := by
    intro e
    ext m
    rw [Subsingleton.elim m 0]
    cases e <;> simp [s]
  have hsinj : Function.Injective s := fun e e' h => by
    have h' := congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 => z.1 0) h
    cases e <;> cases e' <;> first | rfl | (exfalso; simp [hs] at h'; linarith)
  have hssurj : Function.Surjective s := fun z => by
    rcases coe_sphere_zero_apply_eq_one_or z with h | h
    · exact ⟨true, sphere_zero_ext (by simp [hs, h])⟩
    · exact ⟨false, sphere_zero_ext (by simp [hs, h])⟩
  have : Finite (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := .of_surjective s hssurj
  let c : (Unit × Bool) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    Prod.swap ∘ Prod.map (s ∘ Prod.snd) fun x => Homeomorph.unitBall x
  have hc : IsOpenEmbedding c := by
    refine (Homeomorph.prodComm _ _).isOpenEmbedding.comp (.prodMap ?_
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding))
    exact (IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology hsinj
      fun _ _ => isOpen_discrete _).comp (Homeomorph.punitProd _).isOpenEmbedding
  have hcball : ∀ p, c p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ
      (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) := fun p =>
    ⟨(Homeomorph.unitBall p.2).2, mem_univ _⟩
  have hgc : IsOpenEmbedding (g ∘ c) := by
    have hopen : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ
      (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))) := isOpen_ball.prod isOpen_univ
    refine .of_continuous_injective_isOpenMap
      (hgsm.continuousOn.comp_continuous hc.continuous hcball) (fun p q hpq => ?_)
      (.of_nhds_le fun p => ?_)
    · exact hc.injective (hginj (prod_mono_left ball_subset_closedBall (hcball p))
        (prod_mono_left ball_subset_closedBall (hcball q)) hpq)
    · have h : IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 0)) (𝓡 3) ∞ g (c p) :=
        isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          (BoundarylessManifold.isInteriorPoint' _)
          (Filter.eventually_of_mem (hopen.mem_nhds (hcball p)) fun q hq =>
            hgsm.contMDiffAt (hopen.mem_nhds hq)) (hgbij _ (hcball p))
      rw [← Filter.map_map, hc.map_nhds_eq]
      exact h.map_nhds_eq'.ge
  have hcore : (F ∘ a) '' {p | p.2 = 0} = S.core := by
    have h0 : (Homeomorph.unitBall (l 0) : EuclideanSpace ℝ (Fin 1)) = 0 := by
      rw [hl, zero_smul, Homeomorph.coe_unitBall_apply_zero]
    have h1 : ∀ u, F (a (((), u), 0)) = S.toFun (u, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      fun u => by
        rw [show a (((), u), 0) = (u, 0) from Prod.ext rfl h0]
        exact hFS (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    ext y
    constructor
    · rintro ⟨⟨⟨-, u⟩, t⟩, (rfl : t = 0), rfl⟩
      exact ⟨u, (h1 u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(((), u), 0), rfl, h1 u⟩
  have hbelt : (g ∘ c) '' {p | p.2 = 0} = B := by
    rw [hB]
    ext y
    constructor
    · rintro ⟨⟨⟨-, e⟩, x⟩, (rfl : x = 0), rfl⟩
      exact ⟨c (((), e), 0), ⟨Homeomorph.coe_unitBall_apply_zero, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨x, v⟩, ⟨(rfl : x = 0), -⟩, rfl⟩
      obtain ⟨e, rfl⟩ := hssurj v
      exact ⟨(((), e), 0), rfl, congrArg g (Prod.ext Homeomorph.coe_unitBall_apply_zero rfl)⟩
  have hBo : IsOpen Bᶜ := by
    rw [hB]
    exact (((finite_singleton _).prod finite_univ).image g).isClosed.isOpen_compl
  rw [← hcore]
  refine isSphereSurgery_of_centres hC hcl (i := i) hgc ?_ ?_ ?_
  · rw [hbelt]
    refine .of_continuous_injective_isOpenMap
      (hiloc.contMDiffOn.continuousOn.domRestrict) (injOn_iff_injective.1 hiinj)
      (.of_nhds_le fun z => ?_)
    have h := (hiloc z).map_nhds_eq'
    rw [← hBo.isOpenEmbedding_subtypeVal.map_nhds_eq, Filter.map_map] at h
    exact h.ge
  · rw [hbelt, hcore, hicore]
  · rintro ⟨⟩ e u θ hθ
    have hsq : θ < √(1 + θ ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    have hρ : (√(1 + θ ^ 2))⁻¹ * θ ∈ Ioc (0 : ℝ) 1 := by
      have h0 : 0 < √(1 + θ ^ 2) := hθ.trans hsq
      exact ⟨by positivity, by rw [inv_mul_le_one₀ h0]; exact hsq.le⟩
    have hc1 : c (((), e), θ • (u : EuclideanSpace ℝ (Fin 3))) =
        (((√(1 + θ ^ 2))⁻¹ * θ) • (u : EuclideanSpace ℝ (Fin 3)), s e) := by
      refine Prod.ext ?_ rfl
      change (Homeomorph.unitBall (θ • u.1)).1 = _
      rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, norm_smul,
        norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs, smul_smul]
    have ha1 : a (((), u), cond e θ (-θ)) = (u, ((√(1 + θ ^ 2))⁻¹ * θ) •
        (s e : EuclideanSpace ℝ (Fin 1))) := by
      refine Prod.ext rfl ?_
      change (Homeomorph.unitBall (l (cond e θ (-θ)))).1 = _
      rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, hl, hs]
      cases e <;> simp [norm_smul, smul_smul]
    have hw : ((√(1 + θ ^ 2))⁻¹ * θ) • (s e : EuclideanSpace ℝ (Fin 1)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
        abs_of_pos hρ.1]
      exact hρ.2
    change i (g (c _)) = F (a _)
    rw [hc1, ha1]
    exact (hgS u (s e) ⟨_, hw⟩ _ hρ rfl).trans (hFS (u, ⟨_, hw⟩)).symm

/-- Cutting along the empty set leaves the whole space. -/
theorem isCutAlong_empty_iff {M : Type*} [TopologicalSpace M] {X : Set M} :
    Manifold3.IsCutAlong ∅ X ↔ X = univ := by
  constructor
  · rintro ⟨c, -, -, -, rfl⟩
    simp [Set.eq_empty_of_isEmpty]
  · rintro rfl
    refine ⟨fun p => p.1.2.elim, ⟨⟨⟨Subsingleton.elim _ _⟩, fun p => p.1.2.elim⟩, ?_⟩,
      fun x => x.2.elim, ?_, ?_⟩ <;> simp [range_eq_empty, Set.eq_empty_of_isEmpty]

/-- Nothing is changed away from the spheres: surgery along no spheres at all gives the spaces that
are homeomorphic to `M`. -/
theorem isSphereSurgery_empty_iff {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] :
    IsSphereSurgery (∅ : Set M) N ↔ Nonempty (M ≃ₜ N) := by
  constructor
  · rintro ⟨X, n, j, b, hX, hj, -, hcov, hb, hfr⟩
    obtain rfl := isCutAlong_empty_iff.1 hX
    have hempty : b '' {p | ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1} = ∅ := by
      rw [← hb, hfr, frontier_univ, preimage_empty, image_empty]
    have hn : IsEmpty (Fin n) := ⟨fun k => by
      obtain ⟨u, hu⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
        NormedSpace.sphere_nonempty.2 zero_le_one
      exact eq_empty_iff_forall_notMem.1 (image_eq_empty.1 hempty)
        (k, ⟨u, sphere_subset_closedBall hu⟩) (mem_sphere_zero_iff_norm.1 hu)⟩
    have hsurj : Function.Surjective j := range_eq_univ.1 (by simpa [range_eq_empty] using hcov)
    exact ⟨(Homeomorph.Set.univ M).symm.trans (hj.isEmbedding.toHomeomorphOfSurjective hsurj)⟩
  · rintro ⟨e⟩
    have he : IsClosedEmbedding fun x : (univ : Set M) => e x :=
      ((Homeomorph.Set.univ M).trans e).isClosedEmbedding
    refine ⟨univ, 0, fun x => e x, fun p => p.1.elim0, isCutAlong_empty_iff.2 rfl, he,
      ⟨⟨⟨Subsingleton.elim _ _⟩, fun p => p.1.elim0⟩, ?_⟩, ?_, ?_, ?_⟩
    · simp [range_eq_empty]
    · exact eq_univ_of_forall fun z => Or.inl ⟨⟨e.symm z, trivial⟩, e.apply_symm_apply z⟩
    · simp [range_eq_empty, Set.eq_empty_of_isEmpty]
    · simp [range_eq_empty]

/-- Non-example: no new components appear. -/
theorem not_isSphereSurgery_empty_bool : ¬ IsSphereSurgery (∅ : Set Unit) Bool := by
  rw [isSphereSurgery_empty_iff]
  rintro ⟨e⟩
  exact absurd (e.symm.injective (Subsingleton.elim (e.symm true) (e.symm false))) (by decide)

/-- Non-example: the subset has to consist of 2-spheres. A point of the line is no 2-sphere, and
there is no surgery along it, although the line can be cut at the point. -/
theorem not_isSphereSurgery_point (N : Type) [TopologicalSpace N] :
    ¬ IsSphereSurgery ({0} : Set ℝ) N := by
  rintro ⟨X, n, j, b, ⟨c, hc, -, hcl, rfl⟩, hj, hb, -, hsph, hfr⟩
  rw [hsph, frontier_compl_image hc hcl] at hfr
  -- the cut leaves two ends, at `y` and at `y'`
  have hends : ∀ p : ({0} : Set ℝ) × ℝ, |p.2| = 1 → p = (⟨0, rfl⟩, 1) ∨ p = (⟨0, rfl⟩, -1) := by
    rintro ⟨⟨x, rfl⟩, t⟩ ht
    exact ((abs_eq zero_le_one).1 ht).imp (fun h => by rw [← h]) fun h => by rw [← h]
  have h1 : c (⟨0, rfl⟩, 1) ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
    rintro ⟨p, hp, hpc⟩
    rw [hc.injective hpc] at hp
    exact lt_irrefl _ hp.2
  obtain ⟨⟨k, -⟩, -⟩ := hfr.superset ⟨⟨_, h1⟩, ⟨_, abs_one, rfl⟩, rfl⟩
  -- the boundary of a ball has at least three points
  let e : Fin 3 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun m =>
    ⟨EuclideanSpace.single m 1, by simp⟩
  have he : ∀ m, ∃ y : ((c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ : Set ℝ), ∃ s : Bool,
      (y : ℝ) = c (⟨0, rfl⟩, cond s 1 (-1)) ∧ j y = b (k, e m) := by
    intro m
    obtain ⟨y, ⟨p, hp, hpy⟩, hy⟩ := hfr.subset ⟨(k, e m), by simp [e], rfl⟩
    rcases hends p hp with rfl | rfl
    · exact ⟨y, true, hpy.symm, hy⟩
    · exact ⟨y, false, hpy.symm, hy⟩
  choose y s hys hyj using he
  obtain ⟨m, m', hne, hmm⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by simp)
  have hy : y m = y m' := Subtype.ext (by rw [hys, hys, hmm])
  have h2 := hb.injective ((hyj m).symm.trans ((congrArg j hy).trans (hyj m')))
  have h3 := congrArg (fun q => (q.2 : EuclideanSpace ℝ (Fin 3)) m) h2
  simp [e, hne] at h3

end Published3.SphereSurgerySanity
