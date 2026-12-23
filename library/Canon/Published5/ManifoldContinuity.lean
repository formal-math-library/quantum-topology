import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Published5.ManifoldSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous maps into the space of closed manifolds with a tangential structure

The tangent vectors of a closed submanifold vary continuously with the submanifold: those that a
compact set of vectors misses form an open set. It follows that a map from a space `P` into the
space of closed manifolds with an `E`-structure is continuous exactly when the underlying family
of manifolds is continuous and the bundle maps form one continuous map on the vertical tangent
bundle of the family.

## Main results

* `Published5.isOpen_setOf_tangentVectors_misses`: missing a compact set of tangent vectors is an
  open condition.
* `Published5.ManifoldSpace.continuous_iff`: the continuous maps into the space.
-/

open Bundle HigherBord Set Filter
open scoped ContDiff Topology

namespace Published5

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}

/-- The derivative of a map that vanishes on a submanifold near a point kills the tangent vectors
at that point. -/
theorem fderiv_apply_eq_zero_of_eqOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : Set V} (hM : IsSubmanifold d M) {x v : V} (hx : x ∈ M) (hv : v ∈ tangentSpace M x)
    {G : V → W} (hG : DifferentiableAt ℝ G x) (h0 : ∀ᶠ y : M in 𝓝 ⟨x, hx⟩, G y = 0) :
    fderiv ℝ G x v = 0 := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨c, F, -, hF⟩ := hM x hx
  rw [tangentSpace_eq_ker hF hx] at hv
  obtain ⟨γ, hγ, hγ0, hγM⟩ := hF.exists_curve hx (by simpa using hv)
  have hd : HasDerivAt (G ∘ γ) (fderiv ℝ G x v) 0 := by
    have hG' : HasFDerivAt G (fderiv ℝ G x) (γ 0) := hγ0 ▸ hG.hasFDerivAt
    exact hG'.comp_hasDerivAt 0 hγ
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (G ∘ γ) t = 0 := by
    rw [nhds_subtype_eq_comap, eventually_comap] at h0
    have hc : Tendsto γ (𝓝 0) (𝓝 x) := hγ0 ▸ hγ.continuousAt.tendsto
    filter_upwards [hc.eventually h0, hγM] with t ht htM
    exact ht ⟨γ t, htM⟩ rfl
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : W)).congr_of_eventuallyEq hev)

/-- The tangent vectors of a closed submanifold form a closed set. -/
theorem isClosed_tangentVectors (M : ClosedSubmanifold (univ : Set V) d) :
    IsClosed (tangentVectors M.1) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hcl : IsClosed M.1 := closure_subset_iff_isClosed.1 (by simpa using M.2.2.1)
  refine isClosed_iff_frequently.2 fun ⟨x, v⟩ hq => ?_
  have hx : x ∈ M.1 := isClosed_iff_frequently.1 hcl x
    ((continuous_fst.tendsto (x, v)).frequently (hq.mono fun _ h => h.1))
  obtain ⟨c, F, -, hF⟩ := M.2.2.2 x hx
  obtain ⟨hFs, -, U, hU, hxU, hMU⟩ := id hF
  refine ⟨hx, ?_⟩
  rw [tangentSpace_eq_ker hF hx, LinearMap.mem_ker]
  have hc : Continuous fun q : V × V => fderiv ℝ F q.1 q.2 :=
    (hFs.continuous_fderiv_apply (by simp))
  have hU' : ∀ᶠ q : V × V in 𝓝 (x, v), q.1 ∈ U :=
    (continuous_fst.tendsto (x, v)).eventually (hU.mem_nhds hxU)
  have hcl0 : IsClosed {q : V × V | fderiv ℝ F q.1 q.2 = 0} := isClosed_eq hc continuous_const
  refine isClosed_iff_frequently.1 hcl0 (x, v) ((hq.and_eventually hU').mono ?_)
  rintro ⟨y, w⟩ ⟨⟨hy, hw⟩, hyU⟩
  refine fderiv_apply_eq_zero_of_eqOn M.2.2.2 hy hw (hFs.differentiable (by simp) y) ?_
  have : ∀ᶠ z : M.1 in 𝓝 ⟨y, hy⟩, (z : V) ∈ U :=
    continuous_subtype_val.continuousAt.eventually (hU.mem_nhds hyU)
  filter_upwards [this] with z hz
  have hz' : (z : V) ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨z.2, hz⟩
  exact hz'.1

/-- A submanifold near `M` on a neighbourhood of a point has there only tangent vectors that come
from tangent vectors of `M` by the derivative of an embedding near the inclusion. -/
theorem exists_tangentVector_of_mem_basicNhd {M N : ClosedSubmanifold (univ : Set V) d}
    {K : Set V} {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hN : N ∈ M.basicNhd K k fun _ => ε) {y w : V}
    (hy : y ∈ interior K) (hyw : (y, w) ∈ tangentVectors N.1) :
    ∃ x u, (x, u) ∈ tangentVectors M.1 ∧ ‖y - x‖ ≤ ε ∧ ‖w - u‖ ≤ ε * ‖u‖ := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨j, ⟨hje, -, hji⟩, hjn, hNK⟩ := hN
  have hyN : y ∈ range j ∩ K := hNK ▸ ⟨hyw.1, interior_subset hy⟩
  obtain ⟨⟨x, rfl⟩, -⟩ := hyN
  obtain ⟨g, hg, hgj, hgb⟩ := hjn x
  have h0 : ‖g x‖ < ε := by simpa [norm_iteratedFDeriv_zero] using hgb 0 bot_le
  have h1 : ‖fderiv ℝ g (x : V)‖ < ε := by simpa [norm_iteratedFDeriv_one] using hgb 1 hk
  have hgd : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  -- the derivative of the embedding, on all vectors
  let A : V →L[ℝ] V := ContinuousLinearMap.id ℝ V + fderiv ℝ g (x : V)
  have hA : HasFDerivAt (fun z => z + g z) A x := (hasFDerivAt_id (x : V)).add hgd.hasFDerivAt
  have hxj : (x : V) + g x = j x := by rw [hgj.self_of_nhds, add_sub_cancel]
  -- it sends tangent vectors of `M` to tangent vectors of `N`
  have hmap : (tangentSpace M.1 (x : V)).map (A : V →ₗ[ℝ] V) ≤ tangentSpace N.1 (j x) := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨c, F, -, hF⟩ := N.2.2.2 _ hyw.1
    obtain ⟨hFs, -, U, hU, hxU, hNU⟩ := id hF
    rw [tangentSpace_eq_ker hF hyw.1, LinearMap.mem_ker]
    have hFd : HasFDerivAt F (fderiv ℝ F (j x)) ((x : V) + g x) :=
      hxj ▸ (hFs.differentiable (by simp) _).hasFDerivAt
    have hd : HasFDerivAt (fun z => F (z + g z)) ((fderiv ℝ F (j x)).comp A) x :=
      hFd.comp (f := fun z => z + g z) (x : V) hA
    have := fderiv_apply_eq_zero_of_eqOn M.2.2.2 x.2 hv hd.differentiableAt ?_
    · rwa [hd.fderiv] at this
    have hnear : ∀ᶠ z : M.1 in 𝓝 x, j z ∈ U ∩ interior K :=
      hje.continuous.continuousAt.eventually ((hU.inter isOpen_interior).mem_nhds ⟨hxU, hy⟩)
    filter_upwards [hgj, hnear] with z hz hzU
    have hzN : j z ∈ N.1 ∩ K := hNK ▸ ⟨mem_range_self z, interior_subset hzU.2⟩
    have hz0 : j z ∈ F ⁻¹' {0} ∩ U := hNU ▸ ⟨hzN.1, hzU.1⟩
    rw [hz, add_sub_cancel]
    exact hz0.1
  -- and it is injective on them
  have hinj : Function.Injective ((A : V →ₗ[ℝ] V).domRestrict (tangentSpace M.1 (x : V))) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
    obtain ⟨g', hg', hgj', hinj⟩ := hji x
    refine hinj v v.2 ?_
    have hd : HasFDerivAt (fun z => g' z - (z + g z)) (fderiv ℝ g' (x : V) - A) x :=
      (hg'.differentiable (by simp) _).hasFDerivAt.sub hA
    have := fderiv_apply_eq_zero_of_eqOn M.2.2.2 x.2 v.2 hd.differentiableAt (by
      filter_upwards [hgj, hgj'] with z hz hz'
      rw [hz, hz', add_sub_cancel, sub_self])
    rw [hd.fderiv, sub_apply, sub_eq_zero] at this
    exact this.trans hv
  have heq : (tangentSpace M.1 (x : V)).map (A : V →ₗ[ℝ] V) = tangentSpace N.1 (j x) := by
    refine Submodule.eq_of_le_of_finrank_eq hmap ?_
    rw [finrank_tangentSpace N.2.2.2 hyw.1, ← LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace M.2.2.2 x.2]
  obtain ⟨u, hu, huw⟩ : w ∈ (tangentSpace M.1 (x : V)).map (A : V →ₗ[ℝ] V) := heq ▸ hyw.2
  refine ⟨x, u, ⟨x.2, hu⟩, ?_, ?_⟩
  · rw [← hxj, add_sub_cancel_left]
    exact h0.le
  · rw [← huw]
    show ‖u + fderiv ℝ g (x : V) u - u‖ ≤ _
    rw [add_sub_cancel_left]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)

/-- Missing a compact set of tangent vectors is an open condition on closed submanifolds. -/
theorem isOpen_setOf_tangentVectors_misses {C : Set (V × V)} (hC : IsCompact C) :
    IsOpen {M : SubmanifoldSpace (univ : Set V) d |
      Disjoint C (tangentVectors (Subtype.val M))} := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  intro M hM
  obtain ⟨δ, hδ, hsep⟩ := Disjoint.exists_thickenings hM hC (isClosed_tangentVectors M)
  obtain ⟨R, hR, hCR⟩ := hC.isBounded.exists_pos_norm_le
  have hε : 0 < min (1 / 2) (min (δ / 2) (δ / (4 * R))) := by positivity
  refine ⟨Metric.cthickening 1 (Prod.fst '' C), 1, fun _ => min (1 / 2) (min (δ / 2) (δ / (4 * R))),
    (hC.image continuous_fst).cthickening, subset_univ _, continuous_const, fun _ => hε, ?_⟩
  refine fun N hN => Set.disjoint_left.2 fun ⟨y, w⟩ hyC hyN => ?_
  have hy : y ∈ interior (Metric.cthickening 1 (Prod.fst '' C)) :=
    Metric.thickening_subset_interior_cthickening 1 _
      (Metric.self_subset_thickening one_pos _ ⟨_, hyC, rfl⟩)
  obtain ⟨x, u, hxu, hx, hu⟩ := exists_tangentVector_of_mem_basicNhd le_rfl hN hy hyN
  have hw : ‖w‖ ≤ R := (norm_snd_le (y, w)).trans (hCR _ hyC)
  have hu2 : ‖u‖ ≤ 2 * R := by
    have h1 : ‖u‖ ≤ ‖w‖ + ‖w - u‖ := by
      simpa using norm_sub_le w (w - u)
    have h2 : ‖w - u‖ ≤ 1 / 2 * ‖u‖ := hu.trans (by gcongr; exact min_le_left _ _)
    linarith
  have hwu : ‖w - u‖ < δ := by
    refine hu.trans_lt ?_
    calc _ ≤ δ / (4 * R) * (2 * R) := by
          gcongr
          exact (min_le_right _ _).trans (min_le_right _ _)
      _ = δ / 2 := by field_simp; norm_num
      _ < δ := half_lt_self hδ
  refine Set.disjoint_left.1 hsep (Metric.self_subset_thickening hδ C hyC)
    (Metric.mem_thickening_iff.2 ⟨(x, u), hxu, ?_⟩)
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  refine max_lt (hx.trans_lt ?_) hwu
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)

/-- The tangent vectors of the members of a continuous family of closed submanifolds form a closed
set. -/
theorem isClosed_setOf_mem_tangentVectors {P : Type*} [TopologicalSpace P]
    {f : P → SubmanifoldSpace (univ : Set V) d} (hf : Continuous f) :
    IsClosed {q : P × (V × V) | q.2 ∈ tangentVectors (Subtype.val (f q.1))} := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ⟨p, q⟩ hq => ?_)
  obtain ⟨C, hCq, hC, hCc⟩ :=
    local_compact_nhds ((isClosed_tangentVectors (f p)).isOpen_compl.mem_nhds hq)
  have hopen := (isOpen_setOf_tangentVectors_misses (d := d) hCc).preimage hf
  filter_upwards [prod_mem_nhds (hopen.mem_nhds (Set.disjoint_left.2 fun r hr => hC hr)) hCq]
    with r hr hr'
  exact Set.disjoint_left.1 hr.1 hr.2 hr'

namespace ManifoldSpace

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

omit [FiniteDimensional ℝ V] in
/-- Forgetting the structure is continuous. -/
theorem continuous_forget :
    Continuous (forget : ManifoldSpace F E d V → SubmanifoldSpace (univ : Set V) d) :=
  continuous_iff_le_induced.2 inf_le_left

omit [FiniteDimensional ℝ V] in
/-- Sending a compact set of tangent vectors into an open set is an open condition. -/
theorem isOpen_valuesIn {C : Set (V × V)} (hC : IsCompact C) {O : Set (TotalSpace F E)}
    (hO : IsOpen O) : IsOpen (valuesIn C O : Set (ManifoldSpace F E d V)) :=
  (inf_le_right : instTopologicalSpace ≤ _) _
    (TopologicalSpace.isOpen_generateFrom_of_mem ⟨C, O, hC, hO, rfl⟩)

/-- A map into the space of closed manifolds with an `E`-structure is **continuous exactly when**
the family of the manifolds is continuous and the bundle maps form a continuous map on the vertical
tangent bundle of the family. -/
theorem continuous_iff {P : Type*} [TopologicalSpace P] {f : P → ManifoldSpace F E d V} :
    Continuous f ↔ (Continuous fun p => (f p).forget) ∧
      Continuous fun q : {q : P × (V × V) // q.2 ∈ tangentVectors (f q.1).manifold.1} =>
        (f q.1.1).toFun ⟨q.1.2, q.2⟩ := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  refine ⟨fun hf => ⟨continuous_forget.comp hf, continuous_iff_continuousAt.2 ?_⟩,
    fun ⟨hf, hl⟩ => continuous_inf_rng.2 ⟨continuous_induced_rng.2 hf,
      continuous_generateFrom_iff.2 ?_⟩⟩
  · rintro ⟨⟨p, q⟩, hq⟩ s hs
    obtain ⟨O, hOs, hO, hqO⟩ := mem_nhds_iff.1 hs
    have hpre := (hO.preimage (f p).continuous_toFun).mem_nhds hqO
    rw [nhds_subtype_eq_comap] at hpre
    obtain ⟨t, ht, hts⟩ := mem_comap.1 hpre
    obtain ⟨C, hCq, hCt, hC⟩ := local_compact_nhds ht
    have hp : f p ∈ valuesIn C O := fun r hr => hts (hCt hr)
    have hev : ∀ᶠ r : P × (V × V) in 𝓝 (p, q), f r.1 ∈ valuesIn C O ∧ r.2 ∈ C :=
      prod_mem_nhds (((isOpen_valuesIn hC hO).preimage hf).mem_nhds hp) hCq
    exact (continuous_subtype_val.continuousAt.eventually hev).mono fun r hr =>
      hOs (hr.1 ⟨r.1.2, r.2⟩ hr.2)
  · rintro _ ⟨C, O, hC, hO, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    have key : ∀ q ∈ C, ∀ᶠ r : P × (V × V) in 𝓝 (p, q),
        ∀ h : r.2 ∈ tangentVectors (f r.1).manifold.1, (f r.1).toFun ⟨r.2, h⟩ ∈ O := by
      intro q hqC
      by_cases hq : q ∈ tangentVectors (f p).manifold.1
      · have hO' := hl.continuousAt (x := ⟨(p, q), hq⟩) (hO.mem_nhds (hp ⟨q, hq⟩ hqC))
        rw [mem_map, nhds_subtype_eq_comap] at hO'
        obtain ⟨t, ht, hts⟩ := mem_comap.1 hO'
        filter_upwards [ht] with r hr h
        exact hts (a := ⟨r, h⟩) hr
      · have hcl := (isClosed_setOf_mem_tangentVectors hf).isOpen_compl.mem_nhds (x := (p, q)) hq
        filter_upwards [hcl] with r hr h
        exact (hr h).elim
    have := hC.eventually_forall_of_forall_eventually (P := fun p q =>
      ∀ h : q ∈ tangentVectors (f p).manifold.1, (f p).toFun ⟨q, h⟩ ∈ O) key
    filter_upwards [this] with r hr q hq
    exact hr q.1 hq q.2

end ManifoldSpace

end Published5
