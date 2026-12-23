import Canon.TangleGeneral.Continuous.Proofs.Smoothing.Interpolation
import Canon.TangleGeneral.Continuous.Proofs.Smoothing.RegularZeros
import Canon.TangleGeneral.Continuous.Proofs.Smoothing.Stable

/-!
# Smoothing families of submanifolds with an open condition on their points

A family closed in an open set deforms to a smooth one relative to a closed set of parameters,
keeping an open condition on points and tangent spaces, any condition on points which is local
along the manifolds and open in every continuous family, whatever order of derivatives it uses,
and any condition on whole manifolds which is open in every continuous family: approximations
converging in every order form one such family, so near enough ones keep it.

## Main results

* `TangleGeneral.Continuous.exists_familySmoothing_member`: the smoothing, keeping the conditions
  on points and a condition on whole manifolds which is open in every continuous family.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology unitInterval

namespace TangleGeneral.Continuous

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}

/-- An open subset of a finite-dimensional space is the union of compact shells, each with a
compact neighbourhood in it, of which finitely many meet a compact subset. -/
theorem exists_compact_shells {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {W : Set X} (hW : IsOpen W) :
    ∃ K K' : ℕ → Set X, (∀ ν, IsCompact (K ν)) ∧ (∀ ν, IsCompact (K' ν)) ∧
      (∀ ν, K ν ⊆ interior (K' ν)) ∧ (∀ ν, K' ν ⊆ W) ∧ (∀ x ∈ W, ∃ ν, x ∈ K ν) ∧
      ∀ L ⊆ W, IsCompact L → {ν | (K' ν ∩ L).Nonempty}.Finite := by
  have := FiniteDimensional.proper ℝ X
  have : LocallyCompactSpace W := hW.locallyCompactSpace
  let C := (CompactExhaustion.choice W).shiftr
  have hcl : ∀ ν, IsClosed (C ν) := fun ν ↦ (C.isCompact ν).isClosed
  have hval := hW.isOpenEmbedding_subtypeVal
  refine ⟨fun ν ↦ Subtype.val '' (C (ν + 1) \ interior (C ν)),
    fun ν ↦ Subtype.val '' (C (ν + 2) \ interior (C (ν - 1))),
    fun ν ↦ ((C.isCompact _).diff isOpen_interior).image continuous_subtype_val,
    fun ν ↦ ((C.isCompact _).diff isOpen_interior).image continuous_subtype_val,
    fun ν ↦ ?_, fun ν ↦ image_subset_iff.2 fun x _ ↦ x.2, fun x hx ↦ ?_, fun L hLW hL ↦ ?_⟩
  · refine (image_mono fun x hx ↦ show x ∈ interior (C (ν + 2)) \ C (ν - 1) from
      ⟨C.subset_interior_succ _ hx.1, fun h ↦ ?_⟩).trans (interior_maximal (image_mono fun x hx ↦
        ⟨interior_subset hx.1, fun h ↦ hx.2 (interior_subset h)⟩)
          (hval.isOpenMap _ (isOpen_interior.sdiff (hcl _))))
    rcases ν with _ | ν
    · exact h
    · exact hx.2 (C.subset_interior_succ ν h)
  · obtain ⟨ν, hν⟩ : ∃ ν, C.find ⟨x, hx⟩ = ν + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
      have h := C.mem_find ⟨x, hx⟩
      rw [h0] at h
      exact h
    refine ⟨ν, ⟨x, hx⟩, ⟨hν ▸ C.mem_find _, fun h ↦ ?_⟩, rfl⟩
    have := C.mem_iff_find_le.1 (interior_subset h)
    omega
  · obtain ⟨N, hN⟩ := C.exists_superset_of_isCompact
      (hval.toIsEmbedding.isCompact_preimage_iff (hLW.trans Subtype.range_coe.ge) |>.2 hL)
    refine (finite_Iio (N + 2)).subset fun ν ⟨_, ⟨x, hx, rfl⟩, hxL⟩ ↦
      mem_Iio.2 (not_le.1 fun hle ↦ ?_)
    exact hx.2 (C.subset_interior (show N < ν - 1 by omega) (hN hxL))

variable {S B : Set (E × V)} {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The jets whose zeros give points with projections satisfying an open condition form an open
set. -/
theorem isOpen_regularJets_inter {T : Set ((E × V) × (E →L[ℝ] E))} (hO : IsOpen O)
    (hQ : ContDiffOn ℝ ∞ Q O) (hidem : ∀ A ∈ O, IsIdempotentElem (Q A)) (hT : IsOpen T) :
    IsOpen {x : (E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) |
      x.2 ∈ regularJets n O Q ∧ (x.1, eqProj Q x.2) ∈ T} := by
  have hc : ContinuousOn (fun x : (E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) ↦
      (x.1, eqProj Q x.2)) (Prod.snd ⁻¹' regularJets n O Q) :=
    continuous_fst.continuousOn.prodMk
      ((contDiffOn_eqProj hO hQ).continuousOn.comp continuous_snd.continuousOn
        fun x hx ↦ ⟨hx.1, hx.2.1⟩)
  exact hc.isOpen_inter_preimage ((isOpen_regularJets hO hQ hidem).preimage continuous_snd) hT

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Near a family closed in an open set the equation of its defect map cuts out just the family,
by regular jets whose projections satisfy a condition which those onto its tangent spaces do. -/
theorem exists_equationNhd (hS : IsFibrewiseSubmanifold n S) (hB : IsOpen B) (hSB : S ⊆ B)
    (hcl : ∀ q ∈ closure S, q ∈ B → q ∈ S) (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A)) (hfix : ∀ A, IsIdempotentElem A → A ∈ O ∧ Q A = A)
    {g : E × V → E} {W : Set (E × V)} (hW : IsOpen W) (hSW : S ⊆ W) (hg : IsSmoothAlongFibres g W)
    (hgS : ∀ q ∈ S, g q = 0 ∧ IsIdempotentElem (fibreDeriv g q) ∧
      LinearMap.ker (fibreDeriv g q).toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1))
    {T : Set ((E × V) × (E →L[ℝ] E))} (hT : IsOpen T)
    (hST : ∀ q ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) → (q, P) ∈ T) :
    ∃ W₂ N : Set (E × V), IsOpen W₂ ∧ IsOpen N ∧ S ⊆ N ∧ W₂ ⊆ W ∩ B ∧
      (∀ q ∈ W₂, fibreJet g q ∈ regularJets n O Q ∧ (q, eqProj Q (fibreJet g q)) ∈ T) ∧
      (∀ q, q ∈ S ↔ q ∈ W₂ ∧ eqMap Q (fibreJet g q) = 0) ∧
      ∀ q ∈ closure N, q ∈ B → q ∈ W₂ := by
  let W₁ : Set (E × V) := (W ∩ B) ∩ (fun q ↦ (q, fibreJet g q)) ⁻¹'
    {x | x.2 ∈ regularJets n O Q ∧ (x.1, eqProj Q x.2) ∈ T}
  have hW₁ : IsOpen W₁ := (continuousOn_id.prodMk
    ((continuousOn_fibreJet hW hg).mono inter_subset_left)).isOpen_inter_preimage
      (hW.inter hB) (isOpen_regularJets_inter hO hQ hidem hT)
  have hS₁ : ∀ q ∈ S, q ∈ W₁ ∧ eqMap Q (fibreJet g q) = 0 := by
    intro q hq
    obtain ⟨hq0, hPi, hker⟩ := hgS q hq
    obtain ⟨hmap, hreg, hidp, hrange⟩ := regularJets_of_defect (n := n) (Q := Q) hfix hq0 hPi
      (hker ▸ hS.finrank_span_tangentConeAt hq)
    exact ⟨⟨⟨hSW hq, hSB hq⟩, hreg, hST q hq _ hidp (hrange.trans hker)⟩, hmap⟩
  -- shrink so that the zeros are exactly the family
  obtain ⟨hfib₁, -⟩ := isFibrewiseSubmanifold_eqMap hO hQ hidem hW₁
    (hg.mono fun q hq ↦ hq.1.1) fun q hq ↦ hq.2.1
  have hS₂ : S ⊆ interior {q | q ∈ W₁ ∧ (eqMap Q (fibreJet g q) = 0 → q ∈ S)} := fun p hp ↦ by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hW₁.mem_nhds (hS₁ p hp).1,
      hfib₁.eventually_mem_of_subset hS (fun q hq ↦ hS₁ q hq) hp] with q hq hq'
    exact ⟨hq, fun h0 ↦ hq' ⟨hq, h0⟩⟩
  obtain ⟨N, hN, hSN, hNW⟩ := exists_isOpen_closure_inter_subset isOpen_interior hS₂ hcl
  exact ⟨_, N, isOpen_interior, hN, hSN, fun q hq ↦ (interior_subset hq).1.1,
    fun q hq ↦ (interior_subset hq).1.2,
    fun q ↦ ⟨fun hq ↦ ⟨hS₂ hq, (hS₁ q hq).2⟩, fun hq ↦ (interior_subset hq.1).2 hq.2⟩, hNW⟩

/-- **The family of approximations**: maps converging to a given one, fixed over a closed set,
such that along the segments to them the jets at zeros keep an open condition and the zeros a
stable condition on points. -/
theorem exists_segmentFamily (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A)) {g : E × V → E} {W : Set (E × V)} (hW : IsOpen W)
    (hg : IsSmoothAlongFibres g W) {H : Set V} (hH : IsClosed H) (hgH : IsRelSmooth g W H)
    {J : Set ((E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)))} (hJ : IsOpen J)
    (hJO : ∀ x ∈ J, x.2.2.1 ∈ O) (hgO : ∀ q ∈ W, (fibreJet g q).2.1 ∈ O)
    (hgJ : ∀ q ∈ W, eqMap Q (fibreJet g q) = 0 → (q, fibreJet g q) ∈ J)
    (Good : Set E → E × V → Prop)
    (hloc : ∀ (M U : Set E) (q : E × V), IsOpen U → q.1 ∈ U → (Good (M ∩ U) q ↔ Good M q))
    (hopen : ∀ (P : Type) [TopologicalSpace P] (φ : P → V), Continuous φ → ∀ S : Set (E × P),
      IsFibrewiseSubmanifold n S → ∀ p ∈ S, Good {e | (e, p.2) ∈ S} (p.1, φ p.2) →
        ∀ᶠ y in 𝓝 p, y ∈ S → Good {e | (e, y.2) ∈ S} (y.1, φ y.2))
    (hgood : ∀ q ∈ W, eqMap Q (fibreJet g q) = 0 → fibreJet g q ∈ regularJets n O Q ∧
      Good {e | (e, q.2) ∈ W ∧ eqMap Q (fibreJet g (e, q.2)) = 0} q) :
    ∃ G : E × (V × ℝ) → E,
      IsSmoothAlongFibres G {q | (q.1, q.2.1) ∈ W} ∧
      ContDiffOn ℝ ∞ G {q | (q.1, q.2.1) ∈ W ∧ 0 < q.2.2} ∧
      (∀ e v (s : ℝ), s ≤ 0 → G (e, (v, s)) = g (e, v)) ∧
      (∀ e v (s : ℝ), (e, v) ∈ W → v ∈ H → G (e, (v, s)) = g (e, v)) ∧
      let h : E × ((V × ℝ) × I) → E := fun z ↦
        g (z.1, z.2.1.1) + (z.2.2 : ℝ) • (G (z.1, z.2.1) - g (z.1, z.2.1.1))
      ∀ z : E × ((V × ℝ) × I), (z.1, z.2.1.1) ∈ W → (fibreJet h z).2.1 ∈ O ∧
        (eqMap Q (fibreJet h z) = 0 → ((z.1, z.2.1.1), fibreJet h z) ∈ J ∧
          Good {e | (e, z.2.1.1) ∈ W ∧ eqMap Q (fibreJet h (e, z.2)) = 0} (z.1, z.2.1.1)) := by
  let Ω : Set ((E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E))) :=
    {x | x.2.2.1 ∈ O ∧ eqMap Q x.2 ≠ 0} ∪ J
  have hΩ : IsOpen Ω := IsOpen.union
    (((continuousOn_eqMap hQ).comp continuous_snd.continuousOn
      fun x hx ↦ hx).isOpen_inter_preimage
        ((hO.preimage continuous_snd.fst).preimage continuous_snd) isOpen_compl_singleton) hJ
  have hΩO : ∀ x ∈ Ω, x.2.2.1 ∈ O := fun x hx ↦ hx.elim (fun h ↦ h.1) (hJO x)
  have hΩg : ∀ q ∈ W, (q, fibreJet g q) ∈ Ω := fun q hq ↦
    (Classical.em (eqMap Q (fibreJet g q) = 0)).elim (fun h ↦ .inr (hgJ q hq h))
      fun h ↦ .inl ⟨hgO q hq, h⟩
  obtain ⟨K, K', hK, hK', hKK', hK'W, hcov, hfin⟩ := exists_compact_shells hW
  choose m ε hε hclose using fun ν ↦ exists_order_forall_close hO hQ hidem hg Good hloc
    hopen hΩ hΩO hΩg hgood (hK ν) (hKK' ν) (hK'W ν)
  obtain ⟨G, hG, hGs, hG₀, hGH, hGnear⟩ := exists_smoothInterpolation hW hg hH hgH hK' hK'W
    (fun q hq ↦ (hcov q hq).imp fun ν hν ↦ mem_of_superset
      (isOpen_interior.mem_nhds (hKK' ν hν)) interior_subset) hfin m hε
  refine ⟨G, hG, hGs, hG₀, hGH, fun z hz ↦ ?_⟩
  obtain ⟨ν, hν⟩ := hcov (z.1, z.2.1.1) hz
  let G' : E × V → E := fun q ↦ G (q.1, (q.2, z.2.1.2))
  have hG' : IsSmoothAlongFibres G' W :=
    (hG.pullback (g := fun v : V ↦ (v, z.2.1.2)) (continuous_id.prodMk continuous_const)).mono
      fun q hq ↦ hq
  obtain ⟨hΩz, hz₀⟩ := hclose ν _ (isSmoothAlongFibres_segment hW hg hG'
      (c := fun _ : V ↦ (z.2.2 : ℝ)) continuous_const)
    (fun q hq i hi ↦ norm_fibreIterate_segment_sub_le hW hg hG' continuous_const
      (hK'W ν hq) z.2.2.2.1 z.2.2.2.2 i (hGnear _ ν q hq i hi)) (z.1, z.2.1.1) hν
  exact ⟨hΩO _ hΩz, fun h0 ↦ ⟨hΩz.resolve_left fun h ↦ h.2 h0, hz₀ h0⟩⟩

/-- A family closed in an open set deforms to a smooth one, keeping it over a closed set relative
to which it is smooth along reparametrisations in `Γ`, and keeping an open condition and a stable
condition on points, and a condition on manifolds with a parameter that is open in every
continuous family of manifolds, over a metrisable, locally compact, locally path connected space
and with continuous projections onto its tangent spaces, closed in the open set which meets the
two conditions on points. -/
theorem exists_familySmoothing_member (hS : IsFibrewiseSubmanifold n S) (hB : IsOpen B)
    (hSB : S ⊆ B) (hcl : ∀ q ∈ closure S, q ∈ B → q ∈ S) {H : Set V} (hH : IsClosed H)
    (Γ : Set (V → V)) (hΓ : ∀ ψ ∈ Γ, ContDiff ℝ ∞ ψ ∧
      IsSmoothFamilyOn n ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' S) univ)
    (hrel : ∀ (g : E × V → E) (W : Set (E × V)), (∀ ψ ∈ Γ,
      ContDiffOn ℝ ∞ (fun x : E × V ↦ g (x.1, ψ x.2)) ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' W)) →
        IsRelSmooth g W H)
    {T : Set ((E × V) × (E →L[ℝ] E))} (hT : IsOpen T)
    (hST : ∀ q ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) → (q, P) ∈ T) :
    ∀ (Good : Set E → E × V → Prop),
      (∀ (M U : Set E) (q : E × V), IsOpen U → q.1 ∈ U → (Good (M ∩ U) q ↔ Good M q)) →
      (∀ (P : Type) [TopologicalSpace P] (φ : P → V), Continuous φ → ∀ S : Set (E × P),
        IsFibrewiseSubmanifold n S → ∀ p ∈ S, Good {e | (e, p.2) ∈ S} (p.1, φ p.2) →
          ∀ᶠ y in 𝓝 p, y ∈ S → Good {e | (e, y.2) ∈ S} (y.1, φ y.2)) →
      (∀ q ∈ S, Good {e | (e, q.2) ∈ S} q) →
    ∀ (Member : Set E → V → Prop),
      (∀ (P : Type) [TopologicalSpace P] [TopologicalSpace.MetrizableSpace P]
        [WeaklyLocallyCompactSpace P] [LocallyPathConnectedSpace P] (φ : P → V),
        Continuous φ → ∀ S' : Set (E × P), IsFibrewiseSubmanifold n S' →
        ∀ A : E × P → E →L[ℝ] E, ContinuousOn A S' →
        (∀ z ∈ S', (z.1, φ z.2) ∈ B ∧ IsIdempotentElem (A z) ∧
          LinearMap.range (A z).toLinearMap =
            Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2) ∈ S'} z.1) ∧
          ((z.1, φ z.2), A z) ∈ T) →
        (∀ z ∈ closure S', (z.1, φ z.2) ∈ B → z ∈ S') →
        (∀ z ∈ S', Good {e | (e, z.2) ∈ S'} (z.1, φ z.2)) →
          IsOpen {p | Member {e | (e, p) ∈ S'} (φ p)}) →
      (∀ v, Member {e | (e, v) ∈ S} v) →
    ∃ Z P, IsFamilySmoothing n S B H T Z P ∧
      (∀ z ∈ Z, Good {e | (e, z.2) ∈ Z} (z.1, z.2.1)) ∧
      ∀ y : V × I, Member {e | (e, y) ∈ Z} y.1 := by
  intro Good hloc hopen hgood₀ Member hMopen hM₀
  obtain ⟨O, Q, hO, hQ, hidem, hfixP⟩ := exists_idempotentRetraction (E →L[ℝ] E)
  obtain ⟨g, W, hW, hSW, hg, hgS, hgψ⟩ := exists_defectMap hS
  obtain ⟨W₂, N, hW₂, hN, hSN, hW₂B, hgT, hS₂, hNW⟩ :=
    exists_equationNhd hS hB hSB hcl hO hQ hidem hfixP hW hSW hg hgS hT hST
  have hgW₂ : IsSmoothAlongFibres g W₂ := hg.mono fun q hq ↦ (hW₂B hq).1
  -- the segments to all the approximations form one family
  obtain ⟨G, hG, hGs, hG₀, hGH, hall₀⟩ := exists_segmentFamily hO hQ hidem hW₂ hgW₂ hH
    (hrel g W₂ fun ψ hψ ↦ (hgψ ψ (hΓ ψ hψ).1 (hΓ ψ hψ).2).mono fun x hx ↦ (hW₂B hx).1)
    ((hN.preimage continuous_fst).inter (isOpen_regularJets_inter hO hQ hidem hT))
    (fun x hx ↦ hx.2.1.1) (fun q hq ↦ (hgT q hq).1.1)
    (fun q hq h0 ↦ ⟨hSN ((hS₂ q).2 ⟨hq, h0⟩), hgT q hq⟩) Good hloc hopen fun q hq h0 ↦
      ⟨(hgT q hq).1, by
        convert hgood₀ q ((hS₂ q).2 ⟨hq, h0⟩) using 2
        exact Set.ext fun e ↦ (hS₂ (e, q.2)).symm⟩
  let π₀ : E × ((V × ℝ) × I) → E × V := fun z ↦ (z.1, z.2.1.1)
  have hπ₀ : Continuous π₀ := continuous_fst.prodMk continuous_snd.fst.fst
  let D₀ : Set (E × ((V × ℝ) × I)) := π₀ ⁻¹' W₂
  have hD₀ : IsOpen D₀ := hW₂.preimage hπ₀
  let h₀ : E × ((V × ℝ) × I) → E := fun z ↦
    g (π₀ z) + (z.2.2 : ℝ) • (G (z.1, z.2.1) - g (π₀ z))
  have hh₀ : IsSmoothAlongFibres h₀ D₀ :=
    isSmoothAlongFibres_segment hD₀ (hgW₂.pullback continuous_fst.fst)
      (hG.pullback continuous_fst) (c := fun p : (V × ℝ) × I ↦ (p.2 : ℝ))
      (continuous_subtype_val.comp continuous_snd)
  have hzero₀ : ∀ z ∈ D₀, eqMap Q (fibreJet h₀ z) = 0 → π₀ z ∈ N ∧
      fibreJet h₀ z ∈ regularJets n O Q ∧ (π₀ z, eqProj Q (fibreJet h₀ z)) ∈ T :=
    fun z hz h0 ↦ ((hall₀ z hz).2 h0).1
  let Z₀ : Set (E × ((V × ℝ) × I)) := {z | z ∈ D₀ ∧ eqMap Q (fibreJet h₀ z) = 0}
  obtain ⟨hfib₀, hcont₀, hproj₀, hcl₀⟩ := isFibrewiseSubmanifold_regularZeros hO hQ hidem hD₀ hh₀
    (fun z hz ↦ (hall₀ z hz).1) fun z hz h0 ↦ (hzero₀ z hz h0).2.1
  have hclB : ∀ z ∈ closure Z₀, π₀ z ∈ B → z ∈ Z₀ := fun z hz hzB ↦ hcl₀ z hz
    (hNW _ (map_mem_closure hπ₀ hz fun x hx ↦ (hzero₀ x hx.1 hx.2).1) hzB)
  -- where the approximation is not used nothing moves
  have hjet : ∀ e v s (t : I), (e, v) ∈ W₂ → ((t : ℝ) = 0 ∨ s ≤ 0 ∨ v ∈ H) →
      fibreJet h₀ (e, ((v, s), t)) = fibreJet g (e, v) := fun e v s t he hc ↦ by
    refine fibreJet_eq_of_slice_eventuallyEq ?_
    filter_upwards [(hW₂.preimage (continuous_id.prodMk continuous_const)).mem_nhds he] with x hx
    rcases hc with ht | hs | hv
    · simp [h₀, π₀, ht]
    · simp [h₀, π₀, hG₀ x v s hs]
    · simp [h₀, π₀, hGH x v s hx hv]
  have hfixed : ∀ e v s (t : I), ((t : ℝ) = 0 ∨ s ≤ 0 ∨ v ∈ H) →
      ((e, ((v, s), t)) ∈ Z₀ ↔ (e, v) ∈ S) := fun e v s t hc ↦ by
    constructor
    · rintro ⟨he, h0⟩
      rw [hjet e v s t he hc] at h0
      exact (hS₂ _).2 ⟨he, h0⟩
    · exact fun h ↦ ⟨((hS₂ _).1 h).1, (hjet e v s t ((hS₂ _).1 h).1 hc).symm ▸ ((hS₂ _).1 h).2⟩
  -- a jointly smooth positive value of the parameter at which the condition holds
  have := FiniteDimensional.proper ℝ V
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hMember := hMopen ((V × ℝ) × I) (fun p ↦ p.1.1) continuous_fst.fst Z₀ hfib₀
    (fun z ↦ eqProj Q (fibreJet h₀ z)) hcont₀
    (fun z hz ↦ ⟨(hW₂B hz.1).2, (hproj₀ z hz).1, (hproj₀ z hz).2, (hzero₀ z hz.1 hz.2).2.2⟩)
    hclB fun z hz ↦ ((hall₀ z hz.1).2 hz.2).2
  have hMev : ∀ v, ∀ᶠ x in 𝓝 ((v, 0) : V × ℝ), ∀ t : I,
      Member {e | (e, (x, t)) ∈ Z₀} x.1 := fun v ↦ by
    have h : ∀ᶠ x in 𝓝 ((v, 0) : V × ℝ), ∀ t ∈ (univ : Set I),
        Member {e | (e, (x, t)) ∈ Z₀} x.1 :=
      isCompact_univ.eventually_forall_of_forall_eventually fun t _ ↦ hMember.mem_nhds <| by
        change Member {e | (e, ((v, (0 : ℝ)), t)) ∈ Z₀} v
        simp only [hfixed _ v 0 t (.inr (.inl le_rfl))]
        exact hM₀ v
    exact h.mono fun x hx t ↦ hx t (mem_univ t)
  obtain ⟨τ, hτ, hτM⟩ := exists_contDiff_pos
    (p := fun v s ↦ ∀ t : I, Member {e | (e, ((v, s), t)) ∈ Z₀} v) hMev
  -- the family at this value
  let f : V × I → (V × ℝ) × I := fun y ↦ ((y.1, τ y.1), y.2)
  have hf : Continuous f :=
    (continuous_fst.prodMk (hτ.continuous.comp continuous_fst)).prodMk continuous_snd
  let φ : E × (V × I) → E × ((V × ℝ) × I) := Prod.map id f
  have hφ : Continuous φ := continuous_id.prodMap hf
  refine ⟨φ ⁻¹' Z₀, fun z ↦ eqProj Q (fibreJet h₀ (φ z)), ⟨hfib₀.preimage hf,
    fun z hz ↦ ⟨(hW₂B hz.1).2, (hzero₀ _ hz.1 hz.2).2.2⟩,
    fun z hz hzB ↦ hclB _ (map_mem_closure hφ hz fun _ h ↦ h) hzB,
    hcont₀.comp hφ.continuousOn fun _ h ↦ h, fun z hz ↦ (hproj₀ _ hz).1,
    fun z hz ↦ (hproj₀ _ hz).2, fun e v ↦ hfixed e v _ 0 (.inl rfl), ?_,
    fun v hv e t ↦ hfixed e v _ t (.inr (.inr hv)), fun v hv e t he ↦ ?_⟩,
    fun z hz ↦ ((hall₀ _ hz.1).2 hz.2).2, fun y ↦ (hτM y.1).2 y.2⟩
  · -- smooth at time one
    let g' : E × V → E := fun q ↦ G (q.1, (q.2, τ q.2))
    have hg' : ContDiffOn ℝ ∞ g' W₂ :=
      hGs.comp (contDiff_fst.prodMk (contDiff_snd.prodMk (hτ.comp contDiff_snd))).contDiffOn
        fun q hq ↦ ⟨hq, (hτM q.2).1⟩
    have hjet₁ : ∀ q : E × V, fibreJet h₀ (q.1, ((q.2, τ q.2), (1 : I))) = fibreJet g' q :=
      fun q ↦ fibreJet_eq_of_slice_eventuallyEq (.of_forall fun x ↦ by simp [h₀, π₀, g'])
    rw [show {q : E × V | (q.1, (q.2, (1 : I))) ∈ φ ⁻¹' Z₀} =
        {q | q ∈ W₂ ∧ eqMap Q (fibreJet g' q) = 0} from Set.ext fun q ↦ by
      change q ∈ W₂ ∧ eqMap Q (fibreJet h₀ (q.1, ((q.2, τ q.2), (1 : I)))) = 0 ↔ _
      rw [hjet₁]
      rfl]
    refine isSmoothFamilyOn_regularZeros hO hQ hidem hW₂ hg' fun q hq h0 ↦ ?_
    rw [← hjet₁] at h0 ⊢
    exact (hzero₀ (q.1, ((q.2, τ q.2), (1 : I))) hq h0).2.1
  · show eqProj Q _ = eqProj Q _
    rw [show φ (e, (v, t)) = (e, ((v, τ v), t)) from rfl,
      show φ (e, (v, (0 : I))) = (e, ((v, τ v), (0 : I))) from rfl,
      hjet e v _ t ((hS₂ _).1 he).1 (.inr (.inr hv)),
      hjet e v _ 0 ((hS₂ _).1 he).1 (.inl rfl)]

end TangleGeneral.Continuous
