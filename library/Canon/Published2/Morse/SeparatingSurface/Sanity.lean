/-
Tests for separating surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.Morse.OneWayCrossing
import Canon.Lemmas.ComplementaryLemmas.Morse.SaddlePlane
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordPointed
import Canon.Published2.Morse.GradientLike.Sanity
import Canon.Published2.Morse.SeparatingSurface
import Canon.Published2.Morse.StableManifold

/-!
# Tests for separating surfaces

* The zero level of a function separates if the function increases along the field there and is
  negative at the critical points of index at most one and positive at the others. So the surfaces of
  `Export.Manifold.IsSplitting` separate, and so does the middle level of a self-indexing function.
* The Clifford torus separates a self-indexing function on the three-sphere.
* A separating surface is properly embedded, and the function is a Morse function.
* A trajectory from a critical point of index at most one to one of greater index crosses the surface.
* A trajectory that meets the surface comes from a critical point of index at most one, if it comes
  from a critical point, and goes to one of greater index, if it goes to one. It meets the surface
  once only.
* On a connected manifold with critical points of both kinds the empty surface does not separate.
* A plane beside a saddle point does not separate if the trajectories cross it towards the point.
-/

namespace Published2.SeparatingSurfaceSanity

open Filter Manifold Module Published2.Morse Set
open scoped Manifold ContDiff Topology

variable {E H S M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {ι : S → M} {f g : M → ℝ} {ξ : ∀ x : M, TangentSpace (𝓡 3) x} {p q x : M}

/-! ### Level surfaces -/

/-- The zero level of a function separates, if the function increases along the field there and has
the right signs at the critical points. -/
theorem isSeparatingSurface_of_zeroLevel (h : IsGradientLike (𝓡 3) f ξ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hgξ : ∀ x, g x = 0 → (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x (ξ x))
    (hc : ∀ p, IsCriticalPoint (𝓡 3) f p → if morseIndexB (𝓡 3) f p ≤ 1 then g p < 0 else 0 < g p)
    (hι : ContMDiff I (𝓡 3) ∞ ι) (hi : ∀ x, Function.Injective (mfderiv I (𝓡 3) ι x))
    (he : Topology.IsEmbedding ι) (hd : finrank ℝ E = 2) (hr : range ι = g ⁻¹' {0}) :
    IsSeparatingSurface I ι f ξ := by
  have hne : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x (ξ x) ≠ (0 : ℝ) := fun x hx => (hgξ x hx).ne'
  obtain ⟨hU, hV⟩ := frontier_eq_of_mfderiv_ne_zero (h.contMDiff_field.of_le (by norm_cast))
    (hg.mdifferentiable (by simp)) hne
  refine ⟨isTransversalSection_of_comp_eq_zero (hg.mdifferentiable (by simp)) hne hι hi
    (by rw [hd, finrank_euclideanSpace_fin]) fun x => hr.subset (mem_range_self x), he, h,
    {y | g y < 0}, {y | 0 < g y}, isOpen_lt hg.continuous continuous_const,
    isOpen_lt continuous_const hg.continuous, disjoint_left.2 fun y (hy : g y < 0) => hy.not_gt, ?_,
    hU.trans hr.symm, hV.trans hr.symm, hc, fun γ hγ h0 => ?_⟩
  · rw [hr]
    ext y
    exact (ne_iff_lt_or_gt (a := g y) (b := 0)).symm
  · have h₀ : g (γ 0) = 0 := hr.subset h0
    have h₁ := ComplementaryLemmas.Morse.eventually_lt_and_lt hγ (hg.mdifferentiable (by simp) _) (hgξ _ h₀)
    rwa [h₀] at h₁

/-- **Link.** The surface of a splitting in the sense of `Export.Manifold.IsSplitting`, where the field
crosses the surface to the side of the critical points of greater index, separates. -/
theorem isSeparatingSurface_of_isSplitting (h : Export.Manifold.IsSplitting f (fun x => (2 : ℝ) • ξ x) g)
    (hι : ContMDiff I (𝓡 3) ∞ ι) (hi : ∀ x, Function.Injective (mfderiv I (𝓡 3) ι x))
    (he : Topology.IsEmbedding ι) (hd : finrank ℝ E = 2) (hr : range ι = g ⁻¹' {0}) :
    IsSeparatingSurface I ι f ξ := by
  refine isSeparatingSurface_of_zeroLevel
    (GradientLikeSanity.isGradientLike_iff_isPseudoGradient.2 h.isPseudoGradient) h.contMDiff
    (fun x hx => ?_) (fun p hp => ?_) hι hi he hd hr
  · have h₁ := h.pos x hx
    rw [map_smul] at h₁
    exact pos_of_smul_pos_left (α := ℝ) h₁ zero_le_two
  · split_ifs with h₁
    · exact h.neg_of_index_le_one p hp h₁
    · exact h.pos_of_two_le_index p hp (not_le.1 h₁)

/-- The middle level of a self-indexing function separates. -/
theorem isSeparatingSurface_of_isSelfIndexing (h : IsGradientLike (𝓡 3) f ξ)
    (hs : IsSelfIndexing (𝓡 3) f) (hι : ContMDiff I (𝓡 3) ∞ ι)
    (hi : ∀ x, Function.Injective (mfderiv I (𝓡 3) ι x)) (he : Topology.IsEmbedding ι)
    (hd : finrank ℝ E = 2) (hr : range ι = f ⁻¹' {3 / 2}) : IsSeparatingSurface I ι f ξ := by
  have hint : ∀ k : ℕ, (k : ℝ) ≠ 3 / 2 := fun k hk => by
    have : 2 * k = 3 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 3)
    omega
  refine isSeparatingSurface_of_zeroLevel (g := fun x => f x - 3 / 2) h
    (hs.contMDiff.sub contMDiff_const) (fun x hx => ?_) (fun p hp => ?_) hι hi he hd ?_
  · have h₁ : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => f x - 3 / 2) x = _ :=
      ((h.contMDiff.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt.sub
        (hasMFDerivAt_const (3 / 2 : ℝ) x)).mfderiv
    rw [h₁]
    exact (h.pos x fun hp => hint _ ((hs.apply_eq x hp).symm.trans (sub_eq_zero.1 hx))).trans_eq
      (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (ξ x)) (sub_zero _)).symm
  · rw [hs.apply_eq p hp]
    split_ifs with h₁
    · have : (morseIndexB (𝓡 3) f p : ℝ) ≤ 1 := by exact_mod_cast h₁
      linarith
    · have : (2 : ℝ) ≤ morseIndexB (𝓡 3) f p := by exact_mod_cast not_le.1 h₁
      linarith
  · rw [hr]
    ext x
    exact sub_eq_zero.symm

open Export.CliffordMorse Export.IsDiagramOfFlow FloerAnalysis FloerAnalysis.CliffordGradient in
/-- **Example.** The Clifford torus separates a self-indexing function on the three-sphere and a
gradient-like field. A curve off the torus joins the critical points of index zero and one. -/
theorem exists_isSeparatingSurface_clifford :
    ∃ (f : CliffordDiagram.Sphere → ℝ) (ξ : ∀ x : CliffordDiagram.Sphere, TangentSpace (𝓡 3) x),
      IsSelfIndexing (𝓡 3) f ∧ IsSeparatingSurface 𝓘(ℝ, ℂ) CliffordDiagram.inclusion f ξ ∧
      ∃ p q, IsCriticalPoint (𝓡 3) f p ∧ f p = 0 ∧ IsCriticalPoint (𝓡 3) f q ∧ f q = 1 ∧
        JoinedIn (range CliffordDiagram.inclusion)ᶜ p q := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let f : CliffordDiagram.Sphere → ℝ := fun q => morseHeight q
  let ξ : ∀ x : CliffordDiagram.Sphere, TangentSpace (𝓡 3) x := SphereVectorField.field V
  have h₀ : HasMorseZero f ξ (point 0 0 1 0 (by norm_num)) 0 :=
    hasMorseZero_snd (.inl rfl) (coe_point ..) (.inl ⟨rfl, rfl⟩)
  have h₁ : HasMorseZero f ξ (point 0 0 (-1) 0 (by norm_num)) 1 :=
    hasMorseZero_snd (.inr rfl) (coe_point ..) (.inr ⟨rfl, rfl⟩)
  have hp : IsSelfIndexingPair f ξ (point 0 0 1 0 (by norm_num)) (point 1 0 0 0 (by norm_num))
      (fun _ : Fin 1 => point 0 0 (-1) 0 (by norm_num))
      fun _ => point (-1) 0 0 0 (by norm_num) := by
    refine ⟨contDiff_morseHeight.contMDiff.comp contMDiff_coe_sphere,
      SphereVectorField.contMDiff_field inner_V contDiff_V,
      fun i j _ => Subsingleton.elim i j, fun i j _ => Subsingleton.elim i j, h₀, fun _ => h₁,
      fun _ => hasMorseZero_fst (.inr rfl) (coe_point ..) (.inr ⟨rfl, rfl⟩),
      hasMorseZero_fst (.inl rfl) (coe_point ..) (.inl ⟨rfl, rfl⟩), fun q hq => ?_⟩
    have hne : ξ q ≠ 0 := fun h => hq <| by
      simpa only [range_const, mem_union, mem_insert_iff, mem_singleton_iff]
        using (field_eq_zero_iff q).1 h
    have h := morseHeight_increases (q := q) fun h => hne
      ((SphereVectorField.field_eq_zero_iff (inner_V q)).2 h)
    rwa [← SphereVectorField.mfderiv_comp_field inner_V q
      (contDiff_morseHeight.differentiable (by simp) _)] at h
  obtain ⟨hg, hs⟩ := GradientLikeSanity.isGradientLike_of_isSelfIndexingPair hp
  have hc := CliffordDiagram.isComplexHeegaardDiagram.complexStructure
  have hr : range CliffordDiagram.inclusion = f ⁻¹' {3 / 2} := by
    refine hc.range_eq.trans (Set.ext fun q => ⟨fun h => ?_, fun h => ?_⟩)
    · exact (morseHeight_le_half h.1).1.antisymm (half_le_morseHeight h.2).1
    · rcases le_total (normFst q) (normSnd q) with h' | h'
      · exact ⟨h', ((morseHeight_le_half h').2 h).ge⟩
      · exact ⟨((half_le_morseHeight h').2 h).le, h'⟩
  have hv : ∀ {p : CliffordDiagram.Sphere} {k : ℕ}, HasMorseZero f ξ p k → f p = k :=
    fun {p k} ⟨e, _, he, h0, h⟩ => by simpa [h0] using (h p he).1
  refine ⟨f, ξ, hs, isSeparatingSurface_of_isSelfIndexing hg hs hc.contMDiff hc.injective_mfderiv
    hc.isEmbedding Complex.finrank_real_complex hr, _, _,
    (GradientLikeSanity.eq_zero_iff hg _).1 ((field_eq_zero_iff _).2 (.inl (.inl rfl))),
    (hv h₀).trans Nat.cast_zero,
    (GradientLikeSanity.eq_zero_iff hg _).1 ((field_eq_zero_iff _).2 (.inl (.inr rfl))),
    (hv h₁).trans Nat.cast_one,
    JoinedIn.ofLine (f := fun t => point 0 0 (Real.cos (Real.pi * t)) (Real.sin (Real.pi * t))
      (by simp)) ?_ ?_ ?_ ?_⟩
  · have hπ : Continuous fun t : ℝ => (!₂[0, 0, Real.cos (Real.pi * t), Real.sin (Real.pi * t)] :
        EuclideanSpace ℝ (Fin 4)) := by fun_prop
    exact (hπ.subtype_mk _).continuousOn
  · simp
  · simp
  · rintro _ ⟨t, -, rfl⟩ h
    exact absurd (hc.range_eq.subset h).2 (by simp [coe_point, zero_lt_one])

/-! ### Properties -/

/-- The surface is properly embedded: it is a closed subset. -/
theorem isClosedEmbedding (h : IsSeparatingSurface I ι f ξ) : Topology.IsClosedEmbedding ι := by
  obtain ⟨U, V, -, -, -, -, hU, -⟩ := h.exists_sides
  exact ⟨h.isEmbedding, hU ▸ isClosed_frontier⟩

/-- The function is a Morse function. -/
theorem isNondegenerateCriticalPointB (h : IsSeparatingSurface I ι f ξ)
    (hp : IsCriticalPoint (𝓡 3) f p) : IsNondegenerateCriticalPointB (𝓡 3) f p :=
  GradientLikeSanity.isNondegenerateCriticalPointB_of_isGradientLike h.isGradientLike hp

/-- A trajectory from a critical point of index at most one to a critical point of index at least two
crosses the surface. -/
theorem exists_crossing (h : IsSeparatingSurface I ι f ξ) (hp : IsCriticalPoint (𝓡 3) f p)
    (hp' : morseIndexB (𝓡 3) f p ≤ 1) (hq : IsCriticalPoint (𝓡 3) f q)
    (hq' : 2 ≤ morseIndexB (𝓡 3) f q) {γ : ℝ → M} (hγ : Continuous γ)
    (hγp : Tendsto γ atBot (𝓝 p)) (hγq : Tendsto γ atTop (𝓝 q)) : ∃ t, γ t ∈ range ι := by
  obtain ⟨U, V, hU, hV, hd, hUV, -, -, hc, -⟩ := h.exists_sides
  have h₁ : p ∈ U := by simpa [hp'] using hc p hp
  have h₂ : q ∈ V := by simpa [not_le.2 (lt_of_lt_of_le one_lt_two hq')] using hc q hq
  by_contra! h₃
  have h₄ : range γ ⊆ U ∪ V := range_subset_iff.2 fun t => hUV ▸ h₃ t
  obtain ⟨s, hs⟩ := (hγp.eventually (hU.mem_nhds h₁)).exists
  obtain ⟨t, ht⟩ := (hγq.eventually (hV.mem_nhds h₂)).exists
  obtain ⟨y, -, hy₁, hy₂⟩ := (isPreconnected_range hγ) U V hU hV h₄ ⟨_, mem_range_self s, hs⟩
    ⟨_, mem_range_self t, ht⟩
  exact disjoint_left.1 hd hy₁ hy₂

/-- The side to which the trajectories cross holds the critical points of greater index: a trajectory
that meets the surface and tends to a critical point goes to one of index at least two. -/
theorem two_le_morseIndexB (h : IsSeparatingSurface I ι f ξ) (hq : IsCriticalPoint (𝓡 3) f q)
    (hx : x ∈ range ι) (hxq : x ∈ stableManifold ξ q) : 2 ≤ morseIndexB (𝓡 3) f q := by
  obtain ⟨U, V, hU, hV, hd, -, -, hfV, hc, hcr⟩ := h.exists_sides
  obtain ⟨γ, rfl, hγ, hlim⟩ := hxq
  by_contra hn
  have h₁ : q ∈ U := by simpa [Nat.le_of_lt_succ (not_le.1 hn)] using hc q hq
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (hU.mem_nhds h₁)).and (eventually_gt_atTop 0)).exists
  exact disjoint_left.1 hd ht (ComplementaryLemmas.Morse.mem_of_isMIntegralCurveOn_Ici
    (h.isGradientLike.contMDiff_field.of_le (by norm_cast)) hV hd hfV hcr hγ hx ht0)

/-- The side from which the trajectories come holds the critical points of lower index: a trajectory
that meets the surface and comes from a critical point comes from one of index at most one. -/
theorem morseIndexB_le_one (h : IsSeparatingSurface I ι f ξ) (hp : IsCriticalPoint (𝓡 3) f p)
    (hx : x ∈ range ι) (hxp : x ∈ unstableManifold ξ p) : morseIndexB (𝓡 3) f p ≤ 1 := by
  obtain ⟨U, V, hU, hV, hd, -, hfU, -, hc, hcr⟩ := h.exists_sides
  obtain ⟨γ, rfl, hγ, hlim⟩ := hxp
  by_contra hn
  have h₁ : p ∈ V := by simpa [hn] using hc p hp
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (hV.mem_nhds h₁)).and (eventually_lt_atBot 0)).exists
  exact disjoint_left.1 hd (ComplementaryLemmas.Morse.mem_of_isMIntegralCurveOn_Iic
    (h.isGradientLike.contMDiff_field.of_le (by norm_cast)) hU hd hfU hcr hγ hx ht0) ht

/-- A trajectory meets the surface at most once. -/
theorem eq_of_mem_range (h : IsSeparatingSurface I ι f ξ) {γ : ℝ → M} (hγ : IsMIntegralCurve γ ξ)
    {s t : ℝ} (hs : γ s ∈ range ι) (ht : γ t ∈ range ι) : s = t := by
  wlog hst : s < t generalizing s t
  · exact (not_lt.1 hst).eq_or_lt.elim Eq.symm fun h' => (this ht hs h').symm
  obtain ⟨U, V, -, hV, hd, hUV, -, hfV, -, hcr⟩ := h.exists_sides
  have h₁ := ComplementaryLemmas.Morse.mem_of_isMIntegralCurveOn_Ici
    (h.isGradientLike.contMDiff_field.of_le (by norm_cast)) hV hd hfV hcr
    ((hγ.comp_add s).isMIntegralCurveOn _) (by simpa using hs) (sub_pos.2 hst)
  rw [Function.comp_apply, sub_add_cancel] at h₁
  exact absurd ht (hUV.subset (.inr h₁))

/-- On a connected manifold the empty surface does not separate a function with critical points of both
kinds. -/
theorem not_isSeparatingSurface_of_isEmpty [IsEmpty S] [PreconnectedSpace M]
    (hp : IsCriticalPoint (𝓡 3) f p) (hp' : morseIndexB (𝓡 3) f p ≤ 1)
    (hq : IsCriticalPoint (𝓡 3) f q) (hq' : 2 ≤ morseIndexB (𝓡 3) f q) :
    ¬IsSeparatingSurface I ι f ξ := fun h => by
  obtain ⟨U, V, hU, hV, hd, hUV, -, -, hc, -⟩ := h.exists_sides
  have h₁ : p ∈ U := by simpa [hp'] using hc p hp
  have h₂ : q ∈ V := by simpa [not_le.2 (lt_of_lt_of_le one_lt_two hq')] using hc q hq
  rw [range_eq_empty, compl_empty] at hUV
  obtain ⟨y, -, hy₁, hy₂⟩ := isPreconnected_univ U V hU hV hUV.superset ⟨p, mem_univ p, h₁⟩
    ⟨q, mem_univ q, h₂⟩
  exact disjoint_left.1 hd hy₁ hy₂

open ComplementaryLemmas.Morse in
/-- **Non-example.** The plane `x = 1` has the saddle point of `-x² + y² + z²` on one side and no critical
point on the other, but the trajectories of the gradient-like field `(-x, y, z)` cross it to the side of
the saddle point, whose index is one. -/
theorem not_isSeparatingSurface_sidePlane :
    ¬IsSeparatingSurface 𝓘(ℝ, ℝ × ℝ) sidePlane (fun v : EuclideanSpace ℝ (Fin 3) =>
      ∑ i : Fin 3, if (i : ℕ) < 1 then -v i ^ 2 else v i ^ 2) fun v => standardField 1 v := fun h => by
  have h₁ := two_le_morseIndexB h isMorseChart_saddle.isNondegenerateCriticalPointB.2.1
    (mem_range_self 0) sidePlane_mem_stableManifold
  rw [isMorseChart_saddle.morseIndexB_eq] at h₁
  exact absurd h₁ (by simp)

end Published2.SeparatingSurfaceSanity
