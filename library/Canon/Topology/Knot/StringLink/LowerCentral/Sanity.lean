import Canon.Topology.Knot.StringLink.LowerCentral

noncomputable section

open Set unitInterval Manifold LinkPattern.Link
open scoped ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓢 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓜 : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {P : LinkPattern 𝓜 M}

namespace LinkPattern.Link

/-- With no strands (`n = 0`) the tube relation forces `γ' = γ` as parametrised links: `γ` misses
the tube, and off the tube the links agree pointwise (so `γ` is not related to its reverse).
Catalogue: qt-def-stanford-s-pk-equivalence-pure-braid-commutator-equivalence. -/
theorem IsTubeRelated.eq_of_zero {x : SurfaceMarking 𝓢 S 0} {i : C(S × Icc (0 : ℝ) 1, M)}
    {β : SurfaceMarking.StringLink x} {γ γ' : P.Link} (h : IsTubeRelated i β γ γ') :
    γ'.toFun = γ.toFun := by
  obtain ⟨-, h1, -, h3⟩ := h
  refine ContinuousMap.ext fun p => (h3 p (Or.inl ?_)).symm
  rintro ⟨z, hz⟩
  have hz' : z ∈ i ⁻¹' range γ.toFun := by rw [Set.mem_preimage, hz]; exact mem_range_self p
  rw [h1] at hz'
  obtain ⟨q, _⟩ := hz'
  rcases q with ⟨⟨⟩, _⟩ | ⟨j, _⟩; exact Fin.elim0 j

/-- With no strands, an embedded tube off the image of `γ` relates `γ` to itself, by any `β`.
Catalogue: qt-def-stanford-s-pk-equivalence-pure-braid-commutator-equivalence. -/
theorem isTubeRelated_self_of_disjoint {x : SurfaceMarking 𝓢 S 0} {i : C(S × Icc (0 : ℝ) 1, M)}
    (β : SurfaceMarking.StringLink x) {γ : P.Link} (hi : Topology.IsEmbedding i)
    (hγ : Disjoint (range i) (range γ.toFun)) : IsTubeRelated i β γ γ := by
  have he : ∀ f : x.pattern.Source → S × Icc (0 : ℝ) 1, range f = ∅ := fun f =>
    Set.eq_empty_iff_forall_notMem.2 fun _ ⟨p, _⟩ => by
      rcases p with ⟨⟨⟩, _⟩ | ⟨j, _⟩; exact Fin.elim0 j
  have hp : i ⁻¹' range γ.toFun = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun z hz => hγ.ne_of_mem (mem_range_self z) hz rfl
  exact ⟨hi, hp.trans (he _).symm, hp.trans (he _).symm, fun _ _ => rfl⟩

/-- With no strands (`n = 0`) an oriented tube move forces `γ' = γ`: off the tube the links agree
as parametrised links, so the move does not relate `γ` to its reverse.
Catalogue: qt-def-pk-equivalence-oriented-pure-braid-variant-of-pk-equivalence. -/
theorem IsOrientedTubeRelated.eq_of_zero {x : SurfaceMarking 𝓢 S 0} {i : C(S × Icc (0 : ℝ) 1, M)}
    {β : SurfaceMarking.StringLink x} {γ γ' : P.Link} (h : IsOrientedTubeRelated i β γ γ') :
    γ' = γ := by
  have e : γ'.toFun = γ.toFun := h.1.eq_of_zero
  cases γ; cases γ'; cases e; rfl

/-- An arc traversed by the identity runs positively.
Catalogue: qt-def-pk-equivalence-oriented-pure-braid-variant-of-pk-equivalence. -/
theorem isOrientedArc_arc (a : P.arcs) : IsOrientedArc (P := P) fun t => .inr ⟨a, t⟩ :=
  ⟨(↑), continuous_subtype_val, fun _ _ h => h, Or.inr ⟨a, fun t => ⟨t.2, rfl⟩⟩⟩

/-- An arc traversed backwards, `t ↦ 1 - t`, does not run positively.
Catalogue: qt-def-pk-equivalence-oriented-pure-braid-variant-of-pk-equivalence. -/
theorem not_isOrientedArc_symm (a : P.arcs) : ¬IsOrientedArc (P := P) fun t => .inr ⟨a, σ t⟩ := by
  rintro ⟨θ, -, hθ, ⟨-, c, hc⟩ | ⟨b, hb⟩⟩
  · exact absurd (hc 0) Sum.inr_ne_inl
  · have key : ∀ t, θ t = 1 - (t : ℝ) := fun t => by
      obtain ⟨h, e⟩ := hb t
      simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_iff_eq] at e
      rw [← unitInterval.coe_symm_eq, e.2]
    have h01 := hθ (Subtype.coe_lt_coe.1 (by simp) : (0 : I) < 1)
    rw [key, key] at h01
    norm_num at h01

/-- An oriented arc is continuous and injective: it is an arc, and on a circle it neither jumps
nor goes once or more around. -/
theorem IsOrientedArc.continuous_injective {f : I → P.Source} (hf : IsOrientedArc f) :
    Continuous f ∧ Function.Injective f := by
  obtain ⟨θ, hc, hθ, ⟨h2, c, hf⟩ | ⟨a, hf⟩⟩ := hf
  · refine ⟨?_, fun s t hst => ?_⟩
    · rw [funext hf]
      exact continuous_inl.comp
        (continuous_sigmaMk.comp ((ContinuousMap.continuous Circle.exp).comp hc))
    · rw [hf s, hf t] at hst
      simp only [Sum.inl.injEq, Sigma.mk.inj_iff, heq_iff_eq, true_and] at hst
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
      have hb : ∀ u, θ 0 ≤ θ u ∧ θ u ≤ θ 1 := fun u =>
        ⟨hθ.monotone unitInterval.nonneg', hθ.monotone unitInterval.le_one'⟩
      have hpi := Real.pi_pos
      have hm1 : (m : ℝ) < 1 := by nlinarith [hb s, hb t]
      have hm2 : (-1 : ℝ) < m := by nlinarith [hb s, hb t]
      have hm0 : m = 0 := by
        have : m < 1 := by exact_mod_cast hm1
        have : -1 < m := by exact_mod_cast hm2
        omega
      exact hθ.injective (by simpa [hm0] using hm)
  · have hI : ∀ t, θ t ∈ I := fun t => (hf t).1
    have hfe : f = fun t => .inr ⟨a, ⟨θ t, hI t⟩⟩ := funext fun t => (hf t).2
    refine ⟨?_, fun s t hst => ?_⟩
    · rw [hfe]
      exact continuous_inr.comp (continuous_sigmaMk.comp (hc.subtype_mk hI))
    · rw [hfe] at hst
      simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_iff_eq, true_and, Subtype.mk.injEq] at hst
      exact hθ.injective hst

/-- Half a turn of a circle, counterclockwise, is an oriented arc. -/
theorem isOrientedArc_circle_half (c : P.circles) :
    IsOrientedArc (P := P) fun t => .inl ⟨c, Circle.exp (Real.pi * (t : ℝ))⟩ :=
  ⟨fun t => Real.pi * (t : ℝ), by fun_prop,
    fun _ _ h => mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.2 h) Real.pi_pos,
    .inl ⟨by simp only [Set.Icc.coe_one, Set.Icc.coe_zero]; linarith [Real.pi_pos], c, fun _ => rfl⟩⟩

/-- A curve that goes once around a circle is no oriented arc. -/
theorem not_isOrientedArc_circle_turn (c : P.circles) :
    ¬IsOrientedArc (P := P) fun t => .inl ⟨c, Circle.exp (2 * Real.pi * (t : ℝ))⟩ := by
  intro h
  have h01 := h.continuous_injective.2 (a₁ := (0 : I)) (a₂ := (1 : I)) (by simp)
  exact zero_ne_one h01

/-- Catalogue: qt-def-pk-equivalence-oriented-pure-braid-variant-of-pk-equivalence. -/
theorem IsOrientedTubeRelated.exists_target {x : SurfaceMarking 𝓢 S n}
    {i : C(S × Icc (0 : ℝ) 1, M)} {β : SurfaceMarking.StringLink x} {γ γ' : P.Link}
    (h : IsOrientedTubeRelated i β γ γ') (j : Fin n) :
    ∃ f, IsOrientedArc f ∧ ∀ t, γ'.toFun (f t) = i (β.toFun (.inr ⟨j, t⟩)) :=
  (h.2 j).2

end LinkPattern.Link

end
