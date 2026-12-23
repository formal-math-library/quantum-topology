import Canon.Published3.Manifold3.TorusEnd
import Canon.Hyperbolic.CuspEnd.Sanity

/-!
# Tests for torus ends

* The product `T² × ℝ` has the two torus ends that one expects. The part `T² × [0, 1)` of it is not
  an end, though it is homeomorphic to `T² × [0, ∞)`, and neither is `T² × [0, ∞) × {0}` in
  `T² × ℝ × ℝ`.
* A torus end leaves every compact set, so that a compact space has none. Cutting off the part
  `T² × [0, s)` leaves a torus end.
* An open embedding of `T² × ℝ` that maps `T² × [s, ∞)` onto a closed set for every `s` is the same
  as a torus end without its boundary, in the coordinate `exp s` of the ray.
* A cusp of a hyperbolic 3-manifold, in the sense of `Hyperbolic.HyperbolicStructure.IsCusp`, is a
  torus end. For instance the neighbourhoods of the cusps of a complete hyperbolic 3-manifold are.
-/

namespace Published3.Manifold3.TorusEndSanity

open Topology Set _root_.Hyperbolic

open scoped NNReal

variable {X : Type*} [TopologicalSpace X] {e : (Circle × Circle) × ℝ≥0 → X}

/-- Far out along the ray a torus end leaves every compact set. -/
theorem exists_forall_notMem (he : IsTorusEnd e) {K : Set X} (hK : IsCompact K) :
    ∃ s : ℝ≥0, ∀ p, s < p.2 → e p ∉ K := by
  obtain ⟨s, hs⟩ := ((he.1.isCompact_preimage hK).image continuous_snd).bddAbove
  exact ⟨s, fun p hp hpK => absurd (hs ⟨p, hpK, rfl⟩) (not_le.2 hp)⟩

/-- A compact space has no torus end. -/
theorem not_isTorusEnd_of_compactSpace [CompactSpace X] : ¬ IsTorusEnd e := fun he => by
  obtain ⟨s, hs⟩ := exists_forall_notMem he isCompact_univ
  exact hs (1, s + 1) (lt_add_one s) (mem_univ _)

/-- Cutting off the part `T² × [0, s)` of a torus end leaves a torus end. -/
theorem isTorusEnd_add (he : IsTorusEnd e) (s : ℝ≥0) :
    IsTorusEnd fun p : (Circle × Circle) × ℝ≥0 => e (p.1, p.2 + s) := by
  have hcoe : IsClosedEmbedding ((↑) : ℝ≥0 → ℝ) := isClosed_Ici.isClosedEmbedding_subtypeVal
  have hs : IsClosedEmbedding fun x : ℝ≥0 => x + s := (hcoe.of_comp_iff).1
    ((Homeomorph.addRight (s : ℝ)).isClosedEmbedding.comp hcoe)
  refine ⟨he.1.comp (IsClosedEmbedding.id.prodMap hs), ?_⟩
  have h : (fun p : (Circle × Circle) × ℝ≥0 => e (p.1, p.2 + s)) '' {p | 0 < p.2} =
      e '' {p | 0 < p.2} \ e '' {p | p.2 ≤ s} := by
    rw [← image_sdiff he.1.injective]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hs' : s < p.2 + s := lt_add_of_pos_left s hp
      exact ⟨_, ⟨pos_of_gt hs', not_le.2 hs'⟩, rfl⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨(p.1, p.2 - s), (tsub_pos_of_lt (not_le.1 hp) : 0 < p.2 - s),
        congrArg e (Prod.ext rfl (tsub_add_cancel_of_le (not_le.1 hp).le))⟩
  rw [h]
  exact he.2.sdiff (he.1.isClosedMap _ (isClosed_le continuous_snd continuous_const))

/-- An open embedding of `T² × ℝ` that maps `T² × [s, ∞)` onto a closed set, for every `s`, is on
`T² × [0, ∞)` a torus end. -/
theorem isTorusEnd_of_isOpenEmbedding {f : (Circle × Circle) × ℝ → X} (hf : IsOpenEmbedding f)
    (hc : IsClosed (f '' {p | 0 ≤ p.2})) :
    IsTorusEnd fun p : (Circle × Circle) × ℝ≥0 => f (p.1, p.2) := by
  have hi : IsEmbedding fun p : (Circle × Circle) × ℝ≥0 => (p.1, (p.2 : ℝ)) :=
    .prodMap .id .subtypeVal
  refine ⟨⟨hf.isEmbedding.comp hi, ?_⟩, ?_⟩
  · convert hc using 1
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p.1, p.2), p.2.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
  · convert hf.isOpenMap _ (isOpen_lt continuous_const continuous_snd :
      IsOpen {p : (Circle × Circle) × ℝ | 0 < p.2}) using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, le_of_lt hp⟩), hp, rfl⟩

/-- Without its boundary torus, a torus end is an open embedding of `T² × ℝ` that maps
`T² × [s, ∞)` onto a closed set for every `s`, in the coordinate `exp s` of the ray. -/
theorem isOpenEmbedding_exp (he : IsTorusEnd e) :
    IsOpenEmbedding (fun p : (Circle × Circle) × ℝ =>
        e (p.1, ⟨Real.exp p.2, (Real.exp_pos _).le⟩)) ∧
      ∀ s : ℝ, IsClosed ((fun p : (Circle × Circle) × ℝ =>
        e (p.1, ⟨Real.exp p.2, (Real.exp_pos _).le⟩)) '' {p | s ≤ p.2}) := by
  have hexp : IsEmbedding fun x : ℝ => (⟨Real.exp x, (Real.exp_pos _).le⟩ : ℝ≥0) :=
    .of_comp (Real.continuous_exp.subtype_mk _) continuous_subtype_val
      Real.isOpenEmbedding_exp.isEmbedding
  refine ⟨⟨he.1.isEmbedding.comp (IsEmbedding.id.prodMap hexp), ?_⟩, fun s => ?_⟩
  · convert he.2 using 1
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, Real.exp_pos p.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(p.1, Real.log p.2), congrArg e (Prod.ext rfl (NNReal.eq ?_))⟩
      exact Real.exp_log hp
  · convert he.1.isClosedMap {p | (⟨Real.exp s, (Real.exp_pos _).le⟩ : ℝ≥0) ≤ p.2}
      (isClosed_le continuous_const continuous_snd) using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, Real.exp_le_exp.2 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hp0 : (0 : ℝ) < p.2 := (Real.exp_pos s).trans_le hp
      refine ⟨(p.1, Real.log p.2), (Real.le_log_iff_exp_le hp0).2 hp,
        congrArg e (Prod.ext rfl (NNReal.eq ?_))⟩
      exact Real.exp_log hp0

/-- The end of `T² × ℝ` at `+∞`. -/
theorem isTorusEnd_prod_real :
    IsTorusEnd fun p : (Circle × Circle) × ℝ≥0 => (p.1, (p.2 : ℝ)) :=
  isTorusEnd_of_isOpenEmbedding (f := id) .id (by
    rw [image_id]
    exact isClosed_le continuous_const continuous_snd)

/-- The end of `T² × ℝ` at `-∞`. -/
theorem isTorusEnd_prod_real_neg :
    IsTorusEnd fun p : (Circle × Circle) × ℝ≥0 => (p.1, -(p.2 : ℝ)) :=
  isTorusEnd_of_isOpenEmbedding (f := fun p => (p.1, -p.2))
    ((Homeomorph.refl (Circle × Circle)).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
    (((Homeomorph.refl (Circle × Circle)).prodCongr (Homeomorph.neg ℝ)).isClosedMap _
      (isClosed_le continuous_const continuous_snd))

/-- The part `T² × [0, 1)` of `T² × ℝ` is not an end: it stays in a compact set. -/
theorem not_isTorusEnd_bounded :
    ¬ IsTorusEnd fun p : (Circle × Circle) × ℝ≥0 => (p.1, (p.2 / (1 + p.2) : ℝ)) := fun he => by
  obtain ⟨s, hs⟩ := exists_forall_notMem he (isCompact_univ.prod (isCompact_Icc (a := 0) (b := 1)))
  have h : (0 : ℝ) ≤ (s + 1 : ℝ≥0) := (s + 1).2
  exact hs (1, s + 1) (lt_add_one s) ⟨mem_univ _, by positivity,
    (div_le_one (by positivity)).2 (by linarith)⟩

/-- The part `T² × [0, ∞) × {0}` of `T² × ℝ × ℝ` is not an end, since it has no interior. -/
theorem not_isTorusEnd_slice :
    ¬ IsTorusEnd fun p : (Circle × Circle) × ℝ≥0 => (p.1, (p.2 : ℝ), (0 : ℝ)) := fun he => by
  have h := he.2.preimage (f := fun x : ℝ => ((1 : Circle × Circle), (1 : ℝ), x)) (by fun_prop)
  have h0 : (fun x : ℝ => ((1 : Circle × Circle), (1 : ℝ), x)) ⁻¹'
      ((fun p : (Circle × Circle) × ℝ≥0 => (p.1, (p.2 : ℝ), (0 : ℝ))) '' {p | 0 < p.2}) = {0} := by
    ext x
    constructor
    · rintro ⟨p, -, hp⟩
      exact (congrArg (fun q => q.2.2) hp).symm
    · rintro rfl
      exact ⟨(1, 1), (one_pos : (0 : ℝ≥0) < 1), rfl⟩
  rw [h0] at h
  exact not_isOpen_singleton 0 h

/-- A cusp of a hyperbolic 3-manifold is a torus end. -/
theorem exists_isTorusEnd_of_isCusp {H : HyperbolicStructure X} {E : Set X} (h : H.IsCusp E) :
    ∃ e : (Circle × Circle) × ℝ≥0 → X, IsTorusEnd e ∧ range e = E := by
  obtain ⟨e, he⟩ := h.exists_frontier_eq
  let ψ : (Circle × Circle) × ℝ≥0 ≃ₜ E :=
    (((AddCircle.homeomorphCircle one_ne_zero).symm.prodCongr
      (AddCircle.homeomorphCircle one_ne_zero).symm).prodCongr (Homeomorph.refl ℝ≥0)).trans e
  have hr : range (fun p => (ψ p : X)) = E := by
    rw [range_comp', ψ.surjective.range_eq, image_univ, Subtype.range_coe]
  refine ⟨fun p => ψ p, ⟨h.isClosed.isClosedEmbedding_subtypeVal.comp ψ.isClosedEmbedding, ?_⟩, hr⟩
  have hf : ∀ p, (ψ p : X) ∈ frontier E ↔ p.2 = 0 := fun p => by
    rw [he]
    constructor
    · rintro ⟨u, hu, hup⟩
      rw [← show u.2 = p.2 from congrArg Prod.snd (e.injective (Subtype.ext hup))]
      exact hu
    · exact fun hp => ⟨_, hp, rfl⟩
  convert isOpen_interior (s := E) using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    by_contra hx
    exact hp.ne' ((hf p).1 (h.isClosed.frontier_eq ▸ ⟨(ψ p).2, hx⟩))
  · intro hx
    obtain ⟨p, rfl⟩ := hr.ge (interior_subset hx)
    have hp : p.2 ≠ 0 := fun hp => (h.isClosed.frontier_eq ▸ (hf p).2 hp : _ ∈ E \ interior E).2 hx
    exact ⟨p, (pos_iff_ne_zero.2 hp : 0 < p.2), rfl⟩

/-- A neighbourhood of a cusp of a complete hyperbolic 3-manifold is a torus end. -/
theorem exists_isTorusEnd_of_isCuspNeighbourhood (S : CompleteStructure X) {C : Set X}
    (hC : S.IsCuspNeighbourhood C) :
    ∃ e : (Circle × Circle) × ℝ≥0 → X, IsTorusEnd e ∧ range e = C :=
  exists_isTorusEnd_of_isCusp (S.isCusp_of_isCuspNeighbourhood hC)

end Published3.Manifold3.TorusEndSanity
