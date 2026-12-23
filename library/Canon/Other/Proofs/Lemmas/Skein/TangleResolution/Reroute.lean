import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.PieceGluing.Basic

/-!
# Changing some pieces of a tangle

Some pieces of a family that makes up a tangle are exchanged for new ones, which leave through the
same germs, the ends being paired in a new way. The result makes up a tangle with the same free
ends.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Pieces

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type} (P : Pieces F Empty ι) (Q : ι → ℝ → FramedPoint F)
  (L : ι → ℝ) (ρ : Equiv.Perm (ι × Bool))

/-- The family with new paths and lengths; the end `e` takes the place of the old end `ρ e`. -/
def reroute : Pieces F Empty ι where
  loop := Empty.elim
  piece := Q
  len := L
  glued := P.glued.map ρ.symm.toEmbedding
  partner e := ρ.symm (P.partner (ρ e))

/-- The conditions on the new paths of the members of `R`. -/
structure IsRerouting (R : Set ι) : Prop where
  keep : ∀ i ∉ R, Q i = P.piece i ∧ L i = P.len i ∧ ∀ b, ρ (i, b) = (i, b)
  glued : ∀ i ∈ R, ∀ b, ρ (i, b) ∈ P.glued
  len_pos : ∀ i ∈ R, 0 < L i
  band : ∀ i ∈ R, ∀ t ∈ Icc 0 (L i), IsBandWithinAt (Q i) univ t
  height : ∀ i ∈ R, ∀ t ∈ Icc 0 (L i), (Q i t).height ∈ Ioo (0 : ℝ) 1
  interior : ∀ i ∈ R, ∀ t ∈ Icc 0 (L i), (𝓡∂ 2).IsInteriorPoint (Q i t).proj.1
  germ : ∀ i ∈ R, ∀ b, (P.reroute Q L ρ).outward (i, b) =ᶠ[𝓝 0] P.outward (ρ (i, b))
  injective : ∀ i ∈ R, ∀ j ∈ R, ∀ s ∈ Icc 0 (L i), ∀ t ∈ Icc 0 (L j),
    (Q i s).proj = (Q j t).proj → i = j ∧ s = t
  separate : ∀ i ∈ R, ∀ t ∈ Icc 0 (L i), ∀ j ∉ R, ∀ s ∈ Icc 0 (P.len j),
    (Q i t).proj = (P.piece j s).proj → ∃ b, t = (P.reroute Q L ρ).endPar (i, b) ∧
      (P.partner (ρ (i, b))).1 = j ∧ s = P.endPar (P.partner (ρ (i, b)))

variable {P Q L ρ} {R : Set ι}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The glued ends after rerouting. -/
lemma mem_glued_reroute {e : ι × Bool} : e ∈ (P.reroute Q L ρ).glued ↔ ρ e ∈ P.glued := by
  simp [reroute]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Reading outwards starts at the end. -/
lemma outward_zero (e : ι × Bool) : P.outward e 0 = P.endPt e := by
  obtain ⟨i, _ | _⟩ := e <;> simp [outward, endPt, endPar]

namespace IsRerouting

variable (hr : P.IsRerouting Q L ρ R)
include hr

/-- An untouched path has its old ends. -/
lemma eq_of_notMem {e : ι × Bool} (he : e.1 ∉ R) :
    ρ e = e ∧ ρ.symm e = e ∧ (P.reroute Q L ρ).endPar e = P.endPar e ∧
      (P.reroute Q L ρ).endPt e = P.endPt e ∧
        (P.reroute Q L ρ).outward e = P.outward e := by
  obtain ⟨i, b⟩ := e
  obtain ⟨h1, h2, h3⟩ := hr.keep i he
  exact ⟨h3 b, (Equiv.symm_apply_eq ρ).2 (h3 b).symm, by simp [endPar, reroute, h2],
    by simp [endPt, endPar, reroute, h1, h2], funext fun τ => by simp [outward, reroute, h1, h2]⟩

/-- Every end leaves through the germ of the end whose place it takes. -/
lemma outward_eq (e : ι × Bool) :
    (P.reroute Q L ρ).outward e =ᶠ[𝓝 0] P.outward (ρ e) := by
  by_cases he : e.1 ∈ R
  · exact hr.germ e.1 he e.2
  · rw [(hr.eq_of_notMem he).1, (hr.eq_of_notMem he).2.2.2.2]

/-- Every end has the point of the end whose place it takes. -/
lemma endPt_eq (e : ι × Bool) : (P.reroute Q L ρ).endPt e = P.endPt (ρ e) := by
  rw [← outward_zero, ← outward_zero]
  exact (hr.outward_eq e).self_of_nhds

/-- A free end lies on an untouched path. -/
lemma notMem_of_not_glued {e : ι × Bool} (he : e ∉ (P.reroute Q L ρ).glued) : e.1 ∉ R :=
  fun h => he (mem_glued_reroute.2 (hr.glued e.1 h e.2))

/-- The rerouted family makes up a tangle. -/
theorem isValid (h : P.IsValid) : (P.reroute Q L ρ).IsValid := by
  have hfree : ∀ {e}, e ∉ (P.reroute Q L ρ).glued → e ∉ P.glued ∧ e.1 ∉ R := fun {e} he =>
    ⟨fun h' => he (mem_glued_reroute.2 (by rwa [(hr.eq_of_notMem (hr.notMem_of_not_glued he)).1])),
      hr.notMem_of_not_glued he⟩
  have hlen : ∀ i, 0 < L i := fun i => by
    by_cases hi : i ∈ R
    exacts [hr.len_pos i hi, (hr.keep i hi).2.1 ▸ h.len_pos i]
  have hpm : ∀ e ∈ (P.reroute Q L ρ).glued,
      (P.reroute Q L ρ).partner e ∈ (P.reroute Q L ρ).glued := fun e he =>
    mem_glued_reroute.2 (by simpa [reroute] using h.partner_mem _ (mem_glued_reroute.1 he))
  have hpp : ∀ e ∈ (P.reroute Q L ρ).glued,
      (P.reroute Q L ρ).partner ((P.reroute Q L ρ).partner e) = e := fun e he => by
    simp [reroute, h.partner_partner _ (mem_glued_reroute.1 he)]
  have hsep : ∀ i ∈ R, ∀ t ∈ Icc 0 (L i), ∀ j ∉ R, ∀ s ∈ Icc 0 (P.len j),
      (Q i t).proj = (P.piece j s).proj → ∃ b, (i, b) ∈ (P.reroute Q L ρ).glued ∧
        (P.reroute Q L ρ).endPar (i, b) = t ∧ ((P.reroute Q L ρ).partner (i, b)).1 = j ∧
          (P.reroute Q L ρ).endPar ((P.reroute Q L ρ).partner (i, b)) = s := by
    intro i hi t ht j hj s hs e
    obtain ⟨b, hb, hb1, hb2⟩ := hr.separate i hi t ht j hj s hs e
    have hfix := hr.eq_of_notMem (e := P.partner (ρ (i, b))) (by rw [hb1]; exact hj)
    refine ⟨b, mem_glued_reroute.2 (hr.glued i hi b), hb.symm, ?_, ?_⟩
    · show (ρ.symm (P.partner (ρ (i, b)))).1 = j
      rw [hfix.2.1, hb1]
    · show (P.reroute Q L ρ).endPar (ρ.symm (P.partner (ρ (i, b)))) = s
      rw [hfix.2.1, hfix.2.2.1, hb2]
  refine
    { len_pos := hlen
      partner_mem := hpm
      partner_partner := hpp
      partner_ne := fun e he e' => h.partner_ne _ (mem_glued_reroute.1 he) (by
        conv_rhs => rw [← e']
        simp [reroute])
      loop_band := fun k => k.elim
      loop_periodic := fun k => k.elim
      loop_injective := fun k => k.elim
      loop_height := fun k => k.elim
      loop_interior := fun k => k.elim
      band := fun i t ht => ?_
      band_glued := fun e he => ?_
      germ := fun e he => ?_
      height := fun i t ht => ?_
      interior := fun i t ht hf => ?_
      free_boundary := fun e he => ?_
      free_transverse := fun e he v hv => ?_
      free_vertical := fun e he => ?_
      free_heights := fun e he e' he' hne hs => ?_
      injective := fun i j s hs t ht e => ?_
      disjoint := fun k => k.elim }
  · by_cases hi : i ∈ R
    · exact (hr.band i hi t ht).mono (subset_univ _)
    · obtain ⟨h1, h2, -⟩ := hr.keep i hi
      simp only [reroute, h1, h2] at ht ⊢
      exact h.band i t ht
  · by_cases hi : e.1 ∈ R
    · refine hr.band e.1 hi _ ?_
      have := (hlen e.1).le
      obtain ⟨i, _ | _⟩ := e <;> simp [endPar, reroute, this]
    · rw [mem_glued_reroute, (hr.eq_of_notMem hi).1] at he
      rw [(hr.eq_of_notMem hi).2.2.1]
      simpa [reroute, (hr.keep e.1 hi).1] using h.band_glued e he
  · have hg := h.germ _ (mem_glued_reroute.1 he)
    have h2 := hr.outward_eq ((P.reroute Q L ρ).partner e)
    rw [show ρ ((P.reroute Q L ρ).partner e) = P.partner (ρ e) by simp [reroute]] at h2
    have hneg : Tendsto (fun τ : ℝ => -τ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℝ))
    exact ((hr.outward_eq e).trans hg).trans (h2.comp_tendsto hneg).symm
  · by_cases hi : i ∈ R
    · exact hr.height i hi t ht
    · obtain ⟨h1, h2, -⟩ := hr.keep i hi
      simp only [reroute, h1, h2] at ht ⊢
      exact h.height i t ht
  · by_cases hi : i ∈ R
    · exact hr.interior i hi t ht
    · obtain ⟨h1, h2, h3⟩ := hr.keep i hi
      simp only [reroute, h1, h2] at ht ⊢
      refine h.interior i t ht fun b hb => ?_
      have := hf b (fun hg => hb (by rwa [mem_glued_reroute, h3 b] at hg))
      rwa [(hr.eq_of_notMem (e := (i, b)) hi).2.2.1] at this
  · rw [(hr.eq_of_notMem (hfree he).2).2.2.2.1]
    exact h.free_boundary e (hfree he).1
  · obtain ⟨h1, h2, -⟩ := hr.keep e.1 (hfree he).2
    rw [(hr.eq_of_notMem (hfree he).2).2.2.1] at hv
    refine h.free_transverse e (hfree he).1 v ?_
    rw [← h1]
    simpa [reroute, h2] using hv
  · rw [(hr.eq_of_notMem (hfree he).2).2.2.2.1]
    exact h.free_vertical e (hfree he).1
  · rw [(hr.eq_of_notMem (hfree he).2).2.2.2.1, (hr.eq_of_notMem (hfree he').2).2.2.2.1] at hs ⊢
    exact h.free_heights e (hfree he).1 e' (hfree he').1 hne hs
  · by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
    · exact .inl (hr.injective i hi j hj s hs t ht e)
    · obtain ⟨h1, h2, -⟩ := hr.keep j hj
      simp only [reroute, h1, h2] at ht e
      obtain ⟨b, hb, hbs, hb1, hb2⟩ := hsep i hi s hs j hj t ht e
      exact .inr ⟨(i, b), hb, rfl, hbs, hb1, hb2⟩
    · obtain ⟨h1, h2, -⟩ := hr.keep i hi
      simp only [reroute, h1, h2] at hs e
      obtain ⟨b, hb, hbs, hb1, hb2⟩ := hsep j hj t ht i hi s hs e.symm
      exact .inr ⟨_, hpm _ hb, hb1, hb2, by rw [hpp _ hb], by rw [hpp _ hb, hbs]⟩
    · obtain ⟨h1, h2, -⟩ := hr.keep i hi
      obtain ⟨h1', h2', -⟩ := hr.keep j hj
      simp only [reroute, h1, h2, h1', h2'] at hs ht e
      refine (h.injective i j s hs t ht e).imp_right ?_
      rintro ⟨a, ha, ha1, ha2, ha3, ha4⟩
      have ha' := hr.eq_of_notMem (e := a) (by rw [ha1]; exact hi)
      have hp' := hr.eq_of_notMem (e := P.partner a) (by rw [ha3]; exact hj)
      refine ⟨a, mem_glued_reroute.2 (by rwa [ha'.1]), ha1, by rw [ha'.2.2.1, ha2], ?_, ?_⟩
      · show (ρ.symm (P.partner (ρ a))).1 = j
        rw [ha'.1, hp'.2.1, ha3]
      · show (P.reroute Q L ρ).endPar (ρ.symm (P.partner (ρ a))) = t
        rw [ha'.1, hp'.2.1, hp'.2.2.1, ha4]

/-- The free ends stay. -/
lemma freePoints_eq : (P.reroute Q L ρ).freePoints = P.freePoints := by
  ext z
  simp only [freePoints, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨ρ e, fun h' => he (mem_glued_reroute.2 h'), (hr.endPt_eq e).symm⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨ρ.symm e, fun h' => he (by simpa using mem_glued_reroute.1 h'),
      by rw [hr.endPt_eq, Equiv.apply_symm_apply]⟩

/-- The framed points are those of the untouched paths and of the new ones. -/
lemma support_eq : (P.reroute Q L ρ).support =
    (⋃ i ∈ Rᶜ, P.piece i '' Icc 0 (P.len i)) ∪ ⋃ i ∈ R, Q i '' Icc 0 (L i) := by
  ext z
  simp only [support, mem_union, mem_iUnion, IsEmpty.exists_iff, false_or, mem_compl_iff,
    exists_prop]
  constructor
  · rintro ⟨i, hz⟩
    by_cases hi : i ∈ R
    · exact .inr ⟨i, hi, hz⟩
    · obtain ⟨h1, h2, -⟩ := hr.keep i hi
      simp only [reroute, h1, h2] at hz
      exact .inl ⟨i, hi, hz⟩
  · rintro (⟨i, hi, hz⟩ | ⟨i, hi, hz⟩)
    · obtain ⟨h1, h2, -⟩ := hr.keep i hi
      exact ⟨i, by simpa [reroute, h1, h2] using hz⟩
    · exact ⟨i, hz⟩

end IsRerouting

end Canon.Skein.Pieces

end
