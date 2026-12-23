import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.EmptyLoop
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily

/-!
# Sliding meridians off

Meridians may be added to a link at any levels of the box. Where the rest of the link is near the
axis and keeps to the middle half of the levels, they slide out of its way and each costs a
factor `-(A² + A⁻²)`. Squeezing the levels makes any bounded link keep to the middle half.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M}
  {R : Type*} [CommRing R] {A : Rˣ} {φ : Space → M} {C : Set (TangentBundle I M)}
  {Q : Set (Space × Space)} {L₀ : FramedLink I M}

/-- The meridians at levels inside the box lie in the box. -/
lemma mem_modelBox_of_mem_meridianAt {τ : ℝ} (hτ : |τ| < 1) {q : Space × Space}
    (h : q ∈ meridianAt τ) : q.1 ∈ modelBox := by
  obtain ⟨t, rfl⟩ := h
  intro i
  fin_cases i
  · show |3 / 4 * Real.cos t| < 1
    rw [abs_mul]
    norm_num
    nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)]
  · simpa using hτ
  · show |-(3 / 4 * Real.sin t)| < 1
    rw [abs_neg, abs_mul]
    norm_num
    nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]

omit [T2Space M] in
/-- A meridian at a level is a knot in the manifold. -/
lemma exists_link_meridianAt (hφ : IsPositiveEmbedding o φ) (τ : ℝ) :
    ∃ K : FramedLink I M, K.support = framed I φ '' meridianAt τ := by
  refine ⟨(isSmoothFamily_loop hφ (r := fun _ => (3 / 4 : ℝ)) (l := fun _ => τ) (w := fun _ => 0)
    contDiff_const contDiff_const contDiff_const (fun _ => by norm_num) one_ne_zero).member 0, ?_⟩
  rw [meridianAt_eq_range 1 τ, ← range_comp]
  exact subset_antisymm (iUnion_subset fun _ => subset_rfl)
    fun z hz => mem_iUnion.2 ⟨(0 : Fin 1), hz⟩

omit [T2Space M] in
/-- Meridians at given levels may be added round framed points near the axis. -/
theorem HoldsInBox.exists_addMeridians (hφ : IsPositiveEmbedding o φ) (h₀ : HoldsInBox φ C Q L₀)
    (hQ : ∀ q ∈ Q, axisRadiusSq q.1 ≤ 25 / 64) {T : Finset ℝ} (hT : ∀ τ ∈ T, |τ| < 1) :
    ∃ L : FramedLink I M, HoldsInBox φ C (Q ∪ ⋃ τ ∈ T, meridianAt τ) L := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨L₀, by simpa using h₀⟩
  | insert τ T hτ ih =>
    obtain ⟨L, hL⟩ := ih fun σ hσ => hT σ (Finset.mem_insert_of_mem hσ)
    obtain ⟨K, hK⟩ := exists_link_meridianAt hφ τ
    have hbox : ∀ q ∈ meridianAt τ, q.1 ∈ modelBox := fun q hq =>
      mem_modelBox_of_mem_meridianAt (hT τ (Finset.mem_insert_self τ T)) hq
    have hd : Disjoint L.image K.image := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
      rw [hK] at hz'
      obtain ⟨q, hq, rfl⟩ := hz'
      obtain ⟨v, hv, -⟩ := hL.mem_of_proj hφ.1.injective hz (hbox q hq) e.symm
      have hr := axisRadiusSq_of_mem_meridianAt hq
      rcases hv with hv | hv
      · have := hQ _ hv
        rw [hr.1] at this
        norm_num at this
      · obtain ⟨σ, hσ, t, ht⟩ := mem_iUnion₂.1 hv
        obtain ⟨s, rfl⟩ := hq
        refine hτ ?_
        have := congrArg (fun q : Space × Space => q.1 1) ht
        simp at this
        exact this ▸ hσ
    refine ⟨L.union K hd, hL.1, ?_⟩
    rw [FramedLink.support_union, hL.2, hK, union_assoc, ← image_union]
    congr 2
    ext q
    simp only [Finset.set_biUnion_insert, inBox, mem_union, mem_ofPred_eq]
    constructor
    · rintro (⟨hq | hq, hb⟩ | hq)
      exacts [⟨.inl hq, hb⟩, ⟨.inr (.inr hq), hb⟩, ⟨.inr (.inl hq), hbox q hq⟩]
    · rintro ⟨hq | hq | hq, hb⟩
      exacts [.inl ⟨.inl hq, hb⟩, .inr hq, .inl ⟨.inr hq, hb⟩]

/-- Meridians round a link that keeps near the axis and to the middle half of the levels are
trivial circles. -/
theorem HoldsInBox.mk_eq_pow_smul_of_meridians (hφ : IsPositiveEmbedding o φ)
    {L : FramedLink I M} {T : Finset ℝ} (h : HoldsInBox φ C (Q ∪ ⋃ τ ∈ T, meridianAt τ) L)
    (h₀ : HoldsInBox φ C Q L₀) (hQ : ∀ q ∈ Q, axisRadiusSq q.1 ≤ 25 / 64 ∧ |q.1 1| ≤ 1 / 2)
    (hT : ∀ τ ∈ T, |τ| < 3 / 4) :
    SkeinModule.mk o R A L = (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ T.card •
      SkeinModule.mk o R A L₀ := by
  classical
  let f : ℕ → ℝ := fun k => 1 / 2 + ((k : ℝ) + 1) / (4 * (T.card + 1))
  have hf : ∀ k < T.card, 1 / 2 < f k ∧ f k < 3 / 4 := fun k hk => by
    have : (k : ℝ) + 1 ≤ T.card := by exact_mod_cast hk
    refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
    have : ((k : ℝ) + 1) / (4 * (T.card + 1)) < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    simp only [f]
    linarith
  set T' := (Finset.range T.card).image f with hT'
  have hcard : T'.card = T.card := by
    rw [hT', Finset.card_image_of_injective _ fun a b e => ?_, Finset.card_range]
    simp only [f, add_right_inj] at e
    field_simp at e
    exact_mod_cast add_right_cancel e
  have hmem : ∀ τ ∈ T', 1 / 2 < τ ∧ τ < 3 / 4 := fun τ hτ => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hτ
    exact hf k (Finset.mem_range.1 hk)
  obtain ⟨L', hiso, hL'⟩ := h.exists_meridiansAt hφ (fun q hq => (hQ q hq).1) hcard hT
    fun τ hτ => abs_lt.2 ⟨by linarith [hmem τ hτ], (hmem τ hτ).2⟩
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (o := o) (R := R) (A := A) hiso, ← hcard]
  clear_value T'
  clear hT' hcard hiso h
  induction T' using Finset.induction generalizing L' with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_smul]
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    rw [hL'.2, h₀.2]
    simp
  | insert τ S hτ ih =>
    have hS : ∀ σ ∈ S, 1 / 2 < σ ∧ σ < 3 / 4 := fun σ hσ => hmem σ (Finset.mem_insert_of_mem hσ)
    have hτ' := hmem τ (Finset.mem_insert_self τ S)
    obtain ⟨L₁, hL₁⟩ := h₀.exists_addMeridians hφ (fun q hq => (hQ q hq).1) (T := S)
      fun σ hσ => abs_lt.2 ⟨by linarith [hS σ hσ], by linarith [hS σ hσ]⟩
    obtain ⟨ε, hε, hεS⟩ : ∃ ε > 0, ∀ σ ∈ S, ε ≤ |σ - τ| := by
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨σ, hσ, hmin⟩ := S.exists_min_image (fun σ => |σ - τ|) hne
        exact ⟨_, abs_pos.2 (sub_ne_zero.2 fun (e : σ = τ) => hτ (e ▸ hσ)), hmin⟩
    have hQ' : inBox (Q ∪ ⋃ σ ∈ insert τ S, meridianAt σ) =
        inBox ((Q ∪ ⋃ σ ∈ S, meridianAt σ) ∪ meridianAt τ) := by
      rw [Finset.set_biUnion_insert, union_comm (meridianAt τ), union_assoc]
    have hkey : ∀ q ∈ Q ∪ ⋃ σ ∈ S, meridianAt σ, ¬|q.1 1 - τ| < min ε (τ - 1 / 2) := by
      rintro q (hq | hq) hd
      · have := (abs_le.1 (hQ q hq).2).2
        linarith [(abs_lt.1 hd).1, min_le_right ε (τ - 1 / 2)]
      · obtain ⟨σ, hσ, hq⟩ := mem_iUnion₂.1 hq
        rw [(axisRadiusSq_of_mem_meridianAt hq).2.1] at hd
        linarith [hεS σ hσ, min_le_left ε (τ - 1 / 2)]
    rw [(hL'.congr hQ').mk_eq_smul_of_meridianAt hφ hL₁ (lt_min hε (sub_pos.2 hτ'.1))
      (abs_lt.2 ⟨by linarith, by linarith⟩) fun q hq hd => absurd hd (hkey q hq),
      ih hS L₁ hL₁, smul_smul, Finset.card_insert_of_notMem hτ, ← pow_succ']

/-- Space with the levels squeezed by a factor. -/
def squeezeLevels (Y : ℝ) (p : Space) : Space := !₂[p 0, p 1 / Y, p 2]

omit [T2Space M] in
/-- Squeezed coordinates are positive, and their framed points are squeezed framed points. -/
lemma isPositiveEmbedding_comp_squeezeLevels (hφ : IsPositiveEmbedding o φ) {Y : ℝ} (hY : 0 < Y) :
    IsPositiveEmbedding o (φ ∘ squeezeLevels Y) ∧ ∀ q : Space × Space,
      framed I (φ ∘ squeezeLevels Y) q = framed I φ (squeezeLevels Y q.1, squeezeLevels Y q.2) := by
  let T : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap
    { toFun := squeezeLevels Y
      map_add' := fun p q => by ext i; fin_cases i <;> simp [squeezeLevels, add_div]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp [squeezeLevels, mul_div_assoc] }
  have hT : ∀ p, HasFDerivAt (squeezeLevels Y) T p := fun p => T.hasFDerivAt
  refine ⟨hφ.comp_of_det_pos T.contDiff (fun p q h => ?_) fun p => ?_, fun q => ?_⟩
  · ext i
    have := congrArg (fun v : Space => v i) h
    fin_cases i <;> simpa [squeezeLevels, hY.ne'] using this
  · rw [(hT p).fderiv]
    simp [Matrix.det_fin_three, T, squeezeLevels, hY]
  · rw [framed, tangentMap_comp_at _ (hφ.2.1.mdifferentiableAt (by simp))
      (hT q.1).differentiableAt.mdifferentiableAt]
    refine congrArg (tangentMap (𝓡 3) I φ) (TotalSpace.ext rfl (heq_of_eq ?_))
    show mfderiv (𝓡 3) (𝓡 3) (squeezeLevels Y) q.1 q.2 = _
    rw [mfderiv_eq_fderiv, (hT q.1).fderiv]
    rfl

end Canon.Skein.Encircling
