import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UnitInterval

/-!
# Pushing a ball off a collared wall

Along a collar of a closed set `P` in the frontier of `A` the set `A` is pushed into itself, by
heights that vanish exactly on a given compact part `D` of `P` and that stay below a given
compact set `C`. So a ball round a preimage of `C` becomes a ball round `C` which meets `P`
exactly in `D`.

## Main results

* `Canon.IsBallExhausted.exists_ball_inter_eq`: balls with prescribed trace on a collared wall.
-/

noncomputable section

open Set Metric Topology Function TopologicalSpace
open scoped unitInterval

namespace Canon

variable {W : Type*} [TopologicalSpace W]

/-- In a set exhausted by balls with a collared wall `P`, a compact set `C` that meets the wall in
part of a compact set `D ⊆ P` lies in a ball that meets the wall exactly in `D`. -/
theorem IsBallExhausted.exists_ball_inter_eq [MetrizableSpace W] {n : ℕ} {A P : Set W}
    (hex : IsBallExhausted n A) (hA : IsClosed A) {c : P × I → W} (hc : IsClosedEmbedding c)
    (hc0 : ∀ x, c (x, 0) = x) (hcA : range c ⊆ A)
    (hcO : ∃ O, IsOpen O ∧ O ∩ A = c '' {q | q.2 < 1}) {C D : Set W} (hC : IsCompact C)
    (hCA : C ⊆ A) (hD : IsCompact D) (hDne : D.Nonempty) (hDP : D ⊆ P) (hCD : C ∩ P ⊆ D) :
    ∃ b : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → W,
      IsEmbedding b ∧ range b ⊆ A ∧ C ⊆ range b ∧ range b ∩ P = D := by
  let _ := metrizableSpaceMetric W
  obtain ⟨O, hO, hOA⟩ := hcO
  set K : Set (P × I) := c ⁻¹' C ∪ c ⁻¹' D
  have hK : IsClosed K := ((hC.union hD).isClosed).preimage hc.continuous
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hDne
    exact ⟨(⟨x, hDP hx⟩, 0), .inr (by rwa [mem_preimage, hc0])⟩
  -- the height of the push
  let ε : P → ℝ := fun x => min (1 / 2) (infDist ((x, 0) : P × I) K)
  have hε : Continuous ε := continuous_const.min
    ((continuous_infDist_pt K).comp (continuous_id.prodMk continuous_const))
  have hεI : ∀ x, ε x ∈ Icc (0 : ℝ) (1 / 2) := fun x =>
    ⟨le_min (by norm_num) infDist_nonneg, min_le_left _ _⟩
  have hεK : ∀ q ∈ K, ε q.1 ≤ (q.2 : ℝ) := fun q hq => by
    refine (min_le_right _ _).trans ((infDist_le_dist_of_mem hq).trans ?_)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq,
      Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg q.2.2.1]
  have hεD : ∀ x : P, ε x = 0 → (x : W) ∈ D := fun x hx => by
    have h0 : infDist ((x, 0) : P × I) K = 0 := by
      by_contra h
      exact absurd hx (lt_min (by norm_num) (infDist_nonneg.lt_of_ne' h)).ne'
    rcases (hK.mem_iff_infDist_zero hKne).2 h0 with h | h <;> rw [mem_preimage, hc0] at h
    exacts [hCD ⟨h, x.2⟩, h]
  let f : P × I → P × I := fun q => (q.1, ⟨ε q.1 * (1 - q.2) + q.2, by
    have := hεI q.1
    constructor <;> nlinarith [this.1, this.2, q.2.2.1, q.2.2.2]⟩)
  have hfc : Continuous f := by fun_prop
  have hfv : ∀ q, ((f q).2 : ℝ) = ε q.1 * (1 - q.2) + q.2 := fun _ => rfl
  have hfi : Injective f := fun q r h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine Prod.ext h1 (Subtype.ext ?_)
    have h3 : ((f q).2 : ℝ) = (f r).2 := congrArg Subtype.val h2
    rw [hfv, hfv, show r.1 = q.1 from h1.symm] at h3
    nlinarith [(hεI q.1).2]
  let h : W → W := extend c (c ∘ f) id
  have hin : ∀ q, h (c q) = c (f q) := fun q => hc.injective.extend_apply _ _ q
  have hout : ∀ w ∉ range c, h w = w := fun w hw => extend_apply' _ _ _ hw
  have htop : ∀ w ∈ A \ O, h w = w := fun w hw => by
    by_cases hr : w ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      have hq : q.2 = 1 := le_antisymm q.2.2.2 (not_lt.1 fun hlt => hw.2
        (hOA.ge ⟨q, hlt, rfl⟩).1)
      rw [hin]
      exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [hfv, hq])))
    · exact hout w hr
  have hhc : ContinuousOn h A := by
    refine ((ContinuousOn.union_of_isClosed (s := range c) (t := A \ O) ?_ ?_ hc.isClosed_range
      (hA.sdiff hO)).mono fun w hw => ?_)
    · rw [← image_univ, continuousOn_iff_continuous_domRestrict]
      rw [image_univ]
      refine ((hc.continuous.comp hfc).comp hc.isEmbedding.toHomeomorph.symm.continuous).congr
        fun w => ?_
      obtain ⟨q, hq⟩ := w.2
      have : w = hc.isEmbedding.toHomeomorph q := Subtype.ext hq.symm
      subst this
      simp [hin, Set.domRestrict]
    · exact continuousOn_id.congr htop
    · by_cases hwO : w ∈ O
      exacts [.inl (image_subset_range _ _ (hOA.le ⟨hwO, hw⟩)), .inr ⟨hw, hwO⟩]
  have hhi : InjOn h A := fun v hv w hw e => by
    by_cases h1 : v ∈ range c <;> by_cases h2 : w ∈ range c
    · obtain ⟨⟨q, rfl⟩, r, rfl⟩ := h1, h2
      rw [hin, hin] at e
      rw [hfi (hc.injective e)]
    · obtain ⟨q, rfl⟩ := h1
      rw [hin, hout w h2] at e
      exact absurd ⟨_, e⟩ h2
    · obtain ⟨r, rfl⟩ := h2
      rw [hin, hout v h1] at e
      exact absurd ⟨_, e.symm⟩ h1
    · rwa [hout v h1, hout w h2] at e
  have hhP : ∀ w ∈ A, h w ∈ P → h w ∈ D := fun w _ hwP => by
    by_cases hr : w ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      rw [hin] at hwP ⊢
      have h2 : f q = (⟨_, hwP⟩, 0) := hc.injective (hc0 ⟨_, hwP⟩).symm
      have h3 : ((f q).2 : ℝ) = 0 := by rw [h2]; rfl
      rw [hfv] at h3
      have hq0 : (q.2 : ℝ) = 0 := by
        nlinarith [(hεI q.1).1, q.2.2.1, q.2.2.2, mul_nonneg (hεI q.1).1 (sub_nonneg.2 q.2.2.2)]
      have he : ε q.1 = 0 := by rw [hq0] at h3; linarith
      have hfq : f q = q := Prod.ext rfl (Subtype.ext (by rw [hfv, he]; ring))
      rw [hfq, show q = (q.1, 0) from Prod.ext rfl (Subtype.ext hq0), hc0]
      exact hεD _ he
    · rw [hout w hr] at hwP
      exact absurd ⟨_, hc0 ⟨w, hwP⟩⟩ hr
  have hhD : ∀ w ∈ D, h w = w := fun w hw => by
    have he : ε ⟨w, hDP hw⟩ = 0 := le_antisymm (by
      simpa using hεK (⟨w, hDP hw⟩, 0) (.inr (by rwa [mem_preimage, hc0]))) (hεI _).1
    refine (congrArg h (hc0 ⟨w, hDP hw⟩).symm).trans ((hin _).trans ?_)
    have hfix : f (⟨w, hDP hw⟩, 0) = (⟨w, hDP hw⟩, 0) :=
      Prod.ext rfl (Subtype.ext (by simp [hfv, he]))
    rw [hfix, hc0]
  -- a compact set carried over `C`
  set K₁ : Set (P × I) := c ⁻¹' C
  have hK₁ : IsCompact K₁ := hc.isCompact_preimage hC
  set L := C ∪ D ∪ c '' (f ⁻¹' K₁)
  have hL : IsCompact L := (hC.union hD).union <| (((hK₁.image continuous_fst).prod
    isCompact_univ).of_isClosed_subset (hK₁.isClosed.preimage hfc)
      fun q hq => ⟨⟨f q, hq, rfl⟩, mem_univ _⟩).image hc.continuous
  have hLA : L ⊆ A := union_subset
    (union_subset hCA (hDP.trans fun x hx => hcA ⟨_, hc0 ⟨x, hx⟩⟩))
    ((image_subset_range _ _).trans hcA)
  obtain ⟨b, hb, hbA, hLb⟩ := hex L hLA hL
  have hhA : MapsTo h A A := fun w hw => by
    by_cases hr : w ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      exact hcA ⟨_, (hin q).symm⟩
    · rwa [hout w hr]
  have hmem : ∀ v, b v ∈ A := fun v => hbA (mem_range_self v)
  refine ⟨h ∘ b, ((hhc.comp_continuous hb.continuous hmem).isClosedEmbedding
    fun v w e => hb.injective (hhi (hmem v) (hmem w) e)).isEmbedding,
    ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact hhA (hbA (mem_range_self v))
  · rw [range_comp]
    intro w hw
    by_cases hr : w ∈ range c
    · obtain ⟨⟨x, t⟩, rfl⟩ := hr
      have ht : ε x ≤ (t : ℝ) := hεK (x, t) (.inl hw)
      have hd : (0 : ℝ) < 1 - ε x := by linarith [(hεI x).2]
      let s : I := ⟨((t : ℝ) - ε x) / (1 - ε x), div_nonneg (sub_nonneg.2 ht) hd.le,
        (div_le_one hd).2 (by linarith [t.2.2])⟩
      have hs : f (x, s) = (x, t) := Prod.ext rfl (Subtype.ext (by
        rw [hfv]; simp only [s]; field_simp; ring))
      exact ⟨c (x, s), hLb (.inr (mem_image_of_mem c (show f (x, s) ∈ K₁ by rwa [hs]))),
        by rw [hin, hs]⟩
    · exact ⟨w, hLb (.inl (.inl hw)), hout w hr⟩
  · refine Subset.antisymm ?_ fun w hw => ⟨?_, hDP hw⟩
    · rintro _ ⟨⟨v, rfl⟩, hv⟩
      exact hhP _ (hbA (mem_range_self v)) hv
    · obtain ⟨v, hv⟩ := hLb (.inl (.inr hw))
      exact ⟨v, by rw [comp_apply, hv, hhD w hw]⟩

end Canon
