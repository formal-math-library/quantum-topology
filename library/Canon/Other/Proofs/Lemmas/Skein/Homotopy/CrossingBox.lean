import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CrossingBump
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingChange

/-!
# Crossing boxes for a delayed family

In a crossing box of a family with a static strand, the members delayed by either sign of the
bump are a crossing and the switched crossing, and outside the box the two delayed links agree.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable (I) in
/-- A framed point with its framing vector multiplied by `c`. -/
def scaleFraming (c : ℝ) (p : TangentBundle I M) : TangentBundle I M := ⟨p.proj, c • p.2⟩

namespace FramedLink

/-- A smooth family with the numbering of a link multiplies all its framings by a positive
number and keeps all points. -/
lemma exists_isSmoothFamily_scaleFraming (L : FramedLink I M) {c : ℝ} (hc : 0 < c) :
    ∃ Γ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M, IsSmoothFamily Γ ∧
      (∀ i t, Γ i (0, t) = L.band i t) ∧ (∀ i t, Γ i (1, t) = scaleFraming I c (L.band i t)) ∧
      ∀ i p, (Γ i p).proj = (L.band i p.2).proj :=
  L.exists_isSmoothFamily_rescale (ρ := fun _ _ => c) (fun _ => contDiff_const) (fun _ _ => rfl)
    fun _ _ => hc

end FramedLink

namespace Skein

/-- The crossing with the first strand moved by the multiple `σ` of the bump. -/
def signedModel (σ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 2 = σ * bend (p 0 ^ 2)} ∪ {p | p 0 = 0 ∧ p 2 = 0}

lemma signedModel_one : signedModel 1 = crossingModel := by simp [signedModel, crossingModel]

lemma signedModel_neg_one : signedModel (-1) = loweredModel := by
  simp [signedModel, loweredModel]

variable {n : ℕ}

/-- A box in which the component `i₀` of a family at times near `s₀` runs parallel to the first
axis at the height of the time and the static component `j₀` along the second axis, both with
vertical framing after scaling by `μ`; the bump at `t₀` vanishes near `u₀` if they coincide. -/
structure IsCrossingBox (Φ : Fin n → ℝ × ℝ → TangentBundle I M) (i₀ j₀ : Fin n)
    (s₀ t₀ u₀ δ m μ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  width_pos : 0 < δ
  width_lt : δ < 1 / 2
  height : |m| = μ
  height_pos : 0 < μ
  apart : i₀ = j₀ → ∀ (b : ℝ) (k : ℤ), |b| < δ → crossingBump δ t₀ (u₀ + b + k) = 0
  pointΦ : ∀ p ∈ modelBox, p 1 = 0 →
    scaleFraming I μ (Φ i₀ (s₀ + m * p 2, t₀ + δ * p 0)) = tangentMap (𝓡 3) I φ ⟨p, vertical⟩
  pointK : ∀ p ∈ modelBox, p 0 = 0 → p 2 = 0 →
    scaleFraming I μ (Φ j₀ (s₀, u₀ + δ * p 1)) = tangentMap (𝓡 3) I φ ⟨p, vertical⟩
  meets : ∀ i s t, |s - s₀| ≤ μ → (Φ i (s, t)).proj ∈ φ '' modelBox → ∃ p ∈ modelBox, ∃ k : ℤ,
    (i = i₀ ∧ p 1 = 0 ∧ t = t₀ + δ * p 0 + k ∧ s = s₀ + m * p 2) ∨
      (i = j₀ ∧ p 0 = 0 ∧ p 2 = 0 ∧ t = u₀ + δ * p 1 + k)

namespace IsCrossingBox

variable {Φ : Fin n → ℝ × ℝ → TangentBundle I M} {i₀ j₀ : Fin n} {s₀ t₀ u₀ δ m μ : ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

omit [IsManifold I ∞ M] in
lemma abs_delay_le (hm : |m| = μ) (hμ : 0 < μ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (δ t₀ t : ℝ) :
    |σ * m * crossingBump δ t₀ t| ≤ μ := by
  rw [abs_mul, abs_mul, hm, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul,
    abs_of_nonneg (crossingBump_nonneg _ _ _)]
  exact mul_le_of_le_one_right hμ.le (crossingBump_le_one _ _ _)

variable (h : IsCrossingBox Φ i₀ j₀ s₀ t₀ u₀ δ m μ φ)
  (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1)
include h

omit [IsManifold I ∞ M] in
lemma time_eq_of_near (σ b : ℝ) (k : ℤ) (hb : |b| < δ) :
    s₀ + (if j₀ = i₀ then σ * crossingBump δ t₀ (u₀ + b + k) else 0) = s₀ := by
  split_ifs with he
  · rw [h.apart he.symm b k hb, mul_zero, add_zero]
  · rw [add_zero]

omit [IsManifold I ∞ M] in
lemma abs_width_mul_lt {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) (i : Fin 3) :
    |δ * p i| < δ := by
  rw [abs_mul, abs_of_pos h.width_pos]
  exact mul_lt_of_lt_one_right h.width_pos (hp i)

include hper

lemma inter_box {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hb : IsFramedLinkBand (clock Φ i₀ s₀ (crossingBump δ t₀) (0, σ * m))) {L : FramedLink I M}
    (hL : L.support = scaleFraming I μ '' (clockLink hb).support) :
    L.support ∩ TotalSpace.proj ⁻¹' (φ '' modelBox) = localPiece φ (signedModel σ) := by
  have hm0 : m ≠ 0 := fun h0 => h.height_pos.ne' (by rw [← h.height, h0, abs_zero])
  have hBp : ∀ (p : EuclideanSpace ℝ (Fin 3)) (k : ℤ), |p 0| < 1 →
      crossingBump δ t₀ (t₀ + δ * p 0 + k) = bend (p 0 ^ 2) := fun p k hp => by
    rw [crossingBump_add δ t₀ ?_ k, mul_div_cancel_left₀ _ h.width_pos.ne']
    rw [abs_mul, abs_of_pos h.width_pos]
    exact (mul_lt_of_lt_one_right h.width_pos hp).trans h.width_lt
  have hP : ∀ i s t (k : ℤ), Φ i (s, t + k) = Φ i (s, t) := fun i s t k => by
    simpa using (hper i s).int_mul k t
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hzb⟩
    rw [hL] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨i, t, rfl⟩ : ∃ (i : Fin n) (t : ℝ),
        clock Φ i₀ s₀ (crossingBump δ t₀) (0, σ * m) i t = w := by
      obtain ⟨i, t, e⟩ := mem_iUnion.1 hw
      exact ⟨i, t, e⟩
    change (clock Φ i₀ s₀ (crossingBump δ t₀) (0, σ * m) i t).proj ∈ φ '' modelBox at hzb
    simp only [clock, add_zero] at hzb
    have hs : |s₀ + (if i = i₀ then σ * m * crossingBump δ t₀ t else 0) - s₀| ≤ μ := by
      rw [add_sub_cancel_left]
      split_ifs
      · exact abs_delay_le h.height h.height_pos hσ _ _ _
      · rw [abs_zero]; exact h.height_pos.le
    obtain ⟨p, hp, k, ⟨rfl, h1, rfl, hs'⟩ | ⟨rfl, h0, h2, rfl⟩⟩ := h.meets i _ t hs hzb
    · rw [if_pos rfl, add_right_inj, hBp p k (hp 0)] at hs'
      have h2 : p 2 = σ * bend (p 0 ^ 2) := mul_left_cancel₀ hm0 (by linarith)
      refine ⟨p, ⟨.inl ⟨h1, h2⟩, hp⟩, (h.pointΦ p hp h1).symm.trans (congrArg _ ?_)⟩
      simp only [clock, if_true, add_zero, hBp p k (hp 0), hP, h2]
      congr 3; ring
    · refine ⟨p, ⟨.inr ⟨h0, h2⟩, hp⟩, (h.pointK p hp h0 h2).symm.trans (congrArg _ ?_)⟩
      simp only [clock, add_zero, h.time_eq_of_near _ _ _ (h.abs_width_mul_lt hp 1), hP]
  · rintro _ ⟨p, ⟨hS, hp⟩, rfl⟩
    refine ⟨?_, p, hp, rfl⟩
    rw [hL]
    rcases hS with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · refine ⟨clock Φ i₀ s₀ (crossingBump δ t₀) (0, σ * m) i₀ (t₀ + δ * p 0),
        mem_iUnion.2 ⟨i₀, _, rfl⟩, ?_⟩
      refine (congrArg _ ?_).trans (h.pointΦ p hp h1)
      have := hBp p 0 (hp 0)
      simp only [Int.cast_zero, add_zero] at this
      simp only [clock, if_true, add_zero, this, h2]
      congr 2; ring
    · refine ⟨clock Φ i₀ s₀ (crossingBump δ t₀) (0, σ * m) j₀ (u₀ + δ * p 1),
        mem_iUnion.2 ⟨j₀, _, rfl⟩, (congrArg _ ?_).trans (h.pointK p hp h0 h2)⟩
      have := h.time_eq_of_near (σ * m) (δ * p 1) 0 (h.abs_width_mul_lt hp 1)
      simp only [Int.cast_zero, add_zero] at this
      simp only [clock, add_zero, this]

lemma diff_box {σ σ' : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hb : IsFramedLinkBand (clock Φ i₀ s₀ (crossingBump δ t₀) (0, σ * m)))
    (hb' : IsFramedLinkBand (clock Φ i₀ s₀ (crossingBump δ t₀) (0, σ' * m)))
    {L L' : FramedLink I M}
    (hL : L.support = scaleFraming I μ '' (clockLink hb).support)
    (hL' : L'.support = scaleFraming I μ '' (clockLink hb').support) :
    L.support \ TotalSpace.proj ⁻¹' (φ '' modelBox) ⊆ L'.support := by
  rintro z ⟨hz, hout⟩
  rw [hL] at hz
  rw [hL']
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨i, t, rfl⟩ : ∃ (i : Fin n) (t : ℝ),
      clock Φ i₀ s₀ (crossingBump δ t₀) (0, σ * m) i t = w := by
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hw
    exact ⟨i, t, e⟩
  refine ⟨clock Φ i₀ s₀ (crossingBump δ t₀) (0, σ' * m) i t, mem_iUnion.2 ⟨i, t, rfl⟩,
    congrArg (scaleFraming I μ) ?_⟩
  show clock Φ i₀ s₀ (crossingBump δ t₀) (0, σ' * m) i t =
    clock Φ i₀ s₀ (crossingBump δ t₀) (0, σ * m) i t
  by_cases hi : i = i₀
  · subst i
    rcases crossingBump_cases h.width_pos t₀ t with h0 | ⟨b, k, hbδ, rfl, hBv⟩
    · simp [clock, h0]
    · exfalso
      set p : EuclideanSpace ℝ (Fin 3) := !₂[b / δ, 0, σ * bend ((b / δ) ^ 2)]
      have hp0 : |b / δ| < 1 := by
        rw [abs_div, abs_of_pos h.width_pos, div_lt_one h.width_pos]
        linarith [h.width_pos]
      have hp : p ∈ modelBox := fun l => by
        fin_cases l
        · exact hp0
        · simp [p]
        · show |σ * bend ((b / δ) ^ 2)| < 1
          rw [abs_mul, abs_of_nonneg (bend_nonneg _)]
          rcases hσ with rfl | rfl <;> simp <;> linarith [bend_le ((b / δ) ^ 2)]
      refine hout ⟨p, hp, ?_⟩
      refine (congrArg TotalSpace.proj (h.pointΦ p hp rfl)).symm.trans ?_
      have hP : ∀ s, Φ i₀ (s, t₀ + b + k) = Φ i₀ (s, t₀ + b) := fun s => by
        simpa using (hper i₀ s).int_mul k (t₀ + b)
      show (Φ i₀ _).proj = (Φ i₀ _).proj
      rw [hP]
      congr 3
      · rw [if_pos rfl, hBv]; simp [p]; ring
      · simp [p, mul_div_cancel₀ _ h.width_pos.ne']
  · simp [clock, hi]

/-- The two delays form a crossing and a switched crossing with a common rest. -/
theorem exists_agreesWith
    (hbp : IsFramedLinkBand (clock Φ i₀ s₀ (crossingBump δ t₀) (0, 1 * m)))
    (hbm : IsFramedLinkBand (clock Φ i₀ s₀ (crossingBump δ t₀) (0, -1 * m)))
    {Lp Lm : FramedLink I M}
    (hp : Lp.support = scaleFraming I μ '' (clockLink hbp).support)
    (hm : Lm.support = scaleFraming I μ '' (clockLink hbm).support) :
    ∃ C : Set (TangentBundle I M),
      AgreesWith φ C crossingModel Lp ∧ AgreesWith φ C loweredModel Lm := by
  have h1 := h.inter_box hper (.inl rfl) hbp hp
  have h2 := h.inter_box hper (.inr rfl) hbm hm
  rw [signedModel_one] at h1
  rw [signedModel_neg_one] at h2
  set C := Lp.support \ TotalSpace.proj ⁻¹' (φ '' modelBox)
  have hC : Lm.support \ TotalSpace.proj ⁻¹' (φ '' modelBox) = C :=
    Set.Subset.antisymm (fun z hz => ⟨h.diff_box hper (.inr rfl) hbm hbp hm hp hz, hz.2⟩)
      fun z hz => ⟨h.diff_box hper (.inl rfl) hbp hbm hp hm hz, hz.2⟩
  have hdisj : Disjoint (TotalSpace.proj '' C) (φ '' modelBox) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨-, hz⟩, rfl⟩ hz'
    exact hz hz'
  exact ⟨C, ⟨hdisj, by rw [← h1, sdiff_union_inter]⟩,
    ⟨hdisj, by rw [← h2, ← hC, sdiff_union_inter]⟩⟩

end IsCrossingBox

end Skein

end Canon
