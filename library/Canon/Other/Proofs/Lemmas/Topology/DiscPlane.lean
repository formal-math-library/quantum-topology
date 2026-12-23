import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Basic

/-!
# Extending a disc over a collar of its rim to an open disc

In a Hausdorff space let a closed disc be the set where a function is nonnegative, its rim the
zero set, and let the zero set have a collar along which the function is linear. Then the disc
extends to an open embedding of the open disc of radius two.

## Main results

* `Canon.exists_openDisc_of_collar`: the extension.
-/

noncomputable section

open Set Metric Topology Function

namespace Canon

/-- A closed disc that is a nonnegative side of a function, with a collar of its rim, lies in an
open disc in which it is the closed unit disc. -/
theorem exists_openDisc_of_collar {T : Type*} [TopologicalSpace T] [T2Space T] {H : T → ℝ}
    (hH : Continuous H) {φ₀ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → T}
    (hφ : Continuous φ₀) (hinj : Injective φ₀) (hrange : range φ₀ = {t | 0 ≤ H t})
    (hrim : ∀ p, H (φ₀ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1) {ε : ℝ} (hε : 0 < ε)
    {γ : {t : T | H t = 0} × Ioo (-1 : ℝ) 1 → T} (hγ : IsOpenEmbedding γ)
    (hγH : ∀ k h, H (γ (k, h)) = ε * h) (hγ0 : ∀ k, γ (k, ⟨0, by simp⟩) = k.1) :
    ∃ φ : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 → T, IsOpenEmbedding φ ∧
      range φ ⊆ range φ₀ ∪ range γ ∧
      (∀ (p : ball (0 : EuclideanSpace ℝ (Fin 2)) 2)
        (q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
        (p : EuclideanSpace ℝ (Fin 2)) = q → φ p = φ₀ q) ∧
      ∀ p, (H (φ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
        (0 < H (φ p) ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ < 1) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  have hmem : ∀ x : E, ‖x‖ ≤ 1 → x ∈ closedBall (0 : E) 1 := fun x hx =>
    mem_closedBall_zero_iff.2 hx
  have hdir : ∀ x : E, 1 ≤ ‖x‖ → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact (one_pos.trans_le hx).ne'
  let rim : {p : ball (0 : E) 2 | 1 ≤ ‖(p : E)‖} → {t : T | H t = 0} := fun p =>
    ⟨φ₀ ⟨‖(p.1 : E)‖⁻¹ • (p.1 : E), hmem _ (hdir _ p.2).le⟩, (hrim _).2 (hdir _ p.2)⟩
  let height : {p : ball (0 : E) 2 | 1 ≤ ‖(p : E)‖} → Ioo (-1 : ℝ) 1 := fun p =>
    ⟨1 - ‖(p.1 : E)‖, by linarith [mem_ball_zero_iff.1 p.1.2], by
      have h : (1 : ℝ) ≤ ‖(p.1 : E)‖ := p.2
      linarith⟩
  obtain ⟨φ, hin, hout⟩ : ∃ φ : ball (0 : E) 2 → T,
      (∀ (p : ball (0 : E) 2) (hp : ‖(p : E)‖ ≤ 1), φ p = φ₀ ⟨p, hmem _ hp⟩) ∧
      ∀ p : {p : ball (0 : E) 2 | 1 ≤ ‖(p : E)‖}, φ p.1 = γ (rim p, height p) := by
    refine ⟨fun p => if hp : ‖(p : E)‖ ≤ 1 then φ₀ ⟨p, hmem _ hp⟩
      else γ (rim ⟨p, (not_le.1 hp).le⟩, height ⟨p, (not_le.1 hp).le⟩),
      fun p hp => dif_pos hp, fun p => ?_⟩
    rcases (show (1 : ℝ) ≤ ‖(p.1 : E)‖ from p.2).eq_or_lt with h | h
    · simp only [dif_pos h.ge]
      rw [show height p = ⟨0, by simp⟩ from Subtype.ext (by simp [height, ← h]), hγ0]
      exact congrArg φ₀ (Subtype.ext (by simp [← h]))
    · exact dif_neg (not_le.2 h)
  have hφp : ∀ p, (H (φ p) = 0 ↔ ‖(p : E)‖ = 1) ∧ (0 < H (φ p) ↔ ‖(p : E)‖ < 1) ∧
      (H (φ p) < 0 ↔ 1 < ‖(p : E)‖) := by
    intro p
    by_cases hp : ‖(p : E)‖ ≤ 1
    · rw [hin p hp]
      have h0 : 0 ≤ H (φ₀ ⟨p, hmem _ hp⟩) := hrange.le ⟨_, rfl⟩
      refine ⟨hrim _, ?_, iff_of_false h0.not_gt hp.not_gt⟩
      rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
      exact and_congr (iff_of_true h0 hp) (eq_comm.trans (hrim _)).not
    · have hp' := not_le.1 hp
      rw [hout ⟨p, hp'.le⟩, hγH]
      show (ε * (1 - ‖(p : E)‖) = 0 ↔ _) ∧ _
      refine ⟨iff_of_false (mul_neg_of_pos_of_neg hε (by linarith)).ne hp'.ne', ?_,
        iff_of_true (mul_neg_of_pos_of_neg hε (show (1 : ℝ) - ‖(p : E)‖ < 0 by linarith)) hp'⟩
      exact iff_of_false (mul_neg_of_pos_of_neg hε
        (show (1 : ℝ) - ‖(p : E)‖ < 0 by linarith)).not_gt
        hp'.not_gt
  have hcont : Continuous φ := by
    have h1 : IsClosed {p : ball (0 : E) 2 | ‖(p : E)‖ ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {p : ball (0 : E) 2 | 1 ≤ ‖(p : E)‖} :=
      isClosed_le continuous_const (by fun_prop)
    refine continuousOn_univ.1 (((?_ : ContinuousOn φ _).union_of_isClosed ?_ h1 h2).mono
      fun p _ => (le_total ‖(p : E)‖ 1).imp id id)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hφ.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun p : {p : ball (0 : E) 2 | ‖(p : E)‖ ≤ 1} => hmem _ p.2)).congr fun p => (hin p p.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hγ.continuous.comp (Continuous.prodMk ?_ ?_)).congr fun p => (hout p).symm
      · refine ((hφ.comp (Continuous.subtype_mk ?_ _)).subtype_mk _)
        exact ((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
          fun p => (zero_lt_one.trans_le (show (1 : ℝ) ≤ ‖(p.1 : E)‖ from p.2)).ne').smul
            (continuous_subtype_val.comp continuous_subtype_val)
      · exact Continuous.subtype_mk (continuous_const.sub
          (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))) _
  have hφinj : Injective φ := by
    intro p q hpq
    have hiff : ‖(p : E)‖ ≤ 1 ↔ ‖(q : E)‖ ≤ 1 := by
      rw [← not_lt, ← not_lt (a := (1 : ℝ)), ← (hφp p).2.2, ← (hφp q).2.2, hpq]
    by_cases hp : ‖(p : E)‖ ≤ 1
    · rw [hin p hp, hin q (hiff.1 hp)] at hpq
      exact Subtype.ext (show (p : E) = q from Subtype.mk.inj (hinj hpq))
    · have hp' := (not_le.1 hp).le
      have hq' := (not_le.1 fun hq => hp (hiff.2 hq)).le
      rw [hout ⟨p, hp'⟩, hout ⟨q, hq'⟩] at hpq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hγ.injective hpq)
      have h2' : ‖(p : E)‖ = ‖(q : E)‖ := by simpa [height] using congrArg Subtype.val h2
      have h1' : ‖(p : E)‖⁻¹ • (p : E) = ‖(q : E)‖⁻¹ • (q : E) :=
        congrArg Subtype.val (hinj (congrArg Subtype.val h1))
      rw [← h2'] at h1'
      exact Subtype.ext (smul_right_injective E (inv_ne_zero (one_pos.trans_le hp').ne') h1')
  -- the image of each smaller open disc is open
  have hball : ∀ r : ℝ, 1 < r → r < 2 → IsOpen (φ '' {p | ‖(p : E)‖ < r}) := fun r hr1 hr2 => by
    have hA : IsOpen {q : {t : T | H t = 0} × Ioo (-1 : ℝ) 1 | 1 - r < (q.2 : ℝ)} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    convert (isOpen_lt continuous_const hH : IsOpen {t | 0 < H t}).union (hγ.isOpenMap _ hA) using 1
    ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases lt_or_ge ‖(p : E)‖ 1 with h | h
      · exact .inl ((hφp p).2.1.2 h)
      · refine .inr ⟨_, ?_, (hout ⟨p, h⟩).symm⟩
        show 1 - r < 1 - ‖(p : E)‖
        linarith [show ‖(p : E)‖ < r from hp]
    · intro ht
      by_cases h0 : 0 ≤ H t
      · obtain ⟨q, rfl⟩ := hrange.ge h0
        have hq := mem_closedBall_zero_iff.1 q.2
        have hq2 : (q : E) ∈ ball (0 : E) 2 := mem_ball_zero_iff.2 (by linarith)
        refine ⟨⟨q, hq2⟩, show ‖(q : E)‖ < r by linarith, ?_⟩
        rw [hin ⟨q, hq2⟩ hq]
      rcases ht with ht | ⟨⟨k, h⟩, hh, rfl⟩
      · exact absurd ht.le h0
      rw [hγH] at h0
      have hh0 : (h : ℝ) < 0 := not_le.1 fun h' => h0 (mul_nonneg hε.le h')
      obtain ⟨q, hq⟩ := hrange.ge (show 0 ≤ H k.1 from (k.2 : H k.1 = 0).ge)
      have hq1 : ‖(q : E)‖ = 1 := (hrim q).1 (hq ▸ k.2)
      have hn : ‖(1 - (h : ℝ)) • (q : E)‖ = 1 - h := by
        rw [norm_smul, hq1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hh' : 1 - r < (h : ℝ) := hh
      have hx2 : (1 - (h : ℝ)) • (q : E) ∈ ball (0 : E) 2 :=
        mem_ball_zero_iff.2 (by rw [hn]; linarith)
      have hx1 : (⟨_, hx2⟩ : ball (0 : E) 2) ∈ {p : ball (0 : E) 2 | 1 ≤ ‖(p : E)‖} := by
        rw [Set.mem_ofPred_eq]; simp only [hn]; linarith
      refine ⟨⟨_, hx2⟩, by rw [Set.mem_ofPred_eq]; simp only [hn]; linarith, ?_⟩
      rw [hout ⟨⟨_, hx2⟩, hx1⟩]
      congr 1
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · refine (congrArg φ₀ (Subtype.ext ?_)).trans hq
        show ‖(1 - (h : ℝ)) • (q : E)‖⁻¹ • ((1 - (h : ℝ)) • (q : E)) = q
        rw [hn, inv_smul_smul₀ (by linarith)]
      · show 1 - ‖(1 - (h : ℝ)) • (q : E)‖ = h
        rw [hn]; ring
  refine ⟨φ, .of_continuous_injective_isOpenMap hcont hφinj fun A hA => ?_, ?_,
    fun p q hpq => ?_, fun p => ⟨(hφp p).1, (hφp p).2.1⟩⟩
  · refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    have hp2 := mem_ball_zero_iff.1 p.2
    obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt hp2 (show (1 : ℝ) < 2 by norm_num))
    set B : Set (ball (0 : E) 2) := {q | ‖(q : E)‖ ≤ r}
    have hB : IsCompact B := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      rw [show Subtype.val '' B = closedBall (0 : E) r from Set.ext fun x =>
        ⟨fun ⟨q, hq, hqx⟩ => hqx ▸ mem_closedBall_zero_iff.2 hq, fun hx =>
          ⟨⟨x, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx).trans_lt hr2)⟩,
            mem_closedBall_zero_iff.1 hx, rfl⟩⟩]
      exact isCompact_closedBall _ _
    refine ⟨φ '' {q | ‖(q : E)‖ < r} \ φ '' (B \ A), ?_,
      (hball r ((le_max_right _ _).trans_lt hr1) hr2).sdiff
        ((hB.diff hA).image hcont).isClosed,
      ⟨p, (le_max_left _ _).trans_lt hr1, rfl⟩, fun ⟨q, hq, hqp⟩ => hq.2 (hφinj hqp ▸ hp)⟩
    rintro _ ⟨⟨q, hq, rfl⟩, hq'⟩
    exact mem_image_of_mem φ (by_contra fun h => hq' ⟨q, ⟨le_of_lt (show ‖(q : E)‖ < r from hq), h⟩,
      rfl⟩)
  · rintro _ ⟨p, rfl⟩
    by_cases hp : ‖(p : E)‖ ≤ 1
    · exact .inl ⟨_, (hin p hp).symm⟩
    · exact .inr ⟨_, (hout ⟨p, (not_le.1 hp).le⟩).symm⟩
  · rw [hin p (hpq ▸ mem_closedBall_zero_iff.1 q.2)]
    exact congrArg φ₀ (Subtype.ext hpq)

end Canon

end
