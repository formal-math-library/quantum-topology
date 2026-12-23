/-
A compactification of a cusped hyperbolic manifold is its truncation.
-/
import Canon.Bridge.Proofs.Hyperbolic.Filling.Push
import Canon.Bridge.Proofs.Hyperbolic.Filling.Collars
import Canon.Bridge.Proofs.Hyperbolic.TorusEnd
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Canon.ThreeDIndex.Invariance.Proofs.CoreUniqueness.ProductEnd

/-!
# Uniqueness of the compact core

A compact space in which the orbit space of a truncated group is the complement of collared tori
is homeomorphic to the truncation, by a map that is the inclusion below given heights and carries
the band of each cusp above the height into the end of the cusp and its torus. The band of a cusp
is straightened in the coordinates of the end, where the collar of the torus is a collar of the
end of a torus times a line.

## Main results

* `SpineCalculus.exists_band`: one cusp.
* `SpineCalculus.exists_homeomorph_truncation`: the homeomorphism of the truncation.
-/

noncomputable section

open Set Function Topology
open scoped MatrixGroups

namespace SpineCalculus

open Canon Canon.UpperHalfSpace3

variable {ι κ M₀ : Type*} [Finite ι] [TopologicalSpace M₀] [CompactSpace M₀]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M₀ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M₀}
  {η : ι → ℝ} {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [Finite κ]
  {f : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 → N} (hf : IsOpenEmbedding f)
  {col : κ → Torus × Ico (0 : ℝ) 1 → N} (hcol : ∀ k, IsOpenEmbedding (col k))
  (hdisj : Pairwise fun k k' => Disjoint (range (col k)) (range (col k')))
  (hrange : range f = (⋃ k, range fun z => col k (z, ⟨0, left_mem_Ico.2 one_pos⟩))ᶜ)
  (hE : IsCuspEnds g h a b j e η E) {σ : κ ≃ ι} {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
  (hsub : ∀ k (q : Torus × Ico (0 : ℝ) 1), 0 < (q.2 : ℝ) → (q.2 : ℝ) < δ →
    col k q ∈ f '' (E (σ k) '' {p | h (σ k) < p.2}))

omit [CompactSpace M₀] [Finite κ] in
include hf hcol hdisj hrange hE hδ hsub in
/-- The end of a cusp above a height and its torus form the band of heights between that height and
the height of truncation, by a map that is the inclusion at the bottom and the torus at the top. -/
theorem exists_band (hthin : ∀ R : ι → ℝ, (∀ i, h i ≤ R i) → ∃ ε ∈ Ioc (0 : ℝ) 1,
      ∀ k (q : Torus × Ico (0 : ℝ) 1), 0 < (q.2 : ℝ) → (q.2 : ℝ) < ε →
        col k q ∈ f '' (E (σ k) '' {p | R (σ k) < p.2}))
    (l : κ) {c : ℝ} (hc : η (σ l) < c) (hch : c < h (σ l)) :
    ∃ B : C(Torus × Icc c (h (σ l)), N), Injective B ∧
      range B = f '' (E (σ l) '' {p | c ≤ p.2}) ∪
        range (fun z => col l (z, ⟨0, left_mem_Ico.2 one_pos⟩)) ∧
      (∀ z, B (z, ⟨c, le_rfl, hch.le⟩) = f (E (σ l) (z, c))) ∧
      ∀ x, (x.2 : ℝ) = h (σ l) ↔ B x ∈ range fun z => col l (z, ⟨0, left_mem_Ico.2 one_pos⟩) := by
  classical
  set i := σ l with hi
  -- the collar in the coordinates of the end, shifted so that the height `c` is zero
  let ht : ℝ → Ico (0 : ℝ) 1 := fun s => ⟨δ * Manifold3.collarHeight s,
    mul_nonneg hδ.1.le (Manifold3.collarHeight_pos s).le,
    (mul_le_of_le_one_left (Manifold3.collarHeight_pos s).le hδ.2).trans_lt
      (Manifold3.collarHeight s).2.2⟩
  have hht : ∀ s, 0 < (ht s : ℝ) ∧ (ht s : ℝ) < δ := fun s =>
    ⟨mul_pos hδ.1 (Manifold3.collarHeight_pos s), mul_lt_of_lt_one_right hδ.1
      (Manifold3.collarHeight s).2.2⟩
  have htc : Continuous ht :=
    (continuous_const.mul (continuous_subtype_val.comp
      Manifold3.isOpenEmbedding_collarHeight.continuous)).subtype_mk _
  have htlt : ∀ s t, (ht t : ℝ) < ht s ↔ s < t := fun s t => by
    show δ * _ < δ * _ ↔ _
    rw [mul_lt_mul_iff_right₀ hδ.1, lt_iff_not_ge, Manifold3.collarHeight_le_iff, not_le]
  have hsurj : ∀ r : ℝ, 0 < r → r < δ → ∃ s, (ht s : ℝ) = r := fun r h0 h1 => by
    refine ⟨Real.log ((r / δ)⁻¹ - 1), ?_⟩
    have := Manifold3.collarHeight_log (r := ⟨r / δ, (div_pos h0 hδ.1).le, (div_lt_one hδ.1).2 h1⟩)
      (div_pos h0 hδ.1)
    show δ * (Manifold3.collarHeight (Real.log ((r / δ)⁻¹ - 1)) : ℝ) = r
    rw [this]
    exact mul_div_cancel₀ r hδ.1.ne'
  let u : C(Torus × ℝ, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun q => hf.isEmbedding.toHomeomorph.symm ⟨col l (q.1, ht q.2),
      image_subset_range _ _ (hsub l _ (hht q.2).1 (hht q.2).2)⟩,
      hf.isEmbedding.toHomeomorph.symm.continuous.comp
        (((hcol l).continuous.comp (continuous_fst.prodMk (htc.comp continuous_snd))).subtype_mk _)⟩
  have hu : ∀ q, f (u q) = col l (q.1, ht q.2) := fun q =>
    congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply _)
  obtain ⟨P, hP⟩ := hE.exists_coordinates_of_mem_end u (hE.eta_lt i).le fun q => by
    obtain ⟨_, hy, hyq⟩ := hsub l (q.1, ht q.2) (hht q.2).1 (hht q.2).2
    rwa [show u q = _ from hf.injective ((hu q).trans hyq.symm)]
  let cc : Torus × ℝ → Torus × ℝ := fun q => ((P q).1, (P q).2 - c)
  let G : Torus × ℝ → N := fun p => f (E i (p.1, max (p.2 + c) c))
  have hG : Continuous G := hf.continuous.comp ((hE.continuousOn_end i).comp_continuous
    (by fun_prop) fun p => hc.trans_le (le_max_right _ _))
  have hG0 : ∀ p : Torus × ℝ, 0 ≤ p.2 → G p = f (E i (p.1, p.2 + c)) := fun p hp => by
    show f (E i (p.1, max (p.2 + c) c)) = _
    rw [max_eq_left (le_add_of_nonneg_left hp)]
  have hGi : ∀ p q : Torus × ℝ, 0 ≤ p.2 → 0 ≤ q.2 → G p = G q → p = q := fun p q hp hq e => by
    rw [hG0 p hp, hG0 q hq] at e
    have := hE.isOpenEmbedding.injective (a₁ := ⟨i, (p.1, p.2 + c), by linarith⟩)
      (a₂ := ⟨i, (q.1, q.2 + c), by linarith⟩) (hf.injective e)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 this).2))
    exact Prod.ext h1 (add_right_cancel h2)
  have hcc : ∀ q, h i - c < (cc q).2 ∧ G (cc q) = col l (q.1, ht q.2) := fun q => by
    obtain ⟨hpos, hpq⟩ := hP q
    refine ⟨show h i - c < (P q).2 - c by linarith, ?_⟩
    rw [hG0 _ (show (0 : ℝ) ≤ (P q).2 - c by linarith), ← hu q]
    exact congrArg f ((congrArg (fun t => E i ((P q).1, t)) (sub_add_cancel _ c)).trans hpq)
  have hccc : Continuous cc :=
    (continuous_fst.comp P.continuous).prodMk
      ((continuous_snd.comp P.continuous).sub continuous_const)
  have hcci : Injective cc := fun q q' e => by
    have h' := (hcol l).injective ((hcc q).2.symm.trans ((congrArg G e).trans (hcc q').2))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    refine Prod.ext h1 (le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_))
    · exact ((htlt _ _).2 hlt).ne (congrArg Subtype.val h2)
    · exact ((htlt _ _).2 hlt).ne' (congrArg Subtype.val h2)
  have hch' : ∀ p : Torus × ℝ, ∃ φ : OpenPartialHomeomorph (Torus × ℝ)
      (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source :=
    fun p => (exists_chart_height (Homeomorph.refl ℝ) p).imp fun _ hφ => hφ.1
  have hend : IsEndCollar cc := by
    refine ⟨.of_continuous_injective_isOpenMap hccc hcci
      (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3))
        (F := EuclideanSpace ℝ (Fin 3)) rfl (ι := id) continuous_id injective_id hch' hch'
        hccc hcci), fun s => ?_, fun s => ?_, fun R => ?_⟩
    · let K : Set N := range fun x : Torus × Icc (0 : ℝ) (ht s) =>
        col l (x.1, (⟨x.2, x.2.2.1, x.2.2.2.trans_lt (ht s).2.2⟩ : Ico (0 : ℝ) 1))
      have hK : IsCompact K := isCompact_range ((hcol l).continuous.comp (by fun_prop))
      have e : cc '' {q | s ≤ q.2} = {p | h i - c ≤ p.2} ∩ G ⁻¹' K := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          refine ⟨(hcc q).1.le, (q.1, ⟨ht q.2, (hht q.2).1.le,
            not_lt.1 fun hlt => (show ¬ q.2 < s from not_lt.2 hq) ((htlt _ _).1 hlt)⟩), ?_⟩
          exact (hcc q).2.symm
        · rintro ⟨hp, ⟨z, r, hr0, hr⟩, hx⟩
          have hx' : col l (z, ⟨r, hr0, hr.trans_lt (ht s).2.2⟩) = G p := hx
          have hr' : 0 < r := hr0.lt_of_ne' ((mem_range_iff_collar_pos hcol hdisj hrange l
            (z, ⟨r, hr0, hr.trans_lt (ht s).2.2⟩)).1 (by rw [hx']; exact mem_range_self _))
          obtain ⟨t, htt⟩ := hsurj r hr' (hr.trans_lt (hht s).2)
          refine ⟨(z, t), (not_lt.1 fun hlt => absurd (htt ▸ hr : (ht t : ℝ) ≤ ht s)
            (not_le.2 ((htlt _ _).2 hlt)) : s ≤ t), ?_⟩
          refine hGi _ _ (by linarith [(hcc (z, t)).1])
            (by linarith [show h i - c ≤ p.2 from hp]) ?_
          rw [(hcc (z, t)).2, ← hx']
          exact congrArg (fun y => col l (z, y)) (Subtype.ext htt)
      rw [e]
      exact (isClosed_le continuous_const continuous_snd).inter (hK.isClosed.preimage hG)
    · obtain ⟨R, hR, hRk⟩ := hE.exists_height_subset_collar hf hcol hdisj hrange (hht s).1
      obtain ⟨k, hk⟩ := hRk i
      refine ⟨R i + 1 - c, fun p hp => ?_⟩
      have hp0 : R i + 1 ≤ p.2 + c := by linarith
      obtain ⟨q, h0, h1, hq⟩ := hk (p.1, p.2 + c) (show R i ≤ p.2 + c by linarith)
      obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hsub k q h0 (h1.trans (hht s).2)
      have hki : σ k = i := ((hE.mem_image_iff (i := i) (k := σ k) (p := (p.1, p.2 + c))
        (show η i < p.2 + c by linarith [hE.eta_lt i, hR i])
        fun r hr => (hE.eta_lt _).trans hr).1
          ⟨y, hy, hf.injective (hy'.trans hq)⟩).1.symm
      obtain rfl : k = l := σ.injective hki
      obtain ⟨t, htt⟩ := hsurj q.2 h0 (h1.trans (hht s).2)
      refine ⟨(q.1, t), (not_lt.1 fun hlt => absurd (htt ▸ h1 : (ht t : ℝ) < ht s)
        (not_lt.2 ((htlt _ _).2 hlt).le) : s ≤ t), ?_⟩
      have hp' : 0 ≤ p.2 := by linarith [hR i]
      refine hGi _ _ (by linarith [(hcc (q.1, t)).1]) hp' ?_
      rw [(hcc (q.1, t)).2, hG0 p hp', ← hq]
      exact congrArg (col k) (Prod.ext rfl (Subtype.ext htt))
    · obtain ⟨ε, hε, hεR⟩ := hthin (fun i => max (h i) (R + c)) fun i => le_max_left _ _
      obtain ⟨s, hs⟩ := hsurj (min ε δ / 2) (half_pos (lt_min hε.1 hδ.1))
        ((half_lt_self (lt_min hε.1 hδ.1)).trans_le (min_le_right _ _))
      refine ⟨s, fun q hq => ?_⟩
      have hlt : (ht q.2 : ℝ) < ε := by
        have : (ht q.2 : ℝ) ≤ ht s := not_lt.1 fun hlt => (not_lt.2 hq) ((htlt _ _).1 hlt)
        linarith [min_le_left ε δ, half_lt_self (lt_min hε.1 hδ.1)]
      obtain ⟨_, ⟨y, hy, rfl⟩, hyq⟩ := hεR l (q.1, ht q.2) (hht q.2).1 hlt
      have hcc0 : 0 ≤ (cc q).2 := by linarith [(hcc q).1]
      have h3 := (hcc q).2
      rw [hG0 _ hcc0] at h3
      obtain ⟨-, hmem⟩ := (hE.mem_image_iff (i := i) (k := i) (p := ((cc q).1, (cc q).2 + c))
        (show η i < (cc q).2 + c by linarith)
        (S := {p | max (h i) (R + c) < p.2})
        fun r hr => (hE.eta_lt i).trans ((le_max_left _ _).trans_lt hr)).1
          ⟨y, hy, hf.injective (hyq.trans h3.symm)⟩
      linarith [le_max_right (h i) (R + c), show max (h i) (R + c) < (cc q).2 + c from hmem]
  obtain ⟨Ψ, θ, s₁, hΨ0, hΨ1⟩ := hend.exists_homeomorph
  have hΨnn : ∀ p : Torus × ℝ, 0 ≤ p.2 → 0 ≤ (Ψ p).2 := fun p hp => by
    by_contra hn
    have := Ψ.injective (hΨ0 _ (not_le.1 hn).le)
    rw [this] at hn
    exact hn hp
  -- the band
  set m := (c + h i) / 2 with hm
  have hcm : c < m := by linarith
  have hmh : m < h i := by linarith
  let d : ℝ := ht s₁
  let τ : ℝ → Ico (0 : ℝ) 1 := fun t => ⟨min d (max 0 (d * ((h i - t) / (h i - m)))),
    le_min (hht s₁).1.le (le_max_left _ _), (min_le_left _ _).trans_lt (ht s₁).2.2⟩
  have hτ : ∀ t, m ≤ t → t ≤ h i → (τ t : ℝ) = d * ((h i - t) / (h i - m)) := fun t h1 h2 => by
    have h3 : (h i - t) / (h i - m) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    show min d (max 0 _) = _
    rw [max_eq_right (mul_nonneg (hht s₁).1.le h3.1),
      min_eq_right (mul_le_of_le_one_right (hht s₁).1.le h3.2)]
  let B₁ : Torus × ℝ → N := fun x => G (Ψ (x.1, (x.2 - c) / (m - c)))
  let B₂ : Torus × ℝ → N := fun x => col l (θ x.1, τ x.2)
  have hmid : ∀ z : Torus, B₁ (z, m) = B₂ (z, m) := fun z => by
    show G (Ψ (z, (m - c) / (m - c))) = col l (θ z, τ m)
    rw [div_self (by linarith), hΨ1 z 1 le_rfl, sub_self, add_zero, (hcc _).2]
    refine congrArg (fun y => col l (θ z, y)) (Subtype.ext ?_)
    rw [hτ m le_rfl hmh.le, div_self (by linarith), mul_one]
  let B : Torus × ℝ → N := fun x => if x.2 ≤ m then B₁ x else B₂ x
  have hB : Continuous B := by
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun x hx => ?_
    · exact hG.comp (Ψ.continuous.comp (by fun_prop))
    · exact (hcol l).continuous.comp (by fun_prop)
    · rw [show x = (x.1, m) from Prod.ext rfl hx]
      exact hmid _
  have hlow : ∀ x : Torus × ℝ, x.2 ≤ m → B x = B₁ x := fun x hx => if_pos hx
  have hhigh : ∀ x : Torus × ℝ, m < x.2 → B x = B₂ x := fun x hx => if_neg (not_le.2 hx)
  have hzero : ∀ (z : Torus) (t : ℝ), c ≤ t → 0 ≤ (Ψ (z, (t - c) / (m - c))).2 := fun z t ht =>
    hΨnn _ (div_nonneg (by linarith) (by linarith))
  have hin : ∀ x : Torus × ℝ, c ≤ x.2 → x.2 ≤ m → B x ∈ f '' (E i '' {p | c ≤ p.2}) :=
    fun x h1 h2 => by
    rw [hlow x h2, show B₁ x = _ from hG0 _ (hzero x.1 x.2 h1)]
    exact mem_image_of_mem f (mem_image_of_mem _
      (show c ≤ (Ψ _).2 + c by linarith [hzero x.1 x.2 h1]))
  have hupper : ∀ x : Torus × ℝ, m < x.2 → x.2 < h i → ∃ u : ℝ, 1 < u ∧
      B x = G (Ψ (x.1, u)) ∧ (ht (s₁ + (u - 1)) : ℝ) = τ x.2 := fun x h1 h2 => by
    have h3 : (h i - x.2) / (h i - m) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    have h4 : (τ x.2 : ℝ) < d := by
      rw [hτ _ h1.le h2.le]
      exact mul_lt_of_lt_one_right (hht s₁).1 h3.2
    obtain ⟨t, htt⟩ := hsurj (τ x.2) (by rw [hτ _ h1.le h2.le]; exact mul_pos (hht s₁).1 h3.1)
      (h4.trans (hht s₁).2)
    have hts : s₁ < t := (htlt _ _).1 (show (ht t : ℝ) < ht s₁ by rw [htt]; exact h4)
    refine ⟨1 + (t - s₁), by linarith, ?_, by rw [← htt]; ring_nf⟩
    rw [hhigh x h1, hΨ1 _ _ (by linarith), add_sub_cancel_left, add_sub_cancel, (hcc _).2]
    exact congrArg (fun y => col l (θ x.1, y)) (Subtype.ext htt.symm)
  have htop : ∀ z, B (z, h i) = col l (θ z, ⟨0, left_mem_Ico.2 one_pos⟩) := fun z => by
    rw [hhigh (z, h i) hmh]
    refine congrArg (fun y => col l (θ z, y)) (Subtype.ext ?_)
    rw [hτ _ hmh.le le_rfl, sub_self, zero_div, mul_zero]
  have hnot : ∀ x : Torus × ℝ, c ≤ x.2 → x.2 < h i → B x ∈ range f := fun x h1 h2 => by
    rcases le_or_gt x.2 m with h3 | h3
    · exact image_subset_range _ _ (hin x h1 h3)
    · obtain ⟨u, -, hu', -⟩ := hupper x h3 h2
      exact hu' ▸ mem_range_self _
  have hoff : ∀ z, col l (z, ⟨0, left_mem_Ico.2 one_pos⟩) ∉ range f := fun z hz =>
    (mem_range_iff_collar_pos hcol hdisj hrange l _).1 hz rfl
  refine ⟨⟨fun x => B (x.1, x.2), hB.comp (by fun_prop)⟩, ?_, ?_, fun z => ?_, fun x => ?_⟩
  · rintro ⟨z, t, ht1, ht2⟩ ⟨z', t', ht1', ht2'⟩ (e : B (z, t) = B (z', t'))
    suffices hs : (z, t) = ((z', t') : Torus × ℝ) by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs
      rfl
    -- at the top, and at two levels below it
    rcases eq_or_lt_of_le ht2 with rfl | h2 <;> rcases eq_or_lt_of_le ht2' with rfl | h2'
    · rw [htop, htop] at e
      exact Prod.ext (θ.injective (Prod.ext_iff.1 ((hcol l).injective e)).1) rfl
    · exact absurd (htop z ▸ e ▸ hnot (z', t') ht1' h2') (hoff _)
    · exact absurd (htop z' ▸ e.symm ▸ hnot (z, t) ht1 h2) (hoff _)
    have hpar : ∀ w r, c ≤ r → r ≤ m → ∀ w' u, 1 < u → B (w, r) = G (Ψ (w', u)) → False :=
      fun w r h1 h3 w' u hu' e => by
      rw [hlow (w, r) h3] at e
      have := (Prod.ext_iff.1 (Ψ.injective (hGi _ _ (hzero w r h1)
        (hΨnn _ (show (0 : ℝ) ≤ u by linarith)) e))).2
      linarith [(div_le_one (show 0 < m - c by linarith)).2 (show r - c ≤ m - c by linarith)]
    rcases le_or_gt t m with h3 | h3 <;> rcases le_or_gt t' m with h3' | h3'
    · rw [hlow _ h3, hlow _ h3'] at e
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1
        (Ψ.injective (hGi _ _ (hzero z t ht1) (hzero z' t' ht1') e))
      refine Prod.ext h4 ?_
      rw [div_left_inj' (show m - c ≠ 0 by linarith)] at h5
      linarith
    · obtain ⟨u, hu', hxu, -⟩ := hupper (z', t') h3' h2'
      exact (hpar z t ht1 h3 z' u hu' (e.trans hxu)).elim
    · obtain ⟨u, hu', hxu, -⟩ := hupper (z, t) h3 h2
      exact (hpar z' t' ht1' h3' z u hu' (e.symm.trans hxu)).elim
    · rw [hhigh _ h3, hhigh _ h3'] at e
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 ((hcol l).injective e)
      refine Prod.ext (θ.injective h4) ?_
      have h6 := congrArg Subtype.val h5
      rw [hτ _ h3.le h2.le, hτ _ h3'.le h2'.le] at h6
      have := (div_left_inj' (show h i - m ≠ 0 by linarith)).1
        (mul_left_cancel₀ (hht s₁).1.ne' h6)
      linarith
  · refine subset_antisymm (range_subset_iff.2 fun ⟨z, t, ht1, ht2⟩ => ?_) ?_
    · show B (z, t) ∈ _
      rcases eq_or_lt_of_le ht2 with rfl | h2
      · exact .inr ⟨θ z, (htop z).symm⟩
      rcases le_or_gt t m with h3 | h3
      · exact .inl (hin (z, t) ht1 h3)
      · obtain ⟨u, hu', hxu, -⟩ := hupper (z, t) h3 h2
        have h0 := hΨnn (z, u) (show (0 : ℝ) ≤ u by linarith)
        refine .inl ⟨_, mem_image_of_mem _ (show
            ((Ψ (z, u)).1, (Ψ (z, u)).2 + c) ∈ {p : Torus × ℝ | c ≤ p.2}
          from show c ≤ (Ψ (z, u)).2 + c by linarith), ?_⟩
        exact (hG0 _ h0).symm.trans hxu.symm
    · rintro y (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨z, rfl⟩)
      · obtain ⟨⟨w, u⟩, hwu⟩ := Ψ.surjective (p.1, p.2 - c)
        have hp0 : 0 ≤ (Ψ (w, u)).2 := by rw [hwu]; exact sub_nonneg.2 hp
        have hu0 : 0 ≤ u := by
          by_contra hn
          rw [hΨ0 _ (not_le.1 hn).le] at hp0
          exact hn hp0
        have hGp : G (Ψ (w, u)) = f (E i p) := by
          rw [hG0 _ hp0, hwu]
          exact congrArg f (congrArg (E i) (Prod.ext rfl (sub_add_cancel _ _)))
        rcases le_or_gt u 1 with h1 | h1
        · have e : (c + u * (m - c) - c) / (m - c) = u := by
            rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (show m - c ≠ 0 by linarith)]
          have hle : u * (m - c) ≤ m - c := mul_le_of_le_one_left (by linarith) h1
          refine ⟨(w, ⟨c + u * (m - c), le_add_of_nonneg_right (mul_nonneg hu0 (by linarith)),
            by linarith⟩), ?_⟩
          show B (w, c + u * (m - c)) = _
          rw [hlow (w, c + u * (m - c)) (by linarith),
            show B₁ (w, c + u * (m - c)) = _ from congrArg (fun v => G (Ψ (w, v))) e, hGp]
        · set r : ℝ := ((ht (s₁ + (u - 1)) : Ico (0 : ℝ) 1) : ℝ) with hr
          have hrd : r < d := (htlt _ _).2 (by linarith)
          have hrd' : r / d ∈ Ioo (0 : ℝ) 1 :=
            ⟨div_pos (hht _).1 (hht s₁).1, (div_lt_one (hht s₁).1).2 hrd⟩
          have hlt : r / d * (h i - m) < h i - m := mul_lt_of_lt_one_left (by linarith) hrd'.2
          have hpos : 0 < r / d * (h i - m) := mul_pos hrd'.1 (by linarith)
          refine ⟨(w, ⟨h i - r / d * (h i - m), by linarith, by linarith⟩), ?_⟩
          show B (w, h i - r / d * (h i - m)) = _
          rw [hhigh _ (show m < h i - r / d * (h i - m) by linarith), ← hGp, hΨ1 _ _ h1.le,
            (hcc _).2]
          refine congrArg (fun y => col l (θ w, y)) (Subtype.ext ?_)
          rw [hτ _ (by linarith) (by linarith), sub_sub_cancel,
            mul_div_cancel_right₀ _ (show h i - m ≠ 0 by linarith),
            mul_div_cancel₀ _ (show d ≠ 0 from (hht s₁).1.ne')]
      · refine ⟨(θ.symm z, ⟨h i, hch.le, le_rfl⟩), ?_⟩
        show B (θ.symm z, h i) = _
        rw [htop, θ.apply_symm_apply]
  · show B (z, c) = _
    rw [hlow (z, c) hcm.le]
    show G (Ψ (z, (c - c) / (m - c))) = _
    rw [sub_self, zero_div, hΨ0 _ le_rfl, hG0 _ le_rfl, zero_add]
  · constructor
    · intro hx
      refine ⟨θ x.1, ?_⟩
      show _ = B (x.1, x.2)
      rw [hx, htop]
    · rintro ⟨z, hz⟩
      refine le_antisymm x.2.2.2 (not_lt.1 fun hlt => hoff z ?_)
      rw [show col l (z, _) = B (x.1, x.2) from hz]
      exact hnot _ x.2.2.1 hlt

include hf hcol hdisj hrange hE in
/-- **Uniqueness of the compact core.** A compact space in which the orbit space is the complement
of collared tori is homeomorphic to the truncation: below given heights by the inclusion, with the
band of each cusp going to the end of the cusp above that height and its torus, the top to the
torus, and nearly the top to above any given height. -/
theorem exists_homeomorph_truncation [T2Space M₀] (hj : IsEmbedding j) {c : ι → ℝ}
    (hc : ∀ i, η i < c i) (hch : ∀ i, c i < h i) :
    ∃ (Φ : M₀ ≃ₜ N) (σ : κ ≃ ι),
      (∀ x, j x ∉ ⋃ i, E i '' {p | c i < p.2} → Φ x = f (j x)) ∧
      (∀ l z, Φ (e (σ l) z) ∈ range fun w => col l (w, ⟨0, left_mem_Ico.2 one_pos⟩)) ∧
      (∀ i x p, j x = E i p → c i ≤ p.2 → p.2 < h i →
        Φ x ∈ f '' (E i '' {q | c i ≤ q.2})) ∧
      ∀ i R, ∃ δ < h i, ∀ x p, j x = E i p → δ < p.2 → p.2 < h i →
        Φ x ∈ f '' (E i '' {q | R < q.2}) := by
  classical
  obtain ⟨σ, -, -, -, hthin⟩ := hE.exists_equiv_collars hf hcol hdisj hrange hj.continuous
  obtain ⟨δ, hδ, hsub⟩ := hthin h fun _ => le_rfl
  choose B hBi hBr hBc hBh using fun l =>
    exists_band hf hcol hdisj hrange hE hδ hsub hthin l (hc (σ l)) (hch (σ l))
  have hmemj : ∀ i (p : Torus × ℝ), η i < p.2 → p.2 ≤ h i → E i p ∈ range j := fun i p h1 h2 =>
    (hE.mem_range_iff h1).2 h2
  -- the pieces of the truncation
  let A : Set M₀ := j ⁻¹' (⋃ i, E i '' {p | c i < p.2})ᶜ
  have hA : IsClosed A :=
    (isOpen_iUnion fun i => hE.isOpen_end (hc i).le).isClosed_compl.preimage hj.continuous
  let band : ∀ l, C(Torus × Icc (c (σ l)) (h (σ l)), M₀) := fun l =>
    ⟨fun x => hj.toHomeomorph.symm ⟨E (σ l) (x.1, x.2),
      hmemj _ _ ((hc _).trans_le x.2.2.1) x.2.2.2⟩,
      hj.toHomeomorph.symm.continuous.comp (((hE.continuousOn_end _).comp_continuous
        (by fun_prop) fun x => (hc _).trans_le x.2.2.1).subtype_mk _)⟩
  have hband : ∀ l x, j (band l x) = E (σ l) (x.1, x.2) := fun l x =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply _)
  let Dom := A ⊕ (Σ l : κ, Torus × Icc (c (σ l)) (h (σ l)))
  let π : Dom → M₀ := Sum.elim Subtype.val fun x => band x.1 x.2
  let F : Dom → N := Sum.elim (fun x => f (j x.1)) fun x => B x.1 x.2
  have hπc : Continuous π :=
    continuous_subtype_val.sumElim (continuous_sigma fun l => (band l).continuous)
  have hFc : Continuous F :=
    (hf.continuous.comp (hj.continuous.comp continuous_subtype_val)).sumElim
      (continuous_sigma fun l => (B l).continuous)
  have hin : ∀ l x p, j x = E (σ l) p → ∀ h1 : c (σ l) ≤ p.2, ∃ h2 : p.2 ≤ h (σ l),
      band l (p.1, ⟨p.2, h1, h2⟩) = x := fun l x p hx h1 =>
    ⟨(hE.mem_range_iff ((hc _).trans_le h1)).1 ⟨x, hx⟩, hj.injective ((hband l _).trans hx.symm)⟩
  have hπs : Surjective π := fun x => by
    by_cases hx : x ∈ A
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 (notMem_compl_iff.1 hx)
      obtain ⟨l, rfl⟩ := σ.surjective i
      obtain ⟨_, hb⟩ := hin l x p hpx.symm (le_of_lt hp)
      exact ⟨.inr ⟨_, _⟩, hb⟩
  have hF : ∀ d d', π d = π d' ↔ F d = F d' := by
    have hAB : ∀ (x : A) l y, x.1 = band l y ↔ f (j x.1) = B l y := fun x l y => by
      have hmem : B l y ∈ f '' (E (σ l) '' {p | c (σ l) ≤ p.2}) ∪
          range (fun z => col l (z, ⟨0, left_mem_Ico.2 one_pos⟩)) :=
        (hBr l).subset (mem_range_self y)
      constructor
      · intro e
        have hy : (y.2 : ℝ) = c (σ l) := by
          refine le_antisymm (not_lt.1 fun hlt => x.2 (mem_iUnion.2 ⟨σ l, ?_⟩)) y.2.2.1
          exact ⟨(y.1, y.2), hlt, ((congrArg j e).trans (hband l y)).symm⟩
        rw [show y = (y.1, ⟨c (σ l), le_rfl, (hch _).le⟩) from Prod.ext rfl (Subtype.ext hy),
          hBc, e, hband, hy]
      · intro e
        rcases hmem with ⟨_, ⟨p, hp, rfl⟩, hpy⟩ | ⟨z, hz⟩
        · have hjx : j x.1 = E (σ l) p := hf.injective (e.trans hpy.symm)
          have hpc : p.2 = c (σ l) := le_antisymm
            (not_lt.1 fun hlt => x.2 (mem_iUnion.2 ⟨σ l, p, hlt, hjx.symm⟩)) hp
          have hy : y = (p.1, ⟨c (σ l), le_rfl, (hch _).le⟩) :=
            hBi l (by rw [hBc, ← hpy, ← hpc])
          subst hy
          refine hj.injective ?_
          rw [hband, hjx, show p = (p.1, c (σ l)) from Prod.ext rfl hpc]
        · exact absurd (e ▸ mem_range_self (j x.1) : B l y ∈ range f) fun hyf =>
            (mem_range_iff_collar_pos hcol hdisj hrange l _).1
              (show col l (z, ⟨0, left_mem_Ico.2 one_pos⟩) ∈ range f by
                rw [← hz] at hyf; exact hyf) rfl
    intro d d'
    rcases d with x | ⟨l, y⟩ <;> rcases d' with x' | ⟨l', y'⟩
    · exact ⟨fun e => congrArg (f ∘ j) e, fun e => hj.injective (hf.injective e)⟩
    · exact hAB x l' y'
    · exact eq_comm.trans ((hAB x' l y).trans eq_comm)
    constructor
    · intro e
      have e' := congrArg j e
      rw [show π (.inr ⟨l, y⟩) = band l y from rfl, show π (.inr ⟨l', y'⟩) = band l' y' from rfl,
        hband, hband] at e'
      have := hE.isOpenEmbedding.injective
        (a₁ := ⟨σ l, (y.1, y.2), (hc _).trans_le y.2.2.1⟩)
        (a₂ := ⟨σ l', (y'.1, y'.2), (hc _).trans_le y'.2.2.1⟩) e'
      obtain rfl : l = l' := σ.injective (congrArg Sigma.fst this)
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1
        (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 this).2))
      rw [show y = y' from Prod.ext h1 (Subtype.ext h2)]
    · intro e
      change B l y = B l' y' at e
      obtain rfl : l = l' := by
        by_contra hne
        rcases (hBr l).subset (mem_range_self y) with ⟨_, ⟨p, hp, rfl⟩, hpy⟩ | ⟨z, hz⟩ <;>
          rcases (hBr l').subset (mem_range_self y') with ⟨_, ⟨q, hq, rfl⟩, hqy⟩ | ⟨w, hw⟩
        · exact hne (σ.injective ((hE.mem_image_iff ((hc _).trans_le hp)
            fun r hr => (hc _).trans_le hr).1
              ⟨q, hq, hf.injective (hqy.trans (e.symm.trans hpy.symm))⟩).1)
        · exact (mem_range_iff_collar_pos hcol hdisj hrange l'
            (w, ⟨0, left_mem_Ico.2 one_pos⟩)).1 ⟨_, hpy.trans (e.trans hw.symm)⟩ rfl
        · exact (mem_range_iff_collar_pos hcol hdisj hrange l
            (z, ⟨0, left_mem_Ico.2 one_pos⟩)).1 ⟨_, hqy.trans (e.symm.trans hz.symm)⟩ rfl
        · exact Set.disjoint_left.1 (hdisj hne) ⟨_, hz⟩ ⟨_, hw.trans e.symm⟩
      rw [hBi l e]
  have hFs : Surjective F := fun y => by
    by_cases hy : y ∈ range f
    · obtain ⟨q, rfl⟩ := hy
      by_cases hq : q ∈ ⋃ i, E i '' {p | c i < p.2}
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
        obtain ⟨l, rfl⟩ := σ.surjective i
        obtain ⟨x, hx⟩ := (hBr l).superset (.inl ⟨_, mem_image_of_mem _
          (show p ∈ {p : Torus × ℝ | c (σ l) ≤ p.2} from
            (le_of_lt (hp : c (σ l) < p.2) : c (σ l) ≤ p.2)), rfl⟩)
        exact ⟨.inr ⟨_, x⟩, hx⟩
      · obtain ⟨x, hx⟩ : q ∈ range j := by
          rw [hE.range_eq]
          exact fun hm => hq (iUnion_mono (fun i => image_mono fun p hp =>
            show c i < p.2 from (hch i).trans hp) hm)
        exact ⟨.inl ⟨x, fun hm => hq (hx ▸ hm)⟩, congrArg f hx⟩
    · rw [hrange, notMem_compl_iff, mem_iUnion] at hy
      obtain ⟨l, hl⟩ := hy
      obtain ⟨x, hx⟩ := (hBr l).superset (.inr hl)
      exact ⟨.inr ⟨l, x⟩, hx⟩
  let Φ₀ : M₀ → N := fun x => F (surjInv hπs x)
  have hΦ₀ : ∀ d, Φ₀ (π d) = F d := fun d => (hF _ _).1 (surjInv_eq hπs _)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have hΦc : Continuous Φ₀ := by
    refine ((hπc.isClosedMap.isQuotientMap hπc hπs).continuous_iff).2 ?_
    rw [show Φ₀ ∘ π = F from funext hΦ₀]
    exact hFc
  have hΦb : Bijective Φ₀ := ⟨fun x x' e => by
    obtain ⟨d, rfl⟩ := hπs x
    obtain ⟨d', rfl⟩ := hπs x'
    rw [hΦ₀, hΦ₀] at e
    exact (hF d d').2 e, fun y => (hFs y).elim fun d hd => ⟨π d, (hΦ₀ d).trans hd⟩⟩
  have hval : ∀ l x p, j x = E (σ l) p → ∀ h1 : c (σ l) ≤ p.2, ∃ h2 : p.2 ≤ h (σ l),
      Φ₀ x = B l (p.1, ⟨p.2, h1, h2⟩) := fun l x p hx h1 => by
    obtain ⟨h2, hb⟩ := hin l x p hx h1
    exact ⟨h2, (congrArg Φ₀ hb.symm).trans (hΦ₀ (.inr ⟨l, _⟩))⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ₀ hΦb) hΦc, σ,
    fun x hx => hΦ₀ (.inl ⟨x, hx⟩), fun l z => ?_, fun i x p hx h1 h2 => ?_, fun i R => ?_⟩
  · show Φ₀ (e (σ l) z) ∈ _
    have hb : band l (z, ⟨h (σ l), (hch _).le, le_rfl⟩) = e (σ l) z :=
      hj.injective ((hband l _).trans (hE.apply_torus (σ l) z).symm)
    rw [← hb, show Φ₀ (band l _) = _ from hΦ₀ (.inr ⟨l, _⟩)]
    exact (hBh l _).1 rfl
  · show Φ₀ x ∈ _
    obtain ⟨l, rfl⟩ := σ.surjective i
    obtain ⟨_, hxB⟩ := hval l x p hx h1
    rw [hxB]
    exact ((hBr l).subset (mem_range_self _)).resolve_right
      fun hm => h2.ne ((hBh l _).2 hm)
  · obtain ⟨l, rfl⟩ := σ.surjective i
    let R' := max R (c (σ l))
    have hK : IsCompact (f '' (E (σ l) '' {p | c (σ l) ≤ p.2 ∧ p.2 ≤ R'})) := by
      refine (IsCompact.image_of_continuousOn ?_ ((hE.continuousOn_end _).mono fun p hp =>
        (hc _).trans_le hp.1)).image hf.continuous
      rw [show {p : Torus × ℝ | c (σ l) ≤ p.2 ∧ p.2 ≤ R'} = univ ×ˢ Icc (c (σ l)) R' by
        ext p; simp]
      exact isCompact_univ.prod isCompact_Icc
    obtain ⟨U, V, -, hV, hU, hVh, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Torus))
      (isCompact_singleton (x := (⟨h (σ l), (hch _).le, le_rfl⟩ : Icc (c (σ l)) (h (σ l)))))
      (hK.isClosed.isOpen_compl.preimage (B l).continuous) (by
        rintro ⟨z, t⟩ ⟨-, rfl⟩ ⟨q, -, hq⟩
        obtain ⟨w, hw⟩ := (hBh l (z, ⟨h (σ l), (hch _).le, le_rfl⟩)).1 rfl
        exact (mem_range_iff_collar_pos hcol hdisj hrange l (w, _)).1 ⟨q, hq.trans hw.symm⟩ rfl)
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV _ (hVh rfl)
    refine ⟨max (c (σ l)) (h (σ l) - ε), max_lt (hch _) (sub_lt_self _ hε),
      fun x p hx h1 h2 => ?_⟩
    show Φ₀ x ∈ _
    obtain ⟨h2', hxB⟩ := hval l x p hx ((le_max_left _ _).trans h1.le)
    rw [hxB]
    have hB1 : B l (p.1, ⟨p.2, (le_max_left _ _).trans h1.le, h2'⟩) ∉
        f '' (E (σ l) '' {q | c (σ l) ≤ q.2 ∧ q.2 ≤ R'}) :=
      hUV ⟨hU trivial, hεV (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right (c (σ l)) (h (σ l) - ε)])⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, hqB⟩ := ((hBr l).subset (mem_range_self
      (p.1, ⟨p.2, (le_max_left _ _).trans h1.le, h2'⟩))).resolve_right
        fun hm => h2.ne ((hBh l _).2 hm)
    have hR : R' < q.2 := not_le.1 fun hle =>
      hB1 ⟨_, mem_image_of_mem _ (show q ∈ {q : Torus × ℝ | c (σ l) ≤ q.2 ∧ q.2 ≤ R'}
        from ⟨hq, hle⟩), hqB⟩
    exact ⟨_, mem_image_of_mem _ (show q ∈ {q : Torus × ℝ | R < q.2}
      from (le_max_left _ _).trans_lt hR), hqB⟩

end SpineCalculus

end
