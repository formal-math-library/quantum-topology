import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralLoop
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Symmetric loops from their halves, and their deformations

Functions on the unit interval that are odd, or even, about the two ends extend to periodic ones,
so a symmetric loop may be given on the unit interval. A smooth family of symmetric loops is an
isotopy, so loops with increasing ordinates whose abscissae pass the integers in the same way have
one class in the skein algebra.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

/-- A function that is symmetric about both ends of the unit interval extends to one that is so
about all integers and is smooth. -/
lemma exists_symmetric_extension {f : ℝ → ℝ} (hf : ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f v)
    {σ α β : ℝ} (hσ : σ * σ = 1) (hα : -(σ * α) = α)
    (h0 : ∀ᶠ τ in 𝓝 (0 : ℝ), f (-τ) = σ * f τ + α)
    (h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), f (1 + τ) = σ * f (1 - τ) + β) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ v, F (-v) = σ * F v + α) ∧
      (∀ v, F (v + 2) = F v + (σ * α + β)) ∧ ∀ v ∈ Icc (0 : ℝ) 1, F =ᶠ[𝓝 v] f := by
  set D := σ * α + β
  set g : ℝ → ℝ := fun r => if 0 ≤ r then f r else σ * f (-r) + α
  set F : ℝ → ℝ := fun v => g (v - 2 * ⌊(v + 1) / 2⌋) + ⌊(v + 1) / 2⌋ * D
  have hF : ∀ (v : ℝ) (k : ℤ), -1 ≤ v - 2 * k → v - 2 * k < 1 → F v = g (v - 2 * k) + k * D := by
    intro v k h h'
    have hk : ⌊(v + 1) / 2⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    simp only [F]
    rw [hk]
  have hgpos : ∀ r, 0 ≤ r → g r = f r := fun r hr => if_pos hr
  have hgneg : ∀ r, r < 0 → g r = σ * f (-r) + α := fun r hr => if_neg hr.not_ge
  have hfone : f 1 = σ * f 1 + β := by simpa using h1.self_of_nhds
  have hfzero : f 0 = σ * f 0 + α := by simpa using h0.self_of_nhds
  have hβ : σ * β = -β := by linear_combination (-1 - σ) * hfone - f 1 * hσ
  have hshift : ∀ v, F (v + 2) = F v + D := fun v => by
    have h2 : ⌊(v + 2 + 1) / 2⌋ = ⌊(v + 1) / 2⌋ + 1 := by
      rw [show (v + 2 + 1) / 2 = (v + 1) / 2 + 1 by ring, Int.floor_add_one]
    simp only [F, h2]
    push_cast
    rw [show v + 2 - 2 * ((⌊(v + 1) / 2⌋ : ℝ) + 1) = v - 2 * ⌊(v + 1) / 2⌋ by ring]
    ring
  have hint : ∀ r ∈ Ioo (-1 : ℝ) 1, F =ᶠ[𝓝 r] g := fun r hr => by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with v hv
    rw [hF v 0 (by simpa using hv.1.le) (by simpa using hv.2)]
    simp
  have hone : F =ᶠ[𝓝 1] f := by
    have ht : Tendsto (fun v : ℝ => v - 1) (𝓝 1) (𝓝 0) := by
      simpa using (continuous_sub_right (1 : ℝ)).tendsto 1
    filter_upwards [Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 3 / 2 by norm_num),
      ht.eventually h1] with v hv hv1
    rcases lt_or_ge v 1 with hlt | hge
    · rw [hF v 0 (by simp; linarith [hv.1]) (by simpa using hlt)]
      simp [hgpos v (by linarith [hv.1])]
    · rw [hF v 1 (by push_cast; linarith) (by push_cast; linarith [hv.2]),
        hgneg _ (by push_cast; linarith [hv.2])]
      rw [show 1 + (v - 1) = v by ring] at hv1
      rw [hv1, show (1 : ℝ) - (v - 1) = -(v - 2 * ((1 : ℤ) : ℝ)) by push_cast; ring]
      push_cast
      linear_combination -hα
  have hmid : ∀ r ∈ Ico (0 : ℝ) 1, F =ᶠ[𝓝 r] f := fun r hr => by
    rcases hr.1.eq_or_lt with rfl | hpos
    · filter_upwards [hint 0 ⟨by norm_num, zero_lt_one⟩,
        (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h0] with v hv hv0
      rw [neg_neg] at hv0
      rw [hv]
      rcases le_or_gt 0 v with h | h
      · exact hgpos v h
      · rw [hgneg v h]; exact hv0.symm
    · filter_upwards [hint r ⟨by linarith, hr.2⟩, lt_mem_nhds hpos] with v hv hv'
      rw [hv, hgpos v hv'.le]
  have hnear : ∀ v ∈ Icc (0 : ℝ) 1, F =ᶠ[𝓝 v] f := fun v hv =>
    hv.2.eq_or_lt.elim (fun h => h ▸ hone) fun h => hmid v ⟨hv.1, h⟩
  have hneg : ∀ r ∈ Ioo (-1 : ℝ) 0, ContDiffAt ℝ ∞ F r := fun r hr => by
    refine ContDiffAt.congr_of_eventuallyEq ?_
      ((hint r ⟨hr.1, by linarith [hr.2]⟩).trans ((gt_mem_nhds hr.2).mono hgneg))
    exact (contDiffAt_const.mul ((hf (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).comp r
      contDiffAt_id.neg)).add contDiffAt_const
  have hper : ∀ (k : ℤ) v, F (v + 2 * k) = F v + k * D := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro v
      have := hshift (v + 2 * ((n : ℤ) : ℝ))
      rw [ih] at this
      push_cast at this ⊢
      rw [show v + 2 * ((n : ℝ) + 1) = v + 2 * n + 2 by ring, this]; ring
    | pred n ih =>
      intro v
      have := hshift (v + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ))
      rw [show v + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ) + 2 = v + 2 * ((-(n : ℤ) : ℤ) : ℝ) by
        push_cast; ring, ih] at this
      push_cast at this ⊢; linarith
  have hsmooth : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun v => by
    set k := ⌊v / 2⌋
    have a1 := Int.floor_le (v / 2)
    have a2 := Int.lt_floor_add_one (v / 2)
    have base : ContDiffAt ℝ ∞ F (v - 2 * k) ∨ ContDiffAt ℝ ∞ F (v - 2 * (k + 1 : ℤ)) := by
      rcases le_or_gt (v - 2 * k) 1 with h | h
      · exact .inl ((hf _ ⟨by linarith, h⟩).congr_of_eventuallyEq (hnear _ ⟨by linarith, h⟩))
      · exact .inr (hneg _ ⟨by push_cast; linarith, by push_cast; linarith⟩)
    have key : ∀ j : ℤ, ContDiffAt ℝ ∞ F (v - 2 * j) → ContDiffAt ℝ ∞ F v := fun j hj => by
      have e : F = fun u => F (u - 2 * j) + j * D := funext fun u => by
        rw [← hper j (u - 2 * j)]; ring_nf
      rw [e]
      exact (hj.comp v (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
    exact base.elim (key k) (key (k + 1))
  refine ⟨F, hsmooth, fun v => ?_, hshift, hnear⟩
  obtain ⟨u, hu, k, hk⟩ := SymmetricLoop.exists_reduced v
  have hu' : F u = f u := (hnear u hu).self_of_nhds
  have hFneg : F (-u) = σ * f u + α := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu
    · rw [neg_zero, hu', ← hfzero]
    · rw [hF (-1) 0 (by simp) (by simp), hgneg _ (by simp)]
      simp
    · rw [(hint (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).self_of_nhds,
        hgneg _ (by linarith [hu.1]), neg_neg]
  rcases hk with rfl | rfl
  · rw [hper, hu', show -(u + 2 * (k : ℝ)) = -u + 2 * ((-k : ℤ) : ℝ) by push_cast; ring, hper,
      hFneg]
    push_cast
    linear_combination -(k : ℝ) * hβ + (k : ℝ) * σ * hα
  · rw [hper, hFneg, show -(-u + 2 * (k : ℝ)) = u + 2 * ((-k : ℤ) : ℝ) by push_cast; ring, hper,
      hu']
    push_cast
    linear_combination (-(f u) - (k : ℝ) * α) * hσ + ((k : ℝ) + 1) * hα - (k : ℝ) * hβ

namespace SymmetricLoop

/-- A symmetric loop given on the unit interval. -/
theorem exists_of_half {f g : ℝ → ℝ} {a b : ℤ}
    (hf : ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f v) (hg : ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ g v)
    (hf0 : ∀ᶠ τ in 𝓝 (0 : ℝ), f (-τ) = 2 * a - f τ)
    (hf1 : ∀ᶠ τ in 𝓝 (0 : ℝ), f (1 + τ) = 2 * b - f (1 - τ))
    (hg0 : ∀ᶠ τ in 𝓝 (0 : ℝ), g (-τ) = g τ)
    (hg1 : ∀ᶠ τ in 𝓝 (0 : ℝ), g (1 + τ) = g (1 - τ))
    (hreg : ∀ v ∈ Ioo (0 : ℝ) 1, deriv f v ≠ 0 ∨ deriv g v ≠ 0)
    (hd0 : deriv f 0 ≠ 0) (hd1 : deriv f 1 ≠ 0)
    (hcr : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ m : ℤ, f v = m → deriv f v ≠ 0 ∧ deriv g v ≠ 0)
    (hsep : ∀ v ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1, g v = g v' → ∀ m : ℤ,
      f v' = f v + 2 * m ∨ f v' + f v = 2 * ((a : ℝ) + m) → v = v') :
    ∃ L : SymmetricLoop, L.first = a ∧ L.last = b ∧
      ∀ v ∈ Icc (0 : ℝ) 1, L.x =ᶠ[𝓝 v] f ∧ L.y =ᶠ[𝓝 v] g := by
  obtain ⟨X, hX, hXn, hXs, hXe⟩ := exists_symmetric_extension hf (σ := -1) (α := 2 * a)
    (β := 2 * b) (by norm_num) (by ring) (hf0.mono fun τ h => h.trans (by ring))
    (hf1.mono fun τ h => h.trans (by ring))
  obtain ⟨Y, hY, hYn, hYs, hYe⟩ := exists_symmetric_extension hg (σ := 1) (α := 0)
    (β := 0) (by norm_num) (by ring) (hg0.mono fun τ h => h.trans (by ring))
    (hg1.mono fun τ h => h.trans (by ring))
  have ex : ∀ v ∈ Icc (0 : ℝ) 1, X v = f v := fun v hv => (hXe v hv).self_of_nhds
  have ey : ∀ v ∈ Icc (0 : ℝ) 1, Y v = g v := fun v hv => (hYe v hv).self_of_nhds
  have dx : ∀ v ∈ Icc (0 : ℝ) 1, deriv X v = deriv f v := fun v hv => (hXe v hv).deriv_eq
  have dy : ∀ v ∈ Icc (0 : ℝ) 1, deriv Y v = deriv g v := fun v hv => (hYe v hv).deriv_eq
  refine ⟨{ x := X, y := Y, first := a, last := b, contDiff_x := hX, contDiff_y := hY
            x_neg := fun v => by rw [hXn]; ring
            x_add_two := fun v => by rw [hXs]; ring
            y_neg := fun v => by rw [hYn]; ring
            y_periodic := fun v => by rw [hYs]; ring
            regular := fun v hv => by
              rw [dx v (Ioo_subset_Icc_self hv), dy v (Ioo_subset_Icc_self hv)]
              exact hreg v hv
            deriv_zero := by rwa [dx 0 (by simp)]
            deriv_one := by rwa [dx 1 (by simp)]
            crossing := fun v hv m hm => by
              rw [dx v (Ioo_subset_Icc_self hv), dy v (Ioo_subset_Icc_self hv)]
              exact hcr v hv m (ex v (Ioo_subset_Icc_self hv) ▸ hm)
            separated := fun v hv v' hv' h m h' => by
              rw [ex v hv, ex v' hv'] at h'
              rw [ey v hv, ey v' hv'] at h
              exact hsep v hv v' hv' h m h' }, rfl, rfl, fun v hv => ⟨hXe v hv, hYe v hv⟩⟩

/-- The ordinate increases from zero to one. -/
def IsIncreasing (L : SymmetricLoop) : Prop := ∀ v ∈ Ioo (0 : ℝ) 1, 0 < deriv L.y v

lemma IsIncreasing.strictMonoOn {L : SymmetricLoop} (h : L.IsIncreasing) :
    StrictMonoOn L.y (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) L.contDiff_y.continuous.continuousOn
    (by rw [interior_Icc]; exact h)

/-- A smooth family of symmetric loops does not change the class. -/
theorem mk_eq_of_family {S : MarkedSurface} (B : LoopBand S) (L : ℝ → SymmetricLoop)
    (hX : ContDiff ℝ ∞ fun p : ℝ × ℝ => (L p.1).x p.2)
    (hY : ContDiff ℝ ∞ fun p : ℝ × ℝ => (L p.1).y p.2) :
    ClassicalSkeinAlgebra.mk ((L 0).diagram B) = ClassicalSkeinAlgebra.mk ((L 1).diagram B) := by
  refine ClassicalSkeinAlgebra.mk_eq_of_isIsotopic (.rel _ _
    ⟨fun i s => ((L s).diagram B).curve ⟨i.val, i.isLt⟩, ⟨fun i => ?_, fun s => ?_, fun i => ?_⟩,
      ?_⟩)
  · exact (B.contMDiff_path₂ (hX.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
      (hY.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))).contMDiffOn
  · exact ((L s).diagram B).isTransverse
  · exact fun _ _ => rfl
  · rfl

/-- Two loops pass the integers alike: with the same ends, on the same sides and in the same
directions. -/
structure Alike (P Q : SymmetricLoop) : Prop where
  first_eq : P.first = Q.first
  last_eq : P.last = Q.last
  zero_pos : 0 < deriv P.x 0 * deriv Q.x 0
  one_pos : 0 < deriv P.x 1 * deriv Q.x 1
  lt_iff : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ m : ℤ, (P.x v < m ↔ Q.x v < m) ∧ (m < P.x v ↔ m < Q.x v)
  pos : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ m : ℤ, P.x v = m → 0 < deriv P.x v * deriv Q.x v

lemma Alike.crossingParams_eq {P Q : SymmetricLoop} (h : Alike P Q) :
    P.crossingParams = Q.crossingParams := by
  ext v
  refine and_congr_right fun hv => exists_congr fun m => ?_
  obtain ⟨h1, h2⟩ := h.lt_iff v hv m
  simp only [le_antisymm_iff, ← not_lt, h1, h2]

lemma mix_ne_zero {a b t : ℝ} (h : 0 < a * b) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * a + t * b ≠ 0 := by
  rcases mul_pos_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) ha.le, mul_nonneg h0 hb.le]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) ha.le,
      mul_nonpos_of_nonneg_of_nonpos h0 hb.le]

/-- Loops with increasing ordinates that pass the integers alike have one class. -/
theorem Alike.mk_eq {S : MarkedSurface} (B : LoopBand S) {P Q : SymmetricLoop} (h : Alike P Q)
    (hP : P.IsIncreasing) (hQ : Q.IsIncreasing) :
    ClassicalSkeinAlgebra.mk (P.diagram B) = ClassicalSkeinAlgebra.mk (Q.diagram B) := by
  set σ := Real.smoothTransition
  have e0 : ∀ s, 0 ≤ σ s := Real.smoothTransition.nonneg
  have e1 : ∀ s, σ s ≤ 1 := Real.smoothTransition.le_one
  have hdX : ∀ s v, deriv (fun u => (1 - σ s) * P.x u + σ s * Q.x u) v =
      (1 - σ s) * deriv P.x v + σ s * deriv Q.x v := fun s v =>
    (((P.contDiff_x.differentiable (by simp) v).hasDerivAt.const_mul _).add
      ((Q.contDiff_x.differentiable (by simp) v).hasDerivAt.const_mul _)).deriv
  have hdY : ∀ s v, deriv (fun u => (1 - σ s) * P.y u + σ s * Q.y u) v =
      (1 - σ s) * deriv P.y v + σ s * deriv Q.y v := fun s v =>
    (((P.contDiff_y.differentiable (by simp) v).hasDerivAt.const_mul _).add
      ((Q.contDiff_y.differentiable (by simp) v).hasDerivAt.const_mul _)).deriv
  have hpos : ∀ s, ∀ v ∈ Ioo (0 : ℝ) 1, 0 < (1 - σ s) * deriv P.y v + σ s * deriv Q.y v :=
    fun s v hv => by
      rcases (e0 s).eq_or_lt with h0 | h0
      · rw [← h0]; simpa using hP v hv
      · nlinarith [mul_pos h0 (hQ v hv), mul_nonneg (sub_nonneg.2 (e1 s)) (hP v hv).le]
  let L : ℝ → SymmetricLoop := fun s =>
    { x := fun u => (1 - σ s) * P.x u + σ s * Q.x u
      y := fun u => (1 - σ s) * P.y u + σ s * Q.y u
      first := P.first, last := P.last
      contDiff_x := (contDiff_const.mul P.contDiff_x).add (contDiff_const.mul Q.contDiff_x)
      contDiff_y := (contDiff_const.mul P.contDiff_y).add (contDiff_const.mul Q.contDiff_y)
      x_neg := fun v => by rw [P.x_neg, Q.x_neg, h.first_eq]; ring
      x_add_two := fun v => by rw [P.x_add_two, Q.x_add_two, h.first_eq, h.last_eq]; ring
      y_neg := fun v => by rw [P.y_neg, Q.y_neg]
      y_periodic := fun v => by simp only; rw [P.y_periodic, Q.y_periodic]
      regular := fun v hv => .inr (by rw [hdY]; exact (hpos s v hv).ne')
      deriv_zero := by rw [hdX]; exact mix_ne_zero h.zero_pos (e0 s) (e1 s)
      deriv_one := by rw [hdX]; exact mix_ne_zero h.one_pos (e0 s) (e1 s)
      crossing := fun v hv m hm => by
        refine ⟨?_, by rw [hdY]; exact (hpos s v hv).ne'⟩
        obtain ⟨h1, h2⟩ := h.lt_iff v hv m
        rw [hdX]
        refine mix_ne_zero (h.pos v hv m ?_) (e0 s) (e1 s)
        rcases lt_trichotomy (P.x v) m with hlt | he | hgt
        · rcases (e0 s).eq_or_lt with h0 | h0
          · rw [← h0] at hm; linarith
          · nlinarith [mul_lt_mul_of_pos_left (h1.1 hlt) h0,
              mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 (e1 s))]
        · exact he
        · rcases (e0 s).eq_or_lt with h0 | h0
          · rw [← h0] at hm; linarith
          · nlinarith [mul_lt_mul_of_pos_left (h2.1 hgt) h0,
              mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.2 (e1 s))]
      separated := fun v hv v' hv' he _ _ => by
        by_contra hne
        have hlt : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, p < q →
            (1 - σ s) * P.y p + σ s * Q.y p < (1 - σ s) * P.y q + σ s * Q.y q :=
          fun p hp q hq hpq => by
            have a := hP.strictMonoOn hp hq hpq
            have b := hQ.strictMonoOn hp hq hpq
            rcases (e0 s).eq_or_lt with h0 | h0
            · rw [← h0]; simpa using a
            · nlinarith [mul_lt_mul_of_pos_left b h0,
                mul_le_mul_of_nonneg_left a.le (sub_nonneg.2 (e1 s))]
        rcases lt_or_gt_of_ne hne with hh | hh
        · exact (hlt v hv v' hv' hh).ne he
        · exact (hlt v' hv' v hv hh).ne he.symm }
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  have key := mk_eq_of_family B L
    (((contDiff_const.sub hσ).mul (P.contDiff_x.comp contDiff_snd)).add
      (hσ.mul (Q.contDiff_x.comp contDiff_snd)))
    (((contDiff_const.sub hσ).mul (P.contDiff_y.comp contDiff_snd)).add
      (hσ.mul (Q.contDiff_y.comp contDiff_snd)))
  refine Eq.trans ?_ (key.trans ?_)
  all_goals
    refine ClassicalSkeinAlgebra.mk_eq_of_isIsotopic (.of_image_eq ?_)
    simp [L, σ, CurveDiagram.image, CurveDiagram.component, diagram,
      Real.smoothTransition.zero, Real.smoothTransition.one]

end SymmetricLoop

end Canon.MarkedSurface

end
