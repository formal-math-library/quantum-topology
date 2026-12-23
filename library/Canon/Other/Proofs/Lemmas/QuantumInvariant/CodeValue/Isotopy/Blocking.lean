import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Band
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Blocks
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.SignChanges

/-!
# Intervals that contain the common points of two families of curves

Finitely many disjoint intervals on the moving curves, read in bands about the fixed ones, which
contain all common points, split the crossings into blocks. The signed count of a block is read
off from the heights at the ends of its interval.

## Main results

* `CodeValue.IsBlocking.exists_isBlockLayout`: the block layout of the crossings.
-/

noncomputable section

open Set Function Module Filter
open scoped Manifold ContDiff Topology

namespace Canon.CodeValue

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {m m' n : ℕ} {K : Type*}
  {f : Fin m → ℝ × ℝ → F} {b : Fin m' → SimpleClosedCurve (𝓡 2) F} {D : BlockData m' m K}

/-- An interval on an upper curve for each block, with the interval of the lower curve that its
points fall in and a lift of the angle. -/
structure Intervals (K : Type*) where
  /-- The start of the interval on the upper curve. -/
  left : K → ℝ
  /-- Its end. -/
  right : K → ℝ
  /-- The start of the interval on the lower curve. -/
  low : K → ℝ
  /-- Its end. -/
  high : K → ℝ
  /-- The angle along the upper interval. -/
  lift : K → ℝ → ℝ

/-- The intervals `S` hold all common points of the curves `b` and the cores of the bands `f`,
in blocks placed as described by `D`. -/
structure IsBlocking (f : Fin m → ℝ × ℝ → F) (b : Fin m' → SimpleClosedCurve (𝓡 2) F)
    (D : BlockData m' m K) (S : Intervals K) : Prop where
  /-- An upper interval has inner points. -/
  left_lt_right : ∀ c, S.left c < S.right c
  /-- The intervals on an upper curve lie in one period. -/
  exists_upperStart : ∀ i, ∃ u, ∀ c, D.upperCircle c = i → u ≤ S.left c ∧ S.right c ≤ u + 1
  /-- The intervals on a lower curve lie in one period. -/
  exists_lowerStart : ∀ j, ∃ u, ∀ c, D.lowerCircle c = j → u ≤ S.low c ∧ S.high c ≤ u + 1
  /-- The upper intervals follow each other as ranked. -/
  upper_sep : ∀ c c', D.upperCircle c = D.upperCircle c' → c ≠ c' →
    (D.upperRank c < D.upperRank c' ∧ S.right c ≤ S.left c') ∨
      (D.upperRank c' < D.upperRank c ∧ S.right c' ≤ S.left c)
  /-- The lower intervals follow each other as ranked. -/
  lower_sep : ∀ c c', D.lowerCircle c = D.lowerCircle c' → c ≠ c' →
    (D.lowerRank c < D.lowerRank c' ∧ S.high c ≤ S.low c') ∨
      (D.lowerRank c' < D.lowerRank c ∧ S.high c' ≤ S.low c)
  /-- The lift gives the angle. -/
  lift_eq : ∀ c, ∀ t ∈ Icc (S.left c) (S.right c),
    f (D.lowerCircle c) (S.lift c t,
      bandHeight (f (D.lowerCircle c)) (b (D.upperCircle c) t)) = b (D.upperCircle c) t
  /-- The lift is differentiable inside. -/
  differentiableAt : ∀ c, ∀ t ∈ Ioo (S.left c) (S.right c), DifferentiableAt ℝ (S.lift c) t
  /-- The height is zero only inside, at angles in the lower interval. -/
  zero_mem : ∀ c, ∀ t ∈ Icc (S.left c) (S.right c),
    bandHeight (f (D.lowerCircle c)) (b (D.upperCircle c) t) = 0 →
      t ∈ Ioo (S.left c) (S.right c) ∧ S.lift c t ∈ Ioo (S.low c) (S.high c)
  /-- The angle is monotone, or the height has one zero at most. -/
  mono : ∀ c, StrictMonoOn (S.lift c) (Icc (S.left c) (S.right c)) ∨
    StrictAntiOn (S.lift c) (Icc (S.left c) (S.right c)) ∨
      {t ∈ Icc (S.left c) (S.right c) |
        bandHeight (f (D.lowerCircle c)) (b (D.upperCircle c) t) = 0}.Subsingleton
  /-- Every common point lies in an interval. -/
  cover : ∀ i j s t, b i t = f j (s, 0) → ∃ c, D.upperCircle c = i ∧ D.lowerCircle c = j ∧
    ∃ z : ℤ, t + z ∈ Icc (S.left c) (S.right c)

open Classical in
/-- The sign of a band: `1` when the crossings at which a curve rises are positive. -/
def bandSign (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) : ℤ :=
  if (exists_bandSign o he).choose then 1 else -1

variable [DecidableEq K] {S : Intervals K}

/-- The crossings with the cores form a block layout, and the count of a block is read off at the
ends of its interval. -/
theorem IsBlocking.exists_isBlockLayout (h : IsBlocking f b D S) (o : ManifoldOrientation (𝓡 2) F)
    (hf : ∀ j, IsAnnularBand (𝓡 2) (f j)) (hab : ∀ i j, ((hf j).parallel 0).IsTransverse (b i))
    {L : Layout m' m n} (hL : IsCurveLayout o (fun j => (hf j).parallel 0) b L) :
    ∃ (L' : Layout m' m n) (blk : Fin n → K), IsCurveLayout o (fun j => (hf j).parallel 0) b L' ∧
      L'.IsBlockLayout D blk ∧ ∀ c, 2 * L'.weight blk c = bandSign o (hf (D.lowerCircle c)) *
        (signOf (bandHeight (f (D.lowerCircle c)) (b (D.upperCircle c) (S.right c))) -
          signOf (bandHeight (f (D.lowerCircle c)) (b (D.upperCircle c) (S.left c)))) := by
  set y : K → ℝ → ℝ := fun c t => bandHeight (f (D.lowerCircle c)) (b (D.upperCircle c) t)
  have hzero : ∀ i j s t, b i t = f j (s, 0) → bandHeight (f j) (b i t) = 0 := fun i j s t hst =>
    by rw [hst, (hf j).bandHeight_apply]
  have hblk : ∀ p, ∃ c, D.upperCircle c = L.upperCircle p ∧ D.lowerCircle c = L.lowerCircle p ∧
      ∃ z : ℤ, L.upperTime p + z ∈ Icc (S.left c) (S.right c) := fun p =>
    h.cover _ _ _ _ (hL.eq_point p)
  choose blk hbu hbl z hz using hblk
  set t : Fin n → ℝ := fun p => L.upperTime p + z p with ht
  have hbt : ∀ p, b (L.upperCircle p) (t p) = b (L.upperCircle p) (L.upperTime p) := fun p =>
    apply_add_int _ _ _
  have hy0 : ∀ p, y (blk p) (t p) = 0 := fun p => by
    change bandHeight (f (D.lowerCircle (blk p))) (b (D.upperCircle (blk p)) (t p)) = 0
    rw [hbu, hbl, hbt]
    exact hzero _ _ _ _ (hL.eq_point p)
  have hin : ∀ p, t p ∈ Ioo (S.left (blk p)) (S.right (blk p)) ∧
      S.lift (blk p) (t p) ∈ Ioo (S.low (blk p)) (S.high (blk p)) := fun p =>
    h.zero_mem _ _ (hz p) (hy0 p)
  have hlift : ∀ p, ∃ w : ℤ, S.lift (blk p) (t p) = L.lowerTime p + w := fun p => by
    refine (hf (L.lowerCircle p)).parallel 0 |>.injective_mod _ _ ?_
    have h₁ := h.lift_eq _ _ (hz p)
    rw [show bandHeight (f (D.lowerCircle (blk p))) (b (D.upperCircle (blk p)) (t p)) = 0 from
      hy0 p, hbl, hbu, hbt, hL.eq_point p] at h₁
    exact h₁.symm
  -- one interval holds at most one name of a point
  have hsame : ∀ c c' u u', D.upperCircle c = D.upperCircle c' → u ∈ Ioo (S.left c) (S.right c) →
      u' ∈ Ioo (S.left c') (S.right c') → (∃ w : ℤ, u' = u + w) → u = u' ∧ c = c' := by
    intro c c' u u' hcc hu hu' ⟨w, hw⟩
    obtain ⟨u₀, hu₀⟩ := h.exists_upperStart (D.upperCircle c)
    obtain ⟨h₁, h₂⟩ := hu₀ c rfl
    obtain ⟨h₃, h₄⟩ := hu₀ c' hcc.symm
    have hw0 : w = 0 := int_eq_zero_of_abs_lt (abs_lt.2 ⟨by
      linarith [hu.1, hu.2, hu'.1, hu'.2], by linarith [hu.1, hu.2, hu'.1, hu'.2]⟩)
    subst hw0
    rw [Int.cast_zero, add_zero] at hw
    subst hw
    refine ⟨rfl, by_contra fun hne => ?_⟩
    rcases h.upper_sep c c' hcc hne with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
      linarith [hu.1, hu.2, hu'.1, hu'.2]
  let L' : Layout m' m n := ⟨L.upperCircle, L.lowerCircle, t, fun p => S.lift (blk p) (t p),
    L.isPositive⟩
  have hL' : IsCurveLayout o (fun j => (hf j).parallel 0) b L' := by
    refine hL.of_int_shift rfl rfl rfl (fun p => ⟨z p, rfl⟩) hlift (fun p q hpq => ?_)
      fun p q hpq => ?_
    · obtain ⟨u₀, hu₀⟩ := h.exists_upperStart (L.upperCircle p)
      obtain ⟨h₁, h₂⟩ := hu₀ _ (hbu p)
      obtain ⟨h₃, h₄⟩ := hu₀ _ ((hbu q).trans hpq.symm)
      exact abs_sub_lt_iff.2 ⟨by linarith [(hin p).1.2, (hin q).1.1],
        by linarith [(hin q).1.2, (hin p).1.1]⟩
    · obtain ⟨u₀, hu₀⟩ := h.exists_lowerStart (L.lowerCircle p)
      obtain ⟨h₁, h₂⟩ := hu₀ _ (hbl p)
      obtain ⟨h₃, h₄⟩ := hu₀ _ ((hbl q).trans hpq.symm)
      exact abs_sub_lt_iff.2 ⟨by linarith [(hin p).2.2, (hin q).2.1],
        by linarith [(hin q).2.2, (hin p).2.1]⟩
  have hcirc : ∀ {p q c}, blk p = c → blk q = c → L.upperCircle p = L.upperCircle q :=
    fun {p q c} hp hq => by rw [← hbu p, ← hbu q, hp, hq]
  -- the crossings of a block are the zeros of the height
  have hmem : ∀ c u, u ∈ Icc (S.left c) (S.right c) → y c u = 0 → ∃ p, blk p = c ∧ t p = u := by
    intro c u hu hu0
    have hpt : b (D.upperCircle c) u = f (D.lowerCircle c) (S.lift c u, 0) := by
      have := h.lift_eq c u hu
      rw [show bandHeight (f (D.lowerCircle c)) (b (D.upperCircle c) u) = 0 from hu0] at this
      exact this.symm
    obtain ⟨p, hpi, -, hp⟩ := hL.exists_crossing _ _ _ _ hpt
    rw [← hpi, ← hbt p, hpi] at hp
    obtain ⟨w, hw⟩ := (b (D.upperCircle c)).injective_mod _ _ hp
    obtain ⟨h₁, h₂⟩ := hsame _ _ _ _ ((hbu p).trans hpi) (hin p).1 (h.zero_mem c u hu hu0).1 ⟨w, hw⟩
    exact ⟨p, h₂, h₁⟩
  have hne : ∀ c u, u ∈ Icc (S.left c) (S.right c) → y c u = 0 → deriv (y c) u ≠ 0 :=
    fun c u hu hu0 => ((hf _).isTransverse_parallel_iff _ 0).1 (hab _ _) u
      ⟨_, h.lift_eq c u hu⟩ hu0
  have hcont : ∀ c, ContinuousOn (y c) (Icc (S.left c) (S.right c)) := fun c u hu =>
    ((hf _).contDiffAt_height_comp _ ⟨_, h.lift_eq c u hu⟩).continuousAt.continuousWithinAt
  have hsign : ∀ p, (L.isPositive p ↔
      (0 < deriv (y (blk p)) (t p) ↔ (exists_bandSign o (hf (D.lowerCircle (blk p)))).choose)) := by
    intro p
    have hspec := (exists_bandSign o (hf (D.lowerCircle (blk p)))).choose_spec
    have hev : ∀ᶠ u in 𝓝 (t p), f (D.lowerCircle (blk p)) (S.lift (blk p) u,
        bandHeight (f (D.lowerCircle (blk p))) (b (D.upperCircle (blk p)) u)) =
        b (D.upperCircle (blk p)) u :=
      eventually_of_mem (Icc_mem_nhds (hin p).1.1 (hin p).1.2) (h.lift_eq _)
    have hpt := hL'.eq_point p
    have := hspec _ _ _ (S.lift (blk p) (t p)) hev (h.differentiableAt _ _ (hin p).1)
      (by rw [hbu, hbl]; exact hpt.symm) (hne _ _ (hz p) (hy0 p))
    rw [← this]
    have h₁ := hL'.isPositive_iff p
    simp only [L'] at h₁
    rw [h₁, hbu p, hbl p]
  refine ⟨L', blk, hL', ⟨hL'.isSimple, fun p => (hbu p).symm, fun p => (hbl p).symm, ?_, ?_, ?_,
    ?_⟩, fun c => ?_⟩
  · intro p q hpq hne'
    rcases h.upper_sep _ _ ((hbu p).trans (hpq.trans (hbu q).symm)) hne' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact iff_of_true (show t p < t q by linarith [(hin p).1.2, (hin q).1.1]) h₁
    · exact iff_of_false (show ¬t p < t q by linarith [(hin p).1.1, (hin q).1.2]) h₁.not_gt
  · intro p q hpq hne'
    rcases h.lower_sep _ _ ((hbl p).trans (hpq.trans (hbl q).symm)) hne' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact iff_of_true (show S.lift (blk p) (t p) < S.lift (blk q) (t q) by
        linarith [(hin p).2.2, (hin q).2.1]) h₁
    · exact iff_of_false (show ¬S.lift (blk p) (t p) < S.lift (blk q) (t q) by
        linarith [(hin p).2.1, (hin q).2.2]) h₁.not_gt
  · intro c
    rcases h.mono c with hm | hm | hm
    · left
      rintro p q rfl hq hlt
      change S.lift (blk p) (t p) < S.lift (blk q) (t q)
      rw [hq]
      exact hm (hz p) (hq ▸ hz q) hlt
    · right
      rintro p q rfl hq hlt
      change S.lift (blk q) (t q) < S.lift (blk p) (t p)
      rw [hq]
      exact hm (hz p) (hq ▸ hz q) hlt
    · left
      intro p q hp hq hlt
      have := hm ⟨hp ▸ hz p, hp ▸ hy0 p⟩ ⟨hq ▸ hz q, hq ▸ hy0 q⟩
      exact absurd this hlt.ne
  · intro p q hpq hlt hbetween heq
    have hyp := hy0 q
    rw [← hpq] at hyp
    refine not_deriv_pos_iff_of_consecutive hlt ((hcont (blk p)).mono (Icc_subset_Icc (hz p).1
      (hpq ▸ (hz q).2))) (hy0 p) hyp (hne _ _ (hz p) (hy0 p))
      (hne _ _ (hpq ▸ hz q) hyp) (fun u hu hu0 => ?_) ?_
    · obtain ⟨r, hr, rfl⟩ := hmem (blk p) u
        ⟨(hz p).1.trans hu.1.le, hu.2.le.trans (hpq ▸ (hz q).2)⟩ hu0
      exact hbetween r hr hu
    · have h₁ := hsign p
      have h₂ := hsign q
      rw [← hpq, show L.isPositive q = L.isPositive p from heq.symm, h₁] at h₂
      tauto
  · -- the count
    classical
    set T := Finset.univ.filter fun p => blk p = c
    have hT : ∀ {p}, p ∈ T ↔ blk p = c := by simp [T]
    have hsum := two_mul_sum_signOf_deriv (g := y c) (T.image t) (h.left_lt_right c).le (hcont c)
      (fun u => by
        simp only [Finset.mem_image, hT]
        exact ⟨fun ⟨p, hp, hpu⟩ => by subst hp hpu; exact ⟨hz p, hy0 p⟩,
          fun hu => hmem c u hu.1 hu.2⟩)
      (fun h0 => (h.zero_mem c _ (left_mem_Icc.2 (h.left_lt_right c).le) h0).1.1.false)
      (fun h0 => (h.zero_mem c _ (right_mem_Icc.2 (h.left_lt_right c).le) h0).1.2.false)
      (fun u hu => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
        obtain rfl := hT.1 hp
        exact hne _ _ (hz p) (hy0 p))
    rw [Finset.sum_image fun p hp q hq hpq =>
      hL'.isSimple.1 p q (hcirc (hT.1 hp) (hT.1 hq)) hpq] at hsum
    change _ = bandSign o (hf (D.lowerCircle c)) * (signOf (y c (S.right c)) -
      signOf (y c (S.left c)))
    rw [← hsum, Layout.weight, mul_left_comm, Finset.mul_sum (a := bandSign o _)]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun p hp => ?_)
    obtain rfl := hT.1 hp
    have := hsign p
    show (if L.isPositive p then (1 : ℤ) else -1) =
      bandSign o (hf (D.lowerCircle (blk p))) * signOf (deriv (y (blk p)) (t p))
    by_cases hP : (exists_bandSign o (hf (D.lowerCircle (blk p)))).choose <;>
      by_cases hd : 0 < deriv (y (blk p)) (t p) <;>
      simp [bandSign, signOf, hP, hd] at this ⊢ <;> simp [this]

end Canon.CodeValue

end
