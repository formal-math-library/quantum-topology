import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc
import Canon.Other.Proofs.Lemmas.Topology.DiscSquare

/-!
# The disc as a square with given corners

The closed disc is a square whose sides are four given successive arcs of the circle.

## Main results

* `Canon.exists_square_of_four_angles`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

/-- The angle at a place on a segment of angles, and its inverse place. -/
private theorem lerp_mem {a b : ℝ} (hab : a < b) (x : I) : a + x * (b - a) ∈ Icc a b :=
  ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩

private theorem exists_lerp_eq {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ x : I, a + x * (b - a) = t :=
  ⟨⟨(t - a) / (b - a), div_nonneg (by linarith [ht.1]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [ht.2])⟩, by
      show a + (t - a) / (b - a) * (b - a) = t
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
      ring⟩

/-- The closed disc is a square whose bottom, right, top and left sides are the four arcs of the
circle between successive given angles. -/
theorem exists_square_of_four_angles {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hda : d < a + 2 * Real.pi) :
    ∃ κ : I × I ≃ₜ planeDisc,
      (∀ z, ‖(κ z).1‖ = 1 ↔ (z.1 = 0 ∨ z.1 = 1) ∨ (z.2 = 0 ∨ z.2 = 1)) ∧
      (∀ x, ∃ t ∈ Icc a b, κ (x, 0) = circleToDisc (Circle.exp t)) ∧
      (∀ y, ∃ t ∈ Icc b c, κ (1, y) = circleToDisc (Circle.exp t)) ∧
      (∀ x, ∃ t ∈ Icc c d, κ (x, 1) = circleToDisc (Circle.exp t)) ∧
      ∀ y, ∃ t ∈ Icc d (a + 2 * Real.pi), κ (0, y) = circleToDisc (Circle.exp t) := by
  set Q : Set (I × I) := {z | (z.1 = 0 ∨ z.1 = 1) ∨ (z.2 = 0 ∨ z.2 = 1)}
  let r : ℝ → planeDisc := fun t => circleToDisc (Circle.exp t)
  have hrc : Continuous r := continuous_circleToDisc.comp Circle.exp.continuous
  have hinj : ∀ t ∈ Ico a (a + 2 * Real.pi), ∀ u ∈ Ico a (a + 2 * Real.pi), r t = r u → t = u :=
    fun t ht u hu h => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (injective_circleToDisc h)
      have h1 : |(k : ℝ)| < 1 := by
        have : |t - u| < 2 * Real.pi := abs_sub_lt_iff.2
          ⟨by linarith [ht.2, hu.1], by linarith [ht.1, hu.2]⟩
        rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at this
        exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 this
      obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      simpa using hk
  have hper : r (a + 2 * Real.pi) = r a := congrArg circleToDisc (Circle.periodic_exp a)
  -- the angle of a point of the boundary
  let τ : I × I → ℝ := fun z =>
    if z.2 = 0 then a + z.1 * (b - a)
    else if z.1 = 1 then b + z.2 * (c - b)
    else if z.2 = 1 then c + (σ z.1) * (d - c)
    else d + (σ z.2) * (a + 2 * Real.pi - d)
  have h0 : ∀ x : I, r (τ (x, 0)) = r (a + x * (b - a)) := fun x => congrArg r (if_pos rfl)
  have h1 : ∀ y : I, r (τ (1, y)) = r (b + y * (c - b)) := fun y => by
    by_cases hy : y = 0
    · subst hy; rw [h0]; simp
    · exact congrArg r ((if_neg hy).trans (if_pos rfl))
  have h2 : ∀ x : I, r (τ (x, 1)) = r (c + (σ x) * (d - c)) := fun x => by
    by_cases hx : x = 1
    · subst hx; rw [h1]; simp
    · exact congrArg r (((if_neg one_ne_zero).trans (if_neg hx)).trans (if_pos rfl))
  have h3 : ∀ y : I, r (τ (0, y)) = r (d + (σ y) * (a + 2 * Real.pi - d)) := fun y => by
    by_cases hy : y = 0
    · subst hy; rw [h0]; simp [hper]
    by_cases hy' : y = 1
    · subst hy'; rw [h2]; simp
    · exact congrArg r (((if_neg hy).trans (if_neg zero_ne_one)).trans (if_neg hy'))
  have hτc : ContinuousOn (fun z => r (τ z)) Q := by
    have hf : ∀ x : I, IsClosed {z : I × I | z.1 = x} :=
      fun x => isClosed_eq continuous_fst continuous_const
    have hs : ∀ x : I, IsClosed {z : I × I | z.2 = x} :=
      fun x => isClosed_eq continuous_snd continuous_const
    have e0 : ContinuousOn (fun z => r (τ z)) {z | z.2 = 0} :=
      (hrc.comp (by fun_prop : Continuous fun z : I × I => a + z.1 * (b - a))).continuousOn.congr
        fun z (hz : z.2 = 0) => by rw [show z = (z.1, 0) from Prod.ext rfl hz]; exact h0 z.1
    have e1 : ContinuousOn (fun z => r (τ z)) {z | z.1 = 1} :=
      (hrc.comp (by fun_prop : Continuous fun z : I × I => b + z.2 * (c - b))).continuousOn.congr
        fun z (hz : z.1 = 1) => by rw [show z = (1, z.2) from Prod.ext hz rfl]; exact h1 z.2
    have e2 : ContinuousOn (fun z => r (τ z)) {z | z.2 = 1} :=
      (hrc.comp (by fun_prop :
        Continuous fun z : I × I => c + (σ z.1 : I) * (d - c))).continuousOn.congr
          fun z (hz : z.2 = 1) => by rw [show z = (z.1, 1) from Prod.ext rfl hz]; exact h2 z.1
    have e3 : ContinuousOn (fun z => r (τ z)) {z | z.1 = 0} :=
      (hrc.comp (by fun_prop : Continuous fun z : I × I =>
        d + (σ z.2 : I) * (a + 2 * Real.pi - d))).continuousOn.congr
          fun z (hz : z.1 = 0) => by rw [show z = (0, z.2) from Prod.ext hz rfl]; exact h3 z.2
    exact (e3.union_of_isClosed e1 (hf 0) (hf 1)).union_of_isClosed
      (e0.union_of_isClosed e2 (hs 0) (hs 1)) ((hf 0).union (hf 1)) ((hs 0).union (hs 1))
  have hmem : ∀ z ∈ Q, τ z ∈ Icc a (a + 2 * Real.pi) ∧
      (τ z = a + 2 * Real.pi → z = (0, 0)) ∧ (z ≠ (0, 0) →
        (z.2 = 0 ∧ τ z ∈ Ioc a b) ∨ (z.1 = 1 ∧ τ z ∈ Ioc b c) ∨ (z.2 = 1 ∧ τ z ∈ Ioc c d) ∨
          (z.1 = 0 ∧ τ z ∈ Ioc d (a + 2 * Real.pi))) := by
    rintro ⟨x, y⟩ hz
    simp only [τ]
    split_ifs with hy hx hy'
    · obtain ⟨l, u⟩ := lerp_mem hab x
      refine ⟨⟨l, by linarith⟩, fun h => absurd h (by linarith), fun hne => Or.inl ⟨hy, ?_, u⟩⟩
      have hx0 : (x : ℝ) ≠ 0 := fun h => hne (Prod.ext (Subtype.ext h) hy)
      have : 0 < (x : ℝ) * (b - a) := mul_pos (x.2.1.lt_of_ne' hx0) (by linarith)
      linarith
    · obtain ⟨l, u⟩ := lerp_mem hbc y
      refine ⟨⟨by linarith, by linarith⟩, fun h => absurd h (by linarith), fun _ =>
        Or.inr (Or.inl ⟨hx, ?_, u⟩)⟩
      have : 0 < (y : ℝ) * (c - b) :=
        mul_pos (y.2.1.lt_of_ne' fun h => hy (Subtype.ext h)) (by linarith)
      linarith
    · obtain ⟨l, u⟩ := lerp_mem hcd (σ x)
      refine ⟨⟨by linarith, by linarith⟩, fun h => absurd h (by linarith), fun _ =>
        Or.inr (Or.inr (Or.inl ⟨hy', ?_, u⟩))⟩
      have hx' : ((σ x : I) : ℝ) ≠ 0 := fun h => hx (unitInterval.symm_eq_zero.1 (Subtype.ext h))
      have : 0 < ((σ x : I) : ℝ) * (d - c) := mul_pos ((σ x).2.1.lt_of_ne' hx') (by linarith)
      linarith
    · obtain ⟨l, u⟩ := lerp_mem hda (σ y)
      have hx0 : x = 0 := (hz.resolve_right fun h => h.elim hy hy').resolve_right hx
      have hy1 : ((σ y : I) : ℝ) ≠ 0 := fun h => hy' (unitInterval.symm_eq_zero.1 (Subtype.ext h))
      have : 0 < ((σ y : I) : ℝ) * (a + 2 * Real.pi - d) :=
        mul_pos ((σ y).2.1.lt_of_ne' hy1) (by linarith)
      refine ⟨⟨by linarith, u⟩, fun h => ?_, fun _ =>
        Or.inr (Or.inr (Or.inr ⟨hx0, by linarith, u⟩))⟩
      have : ((σ y : I) : ℝ) = 1 := mul_right_cancel₀ (b := a + 2 * Real.pi - d)
        (by linarith) (by linarith)
      exact absurd (unitInterval.symm_eq_one.1 (Subtype.ext this)) hy
  have hτi : InjOn (fun z => r (τ z)) Q := by
    intro z hz w hw h
    obtain ⟨hz1, hz2, hz3⟩ := hmem z hz
    obtain ⟨hw1, hw2, hw3⟩ := hmem w hw
    have h00 : ∀ v ∈ Q, r (τ v) = r a → v = ((0 : I), (0 : I)) := fun v hv hva => by
      obtain ⟨hv1, hv2, hv3⟩ := hmem v hv
      by_contra hne
      have hlt : τ v < a + 2 * Real.pi := hv1.2.lt_of_ne fun h => hne (hv2 h)
      have := hinj _ ⟨hv1.1, hlt⟩ a ⟨le_rfl, by linarith⟩ hva
      rcases hv3 hne with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [h.1]
    have ha0 : r (τ ((0 : I), (0 : I))) = r a := by rw [h0]; simp
    by_cases hz0 : z = ((0 : I), (0 : I))
    · subst hz0; exact (h00 w hw (h.symm.trans ha0)).symm
    by_cases hw0 : w = ((0 : I), (0 : I))
    · subst hw0; exact h00 z hz (h.trans ha0)
    have heq : τ z = τ w := hinj _ ⟨hz1.1, hz1.2.lt_of_ne fun h' => hz0 (hz2 h')⟩ _
      ⟨hw1.1, hw1.2.lt_of_ne fun h' => hw0 (hw2 h')⟩ h
    obtain ⟨x, y⟩ := z
    obtain ⟨x', y'⟩ := w
    rcases hz3 hz0 with ⟨e, hzi⟩ | ⟨e, hzi⟩ | ⟨e, hzi⟩ | ⟨e, hzi⟩ <;>
      rcases hw3 hw0 with ⟨e', hwi⟩ | ⟨e', hwi⟩ | ⟨e', hwi⟩ | ⟨e', hwi⟩ <;>
      first
        | linarith [hzi.1, hzi.2, hwi.1, hwi.2]
        | skip
    all_goals dsimp only at e e' ⊢
    all_goals subst e e'
    all_goals refine Prod.ext ?_ ?_
    all_goals first | rfl | skip
    · have := heq
      simp only [τ, if_true] at this
      exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hab.ne') (add_left_cancel this))
    · by_cases hy : y = 0
      · subst hy; simp [τ] at hzi
      by_cases hy' : y' = 0
      · subst hy'; simp [τ] at hwi
      simp only [τ, hy, hy', if_false, if_true] at heq
      exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hbc.ne') (add_left_cancel heq))
    · by_cases hx : x = 1
      · subst hx; simp [τ] at hzi
      by_cases hx' : x' = 1
      · subst hx'; simp [τ] at hwi
      simp only [τ, hx, hx', one_ne_zero, if_false, if_true] at heq
      exact unitInterval.symm_bijective.injective
        (Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hcd.ne') (add_left_cancel heq)))
    · by_cases hy : y = 0 ∨ y = 1
      · rcases hy with rfl | rfl
        · simp [τ] at hzi
          linarith [hzi.1]
        · simp [τ] at hzi
      by_cases hy' : y' = 0 ∨ y' = 1
      · rcases hy' with rfl | rfl
        · simp [τ] at hwi
          linarith [hwi.1]
        · simp [τ] at hwi
      rw [not_or] at hy hy'
      simp only [τ, hy.1, hy.2, hy'.1, hy'.2, zero_ne_one, if_false] at heq
      exact unitInterval.symm_bijective.injective
        (Subtype.ext (mul_right_cancel₀ (by linarith) (add_left_cancel heq)))
  -- extend over the square
  obtain ⟨D, hD, -, -, -⟩ := exists_homeomorph_square
  let ι := Complex.orthonormalBasisOneI.repr
  let h : planeDisc ≃ₜ I × I := (ι.toHomeomorph.symm.subtype (q := fun w : ℂ => w ∈ closedBall 0 1)
    (by simp)).trans D
  have hh : ∀ p, ‖p.1‖ = 1 ↔ h p ∈ Q := fun p => by
    refine Iff.trans ?_ (hD _)
    show ‖p.1‖ = 1 ↔ ‖ι.symm p.1‖ = 1
    rw [ι.symm.norm_map]
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hQ : ∀ u, h (inclusion sphere_subset_closedBall u) ∈ Q := fun u => (hh _).1 (by simp)
  have hγ : IsEmbedding fun u => r (τ (h (inclusion sphere_subset_closedBall u))) :=
    ((hτc.comp_continuous (h.continuous.comp (continuous_inclusion _)) hQ).isClosedEmbedding
      fun u v huv => inclusion_injective _ (h.injective (hτi (hQ u) (hQ v) huv))).isEmbedding
  have hrimr : ∀ t, ‖(r t).1‖ = 1 := fun t => range_circleToDisc.le (mem_range_self _)
  have hrange : range (fun u => r (τ (h (inclusion sphere_subset_closedBall u)))) =
      id '' {p : planeDisc | ‖p.1‖ = 1} := by
    rw [image_id]
    refine subset_antisymm (range_subset_iff.2 fun u => hrimr _) fun p hp => ?_
    obtain ⟨u, rfl⟩ := range_circleToDisc.ge hp
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc a (a + 2 * Real.pi), r s = r t := by
      refine ⟨toIcoMod Real.two_pi_pos a t, Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _), ?_⟩
      show circleToDisc _ = circleToDisc _
      rw [← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq]
    obtain ⟨z, hz, hzs⟩ : ∃ z ∈ Q, r (τ z) = r s := by
      rcases le_total s b with hb | hb
      · obtain ⟨x, hx⟩ := exists_lerp_eq hab ⟨hs.1, hb⟩
        exact ⟨(x, 0), Or.inr (Or.inl rfl), (h0 x).trans (congrArg r hx)⟩
      rcases le_total s c with hc | hc
      · obtain ⟨x, hx⟩ := exists_lerp_eq hbc ⟨hb, hc⟩
        exact ⟨(1, x), Or.inl (Or.inr rfl), (h1 x).trans (congrArg r hx)⟩
      rcases le_total s d with hd | hd
      · obtain ⟨x, hx⟩ := exists_lerp_eq hcd ⟨hc, hd⟩
        exact ⟨(σ x, 1), Or.inr (Or.inr rfl), (h2 _).trans (congrArg r (by simpa using hx))⟩
      · obtain ⟨x, hx⟩ := exists_lerp_eq hda ⟨hd, hs.2⟩
        exact ⟨(0, σ x), Or.inl (Or.inl rfl), (h3 _).trans (congrArg r (by simpa using hx))⟩
    refine ⟨⟨(h.symm z).1, mem_sphere_zero_iff_norm.2 ((hh _).2 (by simpa using hz))⟩, ?_⟩
    exact (congrArg (fun w => r (τ w)) (h.apply_symm_apply z)).trans (hzs.trans hst)
  obtain ⟨g, hg, hgr, hgγ⟩ := exists_disc_with_rim (g := id) IsEmbedding.id hγ hrange
  have hgs : Surjective g := range_eq_univ.1 (hgr.trans range_id)
  have : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let G : planeDisc ≃ₜ planeDisc :=
    hg.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hg.injective, hgs⟩)
  have hκ : ∀ z ∈ Q, G (h.symm z) = r (τ z) := fun z hz => by
    refine (hgγ ⟨(h.symm z).1, mem_sphere_zero_iff_norm.2 ((hh _).2 (by simpa using hz))⟩).trans ?_
    exact congrArg (fun w => r (τ w)) (h.apply_symm_apply z)
  refine ⟨h.symm.trans G, fun z => ⟨fun hn => ?_, fun hz => ?_⟩, fun x => ?_, fun y => ?_,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨u, hu⟩ := hrange.ge ⟨_, hn, rfl⟩
    have hzu : h.symm z = inclusion sphere_subset_closedBall u :=
      hg.injective (hu.symm.trans (hgγ u).symm)
    rw [← h.apply_symm_apply z, hzu]
    exact hQ u
  · show ‖(G (h.symm z)).1‖ = 1
    rw [hκ z hz]
    exact hrimr _
  · exact ⟨_, lerp_mem hab x, (hκ _ (Or.inr (Or.inl rfl))).trans (h0 x)⟩
  · exact ⟨_, lerp_mem hbc y, (hκ _ (Or.inl (Or.inr rfl))).trans (h1 y)⟩
  · exact ⟨_, lerp_mem hcd (σ x), (hκ _ (Or.inr (Or.inr rfl))).trans (h2 x)⟩
  · exact ⟨_, lerp_mem hda (σ y), (hκ _ (Or.inl (Or.inl rfl))).trans (h3 y)⟩

end Canon
