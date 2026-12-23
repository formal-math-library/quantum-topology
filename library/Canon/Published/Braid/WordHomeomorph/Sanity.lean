import Canon.Braid.Homological.HalfTwist.Sanity
import Canon.Braid.Perm
import Canon.BraidRep.Homological.PlatDisc
import Canon.Lemmas.ConfigurationSpace.DiscBraidIso
import Canon.Published.Braid.WordHomeomorph

/-!
# Tests for the homeomorphism of a braid word

* Artin's theorem: two braid words induce isotopic homeomorphisms of the punctured disc exactly
  when they represent the same braid, every homeomorphism is isotopic to that of a word, and the
  braid group is thereby isomorphic to the mapping class group.
* The homeomorphism of a word moves the punctures by the permutation of the braid. For the word
  `σ_0 σ_1` on three strands the punctures `-1/2`, `0`, `1/2` go to `0`, `1/2`, `-1/2`.
* The homeomorphism of a generator is the end of an isotopy of the disc, fixed on the boundary
  circle, along which the two punctures make half a turn counterclockwise about their midpoint.
* The total winding number of the punctures is the exponent sum of the word.
* A word can fix every puncture without being isotopic to the identity: the square of the
  generator on two strands.
* For an even number of punctures at arbitrary places of the real axis, the isotopy class of the
  transported homeomorphism is `Braid.PlatDisc.wordBraid`.
-/

namespace Published.Braid.WordHomeomorphSanity

open _root_.Braid Metric

/-- The mapping class of the homeomorphism of a word is the image of its braid under a
homomorphism that sends the generators to the classes of the half twists. -/
theorem map_mk_eq {n : ℕ} (f : BraidGroup n →* DiscBraidGroup (standardPunctures n))
    (hf : ∀ i, f (BraidGroup.σ i) = QuotientGroup.mk (halfTwist n i))
    (w : FreeGroup (Fin (n - 1))) :
    f (BraidGroup.mk n w) = QuotientGroup.mk (wordHomeomorph n w) := by
  have h : f.comp (BraidGroup.mk n) =
      (QuotientGroup.mk' (Homeomorph.isotopicToOne (discHomeoGroup (standardPunctures n)))).comp
        (wordHomeomorph n) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    show f (BraidGroup.σ i) = QuotientGroup.mk (wordHomeomorph n (FreeGroup.of i))
    rw [hf, wordHomeomorph, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun h w

/-- **Braids are mapping classes.** An isomorphism from the braid group to the mapping class group
of the punctured disc sends the braid of every word to the isotopy class of its homeomorphism. -/
theorem exists_mulEquiv_mk (n : ℕ) :
    ∃ e : BraidGroup n ≃* DiscBraidGroup (standardPunctures n),
      ∀ w, e (BraidGroup.mk n w) = QuotientGroup.mk (wordHomeomorph n w) := by
  obtain ⟨f, hf, hσ⟩ := exists_braidGroup_hom_bijective n
  exact ⟨MulEquiv.ofBijective f hf, map_mk_eq f hσ⟩

/-- Two words induce homeomorphisms that are isotopic relative to the boundary circle and the
punctures exactly when they represent the same braid. -/
theorem isotopicThrough_iff {n : ℕ} (v w : FreeGroup (Fin (n - 1))) :
    Homeomorph.IsotopicThrough (discHomeoGroup (standardPunctures n)) (wordHomeomorph n v).1
      (wordHomeomorph n w).1 ↔ BraidGroup.mk n v = BraidGroup.mk n w := by
  obtain ⟨e, he⟩ := exists_mulEquiv_mk n
  rw [← Homeomorph.mk_eq_mk_iff_isotopicThrough, ← e.injective.eq_iff, he, he]

/-- Every homeomorphism of the disc that fixes the boundary circle and permutes the punctures is
isotopic to the homeomorphism of a braid word. -/
theorem exists_isotopicThrough {n : ℕ} (h : discHomeoGroup (standardPunctures n)) :
    ∃ w : FreeGroup (Fin (n - 1)), Homeomorph.IsotopicThrough
      (discHomeoGroup (standardPunctures n)) (wordHomeomorph n w).1 h.1 := by
  obtain ⟨e, he⟩ := exists_mulEquiv_mk n
  obtain ⟨w, hw⟩ := BraidGroup.mk_surjective n (e.symm (QuotientGroup.mk h))
  refine ⟨w, Homeomorph.mk_eq_mk_iff_isotopicThrough.1 ?_⟩
  rw [← he, hw, e.apply_symm_apply]

/-- The homeomorphism of a generator rotates the disc about the midpoint of two neighbouring
punctures by half a turn that dies out before the other punctures. -/
theorem of_apply {n : ℕ} (i : Fin (n - 1)) (z : closedBall (0 : ℂ) 1) :
    ((wordHomeomorph n (FreeGroup.of i)).1 z : ℂ) =
      DiscTwist.rotate (((2 * (i : ℝ) + 2 - n) / (n + 1) : ℝ) : ℂ) (2 / ((n : ℝ) + 1))
        Real.pi z := by
  rw [wordHomeomorph, FreeGroup.lift_apply_of]
  rfl

/-- The half twists turn counterclockwise: on three strands the generator `σ_0` turns the point
`1/8` by a quarter turn about `-1/4` and sends it to `-1/4 + 3/8 i`. -/
theorem of_zero_three_apply (z : closedBall (0 : ℂ) 1) (hz : (z : ℂ) = ((1 / 8 : ℝ) : ℂ)) :
    ((wordHomeomorph 3 (FreeGroup.of 0)).1 z : ℂ) = ⟨-1 / 4, 3 / 8⟩ := by
  rw [wordHomeomorph, FreeGroup.lift_apply_of]
  exact HalfTwistSanity.halfTwist_three_apply z hz

/-- The homeomorphism of a word moves the punctures by the permutation of its braid. -/
theorem apply_standardCoord {n : ℕ} (w : FreeGroup (Fin (n - 1))) :
    ∀ (j : Fin n) (z : closedBall (0 : ℂ) 1), (z : ℂ) = standardCoord n j →
      ((wordHomeomorph n w).1 z : ℂ) =
        standardCoord n (BraidGroup.toPerm n (BraidGroup.mk n w) j) := by
  have hof : ∀ (i : Fin (n - 1)) (j : Fin n) (z : closedBall (0 : ℂ) 1),
      (z : ℂ) = standardCoord n j → ((wordHomeomorph n (FreeGroup.of i)).1 z : ℂ) =
        standardCoord n (BraidGroup.adjSwap n i j) := by
    intro i j z hz
    rw [of_apply, hz]
    have h := rotPoint_one n i true j
    rw [rotPoint, cond_true, mul_one] at h
    exact h
  induction w using FreeGroup.induction_on with
  | C1 =>
    intro j z hz
    rw [map_one, map_one, map_one]
    exact hz
  | of i =>
    intro j z hz
    rw [BraidGroup.mk_of, BraidGroup.toPerm_σ]
    exact hof i j z hz
  | inv_of i ih =>
    intro j z hz
    obtain ⟨k, rfl⟩ := (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.of i))).surjective j
    have hk : (standardCoord n k : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_standardCoord_lt k.isLt).le
    have h : (wordHomeomorph n (FreeGroup.of i)).1 ⟨_, hk⟩ = z :=
      Subtype.ext ((ih k ⟨_, hk⟩ rfl).trans hz.symm)
    rw [map_inv, map_inv, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply, ← h]
    exact congrArg Subtype.val ((wordHomeomorph n (FreeGroup.of i)).1.symm_apply_apply ⟨_, hk⟩)
  | mul v w hv hw =>
    intro j z hz
    rw [map_mul, map_mul, map_mul, Equiv.Perm.mul_apply]
    exact hv _ _ (hw j z hz)

/-- The homeomorphism of a word fixes the boundary circle. -/
theorem apply_of_norm_eq_one {n : ℕ} (w : FreeGroup (Fin (n - 1))) (z : closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ = 1) : (wordHomeomorph n w).1 z = z :=
  (wordHomeomorph n w).2.1 z hz

/-- The word `σ_0 σ_1` on three strands moves the punctures `-1/2`, `0`, `1/2` to `0`, `1/2`,
`-1/2`: the letter `σ_1` acts first. -/
theorem three_apply (z : closedBall (0 : ℂ) 1) :
    ((z : ℂ) = ((-1 / 2 : ℝ) : ℂ) →
      ((wordHomeomorph 3 (FreeGroup.of 0 * FreeGroup.of 1)).1 z : ℂ) = 0) ∧
    ((z : ℂ) = 0 → ((wordHomeomorph 3 (FreeGroup.of 0 * FreeGroup.of 1)).1 z : ℂ) =
      ((1 / 2 : ℝ) : ℂ)) ∧
    ((z : ℂ) = ((1 / 2 : ℝ) : ℂ) →
      ((wordHomeomorph 3 (FreeGroup.of 0 * FreeGroup.of 1)).1 z : ℂ) = ((-1 / 2 : ℝ) : ℂ)) := by
  have h (j k : Fin 3)
      (hjk : BraidGroup.toPerm 3 (BraidGroup.mk 3 (FreeGroup.of 0 * FreeGroup.of 1)) j = k)
      (hz : (z : ℂ) = standardCoord 3 j) :
      ((wordHomeomorph 3 (FreeGroup.of 0 * FreeGroup.of 1)).1 z : ℂ) = standardCoord 3 k :=
    hjk ▸ apply_standardCoord _ j z hz
  have e (j k : Fin 3) (hjk : BraidGroup.adjSwap 3 0 (BraidGroup.adjSwap 3 1 j) = k) :
      BraidGroup.toPerm 3 (BraidGroup.mk 3 (FreeGroup.of 0 * FreeGroup.of 1)) j = k := by
    rw [map_mul, map_mul, BraidGroup.mk_of, BraidGroup.mk_of, BraidGroup.toPerm_σ,
      BraidGroup.toPerm_σ, Equiv.Perm.mul_apply, hjk]
  refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
  · refine (h 0 1 (e _ _ (by decide)) (hz.trans ?_)).trans ?_ <;> norm_num [standardCoord]
  · refine (h 1 2 (e _ _ (by decide)) (hz.trans ?_)).trans ?_ <;> norm_num [standardCoord]
  · refine (h 2 0 (e _ _ (by decide)) (hz.trans ?_)).trans ?_ <;> norm_num [standardCoord]

/-- The total winding number of the punctures under the homeomorphism of a word is the exponent sum
of the word. -/
theorem discWinding_mk {n : ℕ} (w : FreeGroup (Fin (n - 1))) :
    discWinding (standardPunctures n) (QuotientGroup.mk (wordHomeomorph n w)) =
      BraidGroup.exponentSum n (BraidGroup.mk n w) := by
  have h : (discWinding (standardPunctures n)).comp
      ((QuotientGroup.mk' (Homeomorph.isotopicToOne (discHomeoGroup (standardPunctures n)))).comp
        (wordHomeomorph n)) = (BraidGroup.exponentSum n).comp (BraidGroup.mk n) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    show discWinding (standardPunctures n)
      (QuotientGroup.mk (FreeGroup.lift (halfTwist n) (FreeGroup.of i))) =
        BraidGroup.exponentSum n (BraidGroup.σ i)
    rw [FreeGroup.lift_apply_of, HalfTwistSanity.discWinding_halfTwist, BraidGroup.exponentSum_σ]
  exact DFunLike.congr_fun h w

/-- The square of the generator on two strands fixes both punctures, and its homeomorphism is not
isotopic to the identity relative to the boundary circle and the punctures. -/
theorem two_sq :
    (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ punctures (standardPunctures 2) →
      (wordHomeomorph 2 (FreeGroup.of 0 ^ 2)).1 z = z) ∧
    ¬ Homeomorph.IsotopicThrough (discHomeoGroup (standardPunctures 2))
      (wordHomeomorph 2 (FreeGroup.of 0 ^ 2)).1 1 := by
  constructor
  · intro z hz
    obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 hz
    refine Subtype.ext ((apply_standardCoord _ j z hj.symm).trans ?_)
    rw [map_pow, map_pow, BraidGroup.mk_of, BraidGroup.toPerm_σ, sq, BraidGroup.adjSwap,
      Equiv.swap_mul_self, Equiv.Perm.one_apply, hj]
  · intro h
    have h1 := (isotopicThrough_iff (FreeGroup.of 0 ^ 2) 1).1 (by rw [map_one]; exact h)
    have h2 := congrArg (BraidGroup.exponentSum 2) h1
    rw [map_one (BraidGroup.mk 2), map_one (BraidGroup.exponentSum 2), map_pow, map_pow,
      BraidGroup.mk_of, BraidGroup.exponentSum_σ] at h2
    exact absurd h2 (by decide)

/-- The homeomorphism of a generator is the end of an isotopy of the disc, fixed on the boundary
circle, along which the two punctures make half a turn counterclockwise about their midpoint while
the others rest. -/
theorem exists_isotopy_of {n : ℕ} (i : Fin (n - 1)) :
    ∃ φ : ℝ → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      Continuous (fun p : ℝ × closedBall (0 : ℂ) 1 => φ p.1 p.2) ∧ φ 0 = 1 ∧
      φ 1 = (wordHomeomorph n (FreeGroup.of i)).1 ∧
      (∀ (t : ℝ) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → φ t z = z) ∧
      ∀ (t : ℝ) (z : closedBall (0 : ℂ) 1),
        ((z : ℂ) = standardCoord n i → (φ t z : ℂ) = standardMid n i -
          1 / (n + 1) * Complex.exp (Real.pi * t * Complex.I)) ∧
        ((z : ℂ) = standardCoord n (i + 1) → (φ t z : ℂ) = standardMid n i +
          1 / (n + 1) * Complex.exp (Real.pi * t * Complex.I)) ∧
        ∀ j : ℕ, j ≠ i → j ≠ i + 1 → (z : ℂ) = standardCoord n j → φ t z = z := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hρ : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have hc := norm_standardMid_add_le i.isLt (two_div_le_three_div n)
  have hl : (standardCoord n i : ℂ) - standardMid n i = -(1 / (n + 1)) := by
    simp only [standardCoord, standardMid]
    push_cast
    ring
  have hr : (standardCoord n (i + 1) : ℂ) - standardMid n i = 1 / (n + 1) := by
    simp only [standardCoord, standardMid]
    push_cast
    ring
  have hnorm : ‖(1 / (n + 1) : ℂ)‖ ≤ 2 / ((n : ℝ) + 1) / 2 := by
    rw [show (1 / (n + 1) : ℂ) = ((1 / (n + 1) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact le_of_eq (by ring)
  refine ⟨fun t => DiscTwist.homeo (standardMid n i) _ hρ hc (Real.pi * t), ?_, ?_, ?_,
    fun t z hz => Subtype.ext (DiscTwist.rotate_of_norm_eq_one hρ hc _ hz),
    fun t z => ⟨fun hz => ?_, fun hz => ?_, fun j hj hj' hz => Subtype.ext ?_⟩⟩
  · exact (DiscTwist.continuous_rotate_comp _ continuous_const (by fun_prop) (by fun_prop)
      fun _ => hρ.ne').subtype_mk _
  · refine Homeomorph.ext fun z => Subtype.ext ?_
    rw [DiscTwist.homeo_apply, mul_zero, DiscTwist.rotate_zero]
    rfl
  · refine Homeomorph.ext fun z => Subtype.ext ?_
    rw [DiscTwist.homeo_apply, mul_one, of_apply]
    rfl
  · rw [DiscTwist.homeo_apply, hz, DiscTwist.rotate_of_le_half hρ _ (by rwa [hl, norm_neg]), hl]
    push_cast
    ring
  · rw [DiscTwist.homeo_apply, hz, DiscTwist.rotate_of_le_half hρ _ (by rwa [hr]), hr]
    push_cast
    ring
  · rw [DiscTwist.homeo_apply, hz]
    exact rotate_standardCoord_of_ne n hj hj' hρ (two_div_le_three_div n) _

/-- For `2n` punctures at any places `-1 < p_0 < ⋯ < p_{2n-1} < 1` the homeomorphism of a word,
carried over from the equally spaced punctures, represents the braid `Braid.PlatDisc.wordBraid` of
the word. -/
theorem wordBraid_eq {n : ℕ} (D : PlatDisc n) (w : List (Fin (2 * n - 1) × Bool)) :
    D.wordBraid w =
      QuotientGroup.mk (D.transport (wordHomeomorph (2 * n) (FreeGroup.mk w))) := by
  rw [wordHomeomorph, FreeGroup.lift_mk]
  show _ = (QuotientGroup.mk' (Homeomorph.isotopicToOne (discHomeoGroup D.marked))).comp
    D.transport _
  rw [map_list_prod, List.map_map, PlatDisc.wordBraid]
  refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
  rcases x with ⟨i, _ | _⟩
  · exact (map_inv ((QuotientGroup.mk' (Homeomorph.isotopicToOne (discHomeoGroup D.marked))).comp
      D.transport) (halfTwist (2 * n) i)).symm
  · rfl

end Published.Braid.WordHomeomorphSanity
