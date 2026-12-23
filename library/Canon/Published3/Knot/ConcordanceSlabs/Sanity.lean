/-
Tests for the elementary slabs of a cobordism and for the count of its critical points.
-/
import Canon.Lemmas.Bordism.CoveringEuler
import Canon.Lemmas.Knot.Concordance.AnnulusSlicing
import Canon.Lemmas.Knot.Concordance.GenericHeight
import Canon.Lemmas.Knot.DippedAnnulus
import Canon.Lemmas.Links3.Knot.ConcordanceSlabs
import Canon.Lemmas.Manifold.IntervalMorse
import Canon.Published3.Knot.ConcordanceSlabs

/-!
# Tests for the elementary slabs of a cobordism

* Every two-dimensional cobordism can be cut into elementary cobordisms.  Any two concordant knots
  are joined by a concordance whose annulus is cut by levels of the height.
* The interval is a cobordism from one point to another, without critical points, and a cobordism
  from two points to the empty set, with one critical point.
* The dipped annulus with a maximum and a minimum is not one elementary cobordism; an annulus with a
  circle of critical points, and an interval with a degenerate critical point, cannot be cut into
  elementary cobordisms.
* The signed number of critical points of a Morse function on a surface is the Euler characteristic.
  For `a x² + b y²` it is the sign of `a b`.
-/

namespace Published3.ConcordanceSlabsSanity

open BordismB Knot Manifold Set
open scoped Manifold ContDiff

/-! ### Surfaces -/

section Surface

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N}

/-- The levels of a slicing of a surface, in the sense of Moore and Segal, cut it into elementary
cobordisms. -/
theorem isElementaryCut_level {f : AdaptedMorseFunction W} {p q : ℕ}
    {oin : Fin p ≃ ConnectedComponents M.carrier} {oout : Fin q ≃ ConnectedComponents N.carrier}
    (s : f.Slicing oin oout) : IsElementaryCut (𝓡∂ 2) f.toFun s.level where
  contMDiff := f.contMDiff_toFun
  strictMono := s.strictMono_level
  mem_Icc := by
    rw [s.level_zero, s.level_last]
    exact f.mem_Icc
  isBoundaryPoint_iff x := by
    rw [s.level_zero, s.level_last]
    refine (Set.ext_iff.1 W.boundary_eq x).trans ?_
    rw [← f.preimage_zero, ← f.preimage_one]
    rfl
  nondegenerate := f.nondegenerate
  ne := s.regular
  subsingleton i := by
    rintro x hx y hy
    rcases s.existsUnique_critical i with h | ⟨-, h⟩
    · exact h.unique hx hy
    · exact absurd hx.1 (h x)

/-- A Morse function on a surface whose critical values are distinct cuts the surface into
elementary cobordisms, along suitable levels. -/
theorem exists_isElementaryCut (f : AdaptedMorseFunction W) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ), IsElementaryCut (𝓡∂ 2) f.toFun t := by
  classical
  obtain ⟨s⟩ := f.nonempty_slicing (Fintype.equivFin (ConnectedComponents M.carrier)).symm
    (Fintype.equivFin (ConnectedComponents N.carrier)).symm
  exact ⟨_, _, isElementaryCut_level s⟩

/-- Every two-dimensional cobordism can be cut into elementary cobordisms. -/
theorem exists_isElementaryCut_surface (W : BordismB M N) :
    ∃ (f : W.carrier → ℝ) (n : ℕ) (t : Fin (n + 1) → ℝ), IsElementaryCut (𝓡∂ 2) f t := by
  obtain ⟨f⟩ := nonempty_adaptedMorseFunction W
  exact ⟨_, exists_isElementaryCut f⟩

open Classical in
/-- The signed number of critical points of a Morse function on a surface is the Euler
characteristic of the surface, the sum of `2 - 2 g - n` over the components, where `g` is the genus
and `n` the number of the boundary circles. -/
theorem signedCriticalCount_eq {f : W.carrier → ℝ} (h : IsMorseOn W f 0 1) :
    signedCriticalCount (𝓡∂ 2) f =
      ∑ᶠ c : ConnectedComponents W.carrier, (2 - 2 * (genus W c : ℤ) - endCount W c) := by
  have hfin : (criticalSet W f).Finite := h.finite_criticalSet
  rw [← h.card_index_zero_add_card_index_two_sub]
  have hcard : ∀ k, (Nat.card {x // x ∈ criticalSet W f ∧ morseIndexB (𝓡∂ 2) f x = k} : ℤ) =
      ∑ x ∈ hfin.toFinset, if morseIndexB (𝓡∂ 2) f x = k then 1 else 0 := by
    intro k
    rw [Finset.sum_boole, Nat.subtype_card (hfin.toFinset.filter fun x =>
      morseIndexB (𝓡∂ 2) f x = k) fun x => by rw [Finset.mem_filter, hfin.mem_toFinset]]
  have hle : ∀ x, morseIndexB (𝓡∂ 2) f x ≤ 2 := fun x =>
    (morseIndex_le_finrank f x).trans finrank_euclideanSpace_fin.le
  rw [hcard 0, hcard 2, hcard 1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine (finsum_mem_eq_finite_toFinset_sum _ hfin).trans (Finset.sum_congr rfl fun x _ => ?_)
  have := hle x
  interval_cases morseIndexB (𝓡∂ 2) f x <;> simp

end Surface

/-! ### Points and intervals -/

/-- A point is a cobordism from the empty set to itself, with one critical point.  It is an
elementary cobordism between two levels exactly when it lies between them. -/
theorem isElementaryCut_point_iff {t : Fin 2 → ℝ} :
    IsElementaryCut (𝓡 0) (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) t ↔ t 0 < 0 ∧ 0 < t 1 := by
  constructor
  · intro h
    have hc : IsCriticalPoint (𝓡 0) (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) 0 :=
      ⟨mdifferentiableAt_const, mfderiv_const⟩
    exact ⟨lt_of_le_of_ne (h.mem_Icc 0).1 (h.ne 0 hc 0).symm,
      lt_of_le_of_ne (h.mem_Icc 0).2 (h.ne 0 hc 1)⟩
  · rintro ⟨h0, h1⟩
    have hne : ∀ i, (0 : ℝ) ≠ t i := Fin.forall_fin_two.2 ⟨h0.ne', h1.ne⟩
    refine ⟨contMDiff_const, ?_, fun _ => ⟨h0.le, h1.le⟩, fun x => ?_, fun x hx => ?_,
      fun _ _ => hne, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact h0.trans h1
    · refine iff_of_false (fun h => ?_) (not_or.2 ⟨hne 0, hne 1⟩)
      exact ((𝓡 0).isInteriorPoint_iff_not_isBoundaryPoint x).1
        BoundarylessManifold.isInteriorPoint h
    · exact ⟨BoundarylessManifold.isInteriorPoint, hx,
        fun u hu => absurd (Subsingleton.elim u 0) hu⟩

/-- The boundary of the unit interval. -/
theorem isBoundaryPoint_interval_iff (x : Icc (0 : ℝ) 1) :
    (𝓡∂ 1).IsBoundaryPoint x ↔ (x : ℝ) = 0 ∨ (x : ℝ) = 1 :=
  (Set.ext_iff.1 boundary_Icc x).trans (or_congr Subtype.ext_iff Subtype.ext_iff)

/-- The interval is a cobordism from one point to another.  The coordinate has no critical points,
so that the levels can be chosen at will. -/
theorem isElementaryCut_interval {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (h0 : t 0 = 0)
    (h1 : t (Fin.last n) = 1) :
    IsElementaryCut (𝓡∂ 1) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t := by
  have hc : ∀ x, ¬ IsCriticalPoint (𝓡∂ 1) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) x := fun x h => by
    have h2 := (isCriticalPoint_comp_subtypeVal_Icc_iff (g := id) differentiableAt_id).1 h
    rw [deriv_id] at h2
    exact one_ne_zero h2
  refine ⟨contMDiff_subtypeVal_Icc, ht, fun x => by rw [h0, h1]; exact x.2, fun x => ?_,
    fun x hx => absurd hx (hc x), fun x hx => absurd hx (hc x), fun i x hx => absurd hx.1 (hc x)⟩
  rw [h0, h1]
  exact isBoundaryPoint_interval_iff x

/-- The ends of a cobordism lie on the first and on the last level. -/
theorem not_isElementaryCut_interval :
    ¬ IsElementaryCut (𝓡∂ 1) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ![-1, 2] := fun h => by
  have h0 := (h.isBoundaryPoint_iff ⟨0, by simp⟩).1 ((isBoundaryPoint_interval_iff _).2 (.inl rfl))
  change (0 : ℝ) = -1 ∨ (0 : ℝ) = 2 at h0
  norm_num at h0

/-- The critical points of `x (1 - x)`. -/
theorem deriv_cap (x : ℝ) : deriv (fun x : ℝ => x * (1 - x)) x = 1 - 2 * x := by
  have h := (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)
  exact h.deriv.trans (by simp; ring)

/-- The interval is also a cobordism from two points to the empty set, with one critical point, the
maximum of `x (1 - x)`. -/
theorem isElementaryCut_cap :
    IsElementaryCut (𝓡∂ 1) (fun x : Icc (0 : ℝ) 1 => (x : ℝ) * (1 - x)) ![0, 1] := by
  have hg : ContDiff ℝ ∞ fun x : ℝ => x * (1 - x) := by fun_prop
  have hc : ∀ x, IsCriticalPoint (𝓡∂ 1) (fun x : Icc (0 : ℝ) 1 => (x : ℝ) * (1 - x)) x ↔
      (x : ℝ) = 1 / 2 := fun x => by
    refine (isCriticalPoint_comp_subtypeVal_Icc_iff (g := fun x : ℝ => x * (1 - x))
      (hg.differentiable (by simp) _)).trans ?_
    rw [deriv_cap]
    constructor <;> intro h <;> linarith
  refine ⟨contMDiff_comp_subtypeVal_Icc_of_contDiff hg, ?_, fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun x hx i => ?_, fun i x hx y hy => ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact one_pos
  · exact ⟨mul_nonneg x.2.1 (sub_nonneg.2 x.2.2), by
      have := x.2.1
      have := x.2.2
      change (x : ℝ) * (1 - x) ≤ 1
      nlinarith⟩
  · have h1 : (x : ℝ) * (1 - x) ≠ 1 := by nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]
    refine (isBoundaryPoint_interval_iff x).trans (Iff.trans ?_ (or_iff_left h1).symm)
    change _ ↔ (x : ℝ) * (1 - x) = 0
    rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  · have hx2 := (hc x).1 hx
    refine (isNondegenerateCriticalPoint_comp_subtypeVal_Icc_iff ?_
      (g := fun x : ℝ => x * (1 - x)) (hg.contDiffAt.of_le (by norm_cast))).2 ⟨?_, ?_⟩
    · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_interval_iff,
        hx2]
      norm_num
    · rw [deriv_cap, hx2]
      norm_num
    · rw [funext deriv_cap]
      simp
  · have hx2 := (hc x).1 hx
    simp only [hx2]
    fin_cases i <;> norm_num
  · exact Subtype.ext (((hc x).1 hx.1).trans ((hc y).1 hy.1).symm)

/-- The inflection point of `(2 x - 1) ^ 3` is a degenerate critical point, and no levels cut the
interval into elementary cobordisms. -/
theorem not_isElementaryCut_cubic {n : ℕ} (t : Fin (n + 1) → ℝ) :
    ¬ IsElementaryCut (𝓡∂ 1) (fun x : Icc (0 : ℝ) 1 => (2 * (x : ℝ) - 1) ^ 3) t := fun h => by
  have hg : ContDiff ℝ ∞ fun x : ℝ => (2 * x - 1) ^ 3 := by fun_prop
  have hd : ∀ x : ℝ, deriv (fun x : ℝ => (2 * x - 1) ^ 3) x = 6 * (2 * x - 1) ^ 2 := fun x => by
    have h := (((hasDerivAt_id x).const_mul 2).sub_const 1).pow 3
    exact h.deriv.trans (by simp; ring)
  have hd2 : ∀ x : ℝ, deriv (fun x : ℝ => 6 * (2 * x - 1) ^ 2) x = 24 * (2 * x - 1) := fun x => by
    have h := ((((hasDerivAt_id x).const_mul 2).sub_const 1).pow 2).const_mul 6
    exact h.deriv.trans (by simp; ring)
  let z : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hz := h.nondegenerate z ((isCriticalPoint_comp_subtypeVal_Icc_iff
    (g := fun x : ℝ => (2 * x - 1) ^ 3) (hg.differentiable (by simp) _)).2 (by
      rw [hd]
      norm_num [z]))
  have h2 := ((isNondegenerateCriticalPoint_comp_subtypeVal_Icc_iff hz.1
    (g := fun x : ℝ => (2 * x - 1) ^ 3) (hg.contDiffAt.of_le (by norm_cast))).1 hz).2
  rw [funext hd, hd2] at h2
  norm_num [z] at h2

/-! ### Concordances of knots -/

section Concordance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K₀ K₁ : Link 𝓘(ℝ, E) E 1}

/-- Concordant knots are joined by a concordance whose annulus is cut into elementary cobordisms by
levels of the height. -/
theorem exists_isElementaryCut_of_concordant [FiniteDimensional ℝ E] (h : Concordant K₀ K₁) :
    ∃ F, IsConcordance K₀ K₁ F ∧ ∃ (n : ℕ) (t : Fin (n + 1) → ℝ),
      IsElementaryCut (𝓡∂ 2) (annulusFun fun p => (F p).2) t := by
  obtain ⟨F, hF, hM⟩ := h.exists_isMorseHeight
  exact ⟨F, hF, exists_isElementaryCut (hM.adaptedMorseFunction hF.isAnnulusHeight)⟩

/-- The dipped annulus with a maximum and a minimum is a concordance with non-degenerate critical
points, but it is not a single elementary cobordism. -/
theorem exists_not_isElementaryCut :
    ∃ F, IsConcordance unknot DippedAnnulus.wideUnknot F ∧
      (∀ p, fderiv ℝ (fun q => (F q).2) p = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun q => (F q).2) p)) ∧
      ¬ IsElementaryCut (𝓡∂ 2) (annulusFun fun p => (F p).2) ![0, 1] := by
  obtain ⟨a, ha, hreg⟩ := DippedAnnulus.exists_depth
  have hF : IsConcordance unknot DippedAnnulus.wideUnknot (DippedAnnulus.annulus a 0 1) :=
    DippedAnnulus.isConcordance ⟨by linarith [ha.1], ha.2.le⟩ (by norm_num)
  refine ⟨_, hF, fun p hp => DippedAnnulus.nondegenerate ha hreg (Or.inl ⟨rfl, rfl⟩) hp,
    fun h => ?_⟩
  obtain ⟨p, hp, -⟩ := DippedAnnulus.exists_isMaxAt ha hreg
  obtain ⟨q, hq, -⟩ := DippedAnnulus.exists_isMinAt ha hreg
  have hg := hF.isAnnulusHeight
  have hmem : ∀ r, fderiv ℝ (fun q => (DippedAnnulus.annulus a 0 1 q).2) r = 0 →
      (DippedAnnulus.annulus a 0 1 r).2 ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    hg.mem_Ioo r.1 r.2 (hg.snd_mem_Ioo_of_fderiv_eq_zero hr).1
      (hg.snd_mem_Ioo_of_fderiv_eq_zero hr).2
  obtain ⟨-, -, -, -, hsub⟩ := hg.isElementaryCut_iff.1 h
  obtain ⟨k, rfl⟩ := hsub 0 p q hp.1 (hmem p hp.1) hq.1 (hmem q hq.1)
  have e : fderiv ℝ (fderiv ℝ (DippedAnnulus.height a 0 1)) (q + deck k) =
      fderiv ℝ (fderiv ℝ (DippedAnnulus.height a 0 1)) q :=
    fderiv_add_deck_of_forall (fun p => hg.fderiv_add_deck p 1) q k
  exact hq.not_isMaxAt ⟨hq.1, fun v hv => e ▸ hp.2 v hv⟩

/-- A dip that does not depend on the angle has a circle of critical points at one height, and no
levels cut its annulus into elementary cobordisms. -/
theorem exists_forall_not_isElementaryCut :
    ∃ F, IsConcordance unknot DippedAnnulus.wideUnknot F ∧ ∀ (n : ℕ) (t : Fin (n + 1) → ℝ),
      ¬ IsElementaryCut (𝓡∂ 2) (annulusFun fun p => (F p).2) t := by
  obtain ⟨a, ha, -⟩ := DippedAnnulus.exists_depth
  have hF := DippedAnnulus.isConcordance (a := a) (α := -1) (β := 0)
    ⟨by linarith [ha.1], ha.2.le⟩ (by norm_num)
  have hg := hF.isAnnulusHeight
  refine ⟨_, hF, fun n t h => ?_⟩
  obtain ⟨u, hu⟩ := DippedAnnulus.exists_critical_circle (show 1 / 8 < a by linarith [ha.1])
  have hu2 := fun θ => hg.snd_mem_Ioo_of_fderiv_eq_zero (hu θ)
  have hcrit := fun θ => (hg.isCriticalPoint_annulusFun_annulusPoint_iff (hu2 θ)).2 (hu θ)
  have hval := fun θ => hg.annulusFun_annulusPoint (Ioo_subset_Icc_self (hu2 θ))
  obtain ⟨k, hk⟩ := exists_eq_add_deck_of_annulusPoint_eq (Ioo_subset_Icc_self (hu2 0))
    (Ioo_subset_Icc_self (hu2 Real.pi)) (h.injOn (hcrit 0) (hcrit Real.pi) (by
      rw [hval, hval]
      simp [DippedAnnulus.annulus, DippedAnnulus.height]))
  have h1 := congrArg Prod.fst hk
  rw [Prod.fst_add, deck_fst] at h1
  have h2 : Real.pi * (2 * k + 1) = 0 := by linarith
  have h3 : (2 * k + 1 : ℝ) = 0 := (mul_eq_zero.1 h2).resolve_left Real.pi_ne_zero
  have h4 : 2 * k + 1 = 0 := by exact_mod_cast h3
  omega

end Concordance

/-! ### The signed number of critical points -/

/-- The Euler characteristic of a point is `1`. -/
theorem signedCriticalCount_point (c : ℝ) :
    signedCriticalCount (𝓡 0) (fun _ : EuclideanSpace ℝ (Fin 0) => c) = 1 := by
  classical
  rw [signedCriticalCount, finsum_unique, finsum_eq_if,
    if_pos ⟨mdifferentiableAt_const, mfderiv_const⟩,
    Nat.le_zero.1 ((morseIndex_le_finrank _ _).trans finrank_euclideanSpace_fin.le), pow_zero]

/-- The derivative of the quadratic height `a x² + b y²`. -/
theorem hasFDerivAt_quadric (a b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => a * q.1 ^ 2 + b * q.2 ^ 2)
      ((2 * a * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * b * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).const_mul a
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2).const_mul b
  refine (h1.add h2).congr_fderiv ?_
  ext <;> simp <;> ring

/-- The second derivative of the quadratic height `a x² + b y²`. -/
theorem fderiv_fderiv_quadric (a b : ℝ) (p v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun q : ℝ × ℝ => a * q.1 ^ 2 + b * q.2 ^ 2) p v w =
      2 * a * v.1 * w.1 + 2 * b * v.2 * w.2 := by
  have e : (fderiv ℝ fun q : ℝ × ℝ => a * q.1 ^ 2 + b * q.2 ^ 2) = fun p =>
      (2 * a * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * b * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun p => (hasFDerivAt_quadric a b p).fderiv
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * a)).smul_const
    (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (2 * b)).smul_const
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [e, (h1.fun_add h2).fderiv]
  simp

/-- The only critical point of the height `a x² + b y²` is the origin. -/
theorem fderiv_quadric_eq_zero_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => a * q.1 ^ 2 + b * q.2 ^ 2) p = 0 ↔ p = 0 := by
  rw [(hasFDerivAt_quadric a b p).fderiv]
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h ((1 : ℝ), (0 : ℝ))
    have h2 := DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))
    ext
    · simpa [ha] using h1
    · simpa [hb] using h2
  · rintro rfl
    simp

/-- The only critical point of the function `a x² + b y²` counts `1` when `a` and `b` have the same
sign, so that the origin is a minimum or a maximum, and `-1` when they have different signs, so that
it is a saddle. -/
theorem signedCriticalCount_quadric {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signedCriticalCount 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => a * p.1 ^ 2 + b * p.2 ^ 2) =
      if 0 < a * b then 1 else -1 := by
  have h0 := fderiv_quadric_eq_zero_iff ha hb
  have hcrit : {p | IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => a * p.1 ^ 2 + b * p.2 ^ 2) p} =
      {0} := by
    ext p
    rw [mem_ofPred_eq, isCriticalPoint_iff_fderiv, h0, mem_singleton_iff]
    exact and_iff_right (hasFDerivAt_quadric a b p).differentiableAt
  have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → ∀ v : ℝ × ℝ, v ≠ 0 →
      0 < 2 * x * v.1 * v.1 + 2 * y * v.2 * v.2 := fun {x y} hx hy v hv => by
    rcases eq_or_ne v.1 0 with h1 | h1
    · have := mul_pos hy (mul_self_pos.2 fun h2 => hv (Prod.ext h1 h2))
      rw [h1]
      linarith
    · have := mul_pos hx (mul_self_pos.2 h1)
      have := mul_nonneg hy.le (mul_self_nonneg v.2)
      linarith
  have hsum : signedCriticalCount 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => a * p.1 ^ 2 + b * p.2 ^ 2) =
      (-1) ^ sigNeg (LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ =>
        a * p.1 ^ 2 + b * p.2 ^ 2) 0).toLinearMap₁₂) :=
    (finsum_mem_congr hcrit fun _ _ => rfl).trans <| finsum_mem_singleton.trans <| by
      rw [morseIndex_eq_sigNeg_fderiv]
  rw [hsum]
  have hH := fderiv_fderiv_quadric a b 0
  rcases ha.lt_or_gt with h1 | h1 <;> rcases hb.lt_or_gt with h2 | h2
  · rw [if_pos (mul_pos_of_neg_of_neg h1 h2), IsMaxAt.sigNeg_eq ⟨(h0 0).2 rfl, fun v hv => ?_⟩,
      even_two.neg_one_pow]
    rw [hH]
    have := hpos (neg_pos.2 h1) (neg_pos.2 h2) v hv
    linarith
  · rw [if_neg (mul_neg_of_neg_of_pos h1 h2).not_gt, IsSaddleAt.sigNeg_eq ⟨(h0 0).2 rfl,
      ⟨(1, 0), ?_⟩, (0, 1), ?_⟩, pow_one]
    all_goals
      rw [hH]
      norm_num
      linarith
  · rw [if_neg (mul_neg_of_pos_of_neg h1 h2).not_gt, IsSaddleAt.sigNeg_eq ⟨(h0 0).2 rfl,
      ⟨(0, 1), ?_⟩, (1, 0), ?_⟩, pow_one]
    all_goals
      rw [hH]
      norm_num
      linarith
  · rw [if_pos (mul_pos h1 h2), IsMinAt.sigNeg_eq ⟨(h0 0).2 rfl, fun v hv => ?_⟩, pow_zero]
    rw [hH]
    exact hpos h1 h2 v hv

end Published3.ConcordanceSlabsSanity
