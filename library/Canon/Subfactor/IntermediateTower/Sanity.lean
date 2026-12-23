import Canon.Subfactor.IntermediateTower
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Subfactor.JonesTower.Sanity
import Canon.Lemmas.Subfactor.Intermediate.Tower
import Canon.Subfactor.Witnesses.IntermediateChain

/-!
# Tests for the tower of an intermediate subfactor

* For `Q = A₀` an intermediate projection is the Jones projection, for `Q = A₁` it is `1`; it is a
  projection above the Jones projection and it commutes with `Q`.
* Every Jones tower of `N ⊆ M` has the intermediate factors and projections of the two
  intermediate subfactors `P = N` and `P = M`; in the first `f` is `e 1, 1, e 3, 1, …` and in the
  second `1, e 2, 1, e 4, …`.
* The intermediate factors lie between the levels.
* For a proper subfactor the projection of `P = M` is not the Jones projection, and the levels
  with the Jones projections are those of no intermediate subfactor.
* For factors with `[M : P] = a²` and `[P : N] = b²` each projection implements the expectation
  onto its factor, its trace alternates between `a⁻²` and `b⁻²`, and the tower is determined by
  `Q 0`.
* A chain with both indices `4` has an intermediate tower, in which `f 1` is neither `e 1` nor `1`
  and `Q 0` is neither `T 0` nor `T 1`; the two ends in a tower of index `4` are the only ones.
-/

namespace Subfactor

namespace IntermediateTowerSanity

open scoped InnerProductSpace

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {A₀ Q A₁ : StarSubalgebra ℂ B} {e f : B} {tr : B →ₗ[ℂ] ℂ}

/-- An operator that is a projection onto everything is the identity. -/
theorem eq_one_of_range_univ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {p : K →L[ℂ] K} (hp : IsStarProjection p) (h : Set.range p = Set.univ) :
    p = 1 := by
  ext ξ
  obtain ⟨η, rfl⟩ : ξ ∈ Set.range p := by rw [h]; exact Set.mem_univ ξ
  rw [one_apply_eq_self, ← mul_apply_eq_comp, hp.isIdempotentElem.eq]

/-- The projection for `Q = A₀` is the Jones projection. -/
theorem isIntermediateProjection_bot_iff :
    IsIntermediateProjection A₀ A₀ A₁ e f tr ↔ IsJonesProjection A₀ A₁ e tr ∧ f = e := by
  constructor
  · rintro ⟨K, _, _, _, π, Ω, hinj, hΩ, hd, p, q, hp, hpe, hpr, hq, hqf, hqr⟩
    refine ⟨⟨K, _, _, _, π, Ω, hinj, hΩ, hd, p, hp, hpe, hpr⟩, ?_⟩
    have h : p = q := hinj (ContinuousLinearMap.IsStarProjection.ext hp hq
      (SetLike.coe_injective (by
        rw [LinearMap.coe_range, LinearMap.coe_range]
        exact hpr.trans hqr.symm)))
    rw [← hqf, ← h, hpe]
  · rintro ⟨⟨K, _, _, _, π, Ω, hinj, hΩ, hd, p, hp, hpe, hpr⟩, rfl⟩
    exact ⟨K, _, _, _, π, Ω, hinj, hΩ, hd, p, p, hp, hpe, hpr, hp, hpe, hpr⟩

/-- The projection for `Q = A₁` is `1`. -/
theorem isIntermediateProjection_top_iff :
    IsIntermediateProjection A₀ A₁ A₁ e f tr ↔ IsJonesProjection A₀ A₁ e tr ∧ f = 1 := by
  constructor
  · rintro ⟨K, _, _, _, π, Ω, hinj, hΩ, hd, p, q, hp, hpe, hpr, hq, hqf, hqr⟩
    refine ⟨⟨K, _, _, _, π, Ω, hinj, hΩ, hd, p, hp, hpe, hpr⟩, ?_⟩
    have h : q = 1 := hinj ((eq_one_of_range_univ hq (hqr.trans hd.closure_eq)).trans
      (map_one π).symm)
    rw [← hqf, h, OneMemClass.coe_one]
  · rintro ⟨⟨K, _, _, _, π, Ω, hinj, hΩ, hd, p, hp, hpe, hpr⟩, rfl⟩
    refine ⟨K, _, _, _, π, Ω, hinj, hΩ, hd, p, 1, hp, hpe, hpr, ?_, rfl, ?_⟩
    · rw [map_one]
      exact .one (K →L[ℂ] K)
    · rw [map_one, hd.closure_eq]
      exact Set.range_eq_univ.2 fun ξ => ⟨ξ, rfl⟩

/-- An intermediate projection is a projection above the Jones projection. -/
theorem isStarProjection_of_isIntermediateProjection
    (h : IsIntermediateProjection A₀ Q A₁ e f tr) (h0 : A₀ ≤ Q) :
    IsStarProjection f ∧ f * e = e := by
  obtain ⟨K, _, _, _, π, Ω, hinj, hΩ, hd, p, q, hp, hpe, hpr, hq, hqf, hqr⟩ := h
  have h1 : q * q = q := hinj (by rw [map_mul, hq.isIdempotentElem.eq])
  have h2 : star q = q := hinj (by rw [map_star, hq.isSelfAdjoint.star_eq])
  have h3 : q * p = p := by
    refine hinj ?_
    ext ξ
    rw [map_mul, mul_apply_eq_comp]
    obtain ⟨η, hη⟩ : π p ξ ∈ Set.range (π q) := by
      rw [hqr]
      refine closure_mono ?_
        (show π p ξ ∈ closure {η : K | ∃ x, π x Ω = η ∧ (x : B) ∈ A₀} by
          rw [← hpr]; exact ⟨ξ, rfl⟩)
      rintro _ ⟨x, hx, hm⟩
      exact ⟨x, hx, h0 hm⟩
    rw [← hη, ← mul_apply_eq_comp, hq.isIdempotentElem.eq]
  rw [← hqf]
  refine ⟨⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩, ?_⟩
  have h4 : (q : B) * p = p := congrArg Subtype.val h3
  rwa [hpe] at h4

/-- An intermediate projection commutes with the intermediate algebra. -/
theorem mul_comm_of_isIntermediateProjection (h : IsIntermediateProjection A₀ Q A₁ e f tr)
    (hQ : Q ≤ A₁) {a : B} (ha : a ∈ Q) : f * a = a * f := by
  obtain ⟨K, _, _, _, π, Ω, hinj, hΩ, hd, p, q, -, -, -, hq, hqf, hqr⟩ := h
  set X : Set K := {ξ : K | ∃ b, π b Ω = ξ ∧ (b : B) ∈ Q}
  have hinv : ∀ c : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {e}), (c : B) ∈ Q → q * c * q = c * q := by
    intro c hc
    refine hinj ?_
    ext ξ
    rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]
    have h1 : π c (π q ξ) ∈ closure X := by
      refine closure_mono ?_ (image_closure_subset_closure_image (π c).continuous
        ⟨π q ξ, by rw [← hqr]; exact ⟨ξ, rfl⟩, rfl⟩)
      rintro _ ⟨_, ⟨b, rfl, hb⟩, rfl⟩
      exact ⟨c * b, by rw [map_mul, mul_apply_eq_comp], mul_mem hc hb⟩
    rw [← hqr] at h1
    obtain ⟨η, hη⟩ := h1
    rw [← hη, ← mul_apply_eq_comp, hq.isIdempotentElem.eq]
  have hs : star q = q := hinj (by rw [map_star, hq.isSelfAdjoint.star_eq])
  let a' : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {e}) :=
    ⟨a, StarAlgebra.subset_adjoin ℂ _ (Or.inl (hQ ha))⟩
  have h2 := congrArg star (hinv (star a') (star_mem ha))
  rw [star_mul, star_mul, star_mul, star_star, hs, ← mul_assoc] at h2
  have h3 : q * a' = a' * q := h2.symm.trans (hinv a' ha)
  rw [← hqf]
  exact congrArg Subtype.val h3

/-- A Jones projection that lies in the upper algebra is `1`, if the trace is faithful there. -/
theorem eq_one_of_mem (h : IsJonesProjection A₀ A₁ e tr) (he : e ∈ A₁)
    (hpos : ∀ x ∈ A₁, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) : e = 1 := by
  by_contra hne
  obtain ⟨r, hr, htr⟩ := hpos (1 - e) (sub_mem (one_mem _) he) (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨K, _, _, _, π, Ω, hinj, hΩ, hd, p, hp, hpe, hpr⟩ := h
  have hfix : π p Ω = Ω := by
    obtain ⟨η, hη⟩ : Ω ∈ Set.range (π p) := by
      rw [hpr]
      exact subset_closure ⟨1, by rw [map_one, one_apply_eq_self], one_mem A₀⟩
    rw [← hη, ← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  have hm : ((1 - p : StarAlgebra.adjoin ℂ ((A₁ : Set B) ∪ {e})) : B) = 1 - e := by simp [hpe]
  have h2 := hΩ (star (1 - p) * (1 - p)) (by
    rw [MulMemClass.coe_mul, StarMemClass.coe_star, hm]
    exact mul_mem (star_mem (sub_mem (one_mem _) he)) (sub_mem (one_mem _) he))
  rw [MulMemClass.coe_mul, StarMemClass.coe_star, hm] at h2
  rw [map_mul, mul_apply_eq_comp, map_sub, map_one, sub_apply, one_apply_eq_self, hfix,
    sub_self, map_zero, inner_zero_right] at h2
  exact hr.ne (Complex.ofReal_eq_zero.1 (htr.symm.trans h2.symm)).symm

/-- Adjoining the unit adds nothing. -/
theorem adjoin_one (S : StarSubalgebra ℂ B) : StarAlgebra.adjoin ℂ ((S : Set B) ∪ {1}) = S :=
  le_antisymm
    (StarAlgebra.adjoin_le (Set.union_subset le_rfl (Set.singleton_subset_iff.2 (one_mem S))))
    fun _ hx => StarAlgebra.subset_adjoin ℂ _ (Or.inl hx)

section Tower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N P M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
  {Q : ℕ → StarSubalgebra ℂ B} {f : ℕ → B}

/-- The intermediate factors lie between the levels, and the projections in the next level. -/
theorem between (hT : IsJonesTower N M T e tr) (h : IsIntermediateTower N P M T e tr Q f) (k : ℕ) :
    T k ≤ Q k ∧ Q k ≤ T (k + 1) ∧ f (k + 1) ∈ T (k + 1 + 1) := by
  have hf : ∀ k, f (k + 1) ∈ T (k + 1 + 1) := by
    intro k
    obtain ⟨K, _, _, _, π, Ω, -, -, -, p, q, -, -, -, -, hqf, -⟩ := h.2.2.2.2.2.2.1 k
    rw [← hqf, ← hT.2.2.2.2.2.2.2.2.1 k]
    exact q.2
  refine ⟨?_, ?_, hf k⟩
  · cases k with
    | zero =>
      obtain ⟨ι, h0, h1, -⟩ := h.2.2.2.2.2.2.2.2
      intro x hx
      obtain ⟨y, hy⟩ := ι.surjective ⟨x, hT.level_le_succ 0 hx⟩
      obtain rfl : (ι y : B) = x := congrArg Subtype.val hy
      exact (h1 y).2 (h.2.2.1 ((h0 y).1 hx))
    | succ k =>
      rw [← h.2.2.2.2.2.2.2.1 k]
      exact fun x hx => StarAlgebra.subset_adjoin ℂ _ (Or.inl hx)
  · cases k with
    | zero => exact h.2.2.2.2.2.1
    | succ k =>
      rw [← h.2.2.2.2.2.2.2.1 k]
      refine StarAlgebra.adjoin_le (Set.union_subset ?_ (Set.singleton_subset_iff.2 (hf k)))
      exact fun x hx => hT.level_le_succ (k + 1) hx

/-- The projections of the intermediate subfactor `P = N`. -/
theorem isIntermediateTower_bot (hT : IsJonesTower N M T e tr) :
    IsIntermediateTower N N M T e tr (fun k => if Even k then T k else T (k + 1))
      (fun k => if Odd k then e k else if k = 0 then 0 else 1) := by
  obtain ⟨ι, h0, h1⟩ := hT.2.2.2.2.2.2.2.2.2
  refine ⟨hT, hT.isIIOneFactor_fst, le_rfl, hT.2.2.1, by simp, by simpa using hT.level_le_succ 0, fun k => ?_, fun k => ?_,
    ι, h0, by simpa using h0, h1⟩
  · have hp := hT.2.2.2.2.2.2.2.1 k
    by_cases hk : Even k
    · simp only [if_pos hk, if_pos hk.add_one, isIntermediateProjection_bot_iff]
      exact ⟨hp, trivial⟩
    · have : ¬ Odd (k + 1) := by simp [Nat.odd_add_one, ← Nat.not_even_iff_odd, hk]
      simp only [if_neg hk, if_neg this, if_neg (Nat.succ_ne_zero k),
        isIntermediateProjection_top_iff]
      exact ⟨hp, trivial⟩
  · by_cases hk : Even k
    · have : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp only [if_pos hk.add_one, if_neg this]
      exact hT.2.2.2.2.2.2.2.2.1 k
    · have h' : Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp only [if_pos h', if_neg (Nat.not_odd_iff_even.2 h'), if_neg (Nat.succ_ne_zero k)]
      exact adjoin_one _

/-- The projections of the intermediate subfactor `P = M`. -/
theorem isIntermediateTower_top (hT : IsJonesTower N M T e tr) :
    IsIntermediateTower N M M T e tr (fun k => if Even k then T (k + 1) else T k)
      (fun k => if Even k then e k else 1) := by
  obtain ⟨ι, h0, h1⟩ := hT.2.2.2.2.2.2.2.2.2
  refine ⟨hT, hT.isIIOneFactor_snd, hT.2.2.1, le_rfl, by simpa using hT.2.2.2.2.2.2.1, by simp, fun k => ?_, fun k => ?_,
    ι, h0, by simp, h1⟩
  · have hp := hT.2.2.2.2.2.2.2.1 k
    by_cases hk : Even k
    · have : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp only [if_pos hk, if_neg this, isIntermediateProjection_top_iff]
      exact ⟨hp, trivial⟩
    · have h' : Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp only [if_neg hk, if_pos h', isIntermediateProjection_bot_iff]
      exact ⟨hp, trivial⟩
  · by_cases hk : Even k
    · have : ¬ Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp only [if_neg this]
      exact adjoin_one _
    · have h' : Even (k + 1) := by simp [Nat.even_add_one, hk]
      simp only [if_pos h']
      exact hT.2.2.2.2.2.2.2.2.1 k

/-- The levels and the Jones projections of a proper subfactor are not the factors and
projections of an intermediate subfactor. -/
theorem not_isIntermediateTower_levels (he : e 1 ∉ T 1) :
    ¬ IsIntermediateTower N P M T e tr T e := by
  intro h
  refine he ?_
  have := h.2.2.2.2.2.2.2.1 0
  exact this ▸ StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl)

end Tower

/-- For a proper subfactor `M` itself gives projections other than the Jones projections, and
factors below the next level. -/
theorem exists_isIntermediateTower :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (Q : ℕ → StarSubalgebra ℂ B) (f : ℕ → B),
      IsJonesTower N M T e tr ∧ IsIntermediateTower N M M T e tr Q f ∧
        N ≠ M ∧ f 1 = 1 ∧ e 1 ≠ 1 ∧ e 1 ∉ Q 1 ∧ Q 1 = T 1 ∧ T 0 ≠ T 1 := by
  obtain ⟨H, _, _, _, N, M, B, _, _, _, _, T, e, tr, hT, hne, h01, he⟩ :=
    JonesTowerSanity.exists_isJonesTower_ne
  refine ⟨H, _, _, _, N, M, B, _, _, _, _, T, e, tr, _, _, hT, isIntermediateTower_top hT, hne,
    by simp, he, ?_, by simp, h01⟩
  simp only [Nat.not_even_one, if_false]
  exact fun h => he (eq_one_of_mem (hT.2.2.2.2.2.2.2.1 0) h
    fun x hx hx0 => JonesTowerSanity.tr_star_mul_self_pos_of_isJonesTower hT hx hx0)

open VonNeumannAlgebra Intermediate

section Chain

universe v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N P M : VonNeumannAlgebra H} {a b : ℝ} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B]
  [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {Q : ℕ → StarSubalgebra ℂ B} {f : ℕ → B}

/-- **The properties of the intermediate projections and algebras.** -/
theorem properties (hP : P.IsIIOneFactor) (ha : 0 < a) (hb : 0 < b)
    (hPN : jonesIndex N P = ENNReal.ofReal (b ^ 2)) (hMP : jonesIndex P M = ENNReal.ofReal (a ^ 2))
    (hJ : IsJonesTower N M T e tr) (hI : IsIntermediateTower N P M T e tr Q f) (k : ℕ) :
    T k ≤ Q k ∧ Q k ≤ T (k + 1) ∧ IsStarProjection (f (k + 1)) ∧ f (k + 1) ∈ T (k + 2) ∧
      f (k + 1) * e (k + 1) = e (k + 1) ∧ (∀ q ∈ Q k, f (k + 1) * q = q * f (k + 1)) ∧
      (∀ x ∈ T (k + 1), ∃ y ∈ Q k, (∀ z ∈ Q k, tr (y * z) = tr (x * z)) ∧
        f (k + 1) * x * f (k + 1) = y * f (k + 1)) ∧
      ∀ x ∈ T (k + 1), tr (x * f (k + 1)) =
        (if Even k then (((a ^ 2)⁻¹ : ℝ) : ℂ) else (((b ^ 2)⁻¹ : ℝ) : ℂ)) * tr x := by
  obtain ⟨ρ, hs, hρ⟩ := exists_isSequence_of_isIntermediateTower hP ha hb hPN hMP hJ hI
  obtain ⟨n, c, d, hc, -⟩ := (hs.intermediate k).exists_basis
  exact ⟨hc.le_left, hc.le_right, hs.isStarProjection hJ.isAlgebraic k,
    (hs.projection k).mem, (hs.projection k).mul_e hJ.isAlgebraic hc,
    fun q hq => (hs.projection k).commute hJ.isAlgebraic hc hq,
    fun x hx => ⟨_, expect_mem tr (Q k) x, fun z hz => hc.tr_expect_mul hJ.isAlgebraic hx hz,
      (hs.projection k).mul_mul_eq hJ.isAlgebraic hc hx⟩,
    fun x hx => by rw [← hρ k]; exact hs.tr_mul hJ.isAlgebraic k hx⟩

/-- The first two projections have the traces `[M : P]⁻¹` and `[P : N]⁻¹`. -/
theorem tr_f_one_two (hP : P.IsIIOneFactor) (ha : 0 < a) (hb : 0 < b)
    (hPN : jonesIndex N P = ENNReal.ofReal (b ^ 2)) (hMP : jonesIndex P M = ENNReal.ofReal (a ^ 2))
    (hJ : IsJonesTower N M T e tr) (hI : IsIntermediateTower N P M T e tr Q f) :
    tr (f 1) = (((a ^ 2)⁻¹ : ℝ) : ℂ) ∧ tr (f 2) = (((b ^ 2)⁻¹ : ℝ) : ℂ) := by
  have h0 := (properties hP ha hb hPN hMP hJ hI 0).2.2.2.2.2.2.2 1 (one_mem _)
  have h1 := (properties hP ha hb hPN hMP hJ hI 1).2.2.2.2.2.2.2 1 (one_mem _)
  simpa [hJ.isAlgebraic.tr_one] using And.intro h0 h1

/-- The tower is determined by the copy of `P`. -/
theorem eq_of_zero_eq (hP : P.IsIIOneFactor) (ha : 0 < a) (hb : 0 < b)
    (hPN : jonesIndex N P = ENNReal.ofReal (b ^ 2)) (hMP : jonesIndex P M = ENNReal.ofReal (a ^ 2))
    (hJ : IsJonesTower N M T e tr) (hI : IsIntermediateTower N P M T e tr Q f)
    {Q' : ℕ → StarSubalgebra ℂ B} {f' : ℕ → B} (hI' : IsIntermediateTower N P M T e tr Q' f')
    (h0 : Q 0 = Q' 0) : Q = Q' ∧ f = f' := by
  obtain ⟨ρ, hs, -⟩ := exists_isSequence_of_isIntermediateTower hP ha hb hPN hMP hJ hI
  obtain ⟨ρ', hs', -⟩ := exists_isSequence_of_isIntermediateTower hP ha hb hPN hMP hJ hI'
  have h := hs.unique hJ.isAlgebraic hs' h0
  refine ⟨funext fun k => (h k).1, funext fun k => ?_⟩
  cases k with
  | zero => rw [hI.2.2.2.2.1, hI'.2.2.2.2.1]
  | succ k => exact (h k).2

end Chain

/-- **The lower end.** For `P = N` the tower is `N = Q 0`, `f 1 = e 1`, `Q 1 = T 2`, `f 2 = 1`,
`Q 2 = T 2`, `f 3 = e 3`. -/
theorem lower_end : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) (B : Type) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (Q : ℕ → StarSubalgebra ℂ B)
    (f : ℕ → B), IsJonesTower N M T e tr → IsIntermediateTower N N M T e tr Q f →
      Q 0 = T 0 ∧ f 1 = e 1 ∧ Q 1 = T 2 ∧ f 2 = 1 ∧ Q 2 = T 2 ∧ f 3 = e 3 := by
  intro H _ _ _ N M B _ _ _ _ T e tr Q f hJ hI
  obtain ⟨-, -, -, -, -, hQ0, hf, hQ, ι, hι0, hιP, -⟩ := hI
  have q0 : Q 0 = T 0 := by
    refine le_antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨w, hw⟩ := ι.surjective ⟨x, hQ0 hx⟩
      have hw' : (ι w : B) = x := congrArg Subtype.val hw
      exact hw' ▸ (hι0 w).2 ((hιP w).1 (hw'.symm ▸ hx))
    · obtain ⟨w, hw⟩ := ι.surjective ⟨x, hJ.isAlgebraic.mono 0 hx⟩
      have hw' : (ι w : B) = x := congrArg Subtype.val hw
      exact hw' ▸ (hιP w).2 ((hι0 w).1 (hw'.symm ▸ hx))
  have f1 : f 1 = e 1 := (isIntermediateProjection_bot_iff.1 (q0 ▸ hf 0)).2
  have q1 : Q 1 = T 2 := by rw [← hQ 0, f1]; exact hJ.adjoin_level_eq 0
  have f2 : f 2 = 1 := (isIntermediateProjection_top_iff.1 (q1 ▸ hf 1)).2
  have q2 : Q 2 = T 2 := by rw [← hQ 1, f2]; exact adjoin_one _
  exact ⟨q0, f1, q1, f2, q2, (isIntermediateProjection_bot_iff.1 (q2 ▸ hf 2)).2⟩

/-- **The upper end.** For `P = M` the tower is `M = Q 0`, `f 1 = 1`, `Q 1 = T 1`, `f 2 = e 2`,
`Q 2 = T 3`, `f 3 = 1`. -/
theorem upper_end : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) (B : Type) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (Q : ℕ → StarSubalgebra ℂ B)
    (f : ℕ → B), IsJonesTower N M T e tr → IsIntermediateTower N M M T e tr Q f →
      Q 0 = T 1 ∧ f 1 = 1 ∧ Q 1 = T 1 ∧ f 2 = e 2 ∧ Q 2 = T 3 ∧ f 3 = 1 := by
  intro H _ _ _ N M B _ _ _ _ T e tr Q f hJ hI
  obtain ⟨-, -, -, -, -, hQ0, hf, hQ, ι, -, hιP, -⟩ := hI
  have q0 : Q 0 = T 1 := by
    refine le_antisymm hQ0 fun x hx => ?_
    obtain ⟨w, hw⟩ := ι.surjective ⟨x, hx⟩
    have hw' : (ι w : B) = x := congrArg Subtype.val hw
    exact hw' ▸ (hιP w).2 w.2
  have f1 : f 1 = 1 := (isIntermediateProjection_top_iff.1 (q0 ▸ hf 0)).2
  have q1 : Q 1 = T 1 := by rw [← hQ 0, f1]; exact adjoin_one _
  have f2 : f 2 = e 2 := (isIntermediateProjection_bot_iff.1 (q1 ▸ hf 1)).2
  have q2 : Q 2 = T 3 := by rw [← hQ 1, f2]; exact hJ.adjoin_level_eq 1
  exact ⟨q0, f1, q1, f2, q2, (isIntermediateProjection_top_iff.1 (q2 ▸ hf 2)).2⟩

/-- The two ends occur in a tower of index `4`, in which the Jones projections differ from `1`
and from the elements of the level below. -/
theorem exists_ends :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      IsJonesTower N M T e tr ∧ e 1 ≠ 1 ∧ e 2 ≠ 1 ∧ e 3 ≠ 1 ∧ e 1 ∉ T 1 ∧
      (∃ Q f, IsIntermediateTower N N M T e tr Q f) ∧
      (∃ Q f, IsIntermediateTower N M M T e tr Q f) ∧
      (∀ Q f, IsIntermediateTower N N M T e tr Q f →
        Q 0 = T 0 ∧ f 1 = e 1 ∧ Q 1 = T 2 ∧ f 2 = 1 ∧ Q 2 = T 2 ∧ f 3 = e 3) ∧
      ∀ Q f, IsIntermediateTower N M M T e tr Q f →
        Q 0 = T 1 ∧ f 1 = 1 ∧ Q 1 = T 1 ∧ f 2 = e 2 ∧ Q 2 = T 3 ∧ f 3 = 1 := by
  obtain ⟨H, _, _, _, N, M, B, _, _, _, _, T, e, tr, hJ, h4⟩ := exists_isJonesTower_four
  have h1 : ∀ {A : VonNeumannAlgebra H}, A.IsIIOneFactor →
      jonesIndex A A = ENNReal.ofReal (1 ^ 2) := fun hA => by
    rw [Subfactor.jonesIndex_self hA.2.2]
    simp
  have hI := Intermediate.exists_isIntermediateTower hJ.isIIOneFactor_fst le_rfl hJ.le two_pos
    one_pos (h1 hJ.isIIOneFactor_fst) h4 hJ
  have hI' := Intermediate.exists_isIntermediateTower hJ.isIIOneFactor_snd hJ.le le_rfl one_pos
    two_pos h4 (h1 hJ.isIIOneFactor_snd) hJ
  exact ⟨H, _, _, _, N, M, B, _, _, _, _, T, e, tr, hJ, (hJ.notMem_level_of_index_four h4 0).2,
    (hJ.notMem_level_of_index_four h4 1).2, (hJ.notMem_level_of_index_four h4 2).2,
    (hJ.notMem_level_of_index_four h4 0).1, hI, hI',
    fun Q f => lower_end H N M B T e tr Q f hJ, fun Q f => upper_end H N M B T e tr Q f hJ⟩

/-- **A proper intermediate subfactor.** In a chain with both indices `4` there is an
intermediate tower; `f 1` has trace `1 / 4` and is neither `e 1`, of trace `1 / 16`, nor `1`, the
algebra `Q 0` is neither `T 0` nor `T 1`, and the Jones projections themselves are not the
projections of an intermediate tower. -/
theorem exists_proper :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N P M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (Q : ℕ → StarSubalgebra ℂ B) (f : ℕ → B),
      IsJonesTower N M T e tr ∧ IsIntermediateTower N P M T e tr Q f ∧
      tr (f 1) = 1 / 4 ∧ tr (e 1) = 1 / 16 ∧ tr (f 2) = 1 / 4 ∧
      f 1 ≠ e 1 ∧ f 1 ≠ 1 ∧ Q 0 ≠ T 0 ∧ Q 0 ≠ T 1 ∧
      ∀ Q' : ℕ → StarSubalgebra ℂ B, ¬ IsIntermediateTower N P M T e tr Q' e := by
  obtain ⟨H, _, _, _, N, P, M, B, _, _, _, _, T, e, tr, hJ, hP, hNP, hPM, hPN, hMP⟩ :=
    exists_chain_isJonesTower
  obtain ⟨Q, f, hI⟩ := Intermediate.exists_isIntermediateTower hP hNP hPM two_pos two_pos hPN hMP hJ
  obtain ⟨h1, h2⟩ := tr_f_one_two hP two_pos two_pos hPN hMP hJ hI
  have he := tr_e_one_eq hP hNP hPM hPN hMP hJ
  have t1 : tr (f 1) = 1 / 4 := by rw [h1]; norm_num
  have t2 : tr (f 2) = 1 / 4 := by rw [h2]; norm_num
  have te : tr (e 1) = 1 / 16 := by rw [he]; norm_num
  have hfe : f 1 ≠ e 1 := fun h => by rw [h, te] at t1; norm_num at t1
  have hf1 : f 1 ≠ 1 := fun h => by rw [h, hJ.isAlgebraic.tr_one] at t1; norm_num at t1
  refine ⟨H, _, _, _, N, P, M, B, _, _, _, _, T, e, tr, Q, f, hJ, hI, t1, te, t2, hfe, hf1,
    fun h => hfe ?_, fun h => hf1 ?_, fun Q' hI' => ?_⟩
  · exact (isIntermediateProjection_bot_iff.1 (h ▸ hI.2.2.2.2.2.2.1 0)).2
  · exact (isIntermediateProjection_top_iff.1 (h ▸ hI.2.2.2.2.2.2.1 0)).2
  · have := (tr_f_one_two hP two_pos two_pos hPN hMP hJ hI').1
    rw [te] at this
    norm_num at this

end IntermediateTowerSanity

end Subfactor
