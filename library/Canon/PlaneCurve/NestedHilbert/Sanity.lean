/-
Tests for the nested punctual Hilbert schemes of plane curve germs.
-/
import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Canon.Lemmas.PlaneCurve.Truncation
import Canon.Lemmas.PlaneCurve.Units
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AdaptedCoord
import Canon.PlaneCurve.Germ.Sanity
import Canon.PlaneCurve.NestedHilbert
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Tests for the nested punctual Hilbert schemes of plane curve germs

* `C^{[0 ≤ 0]}` is the pair `(R, R)`, `C^{[0 ≤ 1]}` the pair `(R, 𝔪)` and `C^{[0 ≤ 2]}` is empty.
* `C^{[l ≤ l]}` consists of the pairs of equal ideals of colength `l`.
* For the smooth germ `y = 0` the scheme `C^{[1 ≤ 2]}` is the point `(𝔪, 𝔪²)` and `C^{[1 ≤ 3]}` is
  empty; for the node `x y = 0` the scheme `C^{[1 ≤ 2]}` has the point `(𝔪, (x², y))`.
* For the cusp `y² = x³` the pair `((x², y), (x², y²))` is no point of `C^{[2 ≤ 4]}`.
* The truncation is `R/𝔪^N`; for the smooth germ it has dimension `N`.
* The spaces `C^{[0 ≤ 0]}`, `C^{[0 ≤ 1]}` and, for the smooth germ, `C^{[1 ≤ 2]}` have Euler
  characteristic `1` and `C^{[0 ≤ 2]}` has Euler characteristic `0`.  All the spaces are separated.
* Every truncation is finite dimensional, of dimension `3` for the node and for the cusp at `N = 2`;
  truncation is injective and keeps colengths on the ideals containing `𝔪^N`, so for `N ≥ l + m`
  the pairs are in bijection with their images, whose variety does not depend on `N`.
* At every exponent `N` the space is homeomorphic to the one at `l + m`.
* The space `C^{[1 ≤ 2]}` of the node is the projective line of the tangent directions: it carries
  a continuous curve that is not constant and has Euler characteristic `2`.
-/

namespace PlaneCurve
namespace NestedHilbertSanity

open Module

/-- The ring structure of the local ring of a germ, named for a shorter instance search. -/
noncomputable local instance localRingCommRing (f : convergentSeries) : CommRing (LocalRing f) :=
  Ideal.Quotient.commRing _

/-- The colength of the image in the local ring of an ideal containing `f`. -/
theorem rank_quotient_map (f : convergentSeries) {K : Ideal convergentSeries}
    (h : Ideal.span {f} ≤ K) :
    Module.rank ℂ (LocalRing f ⧸ K.map (Ideal.Quotient.mk (Ideal.span {f}))) =
      Module.rank ℂ (convergentSeries ⧸ K) := by
  let π : convergentSeries →ₗ[ℂ] LocalRing f :=
    (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})).toLinearMap
  let K' := (K.map (Ideal.Quotient.mk (Ideal.span {f}))).restrictScalars ℂ
  let g : convergentSeries →ₗ[ℂ] (LocalRing f ⧸ K') := K'.mkQ.comp π
  have hg : Function.Surjective g :=
    K'.mkQ_surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span {f}))
  have hker : LinearMap.ker g = K.restrictScalars ℂ := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, Submodule.restrictScalars_mem]
    show Ideal.Quotient.mk _ a ∈ _ ↔ _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 h]
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ K).rank_eq,
    ← (Submodule.Quotient.restrictScalarsEquiv ℂ (K.map (Ideal.Quotient.mk (Ideal.span {f})))).rank_eq,
    ← hker]
  exact (g.quotKerEquivOfSurjective hg).rank_eq.symm

/-- The ideal `(xᵏ, y)` has colength `k` in `ℂ{x, y}`. -/
theorem rank_quotient_span (k : ℕ) :
    Module.rank ℂ (convergentSeries ⧸ Ideal.span {X 0 ^ k, X 1}) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, show Ideal.span {(1 : convergentSeries), X 1} = ⊤ from
      (Ideal.eq_top_iff_one _).2 (Ideal.subset_span (Or.inl rfl))]
    exact rank_subsingleton' ℂ _
  · have h := Sanity.finrank_quotient_span_X_pow_X k
    have : Module.Finite ℂ (convergentSeries ⧸ Ideal.span {X 0 ^ k, X 1}) :=
      Module.finite_of_finrank_pos (by omega)
    rw [← finrank_eq_rank, h]

theorem mem_maximal_iff (g : convergentSeries) :
    g ∈ Ideal.span {X 0, X 1} ↔ MvPowerSeries.constantCoeff g.1 = 0 := by
  have h := Sanity.mem_span_X_pow_X_iff 1 g
  rw [pow_one] at h
  rw [h]
  refine ⟨fun H => ?_, fun H j hj => ?_⟩
  · simpa using H 0 one_pos
  · obtain rfl : j = 0 := by omega
    simpa using H

variable {f : convergentSeries}

theorem span_le_maximal (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    Ideal.span {f} ≤ Ideal.span {X 0, X 1} :=
  (Ideal.span_singleton_le_iff_mem _).2 ((mem_maximal_iff f).2 hf)

/-- The maximal ideal of a germ through the origin has colength `1`. -/
theorem rank_quotient_maximalIdeal (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    Module.rank ℂ (LocalRing f ⧸ maximalIdeal f) = 1 := by
  rw [maximalIdeal, rank_quotient_map f (span_le_maximal hf)]
  have h := rank_quotient_span 1
  rw [pow_one] at h
  simpa using h

theorem eq_top_of_rank_zero {I : Ideal (LocalRing f)}
    (h : Module.rank ℂ (LocalRing f ⧸ I) = 0) : I = ⊤ :=
  Ideal.Quotient.subsingleton_iff.1 (rank_zero_iff.1 h)

theorem rank_quotient_top : Module.rank ℂ (LocalRing f ⧸ (⊤ : Ideal (LocalRing f))) = 0 :=
  rank_subsingleton' ℂ _

/-- `C^{[0 ≤ 0]}` is the pair `(R, R)`. -/
theorem nestedPairs_zero_zero (f : convergentSeries) : nestedPairs f 0 0 = {(⊤, ⊤)} := by
  ext ⟨I, J⟩
  constructor
  · rintro ⟨-, -, hI, hJ⟩
    exact Set.mem_singleton_iff.2 (Prod.ext (eq_top_of_rank_zero (by simpa using hI))
      (eq_top_of_rank_zero (by simpa using hJ)))
  · rintro ⟨⟩
    exact ⟨le_rfl, le_top, by simp only [Nat.cast_zero]; exact rank_quotient_top,
      by simp only [add_zero, Nat.cast_zero]; exact rank_quotient_top⟩

/-- `C^{[0 ≤ 1]}` of a germ through the origin is the pair `(R, 𝔪)`. -/
theorem nestedPairs_zero_one (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    nestedPairs f 0 1 = {(⊤, maximalIdeal f)} := by
  ext ⟨I, J⟩
  constructor
  · rintro ⟨-, hmJ, hI, hJ⟩
    obtain rfl : I = ⊤ := eq_top_of_rank_zero (by simpa using hI)
    rw [Ideal.mul_top] at hmJ
    refine Set.mem_singleton_iff.2 (Prod.ext rfl
      (((Sanity.maximalIdeal_isMaximal hf).eq_of_le ?_ hmJ).symm))
    rintro rfl
    rw [rank_quotient_top] at hJ
    simp at hJ
  · rintro ⟨⟩
    exact ⟨le_top, (Ideal.mul_top _).le, by simp only [Nat.cast_zero]; exact rank_quotient_top,
      by simp only [zero_add, Nat.cast_one]; exact rank_quotient_maximalIdeal hf⟩

/-- `C^{[0 ≤ 2]}` of a germ through the origin is empty: `m` is at most the number of generators
of `I`. -/
theorem nestedPairs_zero_two (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    nestedPairs f 0 2 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ⟨I, J⟩ => ?_
  rintro ⟨-, hmJ, hI, hJ⟩
  obtain rfl : I = ⊤ := eq_top_of_rank_zero (by simpa using hI)
  rw [Ideal.mul_top] at hmJ
  by_cases hJt : J = ⊤
  · subst hJt
    rw [rank_quotient_top] at hJ
    simp at hJ
  · rw [← (Sanity.maximalIdeal_isMaximal hf).eq_of_le hJt hmJ, rank_quotient_maximalIdeal hf] at hJ
    simp at hJ

theorem sq_le_span_sq : Ideal.span {X 0, X 1} * Ideal.span {X 0, X 1} ≤
    Ideal.span {X 0 ^ 2, X 1} := by
  rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
  rintro _ (rfl | rfl | rfl | rfl)
  · exact Ideal.subset_span (Or.inl (pow_two _).symm)
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl))
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))

/-- The pair `(𝔪, (x², y))` is a point of `C^{[1 ≤ 2]}` whenever `f ∈ (x², y)`. -/
theorem mem_nestedPairs_one_one (hf : MvPowerSeries.constantCoeff f.1 = 0)
    (h : f ∈ Ideal.span {X 0 ^ 2, X 1}) :
    (maximalIdeal f, (Ideal.span {X 0 ^ 2, X 1}).map (Ideal.Quotient.mk (Ideal.span {f}))) ∈
      nestedPairs f 1 1 := by
  refine ⟨?_, ?_, by simp only [Nat.cast_one]; exact rank_quotient_maximalIdeal hf, ?_⟩
  · refine Ideal.map_mono ?_
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe]
      rw [pow_two]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
    · exact Ideal.subset_span (Or.inr rfl)
  · dsimp only
    rw [maximalIdeal, ← Ideal.map_mul]
    exact Ideal.map_mono sq_le_span_sq
  · rw [rank_quotient_map f ((Ideal.span_singleton_le_iff_mem _).2 h), rank_quotient_span]

/-- For the smooth germ `y = 0` the scheme `C^{[1 ≤ 2]}` has a point. -/
theorem nestedPairs_smooth_one_one_nonempty : (nestedPairs (X 1) 1 1).Nonempty :=
  ⟨_, mem_nestedPairs_one_one (MvPowerSeries.constantCoeff_X 1)
    (Ideal.subset_span (Or.inr rfl))⟩

/-- For the node `x y = 0` the scheme `C^{[1 ≤ 2]}` has a point. -/
theorem nestedPairs_node_one_one_nonempty : (nestedPairs (X 0 * X 1) 1 1).Nonempty :=
  ⟨_, mem_nestedPairs_one_one (f := X 0 * X 1) (by
      show MvPowerSeries.constantCoeff ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) * .X 1) = 0
      simp)
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))⟩

/-- A larger ideal has a smaller colength. -/
theorem rank_quotient_mono {I J : Ideal (LocalRing f)} (h : I ≤ J) :
    Module.rank ℂ (LocalRing f ⧸ J) ≤ Module.rank ℂ (LocalRing f ⧸ I) :=
  LinearMap.rank_le_of_surjective ((Submodule.factor h).restrictScalars ℂ)
    (Submodule.factor_surjective h)

/-- A proper ideal of the local ring lies in its maximal ideal. -/
theorem le_maximalIdeal {I : Ideal (LocalRing f)} (hI : I ≠ ⊤) : I ≤ maximalIdeal f := by
  intro a ha
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  by_cases hg : MvPowerSeries.constantCoeff g.1 = 0
  · exact Ideal.mem_map_of_mem _ ((mem_maximal_iff g).2 hg)
  · exact absurd (Ideal.eq_top_of_isUnit_mem _ ha
      ((isUnit_of_constantCoeff_ne_zero hg).map _)) hI

/-- The only ideal of colength `1` is the maximal ideal. -/
theorem eq_maximalIdeal_of_rank_one (hf : MvPowerSeries.constantCoeff f.1 = 0)
    {I : Ideal (LocalRing f)} (h : Module.rank ℂ (LocalRing f ⧸ I) = 1) : I = maximalIdeal f := by
  have hne : I ≠ ⊤ := fun e => by
    subst e
    rw [rank_quotient_top] at h
    exact zero_ne_one h
  have hle := le_maximalIdeal hne
  refine le_antisymm hle fun a ha => ?_
  have : Module.Finite ℂ (LocalRing f ⧸ I) := Module.finite_of_rank_eq_one h
  have : Module.Finite ℂ (LocalRing f ⧸ maximalIdeal f) :=
    Module.finite_of_rank_eq_one (rank_quotient_maximalIdeal hf)
  let φ := (Submodule.factor hle).restrictScalars ℂ
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_eq_of_rank_eq (n := 1) (by simpa using h)).trans
        (finrank_eq_of_rank_eq (n := 1) (by simpa using rank_quotient_maximalIdeal hf)).symm)).2
      (Submodule.factor_surjective hle)
  refine (Submodule.Quotient.mk_eq_zero _).1 (hinj ?_)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2 ha

/-- For `m = 0` the two ideals agree: `C^{[l ≤ l]}` is the punctual Hilbert scheme of `l` points. -/
theorem mem_nestedPairs_zero_right_iff (f : convergentSeries) (l : ℕ) (I J : Ideal (LocalRing f)) :
    (I, J) ∈ nestedPairs f l 0 ↔ J = I ∧ Module.rank ℂ (LocalRing f ⧸ I) = l := by
  constructor
  · rintro ⟨hle, -, hI, hJ⟩
    refine ⟨le_antisymm hle fun a ha => ?_, hI⟩
    have : Module.Finite ℂ (LocalRing f ⧸ I) :=
      Module.rank_lt_aleph0_iff.1 (hI.trans_lt Cardinal.natCast_lt_aleph0)
    have : Module.Finite ℂ (LocalRing f ⧸ J) :=
      Module.rank_lt_aleph0_iff.1 (hJ.trans_lt Cardinal.natCast_lt_aleph0)
    let φ := (Submodule.factor hle).restrictScalars ℂ
    have hinj : Function.Injective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((finrank_eq_of_rank_eq hJ).trans (finrank_eq_of_rank_eq hI).symm)).2
        (Submodule.factor_surjective hle)
    refine (Submodule.Quotient.mk_eq_zero _).1 (hinj ?_)
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).2 ha
  · rintro ⟨rfl, h⟩
    exact ⟨le_rfl, Ideal.mul_le_right, h, h⟩

/-- For the smooth germ `y = 0` the scheme `C^{[1 ≤ 2]}` is the single point `(𝔪, 𝔪²)`. -/
theorem nestedPairs_smooth_one_one_subsingleton : (nestedPairs (X 1) 1 1).Subsingleton := by
  have hf : MvPowerSeries.constantCoeff (X 1).1 = 0 := MvPowerSeries.constantCoeff_X 1
  suffices key : ∀ p ∈ nestedPairs (X 1) 1 1,
      p = (maximalIdeal (X 1),
        (Ideal.span {X 0 ^ 2, X 1}).map (Ideal.Quotient.mk (Ideal.span {X 1}))) from
    fun p hp q hq => (key p hp).trans (key q hq).symm
  rintro ⟨I, J⟩ ⟨-, hmJ, hI, hJ⟩
  obtain rfl := eq_maximalIdeal_of_rank_one hf (by simpa using hI)
  refine Prod.ext rfl ?_
  have hsq := span_sq_le hmJ
  refine le_antisymm (fun a ha => ?_) hsq
  set K := (Ideal.span {X 0 ^ 2, X 1}).map (Ideal.Quotient.mk (Ideal.span {X 1})) with hK
  have hK2 : Module.rank ℂ (LocalRing (X 1) ⧸ K) = (2 : ℕ) := by
    rw [hK, rank_quotient_map _ ((Ideal.span_singleton_le_iff_mem _).2
      (Ideal.subset_span (Or.inr rfl))), rank_quotient_span]
  have : Module.Finite ℂ (LocalRing (X 1) ⧸ J) :=
    Module.finite_of_finrank_pos (by rw [finrank_eq_of_rank_eq hJ]; omega)
  have : Module.Finite ℂ (LocalRing (X 1) ⧸ K) :=
    Module.finite_of_finrank_pos (by rw [finrank_eq_of_rank_eq hK2]; omega)
  let φ := (Submodule.factor hsq).restrictScalars ℂ
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_eq_of_rank_eq hK2).trans (finrank_eq_of_rank_eq hJ).symm)).2
      (Submodule.factor_surjective hsq)
  refine (Submodule.Quotient.mk_eq_zero _).1 (hinj ?_)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2 ha
where
  span_sq_le {J : Ideal (LocalRing (X 1))}
      (hmJ : maximalIdeal (X 1) * maximalIdeal (X 1) ≤ J) :
      (Ideal.span {X 0 ^ 2, X 1}).map (Ideal.Quotient.mk (Ideal.span {X 1})) ≤ J := by
    refine le_trans ?_ hmJ
    rw [maximalIdeal, ← Ideal.map_mul, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact Ideal.mem_map_of_mem _
        (pow_two (X 0) ▸ Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl))
          (Ideal.subset_span (Or.inl rfl)))
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      rw [(Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {X 1})).2 (Ideal.mem_span_singleton_self (X 1))]
      exact zero_mem _

/-- For the smooth germ `y = 0` the scheme `C^{[1 ≤ 3]}` is empty. -/
theorem nestedPairs_smooth_one_two : nestedPairs (X 1) 1 2 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ⟨I, J⟩ => ?_
  rintro ⟨-, hmJ, hI, hJ⟩
  obtain rfl := eq_maximalIdeal_of_rank_one (f := X 1) (MvPowerSeries.constantCoeff_X 1)
    (by simpa using hI)
  have hle2 := rank_quotient_mono (nestedPairs_smooth_one_one_subsingleton.span_sq_le hmJ)
  rw [hJ, rank_quotient_map _ ((Ideal.span_singleton_le_iff_mem _).2
    (Ideal.subset_span (Or.inr rfl))), rank_quotient_span] at hle2
  exact absurd (Nat.cast_le.1 hle2) (by omega)

/-- The colength of the image, in a quotient of `ℂ{x, y}`, of an ideal containing the kernel. -/
theorem rank_quotient_map_mk {L K : Ideal convergentSeries} (h : L ≤ K) :
    Module.rank ℂ ((convergentSeries ⧸ L) ⧸ (K.map (Ideal.Quotient.mk L)).restrictScalars ℂ) =
      Module.rank ℂ (convergentSeries ⧸ K) := by
  let g : convergentSeries →ₗ[ℂ]
      ((convergentSeries ⧸ L) ⧸ (K.map (Ideal.Quotient.mk L)).restrictScalars ℂ) :=
    ((K.map (Ideal.Quotient.mk L)).restrictScalars ℂ).mkQ.comp (Ideal.Quotient.mkₐ ℂ L).toLinearMap
  have hg : Function.Surjective g :=
    (Submodule.mkQ_surjective _).comp (Ideal.Quotient.mkₐ_surjective ℂ L)
  have hker : LinearMap.ker g = K.restrictScalars ℂ := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, Submodule.restrictScalars_mem]
    show Ideal.Quotient.mk _ a ∈ _ ↔ _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 h]
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ K).rank_eq, ← hker]
  exact (g.quotKerEquivOfSurjective hg).rank_eq.symm

/-- The truncation of an ideal `K` containing `(f)` and `(x, y)^N`. -/
theorem truncate_map (f : convergentSeries) (N : ℕ) {K : Ideal convergentSeries}
    (h : Ideal.span {f} ≤ K) :
    truncate f N (K.map (Ideal.Quotient.mk (Ideal.span {f}))) =
      (K.map (Ideal.Quotient.mk
        (Ideal.span {f} ⊔ Ideal.span {X 0, X 1} ^ N))).restrictScalars ℂ := by
  rw [truncate, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 h]

/-- The kernel `(f) + (x, y)^N` of the truncation maps onto `𝔪^N`, so the truncation is
`R/𝔪^N`. -/
theorem map_truncationKernel (f : convergentSeries) (N : ℕ) :
    (Ideal.span {f} ⊔ Ideal.span {X 0, X 1} ^ N).map (Ideal.Quotient.mk (Ideal.span {f})) =
      maximalIdeal f ^ N := by
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow, maximalIdeal]

/-- A point of the Grassmannian from a subspace of finite colength. -/
noncomputable def point {V : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) {n : ℕ}
    (h : Module.rank ℂ (V ⧸ W) = n) : Grassmannian ℂ V n where
  toSubmodule := W
  finite_quotient := Module.rank_lt_aleph0_iff.1 (h ▸ Cardinal.natCast_lt_aleph0)
  projective_quotient := Module.Projective.of_free
  rankAtStalk_eq p := by
    have : Module.Finite ℂ (V ⧸ W) :=
      Module.rank_lt_aleph0_iff.1 (h ▸ Cardinal.natCast_lt_aleph0)
    rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, finrank_eq_of_rank_eq h]

/-- The empty germ: for a unit equation every truncation is the zero ring. -/
theorem subsingleton_truncation_one (N : ℕ) : Subsingleton (Truncation 1 N) :=
  Ideal.Quotient.subsingleton_iff.2 (by rw [Ideal.span_singleton_one, top_sup_eq])

/-- For the smooth germ `y = 0` the truncation `R/𝔪^N` has dimension `N`. -/
theorem finrank_truncation_smooth (N : ℕ) : finrank ℂ (Truncation (X 1) N) = N := by
  have h : Ideal.span {X 1} ⊔ Ideal.span {X 0, X 1} ^ N =
      Ideal.span {X 0 ^ N, X 1} := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (Or.inr rfl))
    · induction N with
      | zero =>
        rw [pow_zero, pow_zero]
        exact le_top.trans ((Ideal.eq_top_iff_one (Ideal.span {(1 : convergentSeries), X 1})).2
          (Ideal.subset_span (Or.inl rfl))).ge
      | succ N ih =>
        rw [pow_succ]
        refine (Ideal.mul_mono_left ih).trans ?_
        rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
        rintro _ (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe]
        · exact Ideal.subset_span (Or.inl (pow_succ _ _).symm)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr rfl))
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
    · rw [Ideal.span_le]
      rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe]
      · exact Ideal.mem_sup_right (Ideal.pow_mem_pow (Ideal.subset_span (s := {X 0, X 1}) (Or.inl rfl)) N)
      · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  show finrank ℂ (convergentSeries ⧸ (Ideal.span {X 1} ⊔ Ideal.span {X 0, X 1} ^ N)) = N
  rw [h, Sanity.finrank_quotient_span_X_pow_X]

/-- A nested pair with ideals containing `(x, y)^(l+m)` gives a point of `C^{[l ≤ l+m]}`. -/
theorem nestedHilbertImage_nonempty (f : convergentSeries) {l m N : ℕ}
    {K L : Ideal convergentSeries}
    (hK : Ideal.span {f} ⊔ Ideal.span {X 0, X 1} ^ N ≤ K)
    (hL : Ideal.span {f} ⊔ Ideal.span {X 0, X 1} ^ N ≤ L)
    (hmem : (K.map (Ideal.Quotient.mk (Ideal.span {f})),
      L.map (Ideal.Quotient.mk (Ideal.span {f}))) ∈ nestedPairs f l m) :
    (nestedHilbertImage f l m N).Nonempty := by
  obtain ⟨h₁, h₂, hI, hJ⟩ := hmem
  have hK' := le_sup_left.trans hK
  have hL' := le_sup_left.trans hL
  rw [rank_quotient_map f hK'] at hI
  rw [rank_quotient_map f hL'] at hJ
  exact ⟨(point _ ((rank_quotient_map_mk hK).trans hI), point _ ((rank_quotient_map_mk hL).trans hJ)),
    _, ⟨h₁, h₂, (rank_quotient_map f hK').trans hI, (rank_quotient_map f hL').trans hJ⟩,
    truncate_map f _ hK', truncate_map f _ hL'⟩

/-- Pairs forming a subsingleton have a subsingleton image. -/
theorem nestedHilbertImage_subsingleton (f : convergentSeries) {l m : ℕ} (N : ℕ)
    (h : (nestedPairs f l m).Subsingleton) : (nestedHilbertImage f l m N).Subsingleton := by
  rintro W ⟨p, hp, h₁, h₂⟩ W' ⟨p', hp', h₁', h₂'⟩
  obtain rfl := h hp hp'
  exact Prod.ext (Grassmannian.ext (h₁.symm.trans h₁')) (Grassmannian.ext (h₂.symm.trans h₂'))

open AlgebraicTopology in
/-- A scheme with exactly one point has Euler characteristic `1`. -/
theorem eulerCharacteristic_eq_one (f : convergentSeries) {l m N : ℕ}
    (hne : (nestedHilbertImage f l m N).Nonempty)
    (h : (nestedPairs f l m).Subsingleton) :
    eulerCharacteristic (nestedHilbertImageSpace f l m N) = 1 := by
  obtain ⟨W, hW⟩ := hne
  have : Subsingleton (nestedHilbertImageSpace f l m N) :=
    ⟨fun a b => Subtype.ext (nestedHilbertImage_subsingleton f _ h a.2 b.2)⟩
  have : Nonempty (nestedHilbertImageSpace f l m N) := ⟨⟨W, hW⟩⟩
  have : Unique (nestedHilbertImageSpace f l m N) := Classical.choice (unique_iff_subsingleton_and_nonempty _ |>.2 ⟨inferInstance, inferInstance⟩)
  rw [EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
    (Homeomorph.homeomorphOfUnique (nestedHilbertImageSpace f l m N) Unit),
    EulerCharacteristicSanity.eulerCharacteristic_point]

open AlgebraicTopology in
/-- `χ(C^{[0 ≤ 1]}) = 1` for a germ through the origin. -/
theorem eulerCharacteristic_zero_one (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    eulerCharacteristic (nestedHilbertSpace f 0 1) = 1 := by
  refine eulerCharacteristic_eq_one f ?_ (by rw [nestedPairs_zero_one hf]; exact Set.subsingleton_singleton)
  refine nestedHilbertImage_nonempty f (K := ⊤) (L := Ideal.span {X 0, X 1}) le_top
    (sup_le (span_le_maximal hf) (by rw [zero_add, pow_one])) ?_
  rw [nestedPairs_zero_one hf, Ideal.map_top]
  exact rfl

open AlgebraicTopology in
/-- `χ(C^{[0 ≤ 0]}) = 1`. -/
theorem eulerCharacteristic_zero_zero (f : convergentSeries) :
    eulerCharacteristic (nestedHilbertSpace f 0 0) = 1 := by
  refine eulerCharacteristic_eq_one f ?_ (by rw [nestedPairs_zero_zero]; exact Set.subsingleton_singleton)
  refine nestedHilbertImage_nonempty f (K := ⊤) (L := ⊤) le_top le_top ?_
  rw [nestedPairs_zero_zero, Ideal.map_top]
  exact rfl

open AlgebraicTopology in
/-- For the smooth germ `y = 0` we have `χ(C^{[1 ≤ 2]}) = 1`. -/
theorem eulerCharacteristic_smooth_one_one :
    eulerCharacteristic (nestedHilbertSpace (X 1) 1 1) = 1 := by
  refine eulerCharacteristic_eq_one _ ?_ nestedPairs_smooth_one_one_subsingleton
  refine nestedHilbertImage_nonempty (X 1) (K := Ideal.span {X 0, X 1})
    (L := Ideal.span {X 0 ^ 2, X 1}) (sup_le ?_ ?_) (sup_le ?_ ?_) ?_
  · exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (Or.inr rfl))
  · exact Ideal.pow_le_self two_ne_zero
  · exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (Or.inr rfl))
  · rw [pow_two]; exact sq_le_span_sq
  · exact mem_nestedPairs_one_one (MvPowerSeries.constantCoeff_X 1)
      (Ideal.subset_span (Or.inr rfl))

open AlgebraicTopology in
/-- `χ(C^{[0 ≤ 2]}) = 0` for a germ through the origin. -/
theorem eulerCharacteristic_zero_two (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    eulerCharacteristic (nestedHilbertSpace f 0 2) = 0 := by
  have : IsEmpty (nestedHilbertSpace f 0 2) :=
    ⟨fun W => by
      obtain ⟨p, hp, -⟩ := W.2
      rw [nestedPairs_zero_two hf] at hp
      exact hp⟩
  rw [EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
    (Homeomorph.empty (X := nestedHilbertSpace f 0 2) (Y := Empty)),
    EulerCharacteristicSanity.eulerCharacteristic_empty]

open AlgebraicTopology in
/-- At every exponent `N` the space of `C^{[0 ≤ 0]}` is a point. -/
theorem eulerCharacteristicAt_zero_zero (f : convergentSeries) (N : ℕ) :
    eulerCharacteristic (nestedHilbertSpaceAt f 0 0 N) = 1 := by
  show eulerCharacteristic (nestedHilbertImageSpace f 0 0 (max N (0 + 0))) = 1
  refine eulerCharacteristic_eq_one f ?_
    (by rw [nestedPairs_zero_zero]; exact Set.subsingleton_singleton)
  refine nestedHilbertImage_nonempty f (K := ⊤) (L := ⊤) le_top le_top ?_
  rw [nestedPairs_zero_zero, Ideal.map_top]
  exact rfl

open AlgebraicTopology in
/-- `χ(C^{[0 ≤ 1]}) = 1` for a germ through the origin, at every exponent `N`; so the exponent `0`,
too small for it, is replaced by a larger one. -/
theorem eulerCharacteristicAt_zero_one (hf : MvPowerSeries.constantCoeff f.1 = 0) (N : ℕ) :
    eulerCharacteristic (nestedHilbertSpaceAt f 0 1 N) = 1 := by
  show eulerCharacteristic (nestedHilbertImageSpace f 0 1 (max N (0 + 1))) = 1
  refine eulerCharacteristic_eq_one f ?_
    (by rw [nestedPairs_zero_one hf]; exact Set.subsingleton_singleton)
  refine nestedHilbertImage_nonempty f (K := ⊤) (L := Ideal.span {X 0, X 1}) le_top
    (sup_le (span_le_maximal hf) (Ideal.pow_le_self (by omega))) ?_
  rw [nestedPairs_zero_one hf, Ideal.map_top]
  exact rfl

/-- The coefficient of a linear monomial in a product. -/
theorem coeff_single_one_mul (i : Fin 2) (g h : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (g * h) =
      MvPowerSeries.constantCoeff g * MvPowerSeries.coeff (Finsupp.single i 1) h +
        MvPowerSeries.coeff (Finsupp.single i 1) g * MvPowerSeries.constantCoeff h := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.sum_antidiagonal_succ, MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- The value at the origin and the derivative at the origin along `d`. -/
noncomputable def jetMap (d : ℂ × ℂ) : convergentSeries →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi ![MvPowerSeries.coeff 0 ∘ₗ convergentSeries.val.toLinearMap,
    (d.1 • MvPowerSeries.coeff (Finsupp.single 0 1) +
      d.2 • MvPowerSeries.coeff (Finsupp.single 1 1)) ∘ₗ convergentSeries.val.toLinearMap]

theorem mem_ker_jetMap (d : ℂ × ℂ) (g : convergentSeries) :
    jetMap d g = 0 ↔ MvPowerSeries.constantCoeff g.1 = 0 ∧
      d.1 * MvPowerSeries.coeff (Finsupp.single 0 1) g.1 +
        d.2 * MvPowerSeries.coeff (Finsupp.single 1 1) g.1 = 0 := by
  simp [funext_iff, Fin.forall_fin_two, jetMap]

/-- The functions vanishing at the origin with derivative zero along `d`. -/
def directionIdeal (d : ℂ × ℂ) : Ideal convergentSeries where
  carrier := {g | jetMap d g = 0}
  zero_mem' := map_zero _
  add_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq] at hg hh ⊢
    rw [map_add, hg, hh, add_zero]
  smul_mem' r g hg := by
    rw [Set.mem_ofPred_eq, mem_ker_jetMap] at hg ⊢
    obtain ⟨h0, h1⟩ := hg
    refine ⟨?_, ?_⟩
    · show MvPowerSeries.constantCoeff (r.1 * g.1) = 0
      rw [map_mul, h0, mul_zero]
    · show d.1 * MvPowerSeries.coeff _ (r.1 * g.1) + d.2 * MvPowerSeries.coeff _ (r.1 * g.1) = 0
      rw [coeff_single_one_mul, coeff_single_one_mul, h0, mul_zero, mul_zero, add_zero, add_zero]
      linear_combination MvPowerSeries.constantCoeff r.1 * h1

theorem mem_directionIdeal (d : ℂ × ℂ) (g : convergentSeries) :
    g ∈ directionIdeal d ↔ jetMap d g = 0 := Iff.rfl

theorem directionIdeal_le_maximal (d : ℂ × ℂ) : directionIdeal d ≤ Ideal.span {X 0, X 1} :=
  fun g hg => (mem_maximal_iff g).2 ((mem_ker_jetMap d g).1 hg).1

theorem sq_le_directionIdeal (d : ℂ × ℂ) :
    Ideal.span {X 0, X 1} * Ideal.span {X 0, X 1} ≤ directionIdeal d := by
  rw [Ideal.mul_le]
  intro a ha b hb
  rw [mem_maximal_iff] at ha hb
  rw [mem_directionIdeal, mem_ker_jetMap]
  refine ⟨?_, ?_⟩
  · show MvPowerSeries.constantCoeff (a.1 * b.1) = 0
    rw [map_mul, ha, zero_mul]
  · show d.1 * MvPowerSeries.coeff _ (a.1 * b.1) + d.2 * MvPowerSeries.coeff _ (a.1 * b.1) = 0
    rw [coeff_single_one_mul, coeff_single_one_mul, ha, hb]
    ring

theorem jetMap_one (d : ℂ × ℂ) : jetMap d 1 = ![1, 0] := by
  ext i; fin_cases i <;> simp [jetMap, MvPowerSeries.coeff_one]

theorem jetMap_linear (d : ℂ × ℂ) (u v : ℂ) :
    jetMap d (u • X 0 + v • X 1) = ![0, d.1 * u + d.2 * v] := by
  classical
  ext i; fin_cases i <;>
    simp [jetMap, X, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff]

theorem mem_directionIdeal_linear (d : ℂ × ℂ) (u v : ℂ) :
    u • X 0 + v • X 1 ∈ directionIdeal d ↔ d.1 * u + d.2 * v = 0 := by
  rw [mem_directionIdeal, jetMap_linear]
  simp

theorem rank_quotient_directionIdeal {d : ℂ × ℂ} (hd : d ≠ 0) :
    Module.rank ℂ (convergentSeries ⧸ directionIdeal d) = 2 := by
  have hker : LinearMap.ker (jetMap d) = (directionIdeal d).restrictScalars ℂ := rfl
  obtain ⟨u, v, huv⟩ : ∃ u v : ℂ, d.1 * u + d.2 * v = 1 := by
    by_cases h : d.1 = 0
    · exact ⟨0, d.2⁻¹, by rw [mul_zero, zero_add, mul_inv_cancel₀ fun h' => hd (Prod.ext h h')]⟩
    · exact ⟨d.1⁻¹, 0, by rw [mul_zero, add_zero, mul_inv_cancel₀ h]⟩
  have hs : Function.Surjective (jetMap d) := fun w =>
    ⟨w 0 • 1 + w 1 • (u • X 0 + v • X 1), by
      rw [map_add, map_smul, map_smul, jetMap_one, jetMap_linear, huv]
      ext i; fin_cases i <;> simp⟩
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ (directionIdeal d)).rank_eq, ← hker,
    ((jetMap d).quotKerEquivOfSurjective hs).rank_eq]
  simp

/-- A series of `(x, y)` is a linear one up to `(x, y)²`. -/
theorem exists_linear_add (g : convergentSeries) (hg : g ∈ Ideal.span {X 0, X 1}) :
    ∃ u v : ℂ, ∃ r ∈ Ideal.span {X 0, X 1} * Ideal.span {X 0, X 1},
      g = u • X 0 + v • X 1 + r := by
  obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1
    (origin_pow_le 1 (show g ∈ (origin ^ 1).restrictScalars ℂ by simpa using hg))
  rw [pow_one] at hs
  obtain ⟨u, v, rfl⟩ := Submodule.mem_span_pair.1 hs
  exact ⟨u, v, r, pow_two (Ideal.span {X 0, X 1}) ▸ (Submodule.restrictScalars_mem ℂ _ r).1 hr, rfl⟩

/-- The kernel of the truncation of the node at `N = 2`. -/
noncomputable abbrev nodeKernel : Ideal convergentSeries :=
  Ideal.span {X 0 * X 1} ⊔ Ideal.span {X 0, X 1} ^ (1 + 1)

/-- The ideal of the germ `x y` and the square of the maximal ideal lie in every `directionIdeal`. -/
theorem node_kernel_le_directionIdeal (d : ℂ × ℂ) : nodeKernel ≤ directionIdeal d := by
  rw [nodeKernel, show (1 + 1 : ℕ) = 2 from rfl, pow_two]
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 (sq_le_directionIdeal d
    (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl)))))
    (sq_le_directionIdeal d)

theorem sq_le_nodeKernel :
    Ideal.span {X 0, X 1} * Ideal.span {X 0, X 1} ≤ nodeKernel :=
  le_sup_of_le_right (pow_two _).ge

/-- The truncation `R/𝔪²` of the node has dimension `3`, with basis `1, x, y`. -/
theorem finrank_truncation_node : finrank ℂ (Truncation (X 0 * X 1) (1 + 1)) = 3 := by
  classical
  let Φ : convergentSeries →ₗ[ℂ] (Fin 3 → ℂ) :=
    LinearMap.pi fun i => MvPowerSeries.coeff
      (![0, Finsupp.single 0 1, Finsupp.single 1 1] i) ∘ₗ convergentSeries.val.toLinearMap
  have hlin : ∀ c u v : ℂ, Φ (c • 1 + (u • X 0 + v • X 1)) = ![c, u, v] := fun c u v => by
    ext i; fin_cases i <;>
      simp [Φ, X, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one, Finsupp.single_eq_single_iff]
  have hs : Function.Surjective Φ := fun w =>
    ⟨_, (hlin (w 0) (w 1) (w 2)).trans (by ext i; fin_cases i <;> rfl)⟩
  have hker : LinearMap.ker Φ = nodeKernel.restrictScalars ℂ := by
    ext g
    constructor
    · intro hg
      have h0 : MvPowerSeries.constantCoeff g.1 = 0 := congrFun (LinearMap.mem_ker.1 hg) 0
      obtain ⟨u, v, r, hr, rfl⟩ := exists_linear_add g ((mem_maximal_iff g).2 h0)
      have hr0 : Φ r = 0 := by
        have e₁ := (mem_ker_jetMap (1, 0) r).1 (sq_le_directionIdeal _ hr)
        have e₂ := (mem_ker_jetMap (0, 1) r).1 (sq_le_directionIdeal _ hr)
        ext i; fin_cases i
        · simpa [Φ] using e₁.1
        · simpa [Φ] using e₁.2
        · simpa [Φ] using e₂.2
      have h := (LinearMap.mem_ker.1 hg)
      rw [map_add, hr0, add_zero, ← zero_add (u • X 0 + v • X 1),
        ← zero_smul ℂ (1 : convergentSeries), hlin] at h
      have hu : u = 0 := by simpa using congrFun h 1
      have hv : v = 0 := by simpa using congrFun h 2
      rw [hu, hv, zero_smul, zero_smul, add_zero, zero_add]
      exact sq_le_nodeKernel hr
    · intro hg
      have e₁ := (mem_ker_jetMap (1, 0) g).1 (node_kernel_le_directionIdeal _ hg)
      have e₂ := (mem_ker_jetMap (0, 1) g).1 (node_kernel_le_directionIdeal _ hg)
      rw [LinearMap.mem_ker]
      ext i; fin_cases i
      · simpa [Φ] using e₁.1
      · simpa [Φ] using e₁.2
      · simpa [Φ] using e₂.2
  show finrank ℂ (convergentSeries ⧸ nodeKernel) = 3
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ nodeKernel).finrank_eq, ← hker,
    (Φ.quotKerEquivOfSurjective hs).finrank_eq, finrank_fin_fun]

/-- The truncation `R/𝔪²` of the cusp `y² = x³` has dimension `3` as well: the product `x y` is
zero in it. -/
theorem finrank_truncation_cusp : finrank ℂ (Truncation (X 1 ^ 2 - X 0 ^ 3) 2) = 3 := by
  have h : ∀ g ∈ Ideal.span {X 0, X 1} ^ 2,
      Ideal.span {g} ⊔ Ideal.span {X 0, X 1} ^ 2 = Ideal.span {X 0, X 1} ^ 2 := fun g hg =>
    sup_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 hg)
  have hx : (X 0 : convergentSeries) ∈ Ideal.span {X 0, X 1} := Ideal.subset_span (Or.inl rfl)
  have hy : (X 1 : convergentSeries) ∈ Ideal.span {X 0, X 1} := Ideal.subset_span (Or.inr rfl)
  have hn := finrank_truncation_node
  show finrank ℂ (convergentSeries ⧸
    (Ideal.span {X 1 ^ 2 - X 0 ^ 3} ⊔ Ideal.span {X 0, X 1} ^ 2)) = 3
  rw [h _ (sub_mem (Ideal.pow_mem_pow hy 2)
    (Ideal.pow_le_pow_right (by norm_num) (Ideal.pow_mem_pow hx 3)))]
  change finrank ℂ (convergentSeries ⧸
    (Ideal.span {X 0 * X 1} ⊔ Ideal.span {X 0, X 1} ^ 2)) = 3 at hn
  rwa [h _ (pow_two (Ideal.span {X 0, X 1}) ▸ Ideal.mul_mem_mul hx hy)] at hn

/-- Over the cusp `y² = x³` the pair of `(x², y)` and its smaller ideal `(x², y²)` is no point of
`C^{[2 ≤ 4]}`: the product `x y` lies in `𝔪 (x², y)` but not in the smaller ideal. -/
theorem notMem_nestedPairs_cusp :
    ((Ideal.span {X 0 ^ 2, X 1}).map (Ideal.Quotient.mk (Ideal.span {X 1 ^ 2 - X 0 ^ 3})),
      (Ideal.span {X 0 ^ 2, X 1 ^ 2}).map (Ideal.Quotient.mk (Ideal.span {X 1 ^ 2 - X 0 ^ 3}))) ∉
      nestedPairs (X 1 ^ 2 - X 0 ^ 3) 2 2 := by
  classical
  rintro ⟨-, h, -⟩
  have hf : Ideal.span {X 1 ^ 2 - X 0 ^ 3} ≤ Ideal.span {X 0 ^ 2, X 1 ^ 2} :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_pair.2 ⟨-X 0, 1, by ring⟩)
  have hxy : X 0 * X 1 ∈ Ideal.span {X 0 ^ 2, X 1 ^ 2} := by
    have h1 : Ideal.Quotient.mk (Ideal.span {X 1 ^ 2 - X 0 ^ 3}) (X 0 * X 1) ∈
        (Ideal.span {X 0 ^ 2, X 1 ^ 2}).map (Ideal.Quotient.mk (Ideal.span {X 1 ^ 2 - X 0 ^ 3})) :=
      h (by
        rw [map_mul]
        exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl rfl)))
          (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr rfl))))
    rwa [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hf] at h1
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hxy
  have hc (i : Fin 2) (c : convergentSeries) :
      MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
        (c * X i ^ 2 : convergentSeries).1 = 0 :=
    MvPowerSeries.X_pow_dvd_iff.1 (Dvd.intro_left c.1 rfl) _ (by fin_cases i <;> simp)
  have h2 := congrArg (fun g : convergentSeries =>
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) g.1) hab
  have h3 : MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) = 0 :=
    h2.symm.trans ((map_add _ _ _).trans ((congrArg₂ (· + ·) (hc 0 a) (hc 1 b)).trans (add_zero 0)))
  rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
    MvPowerSeries.coeff_monomial_same, one_mul] at h3
  exact one_ne_zero h3

/-- The truncation at the exponent `0` is the zero ring. -/
theorem subsingleton_truncation_zero (f : convergentSeries) : Subsingleton (Truncation f 0) :=
  Ideal.Quotient.subsingleton_iff.2 (by rw [pow_zero, Ideal.one_eq_top, sup_top_eq])

/-- Every truncation `R/𝔪^N` is finite dimensional. -/
theorem finite_truncation_germ (f : convergentSeries) (N : ℕ) :
    Module.Finite ℂ (Truncation f N) :=
  finite_truncation f N

/-- On the ideals containing `𝔪^N` the truncation is injective and keeps the colength. -/
theorem truncate_injective_and_colength (f : convergentSeries) (N : ℕ) :
    Set.InjOn (truncate f N) {I | maximalIdeal f ^ N ≤ I} ∧
      ∀ I : Ideal (LocalRing f), maximalIdeal f ^ N ≤ I →
        Module.rank ℂ (Truncation f N ⧸ truncate f N I) = Module.rank ℂ (LocalRing f ⧸ I) :=
  ⟨fun _ hI _ hJ h => truncate_injective hI hJ h, fun _ hI => rank_quotient_truncate hI⟩

/-- For `N ≥ l + m` the pairs are in bijection with their images, and another such exponent gives
an isomorphic variety by a map compatible with the pairs. -/
theorem image_bijection_independent (f : convergentSeries) {l m N N' : ℕ} (hN : l + m ≤ N)
    (hN' : l + m ≤ N') :
    (∃ e : nestedPairs f l m ≃ nestedHilbertImage f l m N,
      ∀ p : nestedPairs f l m, (e p).1.1.toSubmodule = truncate f N p.1.1 ∧
        (e p).1.2.toSubmodule = truncate f N p.1.2) ∧
    ∃ e : nestedHilbertImage f l m N ≃ nestedHilbertImage f l m N',
      (∀ (W : nestedHilbertImage f l m N) (p : Ideal (LocalRing f) × Ideal (LocalRing f)),
        p ∈ nestedPairs f l m → truncate f N p.1 = W.1.1.toSubmodule →
        truncate f N p.2 = W.1.2.toSubmodule →
        truncate f N' p.1 = (e W).1.1.toSubmodule ∧ truncate f N' p.2 = (e W).1.2.toSubmodule) ∧
      Grassmannian.IsRegularPairMap _ _ e ∧ Grassmannian.IsRegularPairMap _ _ e.symm :=
  ⟨exists_nestedPairsEquiv hN, exists_regular_nestedHilbertImage_equiv hN hN'⟩

theorem node_constantCoeff :
    MvPowerSeries.constantCoeff (X 0 * X 1 : convergentSeries).1 = 0 := by
  show MvPowerSeries.constantCoeff ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) * .X 1) = 0
  simp

theorem node_mem {d : ℂ × ℂ} (hd : d ≠ 0) :
    (maximalIdeal (X 0 * X 1),
      (directionIdeal d).map (Ideal.Quotient.mk (Ideal.span {X 0 * X 1}))) ∈
      nestedPairs (X 0 * X 1) 1 1 := by
  refine ⟨Ideal.map_mono (directionIdeal_le_maximal d), ?_,
    by simp only [Nat.cast_one]; exact rank_quotient_maximalIdeal node_constantCoeff, ?_⟩
  · dsimp only
    rw [maximalIdeal, ← Ideal.map_mul]
    exact Ideal.map_mono (sq_le_directionIdeal d)
  · rw [rank_quotient_map _ (le_sup_left.trans (node_kernel_le_directionIdeal d)),
      rank_quotient_directionIdeal hd]
    norm_num

theorem nodeKernel_le_maximal : nodeKernel ≤ Ideal.span {X 0, X 1} :=
  sup_le ((Ideal.span_singleton_le_iff_mem _).2
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))))
    (Ideal.pow_le_self two_ne_zero)

theorem rank_quotient_maximal :
    Module.rank ℂ (convergentSeries ⧸ Ideal.span {X 0, X 1}) = (1 : ℕ) := by
  have h := rank_quotient_span 1
  rwa [pow_one] at h

/-- The pair `(𝔪, directionIdeal d)` in `R/𝔪²`. -/
noncomputable def nodePair (d : {d : ℂ × ℂ // d ≠ 0}) :
    Grassmannian ℂ (Truncation (X 0 * X 1) (1 + 1)) 1 ×
      Grassmannian ℂ (Truncation (X 0 * X 1) (1 + 1)) (1 + 1) :=
  (point _ ((rank_quotient_map_mk nodeKernel_le_maximal).trans rank_quotient_maximal),
    point (n := 1 + 1) _ ((rank_quotient_map_mk (node_kernel_le_directionIdeal d.1)).trans
      ((rank_quotient_directionIdeal d.2).trans (by norm_num))))

/-- The point of `C^{[1 ≤ 2]}` of the node given by a direction at the origin. -/
noncomputable def nodePoint (d : {d : ℂ × ℂ // d ≠ 0}) : nestedHilbertSpace (X 0 * X 1) 1 1 :=
  ⟨nodePair d, _, node_mem d.2, truncate_map _ _ (le_sup_left.trans nodeKernel_le_maximal),
    truncate_map _ _ (le_sup_left.trans (node_kernel_le_directionIdeal d.1))⟩

theorem continuous_nodePoint : Continuous nodePoint := by
  let V := Truncation (X 0 * X 1) (1 + 1)
  let φ (d : ℂ × ℂ) : Fin 2 → Dual ℂ V := fun i =>
    ((nodeKernel.restrictScalars ℂ).liftQ ((LinearMap.proj i).comp (jetMap d)) fun g hg => by
      simp [(mem_directionIdeal d g).1 (node_kernel_le_directionIdeal d hg)]) ∘ₗ
        (Submodule.Quotient.restrictScalarsEquiv ℂ nodeKernel).symm.toLinearMap
  have hφ : ∀ d i g, φ d i (Ideal.Quotient.mk nodeKernel g) = jetMap d g i := fun d i g => rfl
  have hker : ∀ d, (⨅ i, LinearMap.ker (φ d i)) =
      ((directionIdeal d).map (Ideal.Quotient.mk nodeKernel)).restrictScalars ℂ := fun d => by
    ext a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Submodule.mem_iInf, Submodule.restrictScalars_mem,
      ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 (node_kernel_le_directionIdeal d),
      mem_directionIdeal, funext_iff]
    simp only [LinearMap.mem_ker]
    rfl
  have hli : ∀ d : {d : ℂ × ℂ // d ≠ 0}, LinearIndependent ℂ (φ d.1) := fun d => by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := LinearMap.congr_fun hc (Ideal.Quotient.mk nodeKernel 1)
    have h := fun u v : ℂ => LinearMap.congr_fun hc (Ideal.Quotient.mk nodeKernel (u • X 0 + v • X 1))
    simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      hφ, jetMap_one, jetMap_linear] at h0 h
    have hx := h 1 0
    have hy := h 0 1
    simp at h0 hx hy
    fin_cases i
    · exact h0
    · by_contra hc'
      exact d.2 (Prod.ext (hx.resolve_left hc') (hy.resolve_left hc'))
  have h2 : @Continuous _ _ _ (Grassmannian.classicalTopology ℂ V (1 + 1))
      fun d => (nodePair d).2 := by
    let _ : TopologicalSpace (Dual ℂ V) := moduleTopology ℂ (Dual ℂ V)
    have : IsModuleTopology ℂ (Dual ℂ V) := ⟨rfl⟩
    have : ContinuousSMul ℂ (Dual ℂ V) := IsModuleTopology.toContinuousSMul ℂ _
    have : ContinuousAdd (Dual ℂ V) := IsModuleTopology.toContinuousAdd ℂ _
    refine continuous_induced_rng.2 ?_
    have hc : Continuous fun d : {d : ℂ × ℂ // d ≠ 0} => (⟨φ d.1, hli d⟩ :
        {ψ : Fin 2 → Dual ℂ V // LinearIndependent ℂ ψ}) := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      fin_cases i
      · refine (continuous_const (y := φ (1, 0) 0)).congr fun d => LinearMap.ext fun a => ?_
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
        rfl
      · refine ((continuous_subtype_val.fst.smul continuous_const).add
          (continuous_subtype_val.snd.smul continuous_const)).congr
            (f := fun d : {d : ℂ × ℂ // d ≠ 0} => d.1.1 • φ (1, 0) 1 + d.1.2 • φ (0, 1) 1)
            fun d => LinearMap.ext fun a => ?_
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
        show d.1.1 * jetMap (1, 0) g 1 + d.1.2 * jetMap (0, 1) g 1 = jetMap d.1 g 1
        simp [jetMap]
    let _ : TopologicalSpace (Submodule ℂ V) :=
      .coinduced (fun ψ : {ψ : Fin 2 → Dual ℂ V // LinearIndependent ℂ ψ} =>
        ⨅ i, LinearMap.ker (ψ.1 i)) inferInstance
    exact ((continuous_coinduced_rng.comp hc).congr fun d => hker d.1)
  let _ := Grassmannian.classicalTopology ℂ V 1
  let _ := Grassmannian.classicalTopology ℂ V (1 + 1)
  exact (continuous_const.prodMk h2).subtype_mk _

theorem nodePair_snd (d : {d : ℂ × ℂ // d ≠ 0}) : (nodePair d).2.toSubmodule =
    ((directionIdeal d.1).map (Ideal.Quotient.mk nodeKernel)).restrictScalars ℂ :=
  rfl

theorem nodePoint_val (d : {d : ℂ × ℂ // d ≠ 0}) : (nodePoint d).1 = nodePair d :=
  rfl

/-- Two directions give the same point exactly when they are proportional. -/
theorem nodePoint_eq_iff (d e : {d : ℂ × ℂ // d ≠ 0}) :
    nodePoint d = nodePoint e ↔ d.1.1 * e.1.2 = d.1.2 * e.1.1 := by
  constructor
  · intro h
    have hg := (mem_directionIdeal_linear d.1 d.1.2 (-d.1.1)).2 (by ring)
    have hm := Ideal.mem_map_of_mem (Ideal.Quotient.mk nodeKernel) hg
    have h' : (nodePair d).2.toSubmodule = (nodePair e).2.toSubmodule := by
      rw [← nodePoint_val, ← nodePoint_val, h]
    rw [nodePair_snd, nodePair_snd] at h'
    rw [Submodule.restrictScalars_injective ℂ _ _ h',
      ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 (node_kernel_le_directionIdeal e.1), mem_directionIdeal_linear] at hm
    linear_combination -hm
  · intro h
    have key : directionIdeal d.1 = directionIdeal e.1 := Ideal.ext fun g => by
      rw [mem_directionIdeal, mem_directionIdeal, mem_ker_jetMap, mem_ker_jetMap]
      refine and_congr_right fun _ => ?_
      set cx := MvPowerSeries.coeff (Finsupp.single 0 1) g.1
      set cy := MvPowerSeries.coeff (Finsupp.single 1 1) g.1
      have hd := d.2
      have he := e.2
      rw [Ne, Prod.ext_iff, not_and_or] at hd he
      constructor
      · intro h'
        rcases hd with hd | hd <;> apply (mul_eq_zero.1 _).resolve_left hd
        · linear_combination e.1.1 * h' + cy * h
        · linear_combination e.1.2 * h' - cx * h
      · intro h'
        rcases he with he | he <;> apply (mul_eq_zero.1 _).resolve_left he
        · linear_combination d.1.1 * h' - cy * h
        · linear_combination d.1.2 * h' + cx * h
    refine Subtype.ext ?_
    rw [nodePoint_val, nodePoint_val]
    refine Prod.ext (Grassmannian.ext rfl) (Grassmannian.ext ?_)
    rw [nodePair_snd, nodePair_snd, key]

/-- Every point of `C^{[1 ≤ 2]}` of the node comes from a direction at the origin. -/
theorem surjective_nodePoint : Function.Surjective nodePoint := by
  rintro ⟨W, ⟨I, J⟩, ⟨hle, hmJ, hI, hJ⟩, hW₁, hW₂⟩
  obtain rfl : I = maximalIdeal (X 0 * X 1) :=
    eq_maximalIdeal_of_rank_one node_constantCoeff (by simpa using hI)
  let K := J.comap (Ideal.Quotient.mk (Ideal.span {X 0 * X 1}))
  have hfK : Ideal.span {X 0 * X 1} ≤ K := (Ideal.mk_ker).ge.trans (Ideal.ker_le_comap _)
  have hKJ : K.map (Ideal.Quotient.mk _) = J :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J
  have hKm : K ≤ Ideal.span {X 0, X 1} := by
    refine (Ideal.comap_mono hle).trans ?_
    rw [maximalIdeal, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 (span_le_maximal node_constantCoeff)]
  have hsq : Ideal.span {X 0, X 1} * Ideal.span {X 0, X 1} ≤ K := by
    refine le_trans ?_ (Ideal.comap_mono hmJ)
    rw [maximalIdeal, ← Ideal.map_mul]
    exact Ideal.le_comap_map
  have hK : Module.rank ℂ (convergentSeries ⧸ K) = (2 : ℕ) := by
    rw [← rank_quotient_map _ hfK, hKJ]
    exact hJ
  have : Module.Finite ℂ (convergentSeries ⧸ K) :=
    Module.rank_lt_aleph0_iff.1 (hK ▸ Cardinal.natCast_lt_aleph0)
  let Λ : (ℂ × ℂ) →ₗ[ℂ] convergentSeries ⧸ K :=
    (Ideal.Quotient.mkₐ ℂ K).toLinearMap ∘ₗ
      ((LinearMap.fst ℂ ℂ ℂ).smulRight (X 0) + (LinearMap.snd ℂ ℂ ℂ).smulRight (X 1))
  have hΛ : ∀ w, Λ w = Ideal.Quotient.mk K (w.1 • X 0 + w.2 • X 1) := fun w => rfl
  have hninj : ¬ Function.Injective Λ := by
    intro h
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_prod, finrank_self, finrank_eq_of_rank_eq hK])).1 h 1
    rw [hΛ, ← map_one (Ideal.Quotient.mk K), Ideal.Quotient.eq] at hw
    classical
    simpa [X] using (mem_maximal_iff _).1 (hKm hw)
  rw [injective_iff_map_eq_zero] at hninj
  push Not at hninj
  obtain ⟨⟨a, b⟩, hab, hne⟩ := hninj
  rw [hΛ, Ideal.Quotient.eq_zero_iff_mem] at hab
  have hd : ((b, -a) : ℂ × ℂ) ≠ 0 := fun h => hne (by
    rw [Prod.ext_iff] at h ⊢
    exact ⟨neg_eq_zero.1 h.2, h.1⟩)
  have hdK : directionIdeal (b, -a) ≤ K := by
    intro g hg
    obtain ⟨u, v, r, hr, rfl⟩ := exists_linear_add g (directionIdeal_le_maximal _ hg)
    have huv := (mem_directionIdeal_linear _ u v).1
      (((directionIdeal _).add_mem_iff_left (sq_le_directionIdeal _ hr)).1 hg)
    refine K.add_mem ?_ (hsq hr)
    obtain ⟨c, rfl, rfl⟩ : ∃ c : ℂ, u = c * a ∧ v = c * b := by
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb => hne (by rw [ha, hb]; rfl)
        subst ha
        refine ⟨v / b, ?_, (div_mul_cancel₀ v hb).symm⟩
        simpa [hb] using huv
      · refine ⟨u / a, (div_mul_cancel₀ u ha).symm, ?_⟩
        field_simp
        linear_combination -huv
    rw [mul_smul, mul_smul, ← smul_add]
    exact Submodule.smul_of_tower_mem K c hab
  have hKd : directionIdeal (b, -a) = K := by
    refine le_antisymm hdK fun g hg => ?_
    have : Module.Finite ℂ (convergentSeries ⧸ directionIdeal (b, -a)) :=
      Module.rank_lt_aleph0_iff.1
        (rank_quotient_directionIdeal hd ▸ Cardinal.natCast_lt_aleph0)
    have hinj : Function.Injective ((Submodule.factor hdK).restrictScalars ℂ) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((finrank_eq_of_rank_eq (n := 2) (by exact_mod_cast rank_quotient_directionIdeal hd)).trans
          (finrank_eq_of_rank_eq hK).symm)).2 (Submodule.factor_surjective hdK)
    refine (Submodule.Quotient.mk_eq_zero _).1 (hinj ?_)
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).2 hg
  refine ⟨⟨(b, -a), hd⟩, Subtype.ext (Prod.ext (Grassmannian.ext ?_) (Grassmannian.ext ?_))⟩
  · exact ((truncate_map _ _ (le_sup_left.trans nodeKernel_le_maximal)).symm.trans hW₁)
  · refine ((truncate_map _ _
      (le_sup_left.trans (node_kernel_le_directionIdeal (b, -a)))).symm.trans ?_).trans hW₂
    rw [hKd, hKJ]

open scoped Classical in
/-- The nested Hilbert scheme `C^{[1 ≤ 2]}` of the node is not discrete: the tangent directions
give a continuous curve that is not constant. -/
theorem exists_nonconstant_curve_node :
    ∃ γ : ℂ → nestedHilbertSpace (X 0 * X 1) 1 1, Continuous γ ∧ γ 0 ≠ γ 1 :=
  ⟨fun t => nodePoint ⟨(1, t), by simp⟩,
    continuous_nodePoint.comp
      (Continuous.subtype_mk (f := fun t : ℂ => ((1, t) : ℂ × ℂ)) (by fun_prop) fun t => by simp),
    fun h => by simpa using (nodePoint_eq_iff _ _).1 h⟩

/-- The nested Hilbert schemes are separated: both ideals of a pair count for the topology. -/
theorem t2Space_nestedHilbertSpace (f : convergentSeries) (l m : ℕ) :
    T2Space (nestedHilbertSpace f l m) := by
  have := finite_truncation f (l + m)
  let _ := Grassmannian.classicalTopology ℂ (Truncation f (l + m)) l
  let _ := Grassmannian.classicalTopology ℂ (Truncation f (l + m)) (l + m)
  obtain ⟨n, P, -, ⟨e⟩⟩ := (isZariskiClosedPair_nestedHilbertImage (f := f)
    (le_refl (l + m))).exists_homeomorph_zeroSet (Module.finBasis ℂ _)
  exact e.isEmbedding.t2Space

open AlgebraicTopology OnePoint Filter Topology in
/-- The nested Hilbert scheme `C^{[1 ≤ 2]}` of the node is the projective line of the tangent
directions, so its Euler characteristic is `2`. -/
theorem eulerCharacteristic_node_one_one :
    eulerCharacteristic (nestedHilbertSpace (X 0 * X 1) 1 1) = 2 := by
  have := t2Space_nestedHilbertSpace (X 0 * X 1) 1 1
  let ψ : OnePoint ℂ → nestedHilbertSpace (X 0 * X 1) 1 1 := fun p =>
    p.elim (nodePoint ⟨(0, 1), by simp⟩) fun t => nodePoint ⟨(1, t), by simp⟩
  have hbij : Function.Bijective ψ := by
    refine ⟨fun p q h => ?_, fun W => ?_⟩
    · induction p using OnePoint.rec <;> induction q using OnePoint.rec <;>
        simp [ψ, nodePoint_eq_iff] at h ⊢
      exact h.symm
    · obtain ⟨⟨⟨u, v⟩, hd⟩, rfl⟩ := surjective_nodePoint W
      by_cases hu : u = 0
      · refine ⟨∞, ?_⟩
        subst hu
        simp [ψ, nodePoint_eq_iff]
      · refine ⟨((v / u : ℂ) : OnePoint ℂ), ?_⟩
        simp only [ψ, OnePoint.elim_some, nodePoint_eq_iff]
        field_simp
  have hcont : Continuous ψ := by
    rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
    refine ⟨?_, continuous_nodePoint.comp
      (Continuous.subtype_mk (f := fun t : ℂ => ((1, t) : ℂ × ℂ)) (by fun_prop) fun t => by simp)⟩
    have hlim : Tendsto (fun t : ℂ => (⟨(t⁻¹, 1), by simp⟩ : {d : ℂ × ℂ // d ≠ 0}))
        (cocompact ℂ) (𝓝 ⟨(0, 1), by simp⟩) := by
      rw [tendsto_subtype_rng, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded.prodMk_nhds tendsto_const_nhds
    refine ((continuous_nodePoint.tendsto _).comp hlim).congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with t ht
    refine (nodePoint_eq_iff _ _).2 ?_
    have : t ≠ 0 := ht
    field_simp
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hbij) hcont
  rw [← EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant e,
    EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
      (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])),
    EulerCharacteristicSanity.eulerCharacteristic_sphere_two]

open AlgebraicTopology in
/-- At the exponent `2` the space of the pairs `C^{[1 ≤ 2]}` of the node has Euler characteristic
`2`, not that of a discrete set of directions. -/
theorem eulerCharacteristicAt_node_one_one :
    eulerCharacteristic (nestedHilbertSpaceAt (X 0 * X 1) 1 1 2) = 2 := by
  rw [nestedHilbertSpaceAt_eq (le_refl (1 + 1))]
  exact eulerCharacteristic_node_one_one

/-- The exponent is harmless: at every `N` the space is homeomorphic to the space at `l + m`. -/
theorem nestedHilbertSpaceAt_homeomorph (f : convergentSeries) (l m N : ℕ) :
    Nonempty (nestedHilbertSpaceAt f l m N ≃ₜ nestedHilbertSpace f l m) := by
  rcases le_total (l + m) N with hN | hN
  · exact SkeinStructure.Constructible.nonempty_homeomorph_nestedHilbertSpaceAt hN
  · show Nonempty (nestedHilbertImageSpace f l m (max N (l + m)) ≃ₜ
      nestedHilbertImageSpace f l m (l + m))
    rw [max_eq_right hN]
    exact ⟨Homeomorph.refl _⟩

end NestedHilbertSanity
end PlaneCurve
