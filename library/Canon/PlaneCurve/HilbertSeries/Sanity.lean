/-
Tests for the generating series of the punctual Hilbert schemes of a plane curve germ.
-/
import Canon.Lemmas.FurtherTheory.DoublePointGenerators
import Canon.Lemmas.FurtherTheory.NestedSeriesStrata
import Canon.Lemmas.PlaneCurve.Multiplicity
import Canon.Lemmas.PlaneCurve.TangentDirections
import Canon.PlaneCurve.HilbertSeries
import Canon.PlaneCurve.NestedHilbert.Sanity

/-!
# Tests for the generating series of punctual Hilbert schemes

* Both series have vanishing coefficients in odd and in negative degrees.
* A germ not through the origin has both series equal to `1`.
* A germ through the origin has constant coefficient `1 - a²` in both series.
* The smooth germ `y = 0` has both series equal to `(1 - a²)/(1 - q²)`.
* The node `x y = 0` has coefficient `(1 - a²)²` at `q²` in both series: its maximal ideal needs
  two generators, and its nested schemes above `𝔪` are a point, a projective line and a point, of
  Euler characteristics `1`, `2`, `1`, the binomial coefficients of that exponent.
* A germ of multiplicity at least `3` has coefficient `2 (1 - a²)²` at `q⁴` in both series: its
  ideals of colength two form a projective line and each needs two generators.
* For every germ and every degree the two series agree: `χ(C^{[l ≤ l+m]})` is the sum over `r` of
  `r.choose m` times that of the stratum of `r` generators, as the fibres are Grassmannians.
* The node is a reduced germ.
* At `q⁴` both series of the cusp `y² = x³` have `(1 - a²) + (1 - a²)²`, one ideal of the line of
  ideals of colength two needing two generators, and those of the node have `2 (1 - a²)²`, two
  ideals needing two.
* Each point of `C^{[l]}` lies in exactly one stratum.
* The powers of `a²` go up to the multiplicity at most.
* The number `m` of a nested pair is at most the number of generators of the larger ideal, so for
  each colength only finitely many `m` contribute.
-/

namespace PlaneCurve
namespace HilbertSeriesSanity

open LaurentPolynomial (T)
open AlgebraicTopology (eulerCharacteristic)
open Module NestedHilbertSanity

/-- The ring structure of the local ring of a germ, named for a shorter instance search. -/
noncomputable local instance localRingCommRing (f : convergentSeries) : CommRing (LocalRing f) :=
  Ideal.Quotient.commRing _

variable {f : convergentSeries}

/-- The coefficient of `hilbertSeries` in a natural degree. -/
theorem hilbertSeries_coeff (f : convergentSeries) (n : ℕ) :
    (hilbertSeries f).coeff n = if Even n then
      ∑ᶠ r : ℕ, (eulerCharacteristic (generatorStratum f (n / 2) r) : LaurentPolynomial ℤ)
        * (1 - T 2) ^ r else 0 := by
  rw [hilbertSeries, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

/-- The coefficient of `nestedHilbertSeries` in a natural degree. -/
theorem nestedHilbertSeries_coeff (f : convergentSeries) (n : ℕ) :
    (nestedHilbertSeries f).coeff n = if Even n then
      ∑ᶠ m : ℕ, (eulerCharacteristic (nestedHilbertSpace f (n / 2) m) : LaurentPolynomial ℤ)
        * (-T 2) ^ m else 0 := by
  rw [nestedHilbertSeries, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

/-- Only even powers of `q` occur. -/
theorem hilbertSeries_coeff_odd (f : convergentSeries) (k : ℕ) :
    (hilbertSeries f).coeff (2 * k + 1 : ℕ) = 0 := by
  rw [hilbertSeries_coeff, if_neg (by simp [parity_simps])]

/-- Only even powers of `q` occur in the nested series. -/
theorem nestedHilbertSeries_coeff_odd (f : convergentSeries) (k : ℕ) :
    (nestedHilbertSeries f).coeff (2 * k + 1 : ℕ) = 0 := by
  rw [nestedHilbertSeries_coeff, if_neg (by simp [parity_simps])]

/-- An empty space has Euler characteristic `0`. -/
theorem eulerCharacteristic_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] :
    eulerCharacteristic X = 0 := by
  rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
    (Homeomorph.empty (X := X) (Y := Empty)),
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_empty]

/-- No pairs, no Euler characteristic. -/
theorem eulerCharacteristic_of_nestedPairs_empty {l m : ℕ} (h : nestedPairs f l m = ∅) :
    eulerCharacteristic (nestedHilbertSpace f l m) = 0 := by
  have : IsEmpty (nestedHilbertSpace f l m) :=
    ⟨fun W => by obtain ⟨p, hp, -⟩ := W.2; rw [h] at hp; exact hp⟩
  exact eulerCharacteristic_of_isEmpty _

/-- When `C^{[l]}` is a point, its strata are that point and empty sets. -/
theorem eulerCharacteristic_generatorStratum {l : ℕ}
    {p : Ideal (LocalRing f) × Ideal (LocalRing f)} (hp : nestedPairs f l 0 = {p})
    (hne : (nestedHilbertImage f l 0 (l + 0)).Nonempty) (r : ℕ) :
    eulerCharacteristic (generatorStratum f l r) = if generatorCount f p.1 = r then 1 else 0 := by
  split_ifs with hr
  · have hs : (nestedPairs f l 0).Subsingleton := by
      rw [hp]; exact Set.subsingleton_singleton
    have huniv : generatorStratum f l r = Set.univ := Set.eq_univ_of_forall fun W => by
      obtain ⟨q, hq, hW, -⟩ := W.2
      refine ⟨q, hq, hW, ?_⟩
      rw [hp, Set.mem_singleton_iff] at hq
      rw [hq, hr]
    rw [huniv, AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
      (Homeomorph.Set.univ _)]
    exact eulerCharacteristic_eq_one f hne hs
  · have : IsEmpty (generatorStratum f l r) := ⟨fun W => by
      obtain ⟨q, hq, -, hqr⟩ := W.2
      rw [hp, Set.mem_singleton_iff] at hq
      exact hr (hq ▸ hqr)⟩
    exact eulerCharacteristic_of_isEmpty _

/-- When `C^{[l]}` is a point, the coefficient of `q^(2l)` is `(1 - a²)^r`, `r` the number of
generators of its ideal. -/
theorem hilbertSeries_coeff_point {l : ℕ}
    {p : Ideal (LocalRing f) × Ideal (LocalRing f)} (hp : nestedPairs f l 0 = {p})
    (hne : (nestedHilbertImage f l 0 (l + 0)).Nonempty) :
    (hilbertSeries f).coeff (2 * l : ℕ) = (1 - T 2) ^ generatorCount f p.1 := by
  rw [hilbertSeries_coeff, if_pos (by simp), Nat.mul_div_cancel_left _ two_pos]
  simp_rw [eulerCharacteristic_generatorStratum hp hne]
  rw [finsum_eq_single _ (generatorCount f p.1) fun r hr => by rw [if_neg hr.symm]; simp]
  simp

/-! ### The number of generators -/

/-- A multiple of `a` lies in `𝔪 · (a)` as an element of `(a)` exactly when it does in `R`. -/
theorem mem_smul_top_iff' (I : Ideal (LocalRing f)) (z : I) :
    z ∈ (maximalIdeal f • ⊤ : Submodule (LocalRing f) I) ↔ (z : LocalRing f) ∈ maximalIdeal f * I := by
  rw [Submodule.mem_smul_top_iff, smul_eq_mul]

/-- The unit ideal of a germ through the origin needs one generator. -/
theorem generatorCount_top (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    generatorCount f ⊤ = 1 := by
  have e : ((⊤ : Ideal (LocalRing f)) ⧸ (maximalIdeal f • ⊤ : Submodule (LocalRing f)
      (⊤ : Ideal (LocalRing f)))) ≃ₗ[LocalRing f] (LocalRing f ⧸ maximalIdeal f) :=
    Submodule.Quotient.equiv _ _ Submodule.topEquiv (by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, smul_eq_mul, Ideal.mul_top])
  rw [generatorCount, (e.restrictScalars ℂ).finrank_eq,
    finrank_eq_of_rank_eq (n := 1) (by simpa using rank_quotient_maximalIdeal hf)]

/-- A principal ideal `(a)` with `a ∉ 𝔪 (a)` needs one generator. -/
theorem generatorCount_span_singleton (hf : MvPowerSeries.constantCoeff f.1 = 0)
    {a : LocalRing f} (ha : a ∉ maximalIdeal f * Ideal.span {a}) :
    generatorCount f (Ideal.span {a}) = 1 := by
  set I := Ideal.span {a}
  let φ : LocalRing f →ₗ[LocalRing f] I ⧸ (maximalIdeal f • ⊤ : Submodule (LocalRing f) I) :=
    (Submodule.mkQ _).comp
      (LinearMap.toSpanSingleton (LocalRing f) I ⟨a, Ideal.mem_span_singleton_self a⟩)
  have hφ : Function.Surjective φ := fun w => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    exact ⟨c, rfl⟩
  have hker : LinearMap.ker φ = maximalIdeal f := by
    refine ((Sanity.maximalIdeal_isMaximal hf).eq_of_le ?_ fun c hc => ?_).symm
    · intro htop
      refine ha ?_
      have h1 : φ 1 = 0 := by rw [← LinearMap.mem_ker, htop]; trivial
      simpa [φ, Submodule.Quotient.mk_eq_zero, mem_smul_top_iff'] using h1
    · rw [LinearMap.mem_ker]
      simp only [φ, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, mem_smul_top_iff']
      exact Ideal.mul_mem_mul hc (Ideal.mem_span_singleton_self a)
  have e : (LocalRing f ⧸ maximalIdeal f) ≃ₗ[LocalRing f]
      I ⧸ (maximalIdeal f • ⊤ : Submodule (LocalRing f) I) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)
  rw [generatorCount, ← (e.restrictScalars ℂ).finrank_eq,
    finrank_eq_of_rank_eq (n := 1) (by simpa using rank_quotient_maximalIdeal hf)]

/-! ### Degree `0` and units -/

/-- The image of `C^{[0 ≤ 0]}` is not empty. -/
theorem nestedHilbertImage_zero_nonempty (f : convergentSeries) :
    (nestedHilbertImage f 0 0 (0 + 0)).Nonempty := by
  refine nestedHilbertImage_nonempty f (K := ⊤) (L := ⊤) le_top le_top ?_
  rw [nestedPairs_zero_zero, Ideal.map_top]
  exact rfl

/-- Only `m ≤ 1` occurs in degree `0` for a germ through the origin. -/
theorem nestedPairs_zero_of_two_le (hf : MvPowerSeries.constantCoeff f.1 = 0) {m : ℕ}
    (hm : 2 ≤ m) : nestedPairs f 0 m = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ⟨I, J⟩ => ?_
  rintro ⟨-, hmJ, hI, hJ⟩
  obtain rfl : I = ⊤ := eq_top_of_rank_zero (by simpa using hI)
  rw [Ideal.mul_top] at hmJ
  have := rank_quotient_mono hmJ
  rw [hJ, rank_quotient_maximalIdeal hf] at this
  norm_cast at this
  omega

/-- The constant coefficient of `hilbertSeries` is `1 - a²`. -/
theorem hilbertSeries_coeff_zero (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    (hilbertSeries f).coeff (0 : ℕ) = 1 - T 2 := by
  rw [show (0 : ℕ) = 2 * 0 from rfl,
    hilbertSeries_coeff_point (nestedPairs_zero_zero f) (nestedHilbertImage_zero_nonempty f),
    generatorCount_top hf, pow_one]

/-- The constant coefficient of `nestedHilbertSeries` is `1 - a²`. -/
theorem nestedHilbertSeries_coeff_zero (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    (nestedHilbertSeries f).coeff (0 : ℕ) = 1 - T 2 := by
  rw [nestedHilbertSeries_coeff, if_pos (by simp), Nat.zero_div,
    finsum_eq_finsetSum_of_support_subset _ (s := Finset.range 2) (fun m hm => ?_)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, eulerCharacteristic_zero_zero,
      eulerCharacteristic_zero_one hf]
    simp [sub_eq_add_neg]
  · by_contra hlt
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hlt
    exact hm (by
      simp [eulerCharacteristic_of_nestedPairs_empty (nestedPairs_zero_of_two_le hf hlt)])

/-- The local ring of a germ not through the origin is zero. -/
theorem subsingleton_localRing (hf : MvPowerSeries.constantCoeff f.1 ≠ 0) :
    Subsingleton (LocalRing f) :=
  Ideal.Quotient.subsingleton_iff.2
    (Ideal.span_singleton_eq_top.2 (isUnit_of_constantCoeff_ne_zero hf))

/-- Away from degree `0` a germ not through the origin has no pairs. -/
theorem nestedPairs_unit (hf : MvPowerSeries.constantCoeff f.1 ≠ 0) {l m : ℕ} (h : l + m ≠ 0) :
    nestedPairs f l m = ∅ := by
  have := subsingleton_localRing hf
  refine Set.eq_empty_of_forall_notMem fun ⟨I, J⟩ hp => h ?_
  have h2 := hp.2.2.2
  rw [Subsingleton.elim J ⊤, rank_quotient_top] at h2
  exact_mod_cast h2.symm

/-- A germ not through the origin has series `1`. -/
theorem hilbertSeries_unit (hf : MvPowerSeries.constantCoeff f.1 ≠ 0) : hilbertSeries f = 1 := by
  have := subsingleton_localRing hf
  rw [hilbertSeries, ← map_one (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ))]
  congr 1
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · have h := hilbertSeries_coeff_point (nestedPairs_zero_zero f)
      (nestedHilbertImage_zero_nonempty f)
    have h0 : generatorCount f (⊤ : Ideal (LocalRing f)) = 0 := finrank_zero_of_subsingleton
    rw [hilbertSeries_coeff, h0, pow_zero] at h
    simpa using h
  · rw [if_neg hn]
    split_ifs with he
    · refine finsum_eq_zero_of_forall_eq_zero fun r => ?_
      have : IsEmpty (generatorStratum f (n / 2) r) := ⟨fun W => by
        obtain ⟨q, hq, -⟩ := W.2
        rw [nestedPairs_unit hf (by obtain ⟨k, rfl⟩ := he; omega)] at hq
        exact hq⟩
      simp [eulerCharacteristic_of_isEmpty]
    · rfl

/-- A germ not through the origin has nested series `1`. -/
theorem nestedHilbertSeries_unit (hf : MvPowerSeries.constantCoeff f.1 ≠ 0) :
    nestedHilbertSeries f = 1 := by
  rw [nestedHilbertSeries, ← map_one (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ))]
  congr 1
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [if_pos (by simp), Nat.zero_div, finsum_eq_single _ 0 fun m hm => by
      simp [eulerCharacteristic_of_nestedPairs_empty
        (nestedPairs_unit hf (show 0 + m ≠ 0 by omega))]]
    simp [eulerCharacteristic_zero_zero]
  · rw [if_neg hn]
    split_ifs with he
    · refine finsum_eq_zero_of_forall_eq_zero fun m => ?_
      simp [eulerCharacteristic_of_nestedPairs_empty
        (nestedPairs_unit hf (show n / 2 + m ≠ 0 by obtain ⟨k, rfl⟩ := he; omega))]
    · rfl

/-! ### The smooth germ `y = 0` -/

/-- The ideal `(xᵏ)` of the local ring of the smooth germ. -/
noncomputable def smoothIdeal (k : ℕ) : Ideal (LocalRing (X 1)) :=
  (Ideal.span {X 0 ^ k, X 1}).map (Ideal.Quotient.mk (Ideal.span {X 1}))

theorem span_X_le (k : ℕ) : Ideal.span {X 1} ≤ Ideal.span {X 0 ^ k, X 1} :=
  (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (Or.inr rfl))

/-- The class of `x` in the local ring of the smooth germ. -/
noncomputable def xbar : LocalRing (X 1) := Ideal.Quotient.mk (Ideal.span {X 1}) (X 0)

theorem smoothIdeal_eq_span (k : ℕ) : smoothIdeal k = Ideal.span {xbar ^ k} := by
  rw [smoothIdeal, Ideal.map_span, Set.image_pair, map_pow,
    (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {X 1})).2 (Ideal.mem_span_singleton_self _),
    Set.pair_comm, Ideal.span_insert_zero]
  rfl

theorem maximalIdeal_eq_smoothIdeal : maximalIdeal (X 1) = smoothIdeal 1 := by
  rw [maximalIdeal, smoothIdeal, pow_one]

theorem maximalIdeal_mul_smoothIdeal (k : ℕ) :
    maximalIdeal (X 1) * smoothIdeal k = smoothIdeal (k + 1) := by
  rw [maximalIdeal_eq_smoothIdeal, smoothIdeal_eq_span, smoothIdeal_eq_span, smoothIdeal_eq_span,
    Ideal.span_singleton_mul_span_singleton, pow_one, pow_succ']

theorem rank_quotient_smoothIdeal (k : ℕ) :
    Module.rank ℂ (LocalRing (X 1) ⧸ smoothIdeal k) = k :=
  (rank_quotient_map _ (span_X_le k)).trans (rank_quotient_span k)

theorem generatorCount_smoothIdeal (k : ℕ) : generatorCount (X 1) (smoothIdeal k) = 1 := by
  rw [smoothIdeal_eq_span]
  refine generatorCount_span_singleton (MvPowerSeries.constantCoeff_X 1) ?_
  rw [← smoothIdeal_eq_span, maximalIdeal_mul_smoothIdeal]
  intro h
  have hle : smoothIdeal k ≤ smoothIdeal (k + 1) := by
    rw [smoothIdeal_eq_span k, Ideal.span_singleton_le_iff_mem]
    exact h
  have := rank_quotient_mono hle
  rw [rank_quotient_smoothIdeal, rank_quotient_smoothIdeal, Nat.cast_le] at this
  omega

/-- The only ideal of colength `l` of the smooth germ is `(xˡ)`. -/
theorem eq_smoothIdeal_of_rank {l : ℕ} {I : Ideal (LocalRing (X 1))}
    (h : Module.rank ℂ (LocalRing (X 1) ⧸ I) = l) : I = smoothIdeal l := by
  classical
  set K := I.comap (Ideal.Quotient.mk (Ideal.span {X 1})) with hKdef
  have hI : I = K.map (Ideal.Quotient.mk (Ideal.span {X 1})) :=
    (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective I).symm
  suffices key : ∃ k, K = Ideal.span {X 0 ^ k, X 1} by
    obtain ⟨k, hk⟩ := key
    have hI' : I = smoothIdeal k := by rw [hI, hk]; rfl
    rw [hI', rank_quotient_smoothIdeal, Nat.cast_inj] at h
    rw [hI', h]
  by_cases hex : ∃ j, ∃ g ∈ K, MvPowerSeries.coeff (Finsupp.single 0 j) g.1 ≠ 0
  · refine ⟨Nat.find hex, le_antisymm (fun g hg => ?_) ?_⟩
    · rw [Sanity.mem_span_X_pow_X_iff]
      intro j hj
      by_contra hne
      exact Nat.find_min hex hj ⟨g, hg, hne⟩
    · obtain ⟨g, hg, hne⟩ := Nat.find_spec hex
      have hgmem : g ∈ Ideal.span {X 0 ^ Nat.find hex, X 1} := by
        rw [Sanity.mem_span_X_pow_X_iff]
        intro j hj
        by_contra hne
        exact Nat.find_min hex hj ⟨g, hg, hne⟩
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hgmem
      have hy : X 1 ∈ K := by
        rw [hKdef, Ideal.mem_comap,
          (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {X 1})).2
            (Ideal.mem_span_singleton_self _)]
        exact zero_mem _
      have hu : IsUnit a := by
        refine isUnit_of_constantCoeff_ne_zero fun h0 => hne ?_
        show MvPowerSeries.coeff _
          (a.1 * MvPowerSeries.X 0 ^ Nat.find hex + b.1 * MvPowerSeries.X 1) = 0
        rw [map_add, MvPowerSeries.X_pow_eq, MvPowerSeries.X_def,
          MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_mul_monomial, if_pos le_rfl,
          if_neg (fun hle => by simpa using hle 1), tsub_self,
          MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
        simp
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · have hsub := sub_mem hg (K.mul_mem_left b hy)
        rw [add_sub_cancel_right] at hsub
        exact (Ideal.unit_mul_mem_iff_mem _ hu).1 hsub
      · exact hy
  · simp only [not_exists, not_and, not_not] at hex
    exfalso
    have hle : I ≤ smoothIdeal (l + 1) := by
      rw [hI]
      exact Ideal.map_mono fun g hg => (Sanity.mem_span_X_pow_X_iff _ g).2 fun j _ => hex j g hg
    have := rank_quotient_mono hle
    rw [rank_quotient_smoothIdeal, h, Nat.cast_le] at this
    omega

/-- The pairs of the smooth germ. -/
theorem nestedPairs_smooth (l m : ℕ) :
    nestedPairs (X 1) l m = if m ≤ 1 then {(smoothIdeal l, smoothIdeal (l + m))} else ∅ := by
  ext ⟨I, J⟩
  constructor
  · rintro ⟨-, hmJ, hI, hJ⟩
    dsimp only at hmJ hI hJ
    obtain rfl := eq_smoothIdeal_of_rank hI
    obtain rfl := eq_smoothIdeal_of_rank hJ
    rw [maximalIdeal_mul_smoothIdeal] at hmJ
    have := rank_quotient_mono hmJ
    rw [rank_quotient_smoothIdeal, rank_quotient_smoothIdeal, Nat.cast_le] at this
    rw [if_pos (by omega)]
    exact rfl
  · intro h
    split_ifs at h with hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨?_, ?_, rank_quotient_smoothIdeal l, rank_quotient_smoothIdeal _⟩
      · rw [smoothIdeal_eq_span, smoothIdeal_eq_span, Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow _ (Nat.le_add_right l m)
      · dsimp only
        rw [maximalIdeal_mul_smoothIdeal, smoothIdeal_eq_span, smoothIdeal_eq_span,
          Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow _ (by omega)
    · exact h.elim

/-- Its nested Hilbert schemes are points for `m ≤ 1`. -/
theorem nestedHilbertImage_smooth_nonempty (l : ℕ) {m : ℕ} (hm : m ≤ 1) :
    (nestedHilbertImage (X 1) l m (l + m)).Nonempty := by
  have hpow : ∀ N, Ideal.span {X 0, X 1} ^ N ≤ Ideal.span {X 0 ^ N, X 1} := fun N => by
    have h : (Ideal.span {X 0, X 1} ^ N).map (Ideal.Quotient.mk (Ideal.span {X 1})) ≤
        smoothIdeal N := by
      rw [Ideal.map_pow]
      show maximalIdeal (X 1) ^ N ≤ smoothIdeal N
      rw [maximalIdeal_eq_smoothIdeal, smoothIdeal_eq_span, smoothIdeal_eq_span,
        Ideal.span_singleton_pow, pow_one]
    rwa [smoothIdeal, Ideal.map_le_iff_le_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 (span_X_le N)] at h
  have hK : ∀ k, k ≤ l + m → Ideal.span {X 1} ⊔ Ideal.span {X 0, X 1} ^ (l + m) ≤
      Ideal.span {X 0 ^ k, X 1} := fun k hk =>
    sup_le (span_X_le k) ((Ideal.pow_le_pow_right hk).trans (hpow k))
  refine nestedHilbertImage_nonempty (X 1) (hK l (Nat.le_add_right l m)) (hK _ le_rfl) ?_
  rw [nestedPairs_smooth, if_pos hm]
  exact rfl

theorem hilbertSeries_smooth_coeff (l : ℕ) :
    (hilbertSeries (X 1)).coeff (2 * l : ℕ) = 1 - T 2 := by
  rw [hilbertSeries_coeff_point (by rw [nestedPairs_smooth, if_pos zero_le_one])
    (nestedHilbertImage_smooth_nonempty l zero_le_one), generatorCount_smoothIdeal, pow_one]

theorem nestedHilbertSeries_smooth_coeff (l : ℕ) :
    (nestedHilbertSeries (X 1)).coeff (2 * l : ℕ) = 1 - T 2 := by
  rw [nestedHilbertSeries_coeff, if_pos (by simp), Nat.mul_div_cancel_left _ two_pos,
    finsum_eq_finsetSum_of_support_subset _ (s := Finset.range 2) (fun m hm => ?_)]
  · have h : ∀ m ≤ 1, eulerCharacteristic (nestedHilbertSpace (X 1) l m) = 1 := fun m hm =>
      eulerCharacteristic_eq_one _ (nestedHilbertImage_smooth_nonempty l hm)
        (by rw [nestedPairs_smooth, if_pos hm]; exact Set.subsingleton_singleton)
    rw [Finset.sum_range_succ, Finset.sum_range_one, h 0 zero_le_one, h 1 le_rfl]
    simp [sub_eq_add_neg]
  · by_contra hlt
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hlt
    exact hm (by simp [eulerCharacteristic_of_nestedPairs_empty
      (show nestedPairs (X 1) l m = ∅ by rw [nestedPairs_smooth, if_neg (by omega)])])

/-- A series in even powers of `q` with constant coefficient `c` is `c/(1 - q²)`. -/
theorem one_sub_sq_mul {F : PowerSeries (LaurentPolynomial ℤ)} {c : LaurentPolynomial ℤ}
    (hev : ∀ l, PowerSeries.coeff (2 * l) F = c)
    (hodd : ∀ l, PowerSeries.coeff (2 * l + 1) F = 0) :
    (1 - PowerSeries.X ^ 2) * F = PowerSeries.C c := by
  refine PowerSeries.ext fun n => ?_
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases k with _ | k
    · simpa using hev 0
    · rw [hev, if_pos (by omega), show 2 * (k + 1) - 2 = 2 * k by omega, hev,
        if_neg (by omega), sub_self]
  · rcases k with _ | k
    · simp [hodd 0]
    · rw [hodd, if_pos (by omega), show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, hodd,
        if_neg (by omega), sub_self]

/-- For the smooth germ `hilbertSeries` is `(1 - a²)/(1 - q²)`. -/
theorem hilbertSeries_smooth :
    (1 - HahnSeries.single (2 : ℤ) 1) * hilbertSeries (X 1) =
      HahnSeries.single 0 (1 - T 2) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ)) (one_sub_sq_mul
    (F := PowerSeries.mk fun n => (hilbertSeries (X 1)).coeff n)
    (c := 1 - T 2) (fun l => by rw [PowerSeries.coeff_mk]; exact hilbertSeries_smooth_coeff l)
    (fun l => by rw [PowerSeries.coeff_mk]; exact hilbertSeries_coeff_odd _ l))
  simp only [hilbertSeries, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk] at h
  simpa [hilbertSeries, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_C] using h

/-- For the smooth germ `nestedHilbertSeries` is `(1 - a²)/(1 - q²)`. -/
theorem nestedHilbertSeries_smooth :
    (1 - HahnSeries.single (2 : ℤ) 1) * nestedHilbertSeries (X 1) =
      HahnSeries.single 0 (1 - T 2) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ)) (one_sub_sq_mul
    (F := PowerSeries.mk fun n => (nestedHilbertSeries (X 1)).coeff n)
    (c := 1 - T 2)
    (fun l => by rw [PowerSeries.coeff_mk]; exact nestedHilbertSeries_smooth_coeff l)
    (fun l => by rw [PowerSeries.coeff_mk]; exact nestedHilbertSeries_coeff_odd _ l))
  simp only [nestedHilbertSeries, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk] at h
  simpa [nestedHilbertSeries, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_C] using h

/-! ### The node `x y = 0` -/

/-- A germ through the origin has the one point `(𝔪, 𝔪)` in `C^{[1]}`. -/
theorem nestedPairs_one_zero (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    nestedPairs f 1 0 = {(maximalIdeal f, maximalIdeal f)} := by
  ext ⟨I, J⟩
  constructor
  · rintro ⟨-, -, hI, hJ⟩
    exact Set.mem_singleton_iff.2 (Prod.ext (eq_maximalIdeal_of_rank_one hf (by simpa using hI))
      (eq_maximalIdeal_of_rank_one hf (by simpa using hJ)))
  · rintro ⟨⟩
    exact ⟨le_rfl, Ideal.mul_le_left,
      by simp only [Nat.cast_one]; exact rank_quotient_maximalIdeal hf,
      by simp only [add_zero, Nat.cast_one]; exact rank_quotient_maximalIdeal hf⟩

/-- The coefficient of `q²` is `(1 - a²)^r`, `r` the number of generators of the maximal ideal. -/
theorem hilbertSeries_coeff_two (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    (hilbertSeries f).coeff (2 : ℕ) = (1 - T 2) ^ generatorCount f (maximalIdeal f) := by
  have hne : (nestedHilbertImage f 1 0 (1 + 0)).Nonempty := by
    have h : Ideal.span {f} ⊔ Ideal.span {X 0, X 1} ^ (1 + 0) ≤ Ideal.span {X 0, X 1} :=
      sup_le (span_le_maximal hf) (by rw [add_zero, pow_one])
    refine nestedHilbertImage_nonempty f h h ?_
    rw [nestedPairs_one_zero hf]
    exact rfl
  rw [show (2 : ℕ) = 2 * 1 from rfl, hilbertSeries_coeff_point (nestedPairs_one_zero hf) hne]

/-- The equation of the node. -/
noncomputable abbrev node : convergentSeries := X 0 * X 1

theorem constantCoeff_node : MvPowerSeries.constantCoeff node.1 = 0 := by
  show MvPowerSeries.constantCoeff ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) * .X 1) = 0
  simp

/-- The coefficients at `x` and at `y`. -/
noncomputable def linearPart : convergentSeries →ₗ[ℂ] ℂ × ℂ :=
  ((MvPowerSeries.coeff (Finsupp.single 0 1)).comp convergentSeries.val.toLinearMap).prod
    ((MvPowerSeries.coeff (Finsupp.single 1 1)).comp convergentSeries.val.toLinearMap)

theorem linearPart_apply (a b : convergentSeries) :
    linearPart (a * X 0 + b * X 1) =
      (MvPowerSeries.constantCoeff a.1, MvPowerSeries.constantCoeff b.1) := by
  classical
  show (MvPowerSeries.coeff _ (a.1 * MvPowerSeries.X 0 + b.1 * MvPowerSeries.X 1),
    MvPowerSeries.coeff _ (a.1 * MvPowerSeries.X 0 + b.1 * MvPowerSeries.X 1)) = _
  simp [MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, Finsupp.single_le_iff,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The coefficients at `x` and at `y` on the local ring of the node. -/
noncomputable def linearPartNode : LocalRing node →ₗ[ℂ] ℂ × ℂ :=
  (Ideal.span {node}).restrictScalars ℂ |>.liftQ linearPart (fun g hg => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hg
    rw [LinearMap.mem_ker, show c * node = c * X 1 * X 0 + 0 * X 1 by rw [node]; ring,
      linearPart_apply]
    show (MvPowerSeries.constantCoeff (c.1 * MvPowerSeries.X 1),
      MvPowerSeries.constantCoeff (0 : MvPowerSeries (Fin 2) ℂ)) = 0
    simp)

/-- The maximal ideal of the node needs two generators. -/
theorem generatorCount_node : generatorCount node (maximalIdeal node) = 2 := by
  let N : Submodule (LocalRing node) (maximalIdeal node) :=
    maximalIdeal node • ⊤
  let ψ : maximalIdeal node →ₗ[ℂ] ℂ × ℂ :=
    linearPartNode.comp ((maximalIdeal node).subtype.restrictScalars ℂ)
  have hψ : Function.Surjective ψ := fun c => by
    refine ⟨⟨Ideal.Quotient.mk _ (algebraMap ℂ _ c.1 * X 0 + algebraMap ℂ _ c.2 * X 1),
      Ideal.mem_map_of_mem _ (Ideal.mem_span_pair.2 ⟨_, _, rfl⟩)⟩, ?_⟩
    show linearPart _ = c
    rw [linearPart_apply]
    show (MvPowerSeries.constantCoeff (algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) c.1),
      MvPowerSeries.constantCoeff (algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) c.2)) = c
    simp [MvPowerSeries.algebraMap_apply]
  have hker : LinearMap.ker ψ = N.restrictScalars ℂ := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_smul_top_iff']
    obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hg
    show linearPart (a * X 0 + b * X 1) = 0 ↔ Ideal.Quotient.mk (Ideal.span {node})
      (a * X 0 + b * X 1) ∈ (Ideal.span {X 0, X 1}).map (Ideal.Quotient.mk (Ideal.span {node})) *
        (Ideal.span {X 0, X 1}).map (Ideal.Quotient.mk (Ideal.span {node}))
    rw [← Ideal.map_mul, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, linearPart_apply, Prod.ext_iff]
    constructor
    · rintro ⟨ha, hb⟩
      exact Ideal.mem_sup_left (add_mem
        (Ideal.mul_mem_mul ((mem_maximal_iff a).2 ha) (Ideal.subset_span (Or.inl rfl)))
        (Ideal.mul_mem_mul ((mem_maximal_iff b).2 hb) (Ideal.subset_span (Or.inr rfl))))
    · intro h
      have hle : Ideal.span {X 0, X 1} * Ideal.span {X 0, X 1} ⊔ Ideal.span {node} ≤
          Ideal.span {X 0, X 1} * Ideal.span {X 0, X 1} :=
        sup_le le_rfl ((Ideal.span_singleton_le_iff_mem _).2
          (Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl))))
      have h0 : linearPart (a * X 0 + b * X 1) = 0 := by
        refine Submodule.mul_induction_on (hle h) (fun u hu v hv => ?_) (fun u v hu hv => ?_)
        · obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hv
          rw [show u * (c * X 0 + d * X 1) = u * c * X 0 + u * d * X 1 by ring, linearPart_apply]
          show (MvPowerSeries.constantCoeff (u.1 * c.1),
            MvPowerSeries.constantCoeff (u.1 * d.1)) = 0
          simp [(mem_maximal_iff u).1 hu]
        · rw [map_add, hu, hv, add_zero]
      rw [linearPart_apply, Prod.ext_iff] at h0
      exact h0
  have e := (Submodule.quotEquivOfEq _ _ hker).symm.trans (ψ.quotKerEquivOfSurjective hψ)
  rw [generatorCount,
    ← (Submodule.Quotient.restrictScalarsEquiv ℂ N).finrank_eq, e.finrank_eq,
    Module.finrank_prod, Module.finrank_self]

/-- The coefficient of `q²` for the node is `(1 - a²)²`. -/
theorem hilbertSeries_node_coeff_two :
    (hilbertSeries node).coeff (2 : ℕ) = (1 - T 2) ^ 2 := by
  rw [hilbertSeries_coeff_two constantCoeff_node, generatorCount_node]

/-- The image of `(x y) + (x, y)²` in the local ring of the node. -/
theorem map_nodeKernel :
    nodeKernel.map (Ideal.Quotient.mk (Ideal.span {node})) =
      maximalIdeal node * maximalIdeal node := by
  rw [nodeKernel, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow,
    show (1 + 1 : ℕ) = 2 from rfl, pow_two, maximalIdeal]

/-- The square of the maximal ideal of the node has colength `3`. -/
theorem rank_quotient_node_sq :
    Module.rank ℂ (LocalRing node ⧸ maximalIdeal node * maximalIdeal node) = (3 : ℕ) := by
  rw [← map_nodeKernel, rank_quotient_map node le_sup_left]
  show Module.rank ℂ (Truncation node (1 + 1)) = _
  have := finite_truncation node (1 + 1)
  rw [← finrank_eq_rank, finrank_truncation_node]

/-- For the node `C^{[1 ≤ 3]}` is the point `(𝔪, 𝔪²)`. -/
theorem nestedPairs_node_one_two :
    nestedPairs node 1 2 =
      {(maximalIdeal node, maximalIdeal node * maximalIdeal node)} := by
  ext ⟨I, J⟩
  constructor
  · rintro ⟨-, hmJ, hI, hJ⟩
    obtain rfl := eq_maximalIdeal_of_rank_one constantCoeff_node (by simpa using hI)
    refine Set.mem_singleton_iff.2 (Prod.ext rfl (le_antisymm ?_ hmJ))
    have : Module.Free ℂ (LocalRing node ⧸ maximalIdeal node * maximalIdeal node) :=
      Module.Free.of_divisionRing ℂ _
    have : Module.Free ℂ (LocalRing node ⧸ J) := Module.Free.of_divisionRing ℂ _
    have : Module.Finite ℂ (LocalRing node ⧸ maximalIdeal node * maximalIdeal node) :=
      Module.finite_of_finrank_pos (by rw [finrank_eq_of_rank_eq rank_quotient_node_sq]; omega)
    have : Module.Finite ℂ (LocalRing node ⧸ J) :=
      Module.finite_of_finrank_pos (by rw [finrank_eq_of_rank_eq hJ]; omega)
    let φ := (Submodule.factor hmJ).restrictScalars ℂ
    have hinj : Function.Injective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((finrank_eq_of_rank_eq rank_quotient_node_sq).trans (finrank_eq_of_rank_eq hJ).symm)).2
        (Submodule.factor_surjective hmJ)
    intro a ha
    refine (Submodule.Quotient.mk_eq_zero _).1 (hinj ?_)
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).2 ha
  · rintro ⟨⟩
    exact ⟨Ideal.mul_le_left, le_rfl,
      by simp only [Nat.cast_one]; exact rank_quotient_maximalIdeal constantCoeff_node,
      rank_quotient_node_sq⟩

/-- For the node `C^{[1 ≤ 1 + m]}` is empty when `m ≥ 3`. -/
theorem nestedPairs_node_one_of_three_le {m : ℕ} (hm : 3 ≤ m) : nestedPairs node 1 m = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ⟨I, J⟩ => ?_
  rintro ⟨-, hmJ, hI, hJ⟩
  obtain rfl := eq_maximalIdeal_of_rank_one constantCoeff_node (by simpa using hI)
  have := rank_quotient_mono hmJ
  rw [hJ, rank_quotient_node_sq, Nat.cast_le] at this
  omega

/-- The nested schemes above the maximal ideal of the node have Euler characteristics `1`, `2`,
`1`, and the coefficient of `q²` in their series is that of `hilbertSeries`. -/
theorem nestedHilbertSeries_node_coeff_two :
    (nestedHilbertSeries node).coeff (2 : ℕ) = (1 - T 2) ^ 2 ∧
      (nestedHilbertSeries node).coeff (2 : ℕ) = (hilbertSeries node).coeff (2 : ℕ) := by
  suffices h : (nestedHilbertSeries node).coeff (2 : ℕ) = (1 - T 2) ^ 2 from
    ⟨h, h.trans hilbertSeries_node_coeff_two.symm⟩
  have h0 : eulerCharacteristic (nestedHilbertSpace node 1 0) = 1 := by
    refine eulerCharacteristic_eq_one node ?_ ?_
    · have h : Ideal.span {node} ⊔ Ideal.span {X 0, X 1} ^ (1 + 0) ≤ Ideal.span {X 0, X 1} :=
        sup_le (span_le_maximal constantCoeff_node) (by rw [add_zero, pow_one])
      refine nestedHilbertImage_nonempty node h h ?_
      rw [nestedPairs_one_zero constantCoeff_node]
      exact rfl
    · rw [nestedPairs_one_zero constantCoeff_node]
      exact Set.subsingleton_singleton
  have h2 : eulerCharacteristic (nestedHilbertSpace node 1 2) = 1 := by
    refine eulerCharacteristic_eq_one node ?_ ?_
    · obtain ⟨e, -⟩ := exists_nestedPairsEquiv (f := node) (l := 1) (m := 2) (le_refl (1 + 2))
      exact ⟨_, (e ⟨(maximalIdeal node, maximalIdeal node * maximalIdeal node),
        by rw [nestedPairs_node_one_two]; exact rfl⟩).2⟩
    · rw [nestedPairs_node_one_two]
      exact Set.subsingleton_singleton
  rw [nestedHilbertSeries_coeff, if_pos (by simp), show 2 / 2 = 1 from rfl,
    finsum_eq_finsetSum_of_support_subset _ (s := Finset.range 3) (fun m hm => ?_)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h2,
      eulerCharacteristic_node_one_one]
    push_cast
    ring
  · by_contra hlt
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hlt
    exact hm (by
      simp [eulerCharacteristic_of_nestedPairs_empty (nestedPairs_node_one_of_three_le hlt)])

/-! ### The scheme of two points -/

/-- The space `C^{[2]}` is Hausdorff. -/
theorem t2Space_colength_two (f : convergentSeries) : T2Space (nestedHilbertSpace f 2 0) := by
  have := finite_truncation f (2 + 0)
  let _ := Grassmannian.classicalTopology ℂ (Truncation f (2 + 0)) 2
  let _ := Grassmannian.classicalTopology ℂ (Truncation f (2 + 0)) (2 + 0)
  obtain ⟨n, P, -, ⟨e⟩⟩ := (isZariskiClosedPair_nestedHilbertImage (f := f)
    (le_refl (2 + 0))).exists_homeomorph_zeroSet (Module.finBasis ℂ _)
  exact e.isEmbedding.t2Space

/-- For a singular germ `C^{[2]}` is the projective line of the tangent directions, of Euler
characteristic `2`. -/
theorem eulerCharacteristic_colength_two (hf : f ∈ origin ^ 2) :
    eulerCharacteristic (nestedHilbertSpace f 2 0) = 2 := by
  have := t2Space_colength_two f
  obtain ⟨ψ, hψ, hbij⟩ := exists_bijective_of_directions (continuous_directionPair hf)
    (surjective_directionPair hf) (directionPair_eq_iff hf)
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hbij) hψ
  rw [← AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant e,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
      (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ)
        (by simp [Complex.finrank_real_complex])),
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_sphere_two]

/-! ### Germs of multiplicity at least three -/

/-- Every ideal of colength two of a germ in `(x, y)³` needs two generators. -/
theorem generatorCount_two_of_mem_cube (hf : f ∈ origin ^ 3)
    {p : Ideal (LocalRing f) × Ideal (LocalRing f)} (hp : p ∈ nestedPairs f 2 0) :
    generatorCount f p.1 = 2 := by
  obtain ⟨-, d, hd⟩ := exists_direction_of_mem hp
  rw [hd]
  exact finrank_generators_directionIdeal hf d

/-- For a germ in `(x, y)³` the only non-empty stratum of `C^{[2]}` is the whole projective line,
of Euler characteristic `2`. -/
theorem eulerCharacteristic_generatorStratum_two (hf : f ∈ origin ^ 3) (r : ℕ) :
    eulerCharacteristic (generatorStratum f 2 r) = if r = 2 then 2 else 0 := by
  split_ifs with hr
  · have huniv : generatorStratum f 2 r = Set.univ := Set.eq_univ_of_forall fun W => by
      obtain ⟨p, hp, hW, -⟩ := W.2
      exact ⟨p, hp, hW, hr ▸ generatorCount_two_of_mem_cube hf hp⟩
    rw [huniv, AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
        (Homeomorph.Set.univ _)]
    exact eulerCharacteristic_colength_two (Ideal.pow_le_pow_right (by norm_num) hf)
  · have : IsEmpty (generatorStratum f 2 r) := ⟨fun W => by
      obtain ⟨p, hp, -, hpr⟩ := W.2
      exact hr (hpr.symm.trans (generatorCount_two_of_mem_cube hf hp))⟩
    exact eulerCharacteristic_of_isEmpty _

/-- For a germ of multiplicity at least `3` the coefficient of `q⁴` is `2 (1 - a²)²`. -/
theorem hilbertSeries_coeff_four (hf : f ∈ origin ^ 3) :
    (hilbertSeries f).coeff (4 : ℕ) = 2 * (1 - T 2) ^ 2 := by
  rw [hilbertSeries_coeff, if_pos (by decide)]
  change (∑ᶠ r : ℕ, (eulerCharacteristic (generatorStratum f 2 r) : LaurentPolynomial ℤ) *
    (1 - T 2) ^ r) = _
  simp_rw [eulerCharacteristic_generatorStratum_two hf]
  rw [finsum_eq_single _ 2 fun r hr => by rw [if_neg hr, Int.cast_zero, zero_mul],
    if_pos rfl, Int.cast_ofNat]

/-- The singularity `x³ = y⁴` has coefficient `2 (1 - a²)²` at `q⁴`. -/
theorem hilbertSeries_cube_coeff_four :
    (hilbertSeries (X 0 ^ 3 - X 1 ^ 4)).coeff (4 : ℕ) = 2 * (1 - T 2) ^ 2 :=
  hilbertSeries_coeff_four (sub_mem
    (Ideal.pow_mem_pow (I := origin) (Ideal.subset_span (Or.inl rfl)) 3)
    (Ideal.pow_le_pow_right (show 3 ≤ 4 by norm_num)
      (Ideal.pow_mem_pow (I := origin) (Ideal.subset_span (Or.inr rfl)) 4)))

/-! ### Every germ, every degree -/

/-- The fibre of `C^{[l ≤ l+m]}` over an ideal with `r` generators is the Grassmannian of
`m`-dimensional quotients of `ℂ^r`: in Euler characteristics, `r.choose m`. -/
theorem eulerCharacteristic_nested_eq_generatorStrata (f : convergentSeries) (l m : ℕ) :
    eulerCharacteristic (nestedHilbertSpace f l m) =
      ∑ᶠ r : ℕ, eulerCharacteristic (generatorStratum f l r) * (r.choose m : ℤ) :=
  FurtherTheory.eulerCharacteristic_nestedHilbertSpace_eq_finsum f l m

/-- The nested series and the series of the integrals of `(1 - a²)^r` are equal, for every germ
and in every degree. -/
theorem nestedHilbertSeries_eq_hilbertSeries (f : convergentSeries) :
    nestedHilbertSeries f = hilbertSeries f :=
  FurtherTheory.nestedHilbertSeries_eq_hilbertSeries f

/-- Every point of `C^{[l]}` lies in exactly one stratum: the strata do not depend on the chosen
ideals, as the truncation determines the ideal. -/
theorem existsUnique_generatorStratum {l : ℕ} (W : nestedHilbertSpace f l 0) :
    ∃! r, W ∈ generatorStratum f l r := by
  obtain ⟨p, hp, hW, -⟩ := W.2
  refine ⟨generatorCount f p.1, ⟨p, hp, hW, rfl⟩, ?_⟩
  rintro r ⟨q, hq, hqW, rfl⟩
  rw [truncate_injective (pow_le_fst hq le_rfl) (pow_le_fst hp le_rfl) (hqW.trans hW.symm)]

/-- In a nested pair `(I, J)` of colengths `l`, `l + m` the ideal `I` needs at least `m`
generators. -/
theorem le_generatorCount_of_mem_nestedPairs {l m : ℕ}
    {p : Ideal (LocalRing f) × Ideal (LocalRing f)} (hp : p ∈ nestedPairs f l m) :
    m ≤ generatorCount f p.1 := by
  have := finite_truncation f (l + m + 1)
  have h1 := pow_le_fst hp (show l + m ≤ l + m + 1 by omega)
  have h2 := pow_le_snd hp (show l + m ≤ l + m + 1 by omega)
  have hmI : maximalIdeal f ^ (l + m + 1) ≤ maximalIdeal f * p.1 := by
    rw [pow_succ']
    exact Ideal.mul_mono le_rfl
      ((Ideal.pow_le_pow_right (by omega)).trans (maximalIdeal_pow_le_of_rank_eq hp.2.2.1))
  have hle : Module.finrank ℂ (truncate f (l + m + 1) (maximalIdeal f * p.1)) ≤
      Module.finrank ℂ (truncate f (l + m + 1) p.2) :=
    Submodule.finrank_mono ((truncate_le_truncate_iff h2).2 hp.2.1)
  have e := SkeinStructure.Constructible.generatorCount_add_finrank_truncate hmI
  have e1 := (truncate f (l + m + 1) p.1).finrank_quotient_add_finrank
  have e2 := (truncate f (l + m + 1) p.2).finrank_quotient_add_finrank
  rw [finrank_eq_of_rank_eq ((rank_quotient_truncate h1).trans hp.2.2.1)] at e1
  rw [finrank_eq_of_rank_eq ((rank_quotient_truncate h2).trans hp.2.2.2)] at e2
  omega

/-- For each colength only finitely many nested schemes have non-zero Euler characteristic. -/
theorem nestedHilbertSeries_finite_support (f : convergentSeries) (l : ℕ) :
    (Function.support fun m : ℕ => eulerCharacteristic (nestedHilbertSpace f l m)).Finite :=
  SkeinStructure.PlaneCurve.finite_eulerCharacteristic_ne_zero f l

/-- The powers of `a²` in the series go up to the multiplicity at most: the coefficient of
`q^(2l)` is the sum over `m ≤ n` for a germ of order `n`. -/
theorem nestedHilbertSeries_coeff_eq_sum_order {n : ℕ}
    (hn : (f : MvPowerSeries (Fin 2) ℂ).order = n) (l : ℕ) :
    (nestedHilbertSeries f).coeff (2 * l : ℕ) = ∑ m ∈ Finset.range (n + 1),
      (eulerCharacteristic (nestedHilbertSpace f l m) : LaurentPolynomial ℤ) * (-T 2) ^ m := by
  rw [nestedHilbertSeries_coeff, if_pos (by simp), Nat.mul_div_cancel_left _ two_pos,
    finsum_eq_finsetSum_of_support_subset _ (s := Finset.range (n + 1)) fun m hm => ?_]
  by_contra h
  simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
  exact hm (by simp [eulerCharacteristic_of_nestedPairs_empty
    (nestedPairs_eq_empty_of_order_lt (l := l)
      (show (f : MvPowerSeries (Fin 2) ℂ).order < m by
        rw [hn]; exact_mod_cast (show n < m by omega)))])

/-- For a germ of multiplicity at least `3` the nested series has `2 (1 - a²)²` at `q⁴`. -/
theorem nestedHilbertSeries_coeff_four (hf : f ∈ origin ^ 3) :
    (nestedHilbertSeries f).coeff (4 : ℕ) = 2 * (1 - T 2) ^ 2 := by
  rw [nestedHilbertSeries_eq_hilbertSeries]
  exact hilbertSeries_coeff_four hf

/-! ### Double points at `q⁴` -/

/-- The ideal of colength two of a direction needs two generators exactly on the tangent cone. -/
theorem directionPair_mem_generatorStratum_iff (hf : f ∈ origin ^ 2) (d : Direction) (r : ℕ) :
    directionPair hf d ∈ generatorStratum f 2 r ↔
      (if secondJet d.1 f = 0 then 2 else 1) = r := by
  have hle : Ideal.span {f} ≤ directionIdeal d.1 :=
    le_sup_left.trans (truncationKernel_le_directionIdeal hf d.1)
  set I := (directionIdeal d.1).map (Ideal.Quotient.mk (Ideal.span {f})) with hI
  have hr : Module.rank ℂ (LocalRing f ⧸ I) = (2 : ℕ) := by
    rw [hI, rank_quotient_map f hle, rank_quotient_directionIdeal d.2]
    norm_num
  have ht : truncate f (2 + 0) I = (directionPair hf d).1.1.toSubmodule := by
    rw [hI, truncate_map f (2 + 0) hle]
    exact (directionPoint_toSubmodule (truncationKernel_le_directionIdeal hf) d).symm
  rw [← FurtherTheory.generatorCount_directionIdeal hf d, ← hI]
  refine ⟨fun h => ?_, fun h => ⟨(I, I), ⟨le_rfl, Ideal.mul_le_right, hr, hr⟩, ht, h⟩⟩
  obtain ⟨p, hp, hW, hpr⟩ := h
  have hpI : p.1 = I := truncate_injective (pow_le_fst hp le_rfl)
    (maximalIdeal_pow_le_of_rank_eq hr) (hW.trans ht.symm)
  exact hpI ▸ hpr

/-- If `k` ideals of colength two of a double point need two generators, in Euler characteristic,
the coefficient of `q⁴` is `(2 - k) (1 - a²) + k (1 - a²)²`. -/
theorem hilbertSeries_coeff_four_of_cone (hf : f ∈ origin ^ 2) {k : ℤ}
    (hk : eulerCharacteristic (generatorStratum f 2 2) = k) :
    (hilbertSeries f).coeff (4 : ℕ) =
      ((2 - k : ℤ) : LaurentPolynomial ℤ) * (1 - T 2) +
        (k : LaurentPolynomial ℤ) * (1 - T 2) ^ 2 := by
  have hemp : ∀ r, r ≠ 1 → r ≠ 2 → IsEmpty (generatorStratum f 2 r) := fun r h1 h2 => ⟨fun W => by
    obtain ⟨d, hd⟩ := surjective_directionPair hf W.1
    have h := (directionPair_mem_generatorStratum_iff hf d r).1 (hd ▸ W.2)
    split_ifs at h
    · exact h2 h.symm
    · exact h1 h.symm⟩
  have hsum := eulerCharacteristic_nested_eq_generatorStrata f 2 0
  rw [eulerCharacteristic_colength_two hf,
    finsum_eq_finsetSum_of_support_subset _ (s := {1, 2}) fun r hr => ?_] at hsum
  rotate_left
  · by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at h
    have := hemp r h.1 h.2
    exact hr (by simp [eulerCharacteristic_of_isEmpty])
  rw [hilbertSeries_coeff, if_pos (by decide), show 4 / 2 = 2 from rfl,
    finsum_eq_finsetSum_of_support_subset _ (s := {1, 2}) fun r hr => ?_]
  · simp only [Finset.sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by simp), Finset.sum_singleton,
      Nat.choose_zero_right, Nat.cast_one, mul_one, hk] at hsum ⊢
    rw [show eulerCharacteristic (generatorStratum f 2 1) = 2 - k by linarith, pow_one]
  · by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at h
    have := hemp r h.1 h.2
    exact hr (by simp [eulerCharacteristic_of_isEmpty])

/-- The equation of the cusp. -/
noncomputable abbrev cusp : convergentSeries := X 1 ^ 2 - X 0 ^ 3

/-- The cusp is a singular germ. -/
theorem cusp_mem : cusp ∈ origin ^ 2 :=
  sub_mem (Ideal.pow_mem_pow (I := origin) (Ideal.subset_span (Or.inr rfl)) 2)
    (Ideal.pow_le_pow_right (show 2 ≤ 3 by norm_num)
      (Ideal.pow_mem_pow (I := origin) (Ideal.subset_span (Or.inl rfl)) 3))

/-- The tangent cone of the cusp is the double line `y = 0`. -/
theorem secondJet_cusp (d : ℂ × ℂ) : secondJet d cusp = d.2 * d.2 := by
  have h := secondJet_linear_mul d 0 1 0 1
  simp only [zero_smul, one_smul, zero_add] at h
  rw [cusp, map_sub, secondJet_eq_zero_of_mem d
    (Ideal.pow_mem_pow (I := origin) (Ideal.subset_span (Or.inl rfl)) 3), sub_zero, pow_two, h]
  ring

/-- The tangent cone of the node is the two axes. -/
theorem secondJet_node (d : ℂ × ℂ) : secondJet d node = d.1 * d.2 := by
  have h := secondJet_linear_mul d 1 0 0 1
  simp only [zero_smul, one_smul, zero_add, add_zero] at h
  rw [node, h]
  ring

/-- For the cusp one ideal of colength two, `(y, x²)`, needs two generators. -/
theorem eulerCharacteristic_generatorStratum_cusp :
    eulerCharacteristic (generatorStratum cusp 2 2) = 1 := by
  have hmem : ∀ d : Direction, directionPair cusp_mem d ∈ generatorStratum cusp 2 2 ↔ d.1.2 = 0 :=
    fun d => by
      rw [directionPair_mem_generatorStratum_iff, secondJet_cusp]
      simp
  have : Subsingleton (generatorStratum cusp 2 2) := ⟨fun a b => Subtype.ext (by
    obtain ⟨d, hd⟩ := surjective_directionPair cusp_mem a.1
    obtain ⟨e, he⟩ := surjective_directionPair cusp_mem b.1
    rw [← hd, ← he, directionPair_eq_iff, (hmem d).1 (hd ▸ a.2), (hmem e).1 (he ▸ b.2)]
    ring)⟩
  have : Nonempty (generatorStratum cusp 2 2) :=
    ⟨⟨directionPair cusp_mem ⟨(1, 0), by simp⟩, (hmem _).2 rfl⟩⟩
  rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_finite_discrete,
    Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩, Nat.cast_one]

/-- The cusp `y² = x³` has `(1 - a²) + (1 - a²)²` at `q⁴`. -/
theorem nestedHilbertSeries_cusp_coeff_four :
    (nestedHilbertSeries cusp).coeff (4 : ℕ) = (1 - T 2) + (1 - T 2) ^ 2 := by
  rw [nestedHilbertSeries_eq_hilbertSeries,
    hilbertSeries_coeff_four_of_cone cusp_mem eulerCharacteristic_generatorStratum_cusp]
  norm_num

/-- The node is a singular germ. -/
theorem node_mem_sq : node ∈ origin ^ 2 := by
  rw [pow_two]
  exact Ideal.mul_mem_mul (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl))

/-- The node is a reduced germ through the origin: its equation is squarefree. -/
theorem squarefree_node : Squarefree node := by
  rintro g ⟨h, hgh⟩
  refine isUnit_of_constantCoeff_ne_zero fun hg => ?_
  have hgo : g ∈ origin := (mem_origin_iff g).2 hg
  have key : ∀ d : ℂ × ℂ, d.1 * d.2 =
      MvPowerSeries.constantCoeff h.1 * (jetMap d g 1 * jetMap d g 1) := fun d => by
    rw [← secondJet_node d, hgh, mul_assoc,
      secondJet_mul d hgo (Ideal.mul_mem_right h origin hgo)]
    have hj : jetMap d (g * h) 1 = MvPowerSeries.constantCoeff h.1 * jetMap d g 1 := by
      simp [jetMap, coeff_single_one_mul, hg]
      ring
    rw [hj]
    ring
  set a := jetMap (1, 0) g 1
  set b := jetMap (0, 1) g 1
  have hab : jetMap (1, 1) g 1 = a + b := by simp [a, b, jetMap]
  have h₁ := key (1, 0)
  have h₂ := key (0, 1)
  have h₃ := key (1, 1)
  rw [hab] at h₃
  simp only [mul_zero, zero_mul, one_mul, zero_eq_mul, mul_eq_zero, or_self] at h₁ h₂ h₃
  rcases h₁ with h₁ | h₁
  · simp [h₁] at h₃
  · rcases h₂ with h₂ | h₂
    · simp [h₂] at h₃
    · rw [show a = 0 from h₁, show b = 0 from h₂] at h₃
      simp at h₃

/-- For the node the two ideals of the axes need two generators. -/
theorem eulerCharacteristic_generatorStratum_node :
    eulerCharacteristic (generatorStratum node 2 2) = 2 := by
  have hf := node_mem_sq
  have hmem : ∀ d : Direction,
      directionPair hf d ∈ generatorStratum node 2 2 ↔ d.1.1 = 0 ∨ d.1.2 = 0 := fun d => by
    rw [directionPair_mem_generatorStratum_iff, secondJet_node]
    simp [or_iff_not_imp_left]
  let g : Fin 2 → generatorStratum node 2 2 :=
    ![⟨directionPair hf ⟨(1, 0), by simp⟩, (hmem _).2 (Or.inr rfl)⟩,
      ⟨directionPair hf ⟨(0, 1), by simp⟩, (hmem _).2 (Or.inl rfl)⟩]
  have hg : Function.Bijective g := by
    refine ⟨fun i j h => ?_, fun W => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [g, directionPair_eq_iff] at h ⊢
    · obtain ⟨d, hd⟩ := surjective_directionPair hf W.1
      rcases (hmem d).1 (hd ▸ W.2) with h | h
      · refine ⟨1, Subtype.ext (hd ▸ ?_)⟩
        simp [g, directionPair_eq_iff, h]
      · refine ⟨0, Subtype.ext (hd ▸ ?_)⟩
        simp [g, directionPair_eq_iff, h]
  have := t2Space_colength_two node
  have : Finite (generatorStratum node 2 2) := Finite.of_surjective g hg.2
  rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_finite_discrete,
    Nat.card_congr (Equiv.ofBijective g hg).symm, Nat.card_fin]
  rfl

/-- The node has `2 (1 - a²)²` at `q⁴`. -/
theorem nestedHilbertSeries_node_coeff_four :
    (nestedHilbertSeries node).coeff (4 : ℕ) = 2 * (1 - T 2) ^ 2 := by
  rw [nestedHilbertSeries_eq_hilbertSeries,
    hilbertSeries_coeff_four_of_cone node_mem_sq eulerCharacteristic_generatorStratum_node]
  norm_num

end HilbertSeriesSanity
end PlaneCurve
