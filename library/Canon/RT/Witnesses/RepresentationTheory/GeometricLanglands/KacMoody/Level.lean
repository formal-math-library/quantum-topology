import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Level
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Level.Sanity

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.KacMoody.Level

open LieAlgebra.IsKilling MvPolynomial

/-- The `L₀`-degree `-n` of the Segal–Sugawara mode `S_n`. -/
def sugawaraWeight : ℤ → ℤ := fun n ↦ -n

/-- `Z_d ⊆ ℚ[S_n | n ∈ ℤ]`, the polynomials of `L₀`-degree `d`. -/
abbrev sugawaraGrading (d : ℤ) : Submodule ℚ (MvPolynomial ℤ ℚ) :=
  weightedHomogeneousSubmodule ℚ sugawaraWeight d

/-- `ℚ[S_n | n ∈ ℤ]` graded by `L₀`-degree, as Mathlib's weighted graded algebra. -/
noncomputable instance : GradedAlgebra sugawaraGrading :=
  weightedGradedAlgebra ℚ sugawaraWeight

/-- A monomial of negative `L₀`-degree contains some `S_n` with `n > 0`. -/
theorem exists_pos_of_weight_neg {d : ℤ →₀ ℕ}
    (hd : Finsupp.weight sugawaraWeight d < 0) : ∃ n, 0 < n ∧ d n ≠ 0 := by
  by_contra h
  push Not at h
  have : 0 ≤ Finsupp.weight sugawaraWeight d := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_nonneg fun n hn ↦ ?_
    have hn' : n ≤ 0 := by
      by_contra hlt
      exact (Finsupp.mem_support_iff.mp hn) (h n (lt_of_not_ge hlt))
    simp only [sugawaraWeight, nsmul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) (by omega)
  omega

/-- A substitution killing every `S_n`, `n > 0`, kills `Z_d` for `d < 0`. -/
theorem sugawara_aeval_eq_zero {S : Type*} [CommRing S] [Algebra ℚ S] (g : ℤ → S)
    (hg : ∀ n, 0 < n → g n = 0) {d : ℤ} (hd : d < 0) {p : MvPolynomial ℤ ℚ}
    (hp : p ∈ sugawaraGrading d) : aeval g p = 0 := by
  rw [mem_weightedHomogeneousSubmodule] at hp
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hw := hp (mem_support_iff.mp he)
  obtain ⟨n, hn, hen⟩ := exists_pos_of_weight_neg (d := e) (by rw [hw]; exact hd)
  rw [aeval_monomial, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hen)
    (by rw [hg n hn, zero_pow hen]), mul_zero]

/-- The inclusion `Z_0 → Z` as a `ℚ`-algebra map. -/
def sugawaraZeroVal : sugawaraGrading 0 →ₐ[ℚ] MvPolynomial ℤ ℚ where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The ideal `(Z·Z_{<0})_0` of `Z_0`, for `Z = ℚ[S_n | n ∈ ℤ]`. -/
noncomputable def sugawaraDegreeZeroIdeal : Ideal (sugawaraGrading 0) :=
  (Ideal.span (⋃ d < 0, (sugawaraGrading d : Set (MvPolynomial ℤ ℚ)))).comap sugawaraZeroVal

/-- A substitution killing every `S_n`, `n > 0`, kills `(Z·Z_{<0})_0`, so it descends to `Z₀`. -/
theorem sugawara_degreeZeroIdeal_le {S : Type*} [CommRing S] [Algebra ℚ S] (g : ℤ → S)
    (hg : ∀ n, 0 < n → g n = 0) :
    ∀ a ∈ sugawaraDegreeZeroIdeal, ((aeval g).comp sugawaraZeroVal) a = 0 := by
  intro a ha
  have hle : Ideal.span (⋃ d < 0, (sugawaraGrading d : Set (MvPolynomial ℤ ℚ))) ≤
      RingHom.ker (aeval g) := by
    rw [Ideal.span_le]
    exact Set.iUnion₂_subset fun d hd p hp ↦ sugawara_aeval_eq_zero g hg hd hp
  exact hle ha

/-- The Segal–Sugawara substitution into `Z(𝔤)`, for a central element `c` such as the Casimir:
`S_0 ↦ c`, `S_n ↦ 0` for `n ≠ 0`. -/
noncomputable def sugawaraToCasimir {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (c : Subalgebra.center ℚ (UniversalEnvelopingAlgebra ℚ L)) :
    ℤ → Subalgebra.center ℚ (UniversalEnvelopingAlgebra ℚ L) :=
  fun n ↦ if n = 0 then c else 0

/-- The degree-zero reduced centre of `ŝ𝔩₂` at the critical level: `Z = ℚ[S_n | n ∈ ℤ]` with
`deg S_n = -n`, `Z₀ = Z_0/(Z·Z_{<0})_0 = ℚ[S_0]`, acting on `(W_{μ(t)})_0 ≅ M_μ^∨` through
`Z(𝔰𝔩₂)` by `[S_0] ↦ Ω`, the Casimir.
See more: Frenkel, Langlands correspondence for loop groups, §9.4.1, unnumbered (formula (9.4-1)).
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
noncomputable def sugawaraDegreeZeroCenter {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (c : Subalgebra.center ℚ (UniversalEnvelopingAlgebra ℚ L)) :
    (sugawaraGrading 0 ⧸ sugawaraDegreeZeroIdeal) →ₐ[ℚ]
      Subalgebra.center ℚ (UniversalEnvelopingAlgebra ℚ L) :=
  Ideal.Quotient.liftₐ sugawaraDegreeZeroIdeal
    ((aeval (sugawaraToCasimir c)).comp sugawaraZeroVal)
    (sugawara_degreeZeroIdeal_le (sugawaraToCasimir c) fun _ hn ↦ if_neg hn.ne')

/-- `S_0 ∈ Z_0`. -/
theorem X_zero_mem_sugawaraGrading : (X 0 : MvPolynomial ℤ ℚ) ∈ sugawaraGrading 0 := by
  simpa [sugawaraWeight] using isWeightedHomogeneous_X ℚ sugawaraWeight (0 : ℤ)

/-- `S_1 S_{-1} ∈ Z_0`. -/
theorem X_one_mul_X_neg_one_mem_sugawaraGrading :
    (X 1 * X (-1) : MvPolynomial ℤ ℚ) ∈ sugawaraGrading 0 := by
  have := (isWeightedHomogeneous_X ℚ sugawaraWeight (1 : ℤ)).mul
    (isWeightedHomogeneous_X ℚ sugawaraWeight (-1 : ℤ))
  simpa [sugawaraWeight] using this

/-- `[S_0]` acts by the chosen central element, such as the Casimir. -/
theorem sugawaraDegreeZeroCenter_toCenter_S0 {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (c : Subalgebra.center ℚ (UniversalEnvelopingAlgebra ℚ L)) :
    sugawaraDegreeZeroCenter c
      (Ideal.Quotient.mk sugawaraDegreeZeroIdeal ⟨X 0, X_zero_mem_sugawaraGrading⟩) = c := by
  change aeval (sugawaraToCasimir c) (X 0) = _
  rw [aeval_X]; rfl

/-- `[S_0] ≠ 0` in `Z₀`: the reduction does not kill the degree-zero Segal–Sugawara mode. -/
theorem sugawaraDegreeZeroCenter_S0_ne_zero :
    Ideal.Quotient.mk sugawaraDegreeZeroIdeal ⟨X 0, X_zero_mem_sugawaraGrading⟩ ≠ 0 := by
  intro h
  have := congrArg (Ideal.Quotient.liftₐ _ ((aeval (fun n : ℤ ↦ if n = 0 then (1 : ℚ) else 0)).comp
    sugawaraZeroVal) (sugawara_degreeZeroIdeal_le _ fun _ hn ↦ if_neg hn.ne')) h
  change aeval (fun n : ℤ ↦ if n = 0 then (1 : ℚ) else 0) (X 0) = 0 at this
  rw [aeval_X] at this
  exact one_ne_zero this

/-- `[S_1 S_{-1}] = 0` in `Z₀`, as `S_1` has negative degree. -/
theorem sugawaraDegreeZeroCenter_S1S_neg1_eq_zero :
    Ideal.Quotient.mk sugawaraDegreeZeroIdeal
      ⟨X 1 * X (-1), X_one_mul_X_neg_one_mem_sugawaraGrading⟩ = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change (X 1 * X (-1) : MvPolynomial ℤ ℚ) ∈
    Ideal.span (⋃ d < 0, (sugawaraGrading d : Set (MvPolynomial ℤ ℚ)))
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_iUnion₂.2
    ⟨-1, by norm_num, by simpa [sugawaraWeight] using
      isWeightedHomogeneous_X ℚ sugawaraWeight (1 : ℤ)⟩))

end RT.Witnesses.RepresentationTheory.GeometricLanglands.KacMoody.Level
