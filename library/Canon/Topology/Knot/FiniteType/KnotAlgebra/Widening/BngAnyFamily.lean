import Canon.Topology.Knot.FiniteType.KnotAlgebra
import Mathlib.Algebra.MvPolynomial.Funext

namespace KnotAlgebraWideningBng

/-- The `h^n`-coefficient of `bngFunction θ` is the degree-`n` part of any polynomial
interpolating `θ^λ_n / θ^λ_0` at every `λ`. -/
theorem bngFunction_coeff_of_interp {ι 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (θ : (ι → ℕ) → PowerSeries 𝕜) (n : ℕ) (P : MvPolynomial ι 𝕜)
    (hP : ∀ l : ι → ℕ, MvPolynomial.eval (fun i => (l i : 𝕜)) P =
      PowerSeries.coeff n (θ l) / PowerSeries.coeff 0 (θ l)) :
    PowerSeries.coeff n (QuantumInvariant.bngFunction θ) =
      MvPolynomial.homogeneousComponent n P := by
  simp only [QuantumInvariant.bngFunction, PowerSeries.coeff_mk]
  split_ifs with h
  · congr 1
    refine MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → 𝕜))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x hx => ?_
    choose l hl using fun i => hx i (Set.mem_univ i)
    obtain rfl : x = fun i => (l i : 𝕜) := funext fun i => (hl i).symm
    rw [h.choose_spec l, hP l]
  · exact absurd ⟨P, hP⟩ h

/-- The `h^n`-coefficient of `barNatanGaroufalidis θ dim` is the degree-`n` part of any
polynomial interpolating `θ^λ_n / dim λ` at every `λ`. -/
theorem barNatanGaroufalidis_coeff_of_interp {ι 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (θ : (ι → ℕ) → PowerSeries 𝕜) (dim : (ι → ℕ) → ℕ) (n : ℕ) (P : MvPolynomial ι 𝕜)
    (hP : ∀ l : ι → ℕ,
      MvPolynomial.eval (fun i => (l i : 𝕜)) P = PowerSeries.coeff n (θ l) / dim l) :
    PowerSeries.coeff n (QuantumInvariant.barNatanGaroufalidis θ dim) =
      MvPolynomial.homogeneousComponent n P := by
  simp only [QuantumInvariant.barNatanGaroufalidis, PowerSeries.coeff_mk]
  split_ifs with h
  · congr 1
    refine MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → 𝕜))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x hx => ?_
    choose l hl using fun i => hx i (Set.mem_univ i)
    obtain rfl : x = fun i => (l i : 𝕜) := funext fun i => (hl i).symm
    rw [h.choose_spec l, hP l]
  · exact absurd ⟨P, hP⟩ h

/-- The family `θ^λ = 1/2 + (λ/2) h` on one Dynkin label: the `h`-coefficient of
`bngFunction θ` is `λ` (the normalised `θ^λ_1 / θ^λ_0 = λ`), and at no `λ` is the
`h^0`-coefficient `θ^λ_0 = 1/2` a natural number, as `dim V_λ` is in the source. -/
theorem bngFunction_half_family :
    PowerSeries.coeff 1 (QuantumInvariant.bngFunction fun l : Unit → ℕ =>
        PowerSeries.mk fun n =>
          if n = 0 then (1 / 2 : ℚ) else if n = 1 then (l () : ℚ) / 2 else 0) =
      MvPolynomial.X () ∧
    ∀ l : Unit → ℕ, ¬ ∃ d : ℕ, PowerSeries.coeff 0 (PowerSeries.mk fun n =>
          if n = 0 then (1 / 2 : ℚ) else if n = 1 then (l () : ℚ) / 2 else 0) = (d : ℚ) := by
  refine ⟨?_, ?_⟩
  · rw [bngFunction_coeff_of_interp _ 1 (MvPolynomial.X ()) fun l => by
      simp only [MvPolynomial.eval_X, PowerSeries.coeff_mk, one_ne_zero, if_false, if_true]
      field_simp]
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X ℚ ())]
    simp only [↓reduceIte]
  · rintro l ⟨d, hd⟩
    simp only [PowerSeries.coeff_mk, if_true] at hd
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · norm_num at hd
    · have h1 : (1 : ℚ) ≤ d := by exact_mod_cast hd0
      linarith

/-- The auxiliary series with its `dim` free, at the same family and `dim = 1`: the
`h`-coefficient is `λ / 2`, and `dim λ = 1 ≠ 1/2 = θ^λ_0`, where the source has
`dim λ = dim V_λ = θ^λ_0`. -/
theorem barNatanGaroufalidis_half_family_dim_one :
    PowerSeries.coeff 1 (QuantumInvariant.barNatanGaroufalidis
        (fun l : Unit → ℕ => PowerSeries.mk fun n =>
          if n = 0 then (1 / 2 : ℚ) else if n = 1 then (l () : ℚ) / 2 else 0)
        (fun _ => 1)) =
      MvPolynomial.C (1 / 2) * MvPolynomial.X () ∧
    ∀ l : Unit → ℕ, (((fun _ : Unit → ℕ => (1 : ℕ)) l : ℕ) : ℚ) ≠
      PowerSeries.coeff 0 (PowerSeries.mk fun n =>
          if n = 0 then (1 / 2 : ℚ) else if n = 1 then (l () : ℚ) / 2 else 0) := by
  refine ⟨?_, ?_⟩
  · rw [barNatanGaroufalidis_coeff_of_interp _ _ 1 (MvPolynomial.C (1 / 2) * MvPolynomial.X ())
      fun l => by
        simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, PowerSeries.coeff_mk,
          one_ne_zero, if_false, if_true, Nat.cast_one, div_one]
        ring]
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C_mul_X _ ())]
    simp only [↓reduceIte]
  · intro l
    simp only [PowerSeries.coeff_mk, if_true, Nat.cast_one]
    norm_num

end KnotAlgebraWideningBng
