import Canon.Topology.ThreeManifold.HomologySphere.UnifiedWRT


noncomputable section

open Set PowerSeries
open scoped Manifold

namespace FramedLink

def wrtFunction (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible})
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
        (Λ : {Λ // (L.1.sublink univ).IsLinkingMatrix Λ})
    (ζ : CommGroup.torsion ℂˣ) : ℂ :=
  L.1.sl2WRT o Λ ζ ⟨_, (show ∃ A : ℂˣ, A ^ 4 = (ζ : ℂˣ) ∧
      IsPrimitiveRoot (A : ℂ) (4 * orderOf (ζ : ℂˣ)) by
    have hr0 : 0 < orderOf (ζ : ℂˣ) := (ζ.2 : IsOfFinOrder (ζ : ℂˣ)).orderOf_pos
    have hμ := Complex.isPrimitiveRoot_exp (4 * orderOf (ζ : ℂˣ)) (by omega)
    have hμ4 := hμ.pow (by omega) rfl
    have hζ : IsPrimitiveRoot ((ζ : ℂˣ) : ℂ) (orderOf (ζ : ℂˣ)) :=
      IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf _)
    have : NeZero (orderOf (ζ : ℂˣ)) := ⟨hr0.ne'⟩
    obtain ⟨i, -, hi⟩ := hμ4.eq_pow_of_pow_eq_one hζ.pow_eq_one
    have hic : i.Coprime (orderOf (ζ : ℂˣ)) := (hμ4.pow_iff_coprime hr0 i).1 (hi ▸ hζ)
    obtain ⟨k, hkr, hk2, hk⟩ : ∃ k, k.Coprime (orderOf (ζ : ℂˣ)) ∧ Odd k ∧
        (Complex.exp (2 * Real.pi * Complex.I / ((4 * orderOf (ζ : ℂˣ) : ℕ) : ℂ)) ^ 4) ^ k =
          ((ζ : ℂˣ) : ℂ) := by
      rcases Nat.even_or_odd i with he | ho
      · refine ⟨i + orderOf (ζ : ℂˣ), Nat.coprime_add_self_left.2 hic, he.add_odd ?_,
          by rw [pow_add, hi, hμ4.pow_eq_one, mul_one]⟩
        rcases Nat.even_or_odd (orderOf (ζ : ℂˣ)) with hre | hro
        · have h2 := Nat.dvd_gcd he.two_dvd hre.two_dvd
          rw [hic.gcd_eq_one] at h2
          omega
        · exact hro
      · exact ⟨i, hic, ho, hi⟩
    have hk4 : k.Coprime 4 := by
      exact Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 hk2)
    have hA := hμ.pow_of_coprime k (Nat.Coprime.mul_right hk4 hkr)
    refine ⟨(hA.isUnit (by omega)).unit, Units.ext ?_, hA⟩
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← pow_mul, mul_comm k 4, pow_mul,
      hk]).choose_spec⟩

def wrtInvariant (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible})
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
        (Λ : {Λ // (L.1.sublink univ).IsLinkingMatrix Λ})
    (r : ℕ+) : ℂ :=
  wrtFunction L o Λ ⟨((Complex.isPrimitiveRoot_exp r r.ne_zero).isUnit r.ne_zero).unit,
    (IsPrimitiveRoot.isUnit_unit r.ne_zero (Complex.isPrimitiveRoot_exp r r.ne_zero)).isOfFinOrder
      r.ne_zero⟩

end FramedLink

namespace PowerSeries

def IsOhtsukiSeries (F : ℚ⟦X⟧) (τ : CommGroup.torsion ℂˣ → ℂ) : Prop :=
  ∀ n : ℕ, ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → p₀ ≤ p → ∀ ζ : CommGroup.torsion ℂˣ,
    orderOf (ζ : ℂˣ) = p → ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ ∃ x ∈ Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)},
      (m : ℂ) * (τ ζ - ∑ i ∈ Finset.range (n + 1),
          ((PowerSeries.coeff i F : ℚ) : ℂ) * (((ζ : ℂˣ) : ℂ) - 1) ^ i) =
        (((ζ : ℂˣ) : ℂ) - 1) ^ (n + 1) * x

end PowerSeries
