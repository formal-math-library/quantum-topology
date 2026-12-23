import Canon.Topology.Knot.FiniteType.LieWeightSystem


noncomputable section

open LaurentPolynomial PowerSeries
open scoped Manifold

namespace LieWeightSystemFurtherChecks

variable (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) //
    euclideanChart ∈ SkeinCube.orientedCharts o})

theorem coloredJones_eq_of_framedColoredJones_twist (L₀ L₁ : FramedLink (ℝ × ℝ × ℝ))
    [Unique L₀.ι] [Unique L₁.ι]
    (fr₀ : {fr : L₀.ι → ℤ // ∀ k, L₀.IsFramingNumber k (fr k)})
    (fr₁ : {fr : L₁.ι → ℤ // ∀ k, L₁.IsFramingNumber k (fr k)})
    (hfr : fr₁.1 default = fr₀.1 default + 1) (n : ℤ)
    (htw : L₁.framedColoredJones o.1 (fun _ => n) =
      (((n - 1).negOnePow : ℤ) • T (n ^ 2 - 1)) * L₀.framedColoredJones o.1 (fun _ => n)) :
    L₁.coloredJones o fr₁ (fun _ => n) = L₀.coloredJones o fr₀ (fun _ => n) := by
  simp only [FramedLink.coloredJones, Fintype.sum_unique, hfr, htw]
  set a := fr₀.1 default
  have hs : (n - 1) * (a + 1) = (n - 1) * a + (n - 1) := by ring
  have ht : -((n ^ 2 - 1) * (a + 1)) = -((n ^ 2 - 1) * a) + -(n ^ 2 - 1) := by ring
  rw [hs, ht, Int.negOnePow_add, T_add]
  simp only [zsmul_eq_mul, Units.val_mul, Int.cast_mul]
  have hu : (((n - 1).negOnePow : ℤ) : ℤ[T;T⁻¹]) * (((n - 1).negOnePow : ℤ) : ℤ[T;T⁻¹]) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hT : (T (-(n ^ 2 - 1)) : ℤ[T;T⁻¹]) * T (n ^ 2 - 1) = 1 := by
    rw [← T_add, neg_add_cancel, T_zero]
  linear_combination (((((n - 1) * a).negOnePow : ℤ) : ℤ[T;T⁻¹]) * T (-((n ^ 2 - 1) * a)) *
      L₀.framedColoredJones o.1 (fun _ => n)) * ((T (-(n ^ 2 - 1)) * T (n ^ 2 - 1)) * hu + hT)

theorem melvinMorton_eq_of_framedColoredJones_twist (L₀ L₁ : FramedLink (ℝ × ℝ × ℝ))
    [Unique L₀.ι] [Unique L₁.ι]
    (fr₀ : {fr : L₀.ι → ℤ // ∀ k, L₀.IsFramingNumber k (fr k)})
    (fr₁ : {fr : L₁.ι → ℤ // ∀ k, L₁.IsFramingNumber k (fr k)})
    (hfr : fr₁.1 default = fr₀.1 default + 1)
    (htw : ∀ k : ℕ, L₁.framedColoredJones o.1 (fun _ => (k : ℤ)) =
      ((((k : ℤ) - 1).negOnePow : ℤ) • T ((k : ℤ) ^ 2 - 1)) *
        L₀.framedColoredJones o.1 (fun _ => (k : ℤ))) :
    L₁.melvinMorton o fr₁ = L₀.melvinMorton o fr₀ := by
  have h : (fun k : ℕ => L₁.coloredJones o fr₁ fun _ => (k : ℤ)) =
      fun k : ℕ => L₀.coloredJones o fr₀ fun _ => (k : ℤ) :=
    funext fun k => coloredJones_eq_of_framedColoredJones_twist o L₀ L₁ fr₀ fr₁ hfr k (htw k)
  rw [FramedLink.melvinMorton, FramedLink.melvinMorton, h]

theorem coloredJones_eq_zero_of_not_bijective
    (hK : ¬ Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (Kauffman.skeinClass _ o.1 (FramedLink.empty (ℝ × ℝ × ℝ)))))
    (L : FramedLink (ℝ × ℝ × ℝ)) (fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)})
    (i : L.ι → ℤ) : L.coloredJones o fr i = 0 := by
  have hb : Kauffman.bracket o.1 = 0 := by
    unfold Kauffman.bracket
    exact dif_neg hK
  rw [FramedLink.coloredJones, FramedLink.framedColoredJones, Kauffman.multiBracket, hb,
    LinearMap.zero_comp, LinearMap.zero_apply, smul_zero, mul_zero]

theorem melvinMorton_eq_zero_of_not_bijective
    (hK : ¬ Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (Kauffman.skeinClass _ o.1 (FramedLink.empty (ℝ × ℝ × ℝ)))))
    (L : FramedLink (ℝ × ℝ × ℝ)) [Unique L.ι]
    (fr : {fr : L.ι → ℤ // ∀ k, L.IsFramingNumber k (fr k)}) :
    L.melvinMorton o fr = 0 := by
  ext n
  rw [FramedLink.melvinMorton, melvinMortonSeries, coeff_mk, map_zero,
    LaurentPolynomial.coloredJonesExpansionCoeff]
  split_ifs with h
  · have h0 : h.choose = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k + 1 : ℕ) : ℚ))
        (fun a b hab => by simpa using hab) fun k => ?_
      have hk := h.choose_spec.2 (k + 1) k.succ_pos
      rw [coloredJones_eq_zero_of_not_bijective o hK, map_zero, map_zero] at hk
      have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact (mul_eq_zero.1 hk).resolve_left hk0
    rw [h0, Polynomial.coeff_zero]
  · rfl

end LieWeightSystemFurtherChecks
