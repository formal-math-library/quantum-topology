/-
Zagier's modularity conjecture: the small knots, and zeros of the Kashaev invariant.
-/
import Canon.Lemmas.MelvinMorton.ColourExpansion
import Canon.VolumeConjecture.Modularity.Proofs.SmallKnots

/-!
# Zagier's modularity conjecture: small knots and zeros

The conjecture is open.  Its conclusion holds for the hyperbolic knots of at most seven crossings
other than `7_2` and its mirror image.  For a knot with the conclusion no value at a rational number
is zero: the value at `γ x` is a multiple of that at `x`, and for `γ x = -1/x` it is conjugate to a
value `J (-1/N)`, which is not zero for large `N`.  So one hyperbolic knot whose coloured Jones
polynomial in colour `N` vanishes at a primitive root of order `N` would refute the conjecture as it
is stated.

The small knots are due to Bettin and Drappeau, *Modularity and value distribution of quantum
invariants of hyperbolic knots* (arXiv 1905.02045).

## Main definitions

* `VolumeConjecture.ModularityAux.IsZagierModular`: the conclusion of the conjecture for one knot.

## Main results

* `VolumeConjecture.ModularityAux.isZagierModular_of_crossingNumber_le_seven`: the small knots.
* `VolumeConjecture.ModularityAux.IsZagierModular.jonesValue_ne_zero`: no zero at a rational
  number.
-/

noncomputable section

open scoped Manifold Real MatrixGroups ComplexConjugate

open Filter Asymptotics Topology

namespace VolumeConjecture.ModularityAux

-- the instances that the statement finds
attribute [local instance 0] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 TopCat.of.chartedSpace

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {oU : Manifold.Orientation (𝓡 3) ↥K.complement}

/-- The conclusion of Zagier's modularity conjecture for the knot `K`, an orientation `oU` of its
complement and a function `J` of the rational numbers, that of the values of the coloured Jones
polynomials of `K`. -/
def IsZagierModular (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement) (J : ℚ → ℂ) : Prop :=
  ∃ (c : ℝ) (φ : ℚ → ℕ → ℂ), Hyperbolic.IsChernSimonsInvariant oU c ∧ (∀ α, φ α 0 ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)), 0 < γ 1 0 → ∀ (n D : ℕ), 1 ≤ D →
      ∃ E : ℚ → ℂ,
        (E =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}] fun x : ℚ =>
          (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ n) ∧
        ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D},
          J (((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)) =
            J x * (2 * π / (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1))) ^ (3 / 2 : ℂ) *
              Complex.exp (Complex.I *
                  ((Hyperbolic.volume ↥K.complement).toReal + Complex.I * c) /
                ((γ 1 0 : ℂ) * (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)))) *
              ((∑ k ∈ Finset.range n, φ ((γ 0 0 : ℚ) / γ 1 0) k *
                (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ k) + E x)) ∧
    (∀ N : ℕ, 1 ≤ N → J (N : ℚ) = 1 ∧ J (-(1 : ℚ) / N) = conj (J ((1 : ℚ) / N))) ∧
    ∀ n : ℕ, ∃ E : ℕ → ℂ, (E =O[atTop] fun N : ℕ => (2 * π * Complex.I / N) ^ n) ∧
      ∀ᶠ N : ℕ in atTop,
        J (-(1 : ℚ) / N) = ((N : ℂ) / Complex.I) ^ (3 / 2 : ℂ) *
          Complex.exp (Complex.I * ((Hyperbolic.volume ↥K.complement).toReal + Complex.I * c) *
            N / (2 * π * Complex.I)) *
          ((∑ k ∈ Finset.range n, φ 0 k * (2 * π * Complex.I / N) ^ k) + E N)

/-- The value at a positive integer is `1`. -/
theorem jonesValue_natCast (N : ℕ) : jonesValue K N = 1 := by
  rw [jonesValue, Rat.den_natCast, MelvinMorton.ofLink_colour_one, map_one]

/-- The values at opposite rational numbers are conjugate. -/
theorem jonesValue_neg (x : ℚ) : jonesValue K (-x) = conj (jonesValue K x) := by
  rw [jonesValue, jonesValue, Rat.den_neg_eq_den, ← ColoredJones.eval₂_conj]
  congr 2
  refine Units.ext ?_
  simp [← Complex.exp_conj, Complex.conj_ofReal, ← Complex.ofReal_ratCast, map_ofNat, neg_div]

/-- The integers tend to infinity along the rational numbers of denominator one. -/
theorem tendsto_natCast_den_le_one :
    Tendsto (fun N : ℕ => (N : ℚ)) atTop (atTop ⊓ 𝓟 {x : ℚ | x.den ≤ 1}) :=
  tendsto_inf.2 ⟨tendsto_natCast_atTop_atTop, tendsto_principal.2 (by simp)⟩

/-- **The case of the inversion.**  The expansions at all cusps contain that of the values at
`-1/N`. -/
theorem isZagierModular_of_expansion {c : ℝ} {φ : ℚ → ℕ → ℂ}
    (hc : Hyperbolic.IsChernSimonsInvariant oU c) (hφ : ∀ α, φ α 0 ≠ 0)
    (h : ∀ (γ : SL(2, ℤ)), 0 < γ 1 0 → ∀ (D m : ℕ), 1 ≤ D →
      ∃ E : ℚ → ℂ,
        (E =O[atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D}] fun x : ℚ =>
          (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ m) ∧
        ∀ᶠ x : ℚ in atTop ⊓ 𝓟 {x : ℚ | x.den ≤ D},
          jonesValue K (((γ 0 0 : ℚ) * x + γ 0 1) / ((γ 1 0 : ℚ) * x + γ 1 1)) =
            jonesValue K x *
                (2 * π / (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1))) ^ (3 / 2 : ℂ) *
              Complex.exp (Complex.I *
                  ((Hyperbolic.volume ↥K.complement).toReal + Complex.I * c) /
                ((γ 1 0 : ℂ) * (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)))) *
              ((∑ k ∈ Finset.range m, φ ((γ 0 0 : ℚ) / γ 1 0) k *
                (2 * π * Complex.I / ((γ 1 0 : ℂ) * x + γ 1 1)) ^ k) + E x)) :
    IsZagierModular K oU (jonesValue K) := by
  refine ⟨c, φ, hc, hφ, fun γ hγ n D hD => h γ hγ D n hD,
    fun N _ => ⟨jonesValue_natCast N, by rw [neg_div, jonesValue_neg]⟩, fun n => ?_⟩
  obtain ⟨E, hE, hJ⟩ := h ModularGroup.S (by simp [ModularGroup.S]) 1 n le_rfl
  refine ⟨fun N => E N, ?_, ?_⟩
  · simpa [ModularGroup.S, Function.comp_def] using hE.comp_tendsto tendsto_natCast_den_le_one
  · filter_upwards [tendsto_natCast_den_le_one.eventually hJ, eventually_gt_atTop 0] with N hN h0
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
    simp only [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, zero_add, add_zero, zero_div,
      Rat.cast_natCast, jonesValue_natCast] at hN
    rw [hN]
    congr 3
    · field_simp
    · field_simp

/-- **Zagier's modularity conjecture for the small knots.**  The conclusion of the conjecture holds
for every hyperbolic knot of at most seven crossings other than `7_2` and its mirror image. -/
theorem isZagierModular_of_crossingNumber_le_seven
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h₀ : K₀.toSphere.IsotopicB K)
    (h7 : Knot.crossingNumber K₀ ≤ 7) (hK : K.IsHyperbolic)
    (h72 : ¬ (Knot.IsDoubleTwist 2 (-5) K ∨ Knot.IsDoubleTwist (-2) 5 K))
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val)
    (J : ℚ → ℂ)
    (hJ : ∀ x : ℚ, J x = LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * π * Complex.I * x / 4)) (Complex.exp_ne_zero _))
      (ColoredJones.ofLink K x.den)) :
    IsZagierModular K oU J := by
  obtain rfl : J = jonesValue K := funext hJ
  obtain ⟨V, c, φ, hc, rfl, -, hφ, h⟩ :=
    exists_modularity_of_crossingNumber_le_seven K K₀ h₀ h7 hK h72 oU hU _ hJ
  exact isZagierModular_of_expansion hc hφ h

/-- The values at two rational numbers with the same denominator are conjugate, so both are zero or
none. -/
theorem jonesValue_eq_zero_of_den_eq {x y : ℚ} (hxy : x.den = y.den) (hx : jonesValue K x = 0) :
    jonesValue K y = 0 := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨R, hR, hval⟩ := exists_eval₂_ofLink_eq_mem_rootAlgebra (N := x.den) hK₀.symm x.den_pos
  have h4 : ∀ z : ℚ, ((Units.mk0 (Complex.exp (2 * π * Complex.I * z / 4))
      (Complex.exp_ne_zero _) : ℂˣ) : ℂ) ^ 4 = Complex.exp (2 * π * Complex.I * z) := fun z => by
    rw [Units.val_mk0, ← Complex.exp_nat_mul]
    ring_nf
  rw [jonesValue, hval, h4] at hx
  rw [jonesValue, ← hxy, hval, h4]
  exact congrFun (eq_of_mem_rootAlgebra x.den_pos hR (zero_mem _)
    (z₀ := ⟨_, (isPrimitiveRoot_exp_rat x).inv⟩) hx) ⟨_, hxy ▸ (isPrimitiveRoot_exp_rat y).inv⟩

/-- **No zero at a rational number.**  A knot with the conclusion of Zagier's conjecture has no
coloured Jones polynomial that vanishes, in colour `N`, at a primitive root of unity of order `N`:
a zero at `x` would be one at `-1 / (x + k)` for all large `k`, which is conjugate to the value at
`-1 / N`, `N` the numerator of `x + k`. -/
theorem IsZagierModular.jonesValue_ne_zero (h : IsZagierModular K oU (jonesValue K)) (x : ℚ) :
    jonesValue K x ≠ 0 := by
  intro hx
  obtain ⟨c, φ, -, hφ, hγ, -, hS⟩ := h
  -- the values at `-1 / N` are not zero for large `N`
  have hne : ∀ᶠ N : ℕ in atTop, jonesValue K (-(1 : ℚ) / N) ≠ 0 := by
    obtain ⟨E, hE, hJ⟩ := hS 1
    have hlim : Tendsto (fun N : ℕ => (2 * π * Complex.I / N : ℂ) ^ 1) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul (2 * π * Complex.I)
    have hE0 := (hE.trans_tendsto hlim).const_add (φ 0 0)
    rw [add_zero] at hE0
    filter_upwards [hJ, hE0.eventually_ne (hφ 0), eventually_gt_atTop 0] with N hN h0 hpos
    rw [hN]
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) (by simpa using h0)
    exact (Complex.cpow_ne_zero_iff).2
      (.inl (div_ne_zero (Nat.cast_ne_zero.2 hpos.ne') Complex.I_ne_zero))
  -- the values at `-1 / (x + k)` are zero for large `k`
  obtain ⟨E, -, hJ⟩ := hγ ModularGroup.S (by simp [ModularGroup.S]) 0 x.den x.den_pos
  have hT : Tendsto (fun k : ℕ => x + k) atTop (atTop ⊓ 𝓟 {y : ℚ | y.den ≤ x.den}) :=
    tendsto_inf.2 ⟨tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop,
      tendsto_principal.2 (.of_forall fun k => by simp [Rat.add_natCast_den])⟩
  have htop : Tendsto (fun k : ℕ => x + k) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun k : ℕ => (x + k).num.natAbs) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [htop.eventually_ge_atTop (b : ℚ)] with k hk
    have h0 : (0 : ℚ) ≤ x + k := (Nat.cast_nonneg b).trans hk
    have h1 : (b : ℚ) ≤ (x + k).num := by
      rw [← Rat.mul_den_eq_num]
      exact hk.trans (le_mul_of_one_le_right h0 (Nat.one_le_cast.2 (x + k).den_pos))
    have h2 : (b : ℤ) ≤ (x + k).num := by exact_mod_cast h1
    omega
  obtain ⟨k, hk, hk', hpos⟩ := ((hT.eventually hJ).and ((hnum.eventually hne).and
    (htop.eventually_gt_atTop 0))).exists
  refine hk' (jonesValue_eq_zero_of_den_eq (x := -1 / (x + k)) ?_ ?_)
  · have h0 : 0 < (x + k).num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hpos.ne')
    rw [neg_div, neg_div, Rat.den_neg_eq_den, Rat.den_neg_eq_den, one_div, one_div,
      Rat.den_inv_of_ne_zero hpos.ne', Rat.inv_natCast_den_of_pos h0]
  · have hx' : jonesValue K (x + k) = 0 := by
      rw [← hx]
      exact_mod_cast jonesValue_add_intCast (K := K) x k
    simpa [ModularGroup.S, hx'] using hk

end VolumeConjecture.ModularityAux

end
