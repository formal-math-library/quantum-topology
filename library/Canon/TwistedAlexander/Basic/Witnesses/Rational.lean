/-
Twisted Alexander polynomials of a space with rational coefficients.
-/
import Canon.TwistedAlexander.Basic
import Canon.TwistedAlexander.Basic.Witnesses.SphereBundle
import Canon.Lemmas.TwistedAlexander.TwistedRational
import Canon.Algebra.LaurentBreadth.Sanity

/-!
# Rational coefficients

Friedl and Vidussi read off the degree of a twisted Alexander polynomial from homology with
rational coefficients (Lemma 2.9): a non-zero twisted Alexander polynomial `Δ` of `N` for the
representation on `ℤ[π/π̃]` has degree `dim_ℚ H_i(N; ℚ[π/π̃][t^{±1}])`.  This file proves this
for the twisted Alexander polynomials of a pointed space `(N, x₀)` in every degree `i`, not only
in the degrees `0` and `1` in which the twisted homology of a space is that of its fundamental
group.

Let `ρ` be a representation of `π₁(N, x₀)` on an abelian group `V` and `ρ'` a representation on
a rational vector space `V'` that is the rationalisation of `V`: an additive map `f : V → V'`
commutes with the actions, every element of `V'` is a rational multiple of a value of `f`, and
the kernel of `f` is torsion.  If `Δ` is a non-zero twisted Alexander polynomial of
`(N, φ, ρ)` of degree `i`, then

* the image of `Δ` in `ℚ[t^{±1}]` is a twisted Alexander polynomial of `(N, φ, ρ')`,
* the twisted Alexander module of `(N, φ, ρ')` is a torsion module over `ℚ[t^{±1}]`, and
* it is a rational vector space of finite dimension, and the dimension is the breadth of `Δ`

(`TwistedAlexanderB.isModuleOrder_rat`).  The permutation modules
`ℤ[X] → ℚ[X]` of a set `X` with an action of `π₁(N, x₀)` and the trivial modules `ℤ → ℚ` are
instances.

For `S¹ × S^m`, `m ≥ 2`, a generator `z` of the fundamental group and `d = φ(z) ≠ 0`, the
twisted Alexander polynomial `t^d - 1` of degree `m` gives
`dim_ℚ H_m(S¹ × S^m; ℚ[t^{±1}]) = |d|`, in a degree in which the homology of the fundamental
group vanishes (`TwistedAlexanderB.finrank_module_circle_prod_sphere_rat`).
-/

namespace TwistedAlexanderB

open scoped LaurentPolynomial ModuleCat

open LaurentPolynomial

variable {N : Type} [TopologicalSpace N] {x₀ : N} (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
  (i : ℕ)

section General

variable {V V' : Type} [AddCommGroup V] [Module ℤ V] [AddCommGroup V'] [Module ℚ V']
  (ρ : Representation ℤ (FundamentalGroup N x₀) V)
  (ρ' : Representation ℚ (FundamentalGroup N x₀) V') (f : V →+ V')

/-- **Torsion with integral and with rational coefficients**, in every degree.  Let `(V', ρ')`
be the rationalisation of `(V, ρ)`: an additive map `f : V → V'` commutes with the actions,
every element of `V'` is a rational multiple of a value of `f`, and the kernel of `f` is
torsion.  The twisted Alexander module of `(N, φ, ρ)` is a torsion module over `ℤ[t^{±1}]` if
and only if that of `(N, φ, ρ')` is a torsion module over `ℚ[t^{±1}]`. -/
theorem isTorsion_module_int_iff_isTorsion_module_rat
    (hf : ∀ (g : FundamentalGroup N x₀) (v : V), f (ρ g v) = ρ' g (f v))
    (hs : ∀ b : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : V, (n : ℚ) • b = f a)
    (hk : ∀ a : V, f a = 0 → IsOfFinAddOrder a) :
    Module.IsTorsion ℤ[T;T⁻¹] (TwistedAlexanderB.module φ ρ i) ↔
      Module.IsTorsion ℚ[T;T⁻¹] (TwistedAlexanderB.module φ ρ' i) := by
  obtain ⟨j, hjs, hjk⟩ := exists_semilinearMap_module_space φ ρ ρ' f hf hs hk i
  exact LaurentPolynomial.isTorsion_iff_of_semilinearMap j hjs hjk

/-- **Rational coefficients** (Friedl–Vidussi, Lemma 2.9), in every degree.  Let `(V', ρ')` be
the rationalisation of `(V, ρ)`: an additive map `f : V → V'` commutes with the actions, every
element of `V'` is a rational multiple of a value of `f`, and the kernel of `f` is torsion.  If
a twisted Alexander polynomial `Δ` of `(N, φ, ρ)` is non-zero, then its image in `ℚ[t^{±1}]` is
a twisted Alexander polynomial of `(N, φ, ρ')`, the twisted Alexander module of `(N, φ, ρ')` is a
torsion module over `ℚ[t^{±1}]` and a rational vector space of finite dimension, and this dimension
is the degree of `Δ`, that is, its breadth. -/
theorem isModuleOrder_rat
    (hf : ∀ (g : FundamentalGroup N x₀) (v : V), f (ρ g v) = ρ' g (f v))
    (hs : ∀ b : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : V, (n : ℚ) • b = f a)
    (hk : ∀ a : V, f a = 0 → IsOfFinAddOrder a) {Δ : ℤ[T;T⁻¹]}
    (h : IsModuleOrder φ ρ i Δ) (h0 : Δ ≠ 0) :
    IsModuleOrder φ ρ' i (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) ∧
      Module.IsTorsion ℚ[T;T⁻¹] (TwistedAlexanderB.module φ ρ' i) ∧
      Module.Finite ℚ (TwistedAlexanderB.module φ ρ' i) ∧
      Δ.breadth = (Module.finrank ℚ (TwistedAlexanderB.module φ ρ' i) : ℕ) := by
  obtain ⟨j, hjs, hjk⟩ := exists_semilinearMap_module_space φ ρ ρ' f hf hs hk i
  obtain ⟨hfin, p, hp0, hdeg, hassoc⟩ :=
    LaurentPolynomial.exists_natDegree_eq_finrank_of_semilinearMap j hjs hjk h h0
  obtain ⟨a, ha, hann⟩ := Module.IsOrderB.exists_ne_zero_forall_smul_eq_zero h h0
  refine ⟨LaurentPolynomial.isOrder_mapRingHom_of_semilinearMap j hjs hjk h h0,
    (LaurentPolynomial.isTorsion_iff_of_semilinearMap j hjs hjk).mp
      fun x => ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, hann x⟩, hfin, ?_⟩
  rw [← LaurentPolynomial.breadth_mapRingHom_of_injective (Int.castRingHom ℚ) Int.cast_injective
    Δ, LaurentPolynomial.breadth_eq_of_associated hassoc,
    LaurentPolynomial.breadth_toLaurent_of_coeff_zero_ne_zero hp0, hdeg]

end General

section Permutation

variable (X : Type) [MulAction (FundamentalGroup N x₀) X]

/-- **Lemma 2.9 with coefficients `ℚ[π/π̃]`**, in every degree.  Let `X` be a set with an action
of `π = π₁(N, x₀)`, for instance `π/π̃` for a subgroup `π̃`.  If a twisted Alexander polynomial
`Δ` of `N` for the representation on `ℤ[X]` is non-zero, then its image is a twisted Alexander
polynomial for the representation on `ℚ[X]`, the module `H_i(N; ℚ[X][t^{±1}])`, which is
`TwistedAlexanderB.module φ` of that representation, is a torsion module over `ℚ[t^{±1}]`,
and its dimension over `ℚ` is the degree of `Δ`. -/
theorem isModuleOrder_ofMulAction_rat {Δ : ℤ[T;T⁻¹]}
    (h : IsModuleOrder φ (Representation.ofMulAction ℤ _ X) i Δ) (h0 : Δ ≠ 0) :
    IsModuleOrder φ (Representation.ofMulAction ℚ _ X) i
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) ∧
      Module.IsTorsion ℚ[T;T⁻¹]
        (TwistedAlexanderB.module φ (Representation.ofMulAction ℚ _ X) i) ∧
      Δ.breadth =
        (Module.finrank ℚ (TwistedAlexanderB.module φ (Representation.ofMulAction ℚ _ X) i) :
          ℕ) := by
  obtain ⟨j, hjs, hjk⟩ := exists_semilinearMap_module_space_ofMulAction φ X i
  obtain ⟨hfin, p, hp0, hdeg, hassoc⟩ :=
    LaurentPolynomial.exists_natDegree_eq_finrank_of_semilinearMap j hjs hjk h h0
  obtain ⟨a, ha, hann⟩ := Module.IsOrderB.exists_ne_zero_forall_smul_eq_zero h h0
  refine ⟨LaurentPolynomial.isOrder_mapRingHom_of_semilinearMap j hjs hjk h h0,
    (LaurentPolynomial.isTorsion_iff_of_semilinearMap j hjs hjk).mp
      fun x => ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, hann x⟩, ?_⟩
  rw [← LaurentPolynomial.breadth_mapRingHom_of_injective (Int.castRingHom ℚ) Int.cast_injective
    Δ, LaurentPolynomial.breadth_eq_of_associated hassoc,
    LaurentPolynomial.breadth_toLaurent_of_coeff_zero_ne_zero hp0, hdeg]

/-- **Lemma 2.9, torsion with integral and with rational coefficients**, in every degree.  For a
set `X` with an action of `π = π₁(N, x₀)`, for instance `π/π̃`, the module
`H_i(N; ℤ[X][t^{±1}])` is a torsion module over `ℤ[t^{±1}]` if and only if
`H_i(N; ℚ[X][t^{±1}])` is a torsion module over `ℚ[t^{±1}]`. -/
theorem isTorsion_module_ofMulAction_int_iff_rat :
    Module.IsTorsion ℤ[T;T⁻¹]
        (TwistedAlexanderB.module φ (Representation.ofMulAction ℤ _ X) i) ↔
      Module.IsTorsion ℚ[T;T⁻¹]
        (TwistedAlexanderB.module φ (Representation.ofMulAction ℚ _ X) i) := by
  obtain ⟨j, hjs, hjk⟩ := exists_semilinearMap_module_space_ofMulAction φ X i
  exact LaurentPolynomial.isTorsion_iff_of_semilinearMap j hjs hjk

end Permutation

section Trivial

/-- **Untwisted polynomials with rational coefficients**, in every degree.  If a twisted
Alexander polynomial `Δ` of `N` for the trivial representation on `ℤ` is non-zero, then its
image is a twisted Alexander polynomial for the trivial representation on `ℚ`, the module
`H_i(N; ℚ[t^{±1}])`, which is `TwistedAlexanderB.module φ` of that representation, is a
torsion module over `ℚ[t^{±1}]`, and its dimension over `ℚ` is the degree of `Δ`. -/
theorem isModuleOrder_trivial_rat {Δ : ℤ[T;T⁻¹]}
    (h : IsModuleOrder φ (Representation.trivial ℤ _ ℤ) i Δ) (h0 : Δ ≠ 0) :
    IsModuleOrder φ (Representation.trivial ℚ _ ℚ) i
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) ∧
      Module.IsTorsion ℚ[T;T⁻¹]
        (TwistedAlexanderB.module φ (Representation.trivial ℚ _ ℚ) i) ∧
      Δ.breadth =
        (Module.finrank ℚ (TwistedAlexanderB.module φ (Representation.trivial ℚ _ ℚ) i) :
          ℕ) := by
  obtain ⟨h1, h2, -, h3⟩ := isModuleOrder_rat φ i (Representation.trivial ℤ _ ℤ)
    (Representation.trivial ℚ _ ℚ) (Int.castAddHom ℚ) (fun _ _ => rfl)
    (fun q => ⟨q.den, Int.natCast_ne_zero.mpr q.den_ne_zero, q.num, by
      rw [smul_eq_mul, Int.coe_castAddHom, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]⟩)
    (fun a ha => by
      rw [Int.cast_eq_zero.mp ha]
      exact IsOfFinAddOrder.zero) h h0
  exact ⟨h1, h2, h3⟩

end Trivial

section SphereBundle

/-- For `d ≠ 0` the polynomial `t^d - 1` has breadth `|d|`. -/
theorem breadth_T_sub_one {d : ℤ} (hd : d ≠ 0) :
    (T d - 1 : ℤ[T;T⁻¹]).breadth = (d.natAbs : WithBot ℕ) := by
  have hc : ∀ k : ℤ,
      (T d - 1 : ℤ[T;T⁻¹]).coeff k = if k = d then 1 else if k = 0 then -1 else 0 := by
    intro k
    rw [← T_zero]
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply]
    split_ifs <;> omega
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · rw [LaurentPolynomial.breadth_eq_of_coeff (f := (T d - 1 : ℤ[T;T⁻¹])) (r := d) (s := 0)
      (by rw [hc]; simp) (by rw [hc]; simp [hd.symm])
      (fun k hk => by rw [hc] at hk; split_ifs at hk <;> omega)]
    congr 1
    omega
  · rw [LaurentPolynomial.breadth_eq_of_coeff (f := (T d - 1 : ℤ[T;T⁻¹])) (r := 0) (s := d)
      (by rw [hc]; simp [hd.symm]) (by rw [hc]; simp)
      (fun k hk => by rw [hc] at hk; split_ifs at hk <;> omega)]
    congr 1
    omega

variable {m : ℕ} {x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
  (φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀ →*
    Multiplicative ℤ)
  {z : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀}

/-- **The rational twisted homology of `S¹ × S^m` in degree `m`.**  For `m ≥ 2`, a generator
`z` of the fundamental group and a homomorphism `φ` with `d = φ(z) ≠ 0`, the module
`H_m(S¹ × S^m; ℚ[t^{±1}])`, which is `TwistedAlexanderB.module φ` of the trivial
representation, is a torsion module over `ℚ[t^{±1}]` and its dimension over `ℚ` is `|d|`, the degree of the twisted Alexander polynomial `t^d - 1` of degree `m`.  The homology of
the fundamental group vanishes in this degree. -/
theorem finrank_module_circle_prod_sphere_rat (hm : 2 ≤ m)
    (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1) :
    Module.IsTorsion ℚ[T;T⁻¹]
        (TwistedAlexanderB.module φ (Representation.trivial ℚ _ ℚ) m) ∧
      Module.finrank ℚ (TwistedAlexanderB.module φ (Representation.trivial ℚ _ ℚ) m) =
        (φ z).toAdd.natAbs := by
  have hd' : (φ z).toAdd ≠ 0 := fun h0 => hd (by rw [← ofAdd_toAdd (φ z), h0, ofAdd_zero])
  have h0 : (T (φ z).toAdd - 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h =>
    hd' (T_injective (R := ℤ) ((sub_eq_zero.1 h).trans T_zero.symm))
  obtain ⟨-, h2, h3⟩ := isModuleOrder_trivial_rat φ m
    (isModuleOrder_circle_prod_sphere (R := ℤ) φ hm hz hd) h0
  rw [breadth_T_sub_one hd'] at h3
  exact ⟨h2, (Nat.cast_injective (R := WithBot ℕ) h3).symm⟩

end SphereBundle

end TwistedAlexanderB
