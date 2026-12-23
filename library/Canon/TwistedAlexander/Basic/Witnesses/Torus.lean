/-
Twisted Alexander polynomials of the torus and of the 3-torus.
-/
import Canon.TwistedAlexander.Basic.Witnesses.Group
import Canon.Lemmas.TwistedAlexander.Coefficients
import Canon.Lemmas.TwistedAlexander.TorusSpace
import Canon.Lemmas.TwistedAlexander.InvertClass
import Canon.Algebra.LaurentBreadth.Sanity

/-!
# Twisted Alexander polynomials of the torus and of the 3-torus

The torus `T² = S¹ × S¹` and the 3-torus `T³ = S¹ × S¹ × S¹` are covered by the plane and by
the 3-space.  Their twisted Alexander polynomials are therefore those of their fundamental
groups `ℤ²` and `ℤ³`, in every degree and for every representation
(`TwistedAlexanderB.isOrderB_module_torus_iff`,
`TwistedAlexanderB.isOrderB_module_torusThree_iff`,
`TwistedAlexanderB.isModuleOrder_torusThree_iff_isGroupPolynomial`).

The 3-torus is a closed 3-manifold that fibres over the circle.  Let `φ` be `d ≠ 0` times the
winding number of the first coordinate (`TwistedAlexanderB.torusThreeClass d`), a class of
divisibility `|d|`.  For the trivial representation over a domain its twisted Alexander
polynomials are

* `t^d - 1` in degree zero,
* `(t^d - 1)²` in degree one, and not `t^d - 1`,
* `t^d - 1` in degree two, and not `1`,
* the units in the degrees above two.

For the homomorphism `α` onto `ℤ/n` that reduces the winding number of the first coordinate
modulo `n` (`TwistedAlexanderB.torusThreeReduction n`) and the regular representation of `ℤ/n`
composed with `α`, they are the polynomials of the class `n d` for the trivial representation:
`t^{n d} - 1`, `(t^{n d} - 1)²`, `t^{n d} - 1` and the units.  The restriction of `φ` to the
kernel of `α` has divisibility `n |d|`; so for `d ≥ 1` the polynomial of degree one is monic of
breadth twice that divisibility, in degree zero the polynomial is `1 - t^{div}` up to a unit, and
so it is in degree two.

The torus has, for the class `d ≠ 0` times the winding number of the first coordinate
(`TwistedAlexanderB.torusClass d`) and the trivial representation over a domain, the twisted
Alexander polynomials `t^d - 1` in the degrees zero and one and the units above.  For the
reduction of the first winding number modulo `n` the polynomial of degree one of the first
winding number is `t^n - 1`, which for `n = 2` is not the square of the untwisted one.
-/

namespace TwistedAlexanderB

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

/-! ### The untwisted case -/

section Untwisted

variable {N : Type} [TopologicalSpace N] {x₀ : N} {R : Type} [CommRing R]

/-- **The untwisted case.**  For the trivial representation on `R`, the orders of the homology
of `N` with coefficients in `coefficientRep φ` of the trivial representation are the orders of
the homology of the chains of the universal cover tensored over the fundamental group with
`R[t^{±1}]`, on which the element `g` of Mathlib's group acts as multiplication by
`t^{φ(g)}`. -/
theorem isOrderB_module_trivial_iff
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (i : ℕ) (Δ : R[T;T⁻¹]) :
    Module.IsOrderB R[T;T⁻¹]
        (TwistedAlexanderB.module φ (Representation.trivial R (FundamentalGroup N x₀) R) i) Δ ↔
      Module.IsOrderB R[T;T⁻¹]
        (((AlgebraicTopology.universalCoverChains R[T;T⁻¹] N x₀).coinvariantsTensorObj
          (Rep.of (weightRep (R := R) φ))).homology i) Δ := by
  have e : (coefficientRep φ (Representation.trivial R (FundamentalGroup N x₀) R)).Equiv
      (weightRep (R := R) φ) :=
    Representation.Equiv.mk (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹])
      (fun g => LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [coefficientRep_trivial_apply, map_smul, weightRep_apply, smul_eq_mul])
  have e2 := e.coinvariantsTensorHomologyEquiv
    (AlgebraicTopology.universalCoverChains R[T;T⁻¹] N x₀) i
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e2 h,
    fun h => Module.IsOrderB.map_linearEquiv e2.symm h⟩

end Untwisted

/-! ### Space and group -/

section Aspherical

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- **The torus is aspherical.**  The homology of the torus with coefficients in
`coefficientRep φ ρ` has the orders of the homology of its fundamental group, in every degree
and for every `φ` and every representation: the torus is covered by the plane. -/
theorem isOrderB_module_torus_iff_isGroupPolynomial
    (φ : FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup (Circle × Circle) (1, 1)) V) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    Module.IsOrderB R[T;T⁻¹] (TwistedAlexanderB.module φ ρ i) Δ ↔
      IsGroupPolynomial φ ρ i Δ := by
  have e := (AlgebraicTopology.torusGroupHomologyIso R[T;T⁻¹]
    (Rep.of (coefficientRep φ ρ)) i).toLinearEquiv
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e.symm h,
    fun h => Module.IsOrderB.map_linearEquiv e h⟩

/-- **The torus and the group `ℤ²`.**  Let `φ : ℤ² → ℤ` be a homomorphism and `ρ` a
representation of `ℤ²`.  For their composites with the isomorphism of the fundamental group of
the torus onto `ℤ²` given by the two winding numbers, the homology of the torus has the orders
of the homology of `(ℤ², φ, ρ)`, in every degree. -/
theorem isOrderB_module_torus_iff
    (φ : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ)
    (ρ : Representation R (Multiplicative ℤ × Multiplicative ℤ) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    Module.IsOrderB R[T;T⁻¹]
        (TwistedAlexanderB.module (φ.comp (FundamentalGroup.torusEquiv 1 1).toMonoidHom)
          (ρ.comp (FundamentalGroup.torusEquiv 1 1).toMonoidHom) i) Δ ↔
      IsGroupPolynomial φ ρ i Δ :=
  (isOrderB_module_torus_iff_isGroupPolynomial _ _ i Δ).trans
    (isGroupPolynomial_congr _ (FundamentalGroup.torusEquiv 1 1) (LinearEquiv.refl R V) φ ρ
      (fun _ _ => rfl) i Δ)

/-- **The 3-torus is aspherical.**  The homology of the 3-torus with coefficients in
`coefficientRep φ ρ` has the orders of the homology of its fundamental group, in every degree
and for every `φ` and every representation: the 3-torus is covered by the 3-space. -/
theorem isOrderB_module_torusThree_iff_isGroupPolynomial
    (φ : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup (Circle × Circle × Circle) (1, 1, 1)) V) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    Module.IsOrderB R[T;T⁻¹] (TwistedAlexanderB.module φ ρ i) Δ ↔
      IsGroupPolynomial φ ρ i Δ := by
  have e := (AlgebraicTopology.torusThreeGroupHomologyIso R[T;T⁻¹]
    (Rep.of (coefficientRep φ ρ)) i).toLinearEquiv
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e.symm h,
    fun h => Module.IsOrderB.map_linearEquiv e h⟩

/-- **The 3-torus is aspherical.**  The twisted Alexander polynomials of the 3-torus are those
of its fundamental group, in every degree and for every `φ` and every
representation: the 3-torus is covered by the 3-space. -/
theorem isModuleOrder_torusThree_iff_isGroupPolynomial
    (φ : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup (Circle × Circle × Circle) (1, 1, 1)) V) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    IsModuleOrder φ ρ i Δ ↔ IsGroupPolynomial φ ρ i Δ :=
  isOrderB_module_torusThree_iff_isGroupPolynomial φ ρ i Δ

/-- **The 3-torus and the group `ℤ³`.**  Let `φ : ℤ³ → ℤ` be a homomorphism and `ρ` a
representation of `ℤ³`.  For their composites with the isomorphism of the fundamental group of
the 3-torus onto `ℤ³` given by the three winding numbers, the homology of the 3-torus has the
orders of the homology of `(ℤ³, φ, ρ)`, in every degree. -/
theorem isOrderB_module_torusThree_iff
    (φ : Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ)
    (ρ : Representation R (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) V) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    Module.IsOrderB R[T;T⁻¹]
        (TwistedAlexanderB.module (φ.comp (FundamentalGroup.torusThreeEquiv 1 1 1).toMonoidHom)
          (ρ.comp (FundamentalGroup.torusThreeEquiv 1 1 1).toMonoidHom) i) Δ ↔
      IsGroupPolynomial φ ρ i Δ :=
  (isOrderB_module_torusThree_iff_isGroupPolynomial _ _ i Δ).trans
    (isGroupPolynomial_congr _ (FundamentalGroup.torusThreeEquiv 1 1 1) (LinearEquiv.refl R V)
      φ ρ (fun _ _ => rfl) i Δ)

end Aspherical

/-! ### The polynomials `t^d - 1` and `(t^d - 1)²` -/

section Polynomials

/-- The polynomials `1 - t^d` and `t^d - 1` differ by the unit `-1`. -/
theorem associated_one_sub_T {R : Type} [CommRing R] (d : ℤ) :
    Associated (1 - T d : R[T;T⁻¹]) (T d - 1) :=
  ⟨-1, by rw [Units.val_neg, Units.val_one]; ring⟩

/-- The polynomial `t^d - 1` is not a unit: it vanishes at `t = 1`. -/
theorem not_isUnit_T_sub_one {R : Type} [CommRing R] [Nontrivial R] (d : ℤ) :
    ¬ IsUnit (T d - 1 : R[T;T⁻¹]) := by
  intro hu
  have h0 := hu.map (LaurentPolynomial.eval₂ (RingHom.id R) (1 : Rˣ))
  rw [map_sub, LaurentPolynomial.eval₂_T, map_one] at h0
  simp at h0

/-- Over a domain and for `d ≠ 0`, the polynomial `t^d - 1` is not zero. -/
theorem T_sub_one_ne_zero {R : Type} [CommRing R] [Nontrivial R] {d : ℤ} (hd : d ≠ 0) :
    (T d - 1 : R[T;T⁻¹]) ≠ 0 := fun h =>
  hd (T_injective (R := R) ((sub_eq_zero.1 h).trans T_zero.symm))

/-- Over a domain and for `d ≠ 0`, the polynomial `t^d - 1` is not a unit multiple of its
square. -/
theorem not_associated_T_sub_one_sq {R : Type} [CommRing R] [IsDomain R] {d : ℤ} (hd : d ≠ 0) :
    ¬ Associated (T d - 1 : R[T;T⁻¹]) ((T d - 1) ^ 2) := by
  intro h
  obtain ⟨c, hc⟩ := h.symm.dvd
  have h1 : (T d - 1 : R[T;T⁻¹]) * 1 = (T d - 1) * ((T d - 1) * c) := by
    rw [mul_one, ← mul_assoc, ← sq]
    exact hc
  exact not_isUnit_T_sub_one d
    (IsUnit.of_mul_eq_one c (mul_left_cancel₀ (T_sub_one_ne_zero hd) h1).symm)

/-- The coefficients of `(t^m - 1)²`, for `m ≥ 1`. -/
theorem coeff_T_natCast_sub_one_sq (m : ℕ) [NeZero m] (k : ℤ) :
    (((T (m : ℤ) - 1) ^ 2 : ℤ[T;T⁻¹])).coeff k =
      if k = 2 * m then 1 else if k = m then -2 else if k = 0 then 1 else 0 := by
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
  have h : ((T (m : ℤ) - 1) ^ 2 : ℤ[T;T⁻¹]) = T (2 * (m : ℤ)) - T m - T m + T 0 := by
    rw [T_zero, two_mul, T_add]
    ring
  rw [h]
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
    Finsupp.add_apply, T_apply]
  split_ifs <;> omega

/-- For `m ≥ 1` the polynomial `(t^m - 1)²` is monic. -/
theorem isMonic_T_natCast_sub_one_sq (m : ℕ) [NeZero m] :
    ((T (m : ℤ) - 1) ^ 2 : ℤ[T;T⁻¹]).IsMonic := by
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
  rw [LaurentPolynomial.isMonic_iff_of_coeff (s := 2 * (m : ℤ))
    (by rw [coeff_T_natCast_sub_one_sq]; simp)
    (fun k hk => by rw [coeff_T_natCast_sub_one_sq] at hk; split_ifs at hk <;> omega)]
  rw [coeff_T_natCast_sub_one_sq]
  simp

/-- For `m ≥ 1` the polynomial `(t^m - 1)²` has breadth `2 m`. -/
theorem breadth_T_natCast_sub_one_sq (m : ℕ) [NeZero m] :
    ((T (m : ℤ) - 1) ^ 2 : ℤ[T;T⁻¹]).breadth = ((2 * m : ℕ) : WithBot ℕ) := by
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
  have h := LaurentPolynomial.breadth_eq_of_coeff (f := ((T (m : ℤ) - 1) ^ 2 : ℤ[T;T⁻¹]))
    (r := 0) (s := 2 * (m : ℤ)) (by rw [coeff_T_natCast_sub_one_sq]; simp [hm.symm])
    (by rw [coeff_T_natCast_sub_one_sq]; simp)
    (fun k hk => by rw [coeff_T_natCast_sub_one_sq] at hk; split_ifs at hk <;> omega)
  rw [h, sub_zero]
  rfl

end Polynomials

/-! ### The 3-torus, untwisted -/

section TorusThree

variable {R : Type} [CommRing R] [IsDomain R] {d : ℤ}

/-- **Degree zero for the 3-torus.**  For the class `φ` that is `d ≠ 0` times the winding
number of the first coordinate, of divisibility `|d|`, and the trivial representation over a
domain, the polynomial `t^d - 1`, which is `1 - t^{div φ}` up to a unit, is a twisted Alexander
polynomial of degree zero of the 3-torus (Friedl–Vidussi, Lemma 2.8 (1)). -/
theorem isModuleOrder_torusThree_zero (hd : d ≠ 0) :
    IsModuleOrder (torusThreeClass d) (Representation.trivial R _ R) 0
      (T d - 1) :=
  (isOrderB_module_trivial_iff _ 0 _).2
    (Module.IsOrderB.of_associated (isOrder_torusThreeModule_zero R hd) (associated_one_sub_T d))

/-- **Degree one for the 3-torus.**  For the class `φ` that is `d ≠ 0` times the winding number
of the first coordinate and the trivial representation over a domain, the polynomial
`(t^d - 1)²` is a twisted Alexander polynomial of degree one of the 3-torus: the twisted
Alexander module of degree one is the sum of two copies of `R[t^{±1}] / (t^d - 1)`. -/
theorem isModuleOrder_torusThree_one (hd : d ≠ 0) :
    IsModuleOrder (torusThreeClass d) (Representation.trivial R _ R) 1
      ((T d - 1) ^ 2) :=
  (isOrderB_module_trivial_iff _ 1 _).2
    (Module.IsOrderB.of_associated (isOrder_torusThreeModule_one R hd)
      ⟨1, by rw [Units.val_one]; ring⟩)

/-- **Degree two for the 3-torus.**  The 3-torus is a closed 3-manifold, so `b₃ = 1`.  For the
class `φ` that is `d ≠ 0` times the winding number of the first coordinate and the trivial
representation over a domain, the polynomial `t^d - 1`, which is `(1 - t^{div φ})^{b₃}` up to a
unit, is a twisted Alexander polynomial of degree two of the 3-torus (Friedl–Vidussi,
Lemma 2.8 (2)). -/
theorem isModuleOrder_torusThree_two (hd : d ≠ 0) :
    IsModuleOrder (torusThreeClass d) (Representation.trivial R _ R) 2
      (T d - 1) :=
  (isOrderB_module_trivial_iff _ 2 _).2
    (Module.IsOrderB.of_associated (isOrder_torusThreeModule_two R hd) (associated_one_sub_T d))

/-- **Degrees above two for the 3-torus.**  For the class `φ` that is `d ≠ 0` times the winding
number of the first coordinate and the trivial representation over a domain, the twisted
Alexander polynomials of the 3-torus in the degrees `i ≥ 3` are the units (Friedl–Vidussi,
Lemma 2.8 (3)). -/
theorem isModuleOrder_torusThree_iff_isUnit (hd : d ≠ 0) {i : ℕ} (hi : 2 < i)
    (Δ : R[T;T⁻¹]) :
    IsModuleOrder (torusThreeClass d) (Representation.trivial R _ R) i Δ ↔
      IsUnit Δ :=
  (isOrderB_module_trivial_iff _ i _).trans (isOrder_torusThreeModule_iff_isUnit R hd hi _)

/-- The twisted Alexander polynomials of degree zero of the 3-torus, for the class `d ≠ 0`
times the winding number of the first coordinate and the trivial representation over a domain,
are the unit multiples of `t^d - 1`. -/
theorem isModuleOrder_torusThree_zero_iff (hd : d ≠ 0) (Δ : R[T;T⁻¹]) :
    IsModuleOrder (torusThreeClass d) (Representation.trivial R _ R) 0 Δ ↔
      Associated Δ (T d - 1) :=
  ⟨fun h => Module.IsOrderB.associated h (isModuleOrder_torusThree_zero hd),
    fun h => Module.IsOrderB.of_associated (isModuleOrder_torusThree_zero hd)
      h.symm⟩

/-- The twisted Alexander polynomials of degree one of the 3-torus, for the class `d ≠ 0` times
the winding number of the first coordinate and the trivial representation over a domain, are
the unit multiples of `(t^d - 1)²`. -/
theorem isModuleOrder_torusThree_one_iff (hd : d ≠ 0) (Δ : R[T;T⁻¹]) :
    IsModuleOrder (torusThreeClass d) (Representation.trivial R _ R) 1 Δ ↔
      Associated Δ ((T d - 1) ^ 2) :=
  ⟨fun h => Module.IsOrderB.associated h (isModuleOrder_torusThree_one hd),
    fun h => Module.IsOrderB.of_associated (isModuleOrder_torusThree_one hd)
      h.symm⟩

/-- The twisted Alexander polynomials of degree two of the 3-torus, for the class `d ≠ 0` times
the winding number of the first coordinate and the trivial representation over a domain, are
the unit multiples of `t^d - 1`. -/
theorem isModuleOrder_torusThree_two_iff (hd : d ≠ 0) (Δ : R[T;T⁻¹]) :
    IsModuleOrder (torusThreeClass d) (Representation.trivial R _ R) 2 Δ ↔
      Associated Δ (T d - 1) :=
  ⟨fun h => Module.IsOrderB.associated h (isModuleOrder_torusThree_two hd),
    fun h => Module.IsOrderB.of_associated (isModuleOrder_torusThree_two hd)
      h.symm⟩

/-- **The degree matters.**  The polynomial `t^d - 1`, which is a twisted Alexander polynomial
of the 3-torus in the degrees zero and two, is not one in degree one. -/
theorem not_isModuleOrder_torusThree_one (hd : d ≠ 0) :
    ¬ IsModuleOrder (torusThreeClass d) (Representation.trivial R _ R) 1
      (T d - 1) := by
  rw [isModuleOrder_torusThree_one_iff hd]
  exact not_associated_T_sub_one_sq hd

/-- The constant `1` is not a twisted Alexander polynomial of degree two of the 3-torus for the
class `d ≠ 0` times the winding number of the first coordinate: the second twisted Alexander
module of a closed 3-manifold need not vanish. -/
theorem not_isModuleOrder_torusThree_two_one (hd : d ≠ 0) :
    ¬ IsModuleOrder (torusThreeClass d) (Representation.trivial R _ R) 2 1 := by
  rw [isModuleOrder_torusThree_two_iff hd]
  exact fun h => not_isUnit_T_sub_one d (h.isUnit_iff.1 isUnit_one)

/-- The class `d` times the winding number of the first coordinate of the 3-torus has
divisibility `|d|`. -/
theorem divisibility_torusThreeClass (d : ℤ) :
    (torusThreeClass d).divisibility = d.natAbs := by
  rw [torusThreeClass, MonoidHom.divisibility_comp_of_surjective _ _
      (FundamentalGroup.torusThreeEquiv 1 1 1).surjective,
    MonoidHom.divisibility_comp_of_surjective _ _ Prod.fst_surjective,
    MonoidHom.divisibility_zpowGroupHom]

/-- **The degree formula for the 3-torus.**  For `d ≥ 1` and the class `φ` that is `d` times
the winding number of the first coordinate, the 3-torus has, for the trivial representation on
`ℤ`, a monic twisted Alexander polynomial of degree one whose breadth is twice the divisibility
of `φ`.  This is the value `‖φ‖_T + (1 + b₃) div φ` of the degree formula of Friedl and
Vidussi for a fibred class, the Thurston norm of the 3-torus being zero and `b₃` being `1`. -/
theorem exists_isMonic_breadth_torusThree (d : ℕ) [NeZero d] :
    ∃ Δ : ℤ[T;T⁻¹],
      IsModuleOrder (torusThreeClass d) (Representation.trivial ℤ _ ℤ) 1 Δ ∧
        Δ.IsMonic ∧ Δ.breadth = ((2 * (torusThreeClass d).divisibility : ℕ) : WithBot ℕ) := by
  refine ⟨(T (d : ℤ) - 1) ^ 2,
    isModuleOrder_torusThree_one (Int.natCast_ne_zero.mpr (NeZero.ne d)),
    isMonic_T_natCast_sub_one_sq d, ?_⟩
  rw [breadth_T_natCast_sub_one_sq, divisibility_torusThreeClass, Int.natAbs_natCast]

end TorusThree

/-! ### The 3-torus, twisted -/

section TorusThreeTwisted

/-- The homomorphism of the fundamental group of the 3-torus onto `ℤ/n` that reduces the
winding number of the first coordinate modulo `n`. -/
noncomputable def torusThreeReduction (n : ℕ) :
    FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative (ZMod n) :=
  ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
    (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ))).comp
      (FundamentalGroup.torusThreeEquiv 1 1 1).toMonoidHom

/-- The homomorphism `torusThreeReduction n` sends a loop class to the winding number of its
first coordinate loop modulo `n`. -/
theorem torusThreeReduction_apply (n : ℕ)
    (g : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1)) :
    torusThreeReduction n g = Multiplicative.ofAdd
      (((Circle.fundamentalGroupEquiv 1
        (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g)).toAdd : ℤ) : ZMod n) :=
  rfl

/-- The homomorphism `torusThreeReduction n` is onto `ℤ/n`. -/
theorem torusThreeReduction_surjective (n : ℕ) :
    Function.Surjective (torusThreeReduction n) := by
  intro y
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
  refine ⟨(FundamentalGroup.torusThreeEquiv 1 1 1).symm (Multiplicative.ofAdd m, 1), ?_⟩
  change Multiplicative.ofAdd ((((FundamentalGroup.torusThreeEquiv 1 1 1)
    ((FundamentalGroup.torusThreeEquiv 1 1 1).symm (Multiplicative.ofAdd m, 1))).1.toAdd : ℤ) :
      ZMod n) = y
  rw [MulEquiv.apply_symm_apply, toAdd_ofAdd, hm, ofAdd_toAdd]

/-- **The 3-torus, twisted.**  For the class `φ` that is `d` times the winding number of the
first coordinate and the homomorphism `α` onto `ℤ/n` that reduces that winding number modulo
`n`, the twisted Alexander polynomials of the 3-torus for `R[ℤ/n]` are, in every degree, the
ones for the trivial representation and the class `n d` times the winding number of the first
coordinate: the covering of the 3-torus that belongs to the kernel of `α` is again a 3-torus,
and `φ` restricts to it as that class. -/
theorem isModuleOrder_torusThree_zmod_iff {R : Type} [CommRing R] (n : ℕ)
    [NeZero n] (d : ℤ) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder (torusThreeClass d)
        ((Representation.leftRegular R (Multiplicative (ZMod n))).comp (torusThreeReduction n))
        i Δ ↔
      IsModuleOrder (torusThreeClass ((n : ℤ) * d))
        (Representation.trivial R _ R) i Δ :=
  (isOrderB_module_torusThree_iff _
    ((Representation.leftRegular R (Multiplicative (ZMod n))).comp
      ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))) i _).trans
    ((isGroupPolynomial_int_cube_zmod_iff n d i _).trans
      (isOrderB_module_torusThree_iff _ (Representation.trivial R _ R) i _).symm)

/-- The restriction of the class `d` times the winding number of the first coordinate of the
3-torus to the kernel of the reduction of that winding number modulo `n` has divisibility
`n |d|`. -/
theorem divisibility_torusThreeClass_restrict_ker (n : ℕ) [NeZero n] (d : ℤ) :
    ((torusThreeClass d).comp (torusThreeReduction n).ker.subtype).divisibility =
      n * d.natAbs := by
  have hmem : ∀ g, g ∈ (torusThreeReduction n).ker ↔
      (n : ℤ) ∣ ((FundamentalGroup.torusThreeEquiv 1 1 1 g).1).toAdd := by
    intro g
    rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd ((((FundamentalGroup.torusThreeEquiv 1 1 1 g).1).toAdd : ℤ) :
      ZMod n) = 1 ↔ _
    rw [ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hval : ∀ g : (torusThreeReduction n).ker,
      intVal ((torusThreeClass d).comp (torusThreeReduction n).ker.subtype) g =
        d * ((FundamentalGroup.torusThreeEquiv 1 1 1 g.1).1).toAdd := by
    intro g
    change (((FundamentalGroup.torusThreeEquiv 1 1 1 g.1).1) ^ d).toAdd = _
    rw [toAdd_zpow, smul_eq_mul]
  rw [MonoidHom.divisibility_eq_iff]
  constructor
  · intro g
    rw [hval]
    obtain ⟨c, hc⟩ := (hmem g.1).1 g.2
    rw [hc, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact ⟨c.natAbs, by ring⟩
  · intro m hm
    have h := hm ⟨(FundamentalGroup.torusThreeEquiv 1 1 1).symm (Multiplicative.ofAdd (n : ℤ), 1),
      (hmem _).2 (by rw [MulEquiv.apply_symm_apply, toAdd_ofAdd])⟩
    rw [hval, MulEquiv.apply_symm_apply, toAdd_ofAdd, Int.natCast_dvd, Int.natAbs_mul,
      Int.natAbs_natCast, mul_comm] at h
    exact h

variable {R : Type} [CommRing R] [IsDomain R] (n : ℕ) [NeZero n] {d : ℤ}

/-- **Degree zero for the 3-torus, twisted.**  For the class `φ` that is `d ≠ 0` times the
winding number of the first coordinate and the reduction `α` of that winding number modulo `n`,
the polynomial `t^{n d} - 1` is a twisted Alexander polynomial of degree zero of the 3-torus
over every domain: it is `1 - t^{div}` up to a unit, where `div = n |d|` is the divisibility of
`φ` on the kernel of `α` (Friedl–Vidussi, Lemma 2.8 (1)). -/
theorem isModuleOrder_torusThree_zmod_zero (hd : d ≠ 0) :
    IsModuleOrder (torusThreeClass d)
      ((Representation.leftRegular R (Multiplicative (ZMod n))).comp (torusThreeReduction n)) 0
      (T (n * d) - 1) :=
  (isModuleOrder_torusThree_zmod_iff n d 0 _).2
    (isModuleOrder_torusThree_zero
      (mul_ne_zero (Int.natCast_ne_zero.2 (NeZero.ne n)) hd))

/-- **Degree one for the 3-torus, twisted.**  For the class `φ` that is `d ≠ 0` times the
winding number of the first coordinate and the reduction `α` of that winding number modulo `n`,
the polynomial `(t^{n d} - 1)²` is a twisted Alexander polynomial of degree one of the 3-torus
over every domain. -/
theorem isModuleOrder_torusThree_zmod_one (hd : d ≠ 0) :
    IsModuleOrder (torusThreeClass d)
      ((Representation.leftRegular R (Multiplicative (ZMod n))).comp (torusThreeReduction n)) 1
      ((T (n * d) - 1) ^ 2) :=
  (isModuleOrder_torusThree_zmod_iff n d 1 _).2
    (isModuleOrder_torusThree_one
      (mul_ne_zero (Int.natCast_ne_zero.2 (NeZero.ne n)) hd))

/-- **Degree two for the 3-torus, twisted.**  For the class `φ` that is `d ≠ 0` times the
winding number of the first coordinate and the reduction `α` of that winding number modulo `n`,
the polynomial `t^{n d} - 1` is a twisted Alexander polynomial of degree two of the 3-torus over
every domain: the divisibility of `φ` on the kernel of `α` is `n |d|`, and `b₃ = 1`
(Friedl–Vidussi, Lemma 2.8 (2)). -/
theorem isModuleOrder_torusThree_zmod_two (hd : d ≠ 0) :
    IsModuleOrder (torusThreeClass d)
      ((Representation.leftRegular R (Multiplicative (ZMod n))).comp (torusThreeReduction n)) 2
      (T (n * d) - 1) :=
  (isModuleOrder_torusThree_zmod_iff n d 2 _).2
    (isModuleOrder_torusThree_two
      (mul_ne_zero (Int.natCast_ne_zero.2 (NeZero.ne n)) hd))

/-- **Degrees above two for the 3-torus, twisted.**  For the class `φ` that is `d ≠ 0` times
the winding number of the first coordinate and the reduction `α` of that winding number modulo
`n`, the twisted Alexander polynomials of the 3-torus in the degrees `i ≥ 3` are the units, over
every domain (Friedl–Vidussi, Lemma 2.8 (3)). -/
theorem isModuleOrder_torusThree_zmod_iff_isUnit (hd : d ≠ 0) {i : ℕ}
    (hi : 2 < i) (Δ : R[T;T⁻¹]) :
    IsModuleOrder (torusThreeClass d)
      ((Representation.leftRegular R (Multiplicative (ZMod n))).comp (torusThreeReduction n)) i
      Δ ↔ IsUnit Δ :=
  (isModuleOrder_torusThree_zmod_iff n d i Δ).trans
    (isModuleOrder_torusThree_iff_isUnit
      (mul_ne_zero (Int.natCast_ne_zero.2 (NeZero.ne n)) hd) hi Δ)

/-- **The degree formula for the 3-torus, twisted.**  For `d ≥ 1`, the class `φ` that is `d`
times the winding number of the first coordinate and the reduction `α` of that winding number
modulo `n`, an epimorphism onto the finite group `ℤ/n`, the 3-torus has a monic twisted
Alexander polynomial of degree one whose breadth is twice the divisibility of the restriction
of `φ` to the kernel of `α`.  This is the value `|G| ‖φ‖_T + (1 + b₃) div φ_α` of the degree
formula of Friedl and Vidussi for a fibred class, the Thurston norm of the 3-torus being zero
and `b₃` being `1`. -/
theorem exists_isMonic_breadth_torusThree_zmod (d : ℕ) [NeZero d] :
    ∃ Δ : ℤ[T;T⁻¹],
      IsModuleOrder (torusThreeClass d)
        ((Representation.leftRegular ℤ (Multiplicative (ZMod n))).comp (torusThreeReduction n))
        1 Δ ∧ Δ.IsMonic ∧
      Δ.breadth = ((2 * ((torusThreeClass d).comp
        (torusThreeReduction n).ker.subtype).divisibility : ℕ) : WithBot ℕ) := by
  have h := isModuleOrder_torusThree_zmod_one (R := ℤ) n (d := (d : ℤ))
    (Int.natCast_ne_zero.mpr (NeZero.ne d))
  rw [← Nat.cast_mul] at h
  refine ⟨_, h, isMonic_T_natCast_sub_one_sq (n * d), ?_⟩
  rw [breadth_T_natCast_sub_one_sq, divisibility_torusThreeClass_restrict_ker,
    Int.natAbs_natCast]

/-- **The representation matters.**  For the first winding number of the 3-torus and its
reduction modulo `2`, the twisted Alexander polynomial of degree one is `(t² - 1)²`; the
polynomial `(t - 1)⁴` of two copies of the trivial representation is not one. -/
theorem not_isModuleOrder_torusThree_zmod_two :
    ¬ IsModuleOrder (torusThreeClass 1)
      ((Representation.leftRegular ℤ (Multiplicative (ZMod 2))).comp (torusThreeReduction 2)) 1
      ((T 1 - 1) ^ 4) := by
  intro h
  have h2 := Module.IsOrderB.associated h
    (isModuleOrder_torusThree_zmod_one (R := ℤ) 2 (d := 1) one_ne_zero)
  obtain ⟨c, hc⟩ := h2.symm.dvd
  have h3 := congrArg evalNegOne hc
  norm_num [evalNegOne_T_one, evalNegOne_T_two] at h3

end TorusThreeTwisted

/-! ### The torus -/

section TorusTwo

variable {R : Type} [CommRing R] [IsDomain R] {d : ℤ}

/-- **Degree zero for the torus.**  For the class `φ` that is `d ≠ 0` times the winding number
of the first coordinate and the trivial representation over a domain, the polynomial `t^d - 1`
is a twisted Alexander polynomial of degree zero of the torus. -/
theorem isModuleOrder_torus_zero (hd : d ≠ 0) :
    IsModuleOrder (torusClass d) (Representation.trivial R _ R) 0 (T d - 1) :=
  (isOrderB_module_trivial_iff _ 0 _).2
    (Module.IsOrderB.of_associated (isOrder_torusModule_zero R hd) (associated_one_sub_T d))

/-- **Degree one for the torus.**  For the class `φ` that is `d ≠ 0` times the winding number
of the first coordinate and the trivial representation over a domain, the polynomial `t^d - 1`
is a twisted Alexander polynomial of degree one of the torus. -/
theorem isModuleOrder_torus_one (hd : d ≠ 0) :
    IsModuleOrder (torusClass d) (Representation.trivial R _ R) 1 (T d - 1) :=
  (isOrderB_module_trivial_iff _ 1 _).2
    (Module.IsOrderB.of_associated (isOrder_torusModule_one R hd) (associated_one_sub_T d))

/-- **Degrees above one for the torus.**  For the class `φ` that is `d ≠ 0` times the winding
number of the first coordinate and the trivial representation over a domain, the twisted
Alexander polynomials of the torus in the degrees `i ≥ 2` are the units. -/
theorem isModuleOrder_torus_iff_isUnit (hd : d ≠ 0) {i : ℕ} (hi : 1 < i)
    (Δ : R[T;T⁻¹]) :
    IsModuleOrder (torusClass d) (Representation.trivial R _ R) i Δ ↔
      IsUnit Δ :=
  (isOrderB_module_trivial_iff _ i _).trans (isOrder_torusModule_iff_isUnit R hd hi _)

/-- The twisted Alexander polynomials of degree one of the torus, for the class `d ≠ 0` times
the winding number of the first coordinate and the trivial representation over a domain, are
the unit multiples of `t^d - 1`. -/
theorem isModuleOrder_torus_one_iff (hd : d ≠ 0) (Δ : R[T;T⁻¹]) :
    IsModuleOrder (torusClass d) (Representation.trivial R _ R) 1 Δ ↔
      Associated Δ (T d - 1) :=
  ⟨fun h => Module.IsOrderB.associated h (isModuleOrder_torus_one hd),
    fun h => Module.IsOrderB.of_associated (isModuleOrder_torus_one hd) h.symm⟩

/-- The constant `1` is not a twisted Alexander polynomial of degree one of the torus for the
class `d ≠ 0` times the winding number of the first coordinate. -/
theorem not_isModuleOrder_torus_one_one (hd : d ≠ 0) :
    ¬ IsModuleOrder (torusClass d) (Representation.trivial R _ R) 1 1 := by
  rw [isModuleOrder_torus_one_iff hd]
  exact fun h => not_isUnit_T_sub_one d (h.isUnit_iff.1 isUnit_one)

/-- The homomorphism of the fundamental group of the torus onto `ℤ/n` that reduces the winding
number of the first coordinate modulo `n`. -/
noncomputable def torusReduction (n : ℕ) :
    FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative (ZMod n) :=
  ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
    (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))).comp
      (FundamentalGroup.torusEquiv 1 1).toMonoidHom

/-- The homomorphism `torusReduction n` sends a loop class to the winding number of its first
coordinate loop modulo `n`. -/
theorem torusReduction_apply (n : ℕ) (g : FundamentalGroup (Circle × Circle) (1, 1)) :
    torusReduction n g = Multiplicative.ofAdd
      (((Circle.fundamentalGroupEquiv 1
        (FundamentalGroup.map ContinuousMap.fst (1, 1) g)).toAdd : ℤ) : ZMod n) :=
  rfl

/-- The class `torusClass 1` is the winding number of the first coordinate. -/
theorem torusClass_one :
    torusClass 1 = (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)).comp
      (FundamentalGroup.torusEquiv 1 1).toMonoidHom :=
  MonoidHom.ext fun _ => zpow_one _

/-- **The torus, twisted.**  For the winding number `φ` of the first coordinate and its
reduction `α` modulo `n`, the polynomial `t^n - 1` is a twisted Alexander polynomial of degree
one of the torus. -/
theorem isModuleOrder_torus_zmod (n : ℕ) [NeZero n] :
    IsModuleOrder (torusClass 1)
      ((Representation.leftRegular ℤ (Multiplicative (ZMod n))).comp (torusReduction n)) 1
      (T (n : ℤ) - 1) := by
  rw [torusClass_one]
  exact (isOrderB_module_torus_iff _
    ((Representation.leftRegular ℤ (Multiplicative (ZMod n))).comp
      ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)))) 1 _).2
    (isGroupPolynomial_int_prod_int_zmod n)

/-- For `n = 2` the twisted polynomial `t² - 1` of the torus is not the square `(t - 1)²` of
the untwisted one: the action of the fundamental group on the basis `ℤ/2` matters. -/
theorem not_isModuleOrder_torus_zmod_two :
    ¬ IsModuleOrder (torusClass 1)
      ((Representation.leftRegular ℤ (Multiplicative (ZMod 2))).comp (torusReduction 2)) 1
      ((T 1 - 1) ^ 2) := by
  intro h
  have h2 := Module.IsOrderB.associated (isModuleOrder_torus_zmod 2) h
  rw [sq] at h2
  exact not_T_two_sub_one_dvd_sq h2.dvd

end TorusTwo

end TwistedAlexanderB
