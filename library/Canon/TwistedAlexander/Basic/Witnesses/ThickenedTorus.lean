/-
Twisted Alexander polynomials of the thickened torus.
-/
import Canon.TwistedAlexander.Basic.Witnesses.Homotopy
import Canon.TwistedAlexander.Basic.Witnesses.Torus

/-!
# The thickened torus

The product `[0, 1] × T²` is a compact 3-manifold whose boundary consists of two tori, and it
fibres over the circle with fibre an annulus.  It is the product of the torus with a
contractible space, so its twisted Alexander polynomials are those of the torus
(`TwistedAlexanderB.isModuleOrder_prod_contractible_iff`).

Let `φ` be `d ≠ 0` times the winding number of the first circle
(`TwistedAlexanderB.thickenedTorusClass d`), a class of divisibility `|d|`.  For the trivial
representation over a domain the twisted Alexander polynomials of the thickened torus are

* `t^d - 1` in the degrees zero and one, and not `(t^d - 1)²` in degree one as on the closed
  3-torus,
* the units in the degrees above one: the polynomial of degree two is `1`, the boundary being
  non-empty.

For `d ≥ 1` every twisted Alexander polynomial of degree one over `ℤ` has breadth `div φ = d`:
the value `‖φ‖_T + (1 + b₃) div φ` of the degree formula of Friedl and Vidussi for a fibred
class, with `‖φ‖_T = 0` and `b₃ = 0`, and not the `2 div φ` of the closed 3-torus
(`TwistedAlexanderB.breadth_eq_divisibility_thickenedTorus`).  For the reduction `α` of the
first winding number modulo `n` and the action on `ℤ[ℤ/n]` through `α`, the polynomial
`t^n - 1` is a twisted Alexander polynomial of degree one of the first winding number; it is
monic and its breadth is the divisibility `n` of the restriction of `φ` to the kernel of `α`
(`TwistedAlexanderB.exists_isMonic_breadth_thickenedTorus_zmod`).
-/

namespace TwistedAlexanderB

open scoped LaurentPolynomial

open LaurentPolynomial

/-- The interval `[0, 1]` is contractible. -/
theorem contractibleSpace_unitInterval : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩

section Polynomials

/-- For `m ≥ 1` the polynomial `t^m - 1` is monic. -/
theorem isMonic_T_natCast_sub_one (m : ℕ) [NeZero m] : (T (m : ℤ) - 1 : ℤ[T;T⁻¹]).IsMonic := by
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
  rw [LaurentPolynomial.isMonic_iff_of_coeff (s := (m : ℤ))
    (by rw [coeff_T_natCast_sub_one]; simp)
    (fun k hk => by rw [coeff_T_natCast_sub_one] at hk; split_ifs at hk <;> omega)]
  rw [coeff_T_natCast_sub_one]
  simp

/-- For `m ≥ 1` the polynomial `t^m - 1` has breadth `m`. -/
theorem breadth_T_natCast_sub_one (m : ℕ) [NeZero m] :
    (T (m : ℤ) - 1 : ℤ[T;T⁻¹]).breadth = (m : WithBot ℕ) := by
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
  have h := LaurentPolynomial.breadth_eq_of_coeff (f := (T (m : ℤ) - 1 : ℤ[T;T⁻¹]))
    (r := 0) (s := (m : ℤ)) (by rw [coeff_T_natCast_sub_one]; simp [hm.symm])
    (by rw [coeff_T_natCast_sub_one]; simp)
    (fun k hk => by rw [coeff_T_natCast_sub_one] at hk; split_ifs at hk <;> omega)
  rw [h, sub_zero]
  rfl

end Polynomials

/-- The class of the thickened torus `[0, 1] × T²` that is `d` times the winding number of the
first circle: the class `torusClass d` of the torus, pulled back along the projection. -/
noncomputable def thickenedTorusClass (d : ℤ) :
    FundamentalGroup (unitInterval × (Circle × Circle)) (0, (1, 1)) →* Multiplicative ℤ :=
  (torusClass d).comp (FundamentalGroup.map
    (ContinuousMap.snd : C(unitInterval × (Circle × Circle), Circle × Circle)) (0, (1, 1)))

section Trivial

variable {R : Type} [CommRing R] {d : ℤ}

/-- For the trivial representation, the twisted Alexander polynomials of the thickened torus
for the class `thickenedTorusClass d` are those of the torus for the class `torusClass d`. -/
theorem isModuleOrder_thickenedTorus_iff (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder (thickenedTorusClass d) (Representation.trivial R _ R) i Δ ↔
      IsModuleOrder (torusClass d) (Representation.trivial R _ R) i Δ :=
  haveI := contractibleSpace_unitInterval
  isModuleOrder_prod_contractible_iff (0 : unitInterval)
    ((1, 1) : Circle × Circle) (torusClass d) (Representation.trivial R _ R) i Δ

variable [IsDomain R]

/-- **Degree zero for the thickened torus.**  For the class `φ` that is `d ≠ 0` times the
winding number of the first circle and the trivial representation over a domain, the polynomial
`t^d - 1` is a twisted Alexander polynomial of degree zero of `[0, 1] × T²`. -/
theorem isModuleOrder_thickenedTorus_zero (hd : d ≠ 0) :
    IsModuleOrder (thickenedTorusClass d) (Representation.trivial R _ R) 0
      (T d - 1) :=
  (isModuleOrder_thickenedTorus_iff 0 _).2
    (isModuleOrder_torus_zero hd)

/-- **Degree one for the thickened torus.**  For the class `φ` that is `d ≠ 0` times the
winding number of the first circle and the trivial representation over a domain, the polynomial
`t^d - 1` is a twisted Alexander polynomial of degree one of `[0, 1] × T²`. -/
theorem isModuleOrder_thickenedTorus_one (hd : d ≠ 0) :
    IsModuleOrder (thickenedTorusClass d) (Representation.trivial R _ R) 1
      (T d - 1) :=
  (isModuleOrder_thickenedTorus_iff 1 _).2
    (isModuleOrder_torus_one hd)

/-- **Degrees above one for the thickened torus.**  For the class `φ` that is `d ≠ 0` times the
winding number of the first circle and the trivial representation over a domain, the twisted
Alexander polynomials of `[0, 1] × T²` in the degrees `i ≥ 2` are the units.  In degree two
this is the vanishing of the second twisted Alexander module of a 3-manifold with non-empty
boundary. -/
theorem isModuleOrder_thickenedTorus_iff_isUnit (hd : d ≠ 0) {i : ℕ}
    (hi : 1 < i) (Δ : R[T;T⁻¹]) :
    IsModuleOrder (thickenedTorusClass d) (Representation.trivial R _ R) i Δ ↔
      IsUnit Δ :=
  (isModuleOrder_thickenedTorus_iff i Δ).trans
    (isModuleOrder_torus_iff_isUnit hd hi Δ)

/-- The twisted Alexander polynomials of degree one of the thickened torus, for the class
`d ≠ 0` times the winding number of the first circle and the trivial representation over a
domain, are the unit multiples of `t^d - 1`. -/
theorem isModuleOrder_thickenedTorus_one_iff (hd : d ≠ 0) (Δ : R[T;T⁻¹]) :
    IsModuleOrder (thickenedTorusClass d) (Representation.trivial R _ R) 1 Δ ↔
      Associated Δ (T d - 1) :=
  (isModuleOrder_thickenedTorus_iff 1 Δ).trans
    (isModuleOrder_torus_one_iff hd Δ)

/-- **The boundary matters.**  The polynomial `(t^d - 1)²`, which is a twisted Alexander
polynomial of degree one of the closed 3-torus, is not one of the thickened torus. -/
theorem not_isModuleOrder_thickenedTorus_one_sq (hd : d ≠ 0) :
    ¬ IsModuleOrder (thickenedTorusClass d) (Representation.trivial R _ R) 1
      ((T d - 1) ^ 2) := by
  rw [isModuleOrder_thickenedTorus_one_iff hd]
  exact fun h => not_associated_T_sub_one_sq hd h.symm

end Trivial

section DegreeFormula

/-- The class `d` times the winding number of the first coordinate of the torus has
divisibility `|d|`. -/
theorem divisibility_torusClass (d : ℤ) : (torusClass d).divisibility = d.natAbs := by
  rw [torusClass, MonoidHom.divisibility_comp_of_surjective _ _
      (FundamentalGroup.torusEquiv 1 1).surjective,
    MonoidHom.divisibility_comp_of_surjective _ _ Prod.fst_surjective,
    MonoidHom.divisibility_zpowGroupHom]

/-- The projection of the thickened torus to the torus is onto on fundamental groups. -/
theorem surjective_fundamentalGroup_map_snd_thickenedTorus :
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.snd : C(unitInterval × (Circle × Circle), Circle × Circle)) (0, (1, 1))) :=
  fun γ => ⟨_, AlgebraicTopology.fundamentalGroupSnd_map_sndInclusion (0 : unitInterval)
    ((1, 1) : Circle × Circle) γ⟩

/-- The class `d` times the winding number of the first circle of the thickened torus has
divisibility `|d|`. -/
theorem divisibility_thickenedTorusClass (d : ℤ) :
    (thickenedTorusClass d).divisibility = d.natAbs :=
  (MonoidHom.divisibility_comp_of_surjective (torusClass d) _
    surjective_fundamentalGroup_map_snd_thickenedTorus).trans (divisibility_torusClass d)

/-- **The degree formula for the thickened torus.**  For `d ≥ 1` and the class `φ` that is `d`
times the winding number of the first circle, every twisted Alexander polynomial of degree one
of `[0, 1] × T²` for the trivial representation on `ℤ` has breadth the divisibility of `φ`.
This is the value `‖φ‖_T + (1 + b₃) div φ` of the degree formula of Friedl and Vidussi for a
fibred class: the fibre is an annulus, of Thurston norm zero, and `b₃ = 0` as the boundary is
not empty.  On the closed 3-torus, where `b₃ = 1`, the breadth is twice the divisibility. -/
theorem breadth_eq_divisibility_thickenedTorus (d : ℕ) [NeZero d] {Δ : ℤ[T;T⁻¹]}
    (h : IsModuleOrder (thickenedTorusClass d) (Representation.trivial ℤ _ ℤ) 1
      Δ) :
    Δ.breadth = (((thickenedTorusClass d).divisibility : ℕ) : WithBot ℕ) := by
  rw [LaurentPolynomial.breadth_eq_of_associated
      ((isModuleOrder_thickenedTorus_one_iff
        (Int.natCast_ne_zero.mpr (NeZero.ne d)) Δ).1 h),
    breadth_T_natCast_sub_one, divisibility_thickenedTorusClass, Int.natAbs_natCast]

/-- For `d ≥ 1` and the class `φ` that is `d` times the winding number of the first circle,
the thickened torus has, for the trivial representation on `ℤ`, a monic twisted Alexander
polynomial of degree one whose breadth is the divisibility of `φ`. -/
theorem exists_isMonic_breadth_thickenedTorus (d : ℕ) [NeZero d] :
    ∃ Δ : ℤ[T;T⁻¹],
      IsModuleOrder (thickenedTorusClass d) (Representation.trivial ℤ _ ℤ) 1 Δ ∧
        Δ.IsMonic ∧ Δ.breadth = (((thickenedTorusClass d).divisibility : ℕ) : WithBot ℕ) :=
  have h := isModuleOrder_thickenedTorus_one (R := ℤ) (d := (d : ℤ))
    (Int.natCast_ne_zero.mpr (NeZero.ne d))
  ⟨_, h, isMonic_T_natCast_sub_one d, breadth_eq_divisibility_thickenedTorus d h⟩

end DegreeFormula

section Twisted

/-- The homomorphism of the fundamental group of the thickened torus onto `ℤ/n` that reduces
the winding number of the first circle modulo `n`. -/
noncomputable def thickenedTorusReduction (n : ℕ) :
    FundamentalGroup (unitInterval × (Circle × Circle)) (0, (1, 1)) →*
      Multiplicative (ZMod n) :=
  (torusReduction n).comp (FundamentalGroup.map
    (ContinuousMap.snd : C(unitInterval × (Circle × Circle), Circle × Circle)) (0, (1, 1)))

/-- **The thickened torus, twisted.**  For the winding number `φ` of the first circle and its
reduction `α` modulo `n`, the polynomial `t^n - 1` is a twisted Alexander polynomial of degree
one of `[0, 1] × T²`, for the action on `ℤ[ℤ/n]` through `α`. -/
theorem isModuleOrder_thickenedTorus_zmod (n : ℕ) [NeZero n] :
    IsModuleOrder (thickenedTorusClass 1)
      ((Representation.leftRegular ℤ (Multiplicative (ZMod n))).comp
        (thickenedTorusReduction n)) 1 (T (n : ℤ) - 1) :=
  haveI := contractibleSpace_unitInterval
  (isModuleOrder_prod_contractible_iff (0 : unitInterval)
    ((1, 1) : Circle × Circle) (torusClass 1)
    ((Representation.leftRegular ℤ (Multiplicative (ZMod n))).comp (torusReduction n)) 1
      _).2 (isModuleOrder_torus_zmod n)

/-- The restriction of the winding number of the first circle of the thickened torus to the
kernel of its reduction modulo `n` has divisibility `n`. -/
theorem divisibility_thickenedTorusClass_restrict_ker (n : ℕ) [NeZero n] :
    ((thickenedTorusClass 1).comp (thickenedTorusReduction n).ker.subtype).divisibility = n := by
  let s : FundamentalGroup (unitInterval × (Circle × Circle)) (0, (1, 1)) →*
      FundamentalGroup (Circle × Circle) (1, 1) :=
    FundamentalGroup.map
      (ContinuousMap.snd : C(unitInterval × (Circle × Circle), Circle × Circle)) (0, (1, 1))
  have hmem : ∀ g, g ∈ (thickenedTorusReduction n).ker ↔
      (n : ℤ) ∣ ((FundamentalGroup.torusEquiv 1 1 (s g)).1).toAdd := by
    intro g
    rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd ((((FundamentalGroup.torusEquiv 1 1 (s g)).1).toAdd : ℤ) :
      ZMod n) = 1 ↔ _
    rw [ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hval : ∀ g : (thickenedTorusReduction n).ker,
      intVal ((thickenedTorusClass 1).comp (thickenedTorusReduction n).ker.subtype) g =
        ((FundamentalGroup.torusEquiv 1 1 (s g.1)).1).toAdd := by
    intro g
    change (((FundamentalGroup.torusEquiv 1 1 (s g.1)).1) ^ (1 : ℤ)).toAdd = _
    rw [zpow_one]
  rw [MonoidHom.divisibility_eq_iff]
  constructor
  · intro g
    rw [hval]
    exact (hmem g.1).1 g.2
  · intro m hm
    obtain ⟨g, hg⟩ := surjective_fundamentalGroup_map_snd_thickenedTorus
      ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd (n : ℤ), 1))
    have hg' : s g = (FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd (n : ℤ), 1) :=
      hg
    have h := hm ⟨g, (hmem g).2 (by rw [hg', MulEquiv.apply_symm_apply, toAdd_ofAdd])⟩
    rw [hval] at h
    change (m : ℤ) ∣ ((FundamentalGroup.torusEquiv 1 1 (s g)).1).toAdd at h
    rw [hg', MulEquiv.apply_symm_apply, toAdd_ofAdd, Int.natCast_dvd_natCast] at h
    exact h

/-- **The degree formula for the thickened torus, twisted.**  For the winding number `φ` of the
first circle and its reduction `α` modulo `n`, an epimorphism onto the finite group `ℤ/n`, the
thickened torus has a monic twisted Alexander polynomial of degree one whose breadth is the
divisibility of the restriction of `φ` to the kernel of `α`.  This is the value
`|G| ‖φ‖_T + (1 + b₃) div φ_α` of the degree formula of Friedl and Vidussi for a fibred class,
the Thurston norm of the thickened torus being zero and `b₃` being `0`. -/
theorem exists_isMonic_breadth_thickenedTorus_zmod (n : ℕ) [NeZero n] :
    ∃ Δ : ℤ[T;T⁻¹],
      IsModuleOrder (thickenedTorusClass 1)
        ((Representation.leftRegular ℤ (Multiplicative (ZMod n))).comp
          (thickenedTorusReduction n)) 1 Δ ∧ Δ.IsMonic ∧
      Δ.breadth = ((((thickenedTorusClass 1).comp
        (thickenedTorusReduction n).ker.subtype).divisibility : ℕ) : WithBot ℕ) :=
  ⟨_, isModuleOrder_thickenedTorus_zmod n, isMonic_T_natCast_sub_one n, by
    rw [breadth_T_natCast_sub_one, divisibility_thickenedTorusClass_restrict_ker]⟩

end Twisted

end TwistedAlexanderB
