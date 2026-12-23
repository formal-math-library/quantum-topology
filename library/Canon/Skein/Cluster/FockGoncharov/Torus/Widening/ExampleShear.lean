import Canon.Skein.Cluster.FockGoncharov.PositiveSpace

noncomputable section

namespace TorusExampleShear

open CategoryTheory AlgebraicGeometry

/-- The ring `ℚ[ℤ²] = ℚ[a^{±1}, b^{±1}]` of regular functions on the torus `X_{ℤ²}`. -/
abbrev 𝕃₂ : Type := AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)

/-- The field `ℚ(ℤ²) = ℚ(a, b)` of rational functions on the torus `X_{ℤ²}`. -/
abbrev 𝕂₂ : Type := Scheme.functionField (torusScheme ℚ (Fin 2 →₀ ℤ))

/-- The `i`-th coordinate character of `X_{ℤ²}`, the monomial `X^{e_i}` of `ℚ[ℤ²]` (for `i = 0, 1`:
`a, b` on the source torus, `x, y` on the target torus).
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.

Catalogue: qt-def-positive-rational-map. -/
def coord (i : Fin 2) : 𝕃₂ := AddMonoidAlgebra.single (Finsupp.single i 1) 1

/-- The rational map `X_{ℤ²} ⇢ X_{ℤ²}` over `ℚ` whose restriction to the generic point is `Spec`
of a given ring map `φ : ℚ[ℤ²] → ℚ(ℤ²)`: the morphism `Spec ℚ(ℤ²) → X_{ℤ²}` spread out to a
rational map (Mathlib's `Scheme.RationalMap.ofFunctionField`, over `Spec ℚ`; the target is of
finite type over `ℚ`). Its pull-back of the character `X^v` is `φ(X^v)`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.

Catalogue: qt-def-positive-rational-map. -/
def ofPullback (φ : 𝕃₂ →+* 𝕂₂) :
    (torusScheme ℚ (Fin 2 →₀ ℤ)).RationalMap (torusScheme ℚ (Fin 2 →₀ ℤ)) :=
  haveI : AddMonoid.FG (Fin 2 →₀ ℤ) :=
    AddGroup.fg_iff_addMonoid_fg.mp (Module.Finite.iff_addGroup_fg.mp inferInstance)
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℚ 𝕃₂))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      RingHom.finiteType_algebraMap]
    infer_instance
  Scheme.RationalMap.ofFunctionField (Spec.map (CommRingCat.ofHom (algebraMap ℚ 𝕃₂)))
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ 𝕃₂))) (Spec.map (CommRingCat.ofHom φ)) (by
      rw [Spec.fromSpecStalk_eq']
      refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
      congr 1
      exact CommRingCat.hom_ext (Subsingleton.elim _ _))

/-- The pull-back `f^* : ℚ[ℤ²] → ℚ(ℤ²)` of the rational map `ofPullback φ` is `φ`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.

Catalogue: qt-def-positive-rational-map. -/
theorem preimage_ofPullback (φ : 𝕃₂ →+* 𝕂₂) :
    (Spec.preimage (ofPullback φ).fromFunctionField).hom = φ := by
  unfold ofPullback
  rw [Scheme.RationalMap.fromFunctionField_ofFunctionField]
  exact congrArg CommRingCat.Hom.hom (Spec.preimage_map _)

/-- The ring map `ℚ[ℤ²] → ℚ(ℤ²)` sending the coordinate characters `X^{e_0}, X^{e_1}` to two given
non-zero rational functions `u_0, u_1` (and so `X^{(m, n)}` to `u_0^m u_1^n`).
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.

Catalogue: qt-def-positive-rational-map. -/
def pullbackOfUnits (u : Fin 2 → 𝕂₂ˣ) : 𝕃₂ →+* 𝕂₂ :=
  AddMonoidAlgebra.liftNCRingHom ((algebraMap 𝕃₂ 𝕂₂).comp (algebraMap ℚ 𝕃₂))
    ((Units.coeHom 𝕂₂).comp (AddMonoidHom.toMultiplicativeLeft
      (Finsupp.liftAddHom fun i => zmultiplesHom (Additive 𝕂₂ˣ) (Additive.ofMul (u i)))))
    (fun _ _ => Commute.all _ _)

/-- `pullbackOfUnits u` sends the `i`-th coordinate character to `u_i`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.

Catalogue: qt-def-positive-rational-map. -/
theorem pullbackOfUnits_coord (u : Fin 2 → 𝕂₂ˣ) (i : Fin 2) :
    pullbackOfUnits u (coord i) = u i := by
  simp [pullbackOfUnits, coord]

/-- A non-zero Laurent polynomial on `X_{ℤ²}` with non-negative coefficients is a positive
rational function.
See more: fock-goncharov-moduli-local-systems, p. 15, unnumbered.

Catalogue: qt-def-positive-rational-map. -/
theorem algebraMap_mem {p : 𝕃₂} (hp : p ≠ 0) (hp' : ∀ w, 0 ≤ p.coeff w) :
    algebraMap 𝕃₂ 𝕂₂ p ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ) := by
  classical
  refine ⟨p, 1, hp, one_ne_zero, hp', fun w => ?_, by rw [map_one, mul_one]⟩
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The print's ⸤equivalently⸥ clause checked on a basis: a ring map `φ : ℚ[ℤ²] → ℚ(ℤ²)` that sends
the two coordinate characters to positive rational functions sends every character `X^v` to a
positive rational function (the positive functions are closed under products and inverses).
See more: fock-goncharov-moduli-local-systems, p. 15, unnumbered.

Catalogue: qt-def-positive-rational-map. -/
theorem mem_of_coord {φ : 𝕃₂ →+* 𝕂₂}
    (h : ∀ i, φ (coord i) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ))
    (v : Fin 2 →₀ ℤ) :
    φ (.single v 1) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ) := by
  have one_mem : (1 : 𝕂₂) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ) := by
    rw [← map_one (algebraMap 𝕃₂ 𝕂₂)]
    refine algebraMap_mem one_ne_zero fun w => ?_
    classical
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  let S : AddSubgroup (Fin 2 →₀ ℤ) :=
    { carrier := {v | φ (.single v 1) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ)}
      zero_mem' := by
        change φ (.single 0 1) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ)
        rw [← AddMonoidAlgebra.one_def, map_one]
        exact one_mem
      add_mem' := fun {v w} hv hw => by
        change φ (.single (v + w) 1) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ)
        rw [← one_mul (1 : ℚ), ← AddMonoidAlgebra.single_mul_single, map_mul]
        exact latticeTorus.mul_mem_positiveRationalFunctions hv hw
      neg_mem' := fun {v} hv => by
        have e : φ (.single v 1) * φ (.single (-v) 1) = 1 := by
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
            ← AddMonoidAlgebra.one_def, map_one]
        change φ (.single (-v) 1) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ)
        rw [eq_inv_of_mul_eq_one_right e]
        exact latticeTorus.inv_mem_positiveRationalFunctions hv }
  change v ∈ S
  induction v using Finsupp.induction_linear with
  | zero => exact S.zero_mem
  | add v w hv hw => exact S.add_mem hv hw
  | single j k =>
    rw [← Finsupp.smul_single_one]
    exact S.zsmul_mem (show Finsupp.single j 1 ∈ S from h j) k

/-- The Laurent polynomial `a + b` on `X_{ℤ²}` is not zero.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.

Catalogue: qt-def-positive-rational-map. -/
theorem coord_add_ne_zero : coord 0 + coord 1 ≠ 0 := by
  have hne : (Finsupp.single 1 1 : Fin 2 →₀ ℤ) ≠ Finsupp.single 0 1 := by
    rw [Ne, Finsupp.single_left_inj one_ne_zero]
    decide
  intro h
  have := congrArg (fun p : 𝕃₂ => p.coeff (Finsupp.single 0 1)) h
  simp [coord, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, hne] at this

/-- The Laurent polynomial `x − y` on `X_{ℤ²}` is not zero.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.

Catalogue: qt-def-positive-rational-map. -/
theorem coord_sub_ne_zero : coord 0 - coord 1 ≠ 0 := by
  have hne : (Finsupp.single 1 1 : Fin 2 →₀ ℤ) ≠ Finsupp.single 0 1 := by
    rw [Ne, Finsupp.single_left_inj one_ne_zero]
    decide
  intro h
  have := congrArg (fun p : 𝕃₂ => p.coeff (Finsupp.single 0 1)) h
  simp [coord, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, hne] at this

/-- A coordinate character of `X_{ℤ²}` is not zero.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.

Catalogue: qt-def-positive-rational-map. -/
theorem coord_ne_zero (i : Fin 2) : coord i ≠ 0 := by
  simp [coord]

/-- The shear `(a, b) ↦ (x, y) = (a + b, b)` of the torus `X_{ℤ²} = 𝔾_m²` over `ℚ`, the map of the
print's Example: a rational map, not a morphism (it is undefined where `a + b = 0`), whose
pull-back sends `x ↦ a + b`, `y ↦ b`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.
Catalogue: qt-def-positive-rational-map. -/
def shear : (torusScheme ℚ (Fin 2 →₀ ℤ)).RationalMap (torusScheme ℚ (Fin 2 →₀ ℤ)) :=
  ofPullback (pullbackOfUnits
    ![Units.mk0 (algebraMap 𝕃₂ 𝕂₂ (coord 0 + coord 1))
        ((map_ne_zero_iff _ (IsFractionRing.injective 𝕃₂ 𝕂₂)).mpr coord_add_ne_zero),
      Units.mk0 (algebraMap 𝕃₂ 𝕂₂ (coord 1))
        ((map_ne_zero_iff _ (IsFractionRing.injective 𝕃₂ 𝕂₂)).mpr (coord_ne_zero 1))])

/-- The inverse `(x, y) ↦ (a, b) = (x − y, y)` of the shear, as a rational map of `X_{ℤ²}` over
`ℚ`: its pull-back sends `a ↦ x − y`, `b ↦ y`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.
Catalogue: qt-def-positive-rational-map. -/
def shearInv : (torusScheme ℚ (Fin 2 →₀ ℤ)).RationalMap (torusScheme ℚ (Fin 2 →₀ ℤ)) :=
  ofPullback (pullbackOfUnits
    ![Units.mk0 (algebraMap 𝕃₂ 𝕂₂ (coord 0 - coord 1))
        ((map_ne_zero_iff _ (IsFractionRing.injective 𝕃₂ 𝕂₂)).mpr coord_sub_ne_zero),
      Units.mk0 (algebraMap 𝕃₂ 𝕂₂ (coord 1))
        ((map_ne_zero_iff _ (IsFractionRing.injective 𝕃₂ 𝕂₂)).mpr (coord_ne_zero 1))])

/-- The shear pulls the character `x` back to `a + b`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.
Catalogue: qt-def-positive-rational-map. -/
theorem shear_pullback_x :
    (Spec.preimage shear.fromFunctionField).hom (coord 0) =
      algebraMap 𝕃₂ 𝕂₂ (coord 0 + coord 1) := by
  rw [shear, preimage_ofPullback, pullbackOfUnits_coord]
  rfl

/-- The shear pulls the character `y` back to `b`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.
Catalogue: qt-def-positive-rational-map. -/
theorem shear_pullback_y :
    (Spec.preimage shear.fromFunctionField).hom (coord 1) = algebraMap 𝕃₂ 𝕂₂ (coord 1) := by
  rw [shear, preimage_ofPullback, pullbackOfUnits_coord]
  rfl

/-- The print's Example, first half: the shear `x = a + b, y = b` is a positive rational map.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.
Catalogue: qt-def-positive-rational-map. -/
theorem isPositiveRationalMap_shear : latticeTorus.IsPositiveRationalMap shear := by
  have nonneg (p q : 𝕃₂) (hp : ∀ w, 0 ≤ p.coeff w) (hq : ∀ w, 0 ≤ q.coeff w) (w) :
      0 ≤ (p + q).coeff w := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_nonneg (hp w) (hq w)
  have coord_nonneg (i : Fin 2) (w : Fin 2 →₀ ℤ) : 0 ≤ (coord i).coeff w := by
    classical
    rw [coord, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  intro v
  rw [shear, preimage_ofPullback]
  refine mem_of_coord (fun i => ?_) v
  rw [pullbackOfUnits_coord]
  fin_cases i
  · exact algebraMap_mem coord_add_ne_zero (nonneg _ _ (coord_nonneg 0) (coord_nonneg 1))
  · exact algebraMap_mem (coord_ne_zero 1) (coord_nonneg 1)

/-- The inverse of the shear pulls the character `a` back to `x − y`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.
Catalogue: qt-def-positive-rational-map. -/
theorem shearInv_pullback_a :
    (Spec.preimage shearInv.fromFunctionField).hom (coord 0) =
      algebraMap 𝕃₂ 𝕂₂ (coord 0 - coord 1) := by
  rw [shearInv, preimage_ofPullback, pullbackOfUnits_coord]
  rfl

/-- The inverse of the shear pulls the character `b` back to `y`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.
Catalogue: qt-def-positive-rational-map. -/
theorem shearInv_pullback_b :
    (Spec.preimage shearInv.fromFunctionField).hom (coord 1) = algebraMap 𝕃₂ 𝕂₂ (coord 1) := by
  rw [shearInv, preimage_ofPullback, pullbackOfUnits_coord]
  rfl

/-- The print's Example, second half: the inverse `b = y, a = x − y` of the shear is not a
positive rational map. It pulls the character `a` back to `x − y`; were `x − y = A / B` with `A, B`
non-zero of non-negative coefficients, then `(x − y) B = A`, and at the point `x = y = 1` the sum of
the coefficients of `A` would vanish, so `A = 0`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.
Catalogue: qt-def-positive-rational-map. -/
theorem not_isPositiveRationalMap_shearInv : ¬ latticeTorus.IsPositiveRationalMap shearInv := by
  intro h
  have h0 := h (Finsupp.single 0 1)
  rw [show (AddMonoidAlgebra.single (Finsupp.single 0 1) 1 : 𝕃₂) = coord 0 from rfl,
    shearInv_pullback_a] at h0
  obtain ⟨A, B, hA, -, hA', -, hAB⟩ := h0
  rw [← map_mul] at hAB
  have e := IsFractionRing.injective 𝕃₂ 𝕂₂ hAB
  have hε : AddMonoidAlgebra.lift ℚ ℚ (Fin 2 →₀ ℤ) 1 A = 0 := by
    rw [← e, map_mul, map_sub]
    simp [coord, AddMonoidAlgebra.lift_single]
  rw [AddMonoidAlgebra.lift_apply] at hε
  simp only [MonoidHom.one_apply, smul_eq_mul, mul_one] at hε
  rw [Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hA' v)] at hε
  apply hA
  rw [← AddMonoidAlgebra.coeff_eq_zero]
  ext v
  by_cases hv : v ∈ A.coeff.support
  · exact hε v hv
  · simpa using hv

/-- Non-degeneracy: the shear is not a monomial map. Its pull-back of `x` is the binomial `a + b`,
which is no scalar multiple `c X^v` of a character (so the shear is neither the identity nor any
monomial map `X^v ↦ X^{M v}`).
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.
Catalogue: qt-def-positive-rational-map. -/
theorem shear_pullback_x_ne_monomial (v : Fin 2 →₀ ℤ) (c : ℚ) :
    (Spec.preimage shear.fromFunctionField).hom (coord 0) ≠
      algebraMap 𝕃₂ 𝕂₂ (AddMonoidAlgebra.single v c) := by
  have hne : (Finsupp.single 1 1 : Fin 2 →₀ ℤ) ≠ Finsupp.single 0 1 := by
    rw [Ne, Finsupp.single_left_inj one_ne_zero]
    decide
  rw [shear_pullback_x]
  intro h
  have e := IsFractionRing.injective 𝕃₂ 𝕂₂ h
  have h0 := congrArg (fun p : 𝕃₂ => p.coeff (Finsupp.single 0 1)) e
  have h1 := congrArg (fun p : 𝕃₂ => p.coeff (Finsupp.single 1 1)) e
  simp [coord, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    hne, hne.symm] at h0 h1
  split_ifs at h0 h1 with ha hb <;> (try simp_all)
  linarith

/-- The two maps are mutually inverse on coordinates: the shear pulls `x − y` back to `a`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.
Catalogue: qt-def-positive-rational-map. -/
theorem shear_pullback_x_sub_y :
    (Spec.preimage shear.fromFunctionField).hom (coord 0 - coord 1) =
      algebraMap 𝕃₂ 𝕂₂ (coord 0) := by
  rw [map_sub, shear_pullback_x, shear_pullback_y, ← map_sub, add_sub_cancel_right]

/-- The two maps are mutually inverse on coordinates: the inverse of the shear pulls `a + b` back
to `x`.
See more: fock-goncharov-moduli-local-systems, p. 15, Example, unnumbered.
Catalogue: qt-def-positive-rational-map. -/
theorem shearInv_pullback_a_add_b :
    (Spec.preimage shearInv.fromFunctionField).hom (coord 0 + coord 1) =
      algebraMap 𝕃₂ 𝕂₂ (coord 0) := by
  rw [map_add, shearInv_pullback_a, shearInv_pullback_b, ← map_add, sub_add_cancel]

end TorusExampleShear
