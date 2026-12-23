import Canon.StandardForms.LevineModules
import Canon.Alexander.GroupRing
import Canon.Lemmas.Alexander.RationalPolynomial
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Alexander.Split
import Canon.Lemmas.Alexander.TameKnotModule
import Canon.Lemmas.Knot.UnknotGroup
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Tests for the rational Alexander module

* It is the integral Alexander module tensored with `ℚ`: there is a map from the integral module,
  semilinear for the inclusion of the coefficients, whose image spans up to positive integers and
  whose kernel is the additive torsion.
* Reversing the generator of the deck group twists the action by `T ↦ T⁻¹`.
* It is zero for an injective `φ`, so for the unknot; for the trefoil knot it is not
  zero and is killed by `T - 1 + T⁻¹`.
* For a tame knot it is finitely generated, killed by a nonzero polynomial, and multiplication
  by `1 - T` is a bijection of it.
* For the semidirect product of `ℤ[T;T⁻¹] ⧸ (T - 2)` by `ℤ` the variable acts as `2`, not as its
  inverse, on a module that is not zero.
-/

namespace StandardForms.LevineModules.Sanity

open LaurentPolynomial TensorProduct SemidirectProduct
open scoped Manifold

/-- The rational Laurent polynomials are the localisation of the integral ones at the nonzero
integers. -/
theorem isLocalization_rat :
    letI : Algebra ℤ[T;T⁻¹] ℚ[T;T⁻¹] :=
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).toAlgebra
    IsLocalization (Submonoid.map (C : ℤ →+* ℤ[T;T⁻¹]) (nonZeroDivisors ℤ)) ℚ[T;T⁻¹] := by
  let _ : Algebra ℤ[T;T⁻¹] ℚ[T;T⁻¹] :=
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).toAlgebra
  have hC : ∀ n : ℤ, algebraMap ℤ[T;T⁻¹] ℚ[T;T⁻¹] (C n) = C (n : ℚ) := fun n => by
    have h := Alexander.mapRingHom_C_mul_T n 0
    rwa [T_zero, mul_one, T_zero, mul_one] at h
  have hinj : Function.Injective (algebraMap ℤ[T;T⁻¹] ℚ[T;T⁻¹]) := by
    intro p q h
    ext n
    have h' := congrArg (fun f : ℚ[T;T⁻¹] => f.coeff n) h
    simpa [RingHom.algebraMap_toAlgebra] using h'
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_, n, hn, rfl⟩
    change IsUnit (algebraMap ℤ[T;T⁻¹] ℚ[T;T⁻¹] (C n))
    rw [hC]
    exact (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn))).map C
  · intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨⟨a, s⟩, ha⟩ := hp
      obtain ⟨⟨b, t⟩, hb⟩ := hq
      refine ⟨(a * t + b * s, s * t), ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add, ← ha, ← hb]
      ring
    | C_mul_T n a =>
      refine ⟨(C a.num * T n, ⟨C (a.den : ℤ), (a.den : ℤ),
        mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 a.den_pos.ne'), rfl⟩), ?_⟩
      change C a * T n * algebraMap ℤ[T;T⁻¹] ℚ[T;T⁻¹] (C (a.den : ℤ)) = _
      rw [hC, show algebraMap ℤ[T;T⁻¹] ℚ[T;T⁻¹] (C a.num * T n) = C (a.num : ℚ) * T n from
        Alexander.mapRingHom_C_mul_T a.num n, Int.cast_natCast, mul_right_comm, ← map_mul,
        Rat.mul_den_eq_num]
  · intro p q h
    exact ⟨1, by rw [hinj h]⟩

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

/-- The rational Alexander module is the integral one tensored with `ℚ`: it receives an additive
map from the integral module, semilinear for the inclusion of the coefficients, whose image
contains a positive multiple of every element and whose kernel consists of the elements killed
by a positive integer. -/
theorem exists_isRationalisation :
    ∃ ι : Alexander.Module φ hφ →+ rationalAlexanderModule φ hφ,
      (∀ (p : ℤ[T;T⁻¹]) (a : Alexander.Module φ hφ),
        ι (p • a) = AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p • ι a) ∧
      (∀ y, ∃ n : ℕ, 0 < n ∧ ∃ a, ι a = n • y) ∧
      ∀ a, ι a = 0 ↔ ∃ n : ℕ, 0 < n ∧ n • a = 0 := by
  let _ : Algebra ℤ[T;T⁻¹] ℚ[T;T⁻¹] :=
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).toAlgebra
  have := isLocalization_rat
  let S : Submonoid ℤ[T;T⁻¹] := Submonoid.map (C : ℤ →+* ℤ[T;T⁻¹]) (nonZeroDivisors ℤ)
  let f : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] ℚ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] Alexander.Module φ hφ :=
    TensorProduct.mk ℤ[T;T⁻¹] ℚ[T;T⁻¹] (Alexander.Module φ hφ) 1
  have : IsLocalizedModule S f :=
    (isLocalizedModule_iff_isBaseChange S ℚ[T;T⁻¹] f).2 (TensorProduct.isBaseChange _ _ _)
  have hmem : ∀ s ∈ S, ∃ n : ℕ, 0 < n ∧ ∃ u : ℤ, (C (u * n) : ℤ[T;T⁻¹]) = s ∧ IsUnit u := by
    rintro _ ⟨m, hm, rfl⟩
    refine ⟨m.natAbs, Int.natAbs_pos.2 (nonZeroDivisors.ne_zero hm), m.sign, ?_, ?_⟩
    · rw [Int.sign_mul_natAbs]
    · rcases lt_or_gt_of_ne (nonZeroDivisors.ne_zero hm) with h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; exact isUnit_one.neg
      · rw [Int.sign_eq_one_of_pos h]; exact isUnit_one
  refine ⟨f.toAddMonoidHom, fun p a => ?_, fun y => ?_, fun a => ⟨fun h => ?_, ?_⟩⟩
  · change f (p • a) = (algebraMap ℤ[T;T⁻¹] ℚ[T;T⁻¹] p) • f a
    rw [map_smul]
    exact (algebraMap_smul ℚ[T;T⁻¹] p (f a)).symm
  · obtain ⟨⟨a, s, hs⟩, h⟩ := IsLocalizedModule.surj S f y
    obtain ⟨n, hn, u, rfl, hu⟩ := hmem s hs
    refine ⟨n, hn, u • a, ?_⟩
    change f (u • a) = n • y
    rw [map_zsmul, ← h]
    change u • ((C (u * n) : ℤ[T;T⁻¹]) •
      (show ℚ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] Alexander.Module φ hφ from y)) = _
    rw [map_mul, map_natCast, show (C u : ℤ[T;T⁻¹]) = (u : ℤ[T;T⁻¹]) from eq_intCast _ u,
      mul_smul, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul, smul_smul]
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> simp <;> rfl
  · obtain ⟨⟨s, hs⟩, h'⟩ := (IsLocalizedModule.eq_zero_iff S f).1 h
    obtain ⟨n, hn, u, rfl, hu⟩ := hmem s hs
    refine ⟨n, hn, ?_⟩
    change (C (u * n) : ℤ[T;T⁻¹]) • a = 0 at h'
    rw [map_mul, map_natCast, show (C u : ℤ[T;T⁻¹]) = (u : ℤ[T;T⁻¹]) from eq_intCast _ u,
      mul_smul, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul] at h'
    rcases Int.isUnit_iff.1 hu with rfl | rfl <;> simpa using h'
  · rintro ⟨n, hn, h⟩
    refine (IsLocalizedModule.eq_zero_iff S f).2 ⟨⟨C (n : ℤ), (n : ℤ),
      mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 hn.ne'), rfl⟩, ?_⟩
    change (C (n : ℤ) : ℤ[T;T⁻¹]) • a = 0
    rw [map_natCast, Nat.cast_smul_eq_nsmul, h]

/-- The other generator of the deck group gives the same group with the action of the Laurent
polynomials twisted by `T ↦ T⁻¹`. -/
theorem exists_addEquiv_inv (hφ' : Function.Surjective ⇑φ⁻¹) :
    ∃ E : rationalAlexanderModule φ⁻¹ hφ' ≃+ rationalAlexanderModule φ hφ,
      ∀ (p : ℚ[T;T⁻¹]) (y : rationalAlexanderModule φ⁻¹ hφ'), E (p • y) = invert p • E y := by
  let _ : Algebra ℤ[T;T⁻¹] ℚ[T;T⁻¹] :=
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).toAlgebra
  exact _root_.Module.exists_addEquiv_baseChange_semilinear
    (A := ℚ[T;T⁻¹]) (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingEquiv
    (invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]).toRingEquiv (fun p => Alexander.invert_mapRingHom p)
    (Alexander.Module.addEquivOfKerEq φ hφ hφ' (Alexander.ker_inv φ))
    (Alexander.Module.addEquivOfKerEq_inv_smul φ hφ hφ')

/-- A Laurent polynomial with integer coefficients that kills the integral Alexander module kills
the rational one. -/
theorem mapRingHom_smul_eq_zero (p : ℤ[T;T⁻¹]) (h : ∀ a : Alexander.Module φ hφ, p • a = 0)
    (y : rationalAlexanderModule φ hφ) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p • y = 0 := by
  obtain ⟨ι, hι, hsurj, -⟩ := exists_isRationalisation φ hφ
  obtain ⟨n, hn, a, ha⟩ := hsurj y
  have hu : IsUnit (C (n : ℚ) : ℚ[T;T⁻¹]) :=
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hn.ne')).map C
  refine hu.smul_eq_zero.1 ?_
  rw [map_natCast, Nat.cast_smul_eq_nsmul, smul_comm, ← ha, ← hι, h, map_zero]

/-- A Laurent polynomial with integer coefficients that maps the integral Alexander module onto
itself maps the rational one onto itself. -/
theorem surjective_mapRingHom_smul (p : ℤ[T;T⁻¹])
    (h : Function.Surjective fun a : Alexander.Module φ hφ => p • a) :
    Function.Surjective fun y : rationalAlexanderModule φ hφ =>
      AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p • y := by
  obtain ⟨ι, hι, hsurj, -⟩ := exists_isRationalisation φ hφ
  intro y
  obtain ⟨n, hn, a, ha⟩ := hsurj y
  obtain ⟨b, rfl⟩ := h a
  obtain ⟨u, hu⟩ : IsUnit (C (n : ℚ) : ℚ[T;T⁻¹]) :=
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hn.ne')).map C
  refine ⟨(↑u⁻¹ : ℚ[T;T⁻¹]) • ι b, ?_⟩
  change AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p •
    ((↑u⁻¹ : ℚ[T;T⁻¹]) • ι b) = y
  rw [smul_comm, ← hι, ha, ← Nat.cast_smul_eq_nsmul ℚ[T;T⁻¹], ← map_natCast C, ← hu, smul_smul,
    Units.inv_mul, one_smul]

/-- A scalar that maps a finitely generated module onto itself acts on it by a bijection. -/
theorem bijective_smul_of_surjective {R M : Type*} [CommRing R] [AddCommGroup M]
    [_root_.Module R M] (hM : _root_.Module.Finite R M) {r : R}
    (h : Function.Surjective fun y : M => r • y) : Function.Bijective fun y : M => r • y :=
  have := hM
  OrzechProperty.bijective_of_surjective_endomorphism (LinearMap.lsmul R M r) h

/-- An injective `φ` has the zero module. -/
theorem subsingleton_of_injective (h : Function.Injective φ) :
    Subsingleton (rationalAlexanderModule φ hφ) :=
  Alexander.subsingleton_rationalModule_of_ker_eq_bot φ hφ ((MonoidHom.ker_eq_bot_iff φ).2 h)

/-- The rational Alexander module of the unknot is zero, for each of the two abelianisation
maps. -/
theorem subsingleton_unknot (x : ↥(Knot.unknot.toSphere.carrierᶜ))
    (φ : FundamentalGroup ↥(Knot.unknot.toSphere.carrierᶜ) x →* Multiplicative ℤ)
    (hφ : Alexander.IsAbelianizationMap φ) :
    Subsingleton (rationalAlexanderModule φ hφ.1) := by
  refine Alexander.subsingleton_rationalModule_of_ker_eq_bot φ hφ.1 ?_
  rw [hφ.2, commutator_eq_closure, Subgroup.closure_eq_bot_iff]
  rintro _ ⟨a, b, rfl⟩
  exact commutatorElement_eq_one_iff_mul_comm.2 (Knot.unknotGroup_mul_comm x a b)

/-- The rational Alexander module of the trefoil knot is not zero. -/
theorem not_subsingleton_trefoil (h : Int.gcd 2 3 = 1)
    (x : ↥(Knot.torusKnot 2 3 h).complement)
    (φ : FundamentalGroup ↥(Knot.torusKnot 2 3 h).complement x →* Multiplicative ℤ)
    (hφ : Alexander.IsAbelianizationMap φ) :
    ¬ Subsingleton (rationalAlexanderModule φ hφ.1) := by
  intro hsub
  have : Subsingleton (Alexander.rationalModule φ hφ.1) := hsub
  have hP := _root_.Module.isPresentationMatrix_zero_of_subsingleton ℚ[T;T⁻¹]
    (Alexander.rationalModule φ hφ.1)
  have hG : Alexander.IsRationalAlexanderPolynomialOfGroup
      (FundamentalGroup ↥(Knot.torusKnot 2 3 h).complement x) 1 (1 : ℚ[T;T⁻¹]) := by
    refine ⟨φ, hφ.1, Alexander.map_eq_one_iff_isOfFinOrder_of_ker_eq_commutator hφ.2,
      ⟨0, 0, 0, hP, ?_⟩, map_one _, by simp⟩
    rw [hP.span_minors_eq_top_of_subsingleton, Ideal.map_top, Ideal.span_singleton_one]
  obtain ⟨Δ₀, hn, he⟩ :=
    (Alexander.isRationalAlexanderPolynomialOfGroup_knot_iff _ x 1).1 hG
  have hΔ : Δ₀ = T 1 - 1 + T (-1) :=
    (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h Δ₀).1 hn
  subst hΔ
  have h3 := congrArg (eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)) he
  simp only [map_add, map_sub, map_one, LaurentPolynomial.mapRingHom_T,
    Alexander.squareVariable_T] at h3
  simp at h3
  norm_num at h3

/-- The determinant of a square presentation matrix kills the module that it presents. -/
theorem det_smul_eq_zero_of_equiv {R M : Type*} [CommRing R] [AddCommGroup M] [_root_.Module R M]
    {n : ℕ} {P : Matrix (Fin n) (Fin n) R}
    (e : M ≃ₗ[R] (Fin n → R) ⧸ LinearMap.range P.mulVecLin) (a : M) : P.det • a = 0 := by
  refine e.injective ?_
  rw [map_smul, map_zero]
  obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ (e a)
  rw [← hw, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨P.adjugate.mulVec w, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec]⟩

/-- The polynomial `T - 1 + T⁻¹` of the trefoil knot kills its rational Alexander module. -/
theorem trefoilPolynomial_smul_eq_zero (h : Int.gcd 2 3 = 1)
    (x : ↥(Knot.torusKnot 2 3 h).complement)
    (φ : FundamentalGroup ↥(Knot.torusKnot 2 3 h).complement x →* Multiplicative ℤ)
    (hφ : Alexander.IsAbelianizationMap φ) (y : rationalAlexanderModule φ hφ.1) :
    (T 1 - 1 + T (-1) : ℚ[T;T⁻¹]) • y = 0 := by
  obtain ⟨n, P, ⟨e⟩, hord⟩ :=
    Alexander.Module.exists_square_presentation_of_knot (Knot.torusKnot 2 3 h) x
      (MulEquiv.refl (FundamentalGroup ↥(Knot.torusKnot 2 3 h).complement x)) φ hφ.1
  have hΔ := ((Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h
    (T 1 - 1 + T (-1))).2 rfl).1
  have hdet : Alexander.IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement P.det :=
    ⟨hΔ.1, x, φ, hφ.1, hφ.2, hord⟩
  have hdvd : P.det ∣ T 1 - 1 + T (-1) := by
    rcases hdet.associated_or hΔ with ha | ha
    · exact ha.dvd
    · have hi : LaurentPolynomial.invert (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = T 1 - 1 + T (-1) := by
        rw [map_add, map_sub, map_one, invert_T, invert_T, neg_neg]
        ring
      rw [hi] at ha
      exact ha.dvd
  have hkill : ∀ a : Alexander.Module φ hφ.1, (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) • a = 0 := fun a => by
    obtain ⟨q, hq⟩ := hdvd
    have h0 : P.det • a = 0 := det_smul_eq_zero_of_equiv e a
    exact (congrArg (· • a) (hq.trans (mul_comm P.det q))).trans
      ((mul_smul q P.det a).trans ((congrArg (q • ·) h0).trans (smul_zero q)))
  have hmap : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (T 1 - 1 + T (-1)) =
      T 1 - 1 + T (-1) := by
    simp only [map_add, map_sub, map_one, LaurentPolynomial.mapRingHom_T]
  exact hmap ▸ mapRingHom_smul_eq_zero φ hφ.1 _ hkill y

/-- The rational Alexander module of a tame knot is a finitely generated torsion module on which
multiplication by `1 - T` is an isomorphism. -/
theorem tameKnot_finite_torsion_bijective
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : Knot.IsTameKnot K) (x : ↥Kᶜ)
    (φ : FundamentalGroup ↥Kᶜ x →* Multiplicative ℤ) (hφ : Alexander.IsAbelianizationMap φ) :
    _root_.Module.Finite ℚ[T;T⁻¹] (rationalAlexanderModule φ hφ.1) ∧
      (∃ p : ℚ[T;T⁻¹], p ≠ 0 ∧ ∀ y : rationalAlexanderModule φ hφ.1, p • y = 0) ∧
      Function.Bijective fun y : rationalAlexanderModule φ hφ.1 =>
        (1 - T 1 : ℚ[T;T⁻¹]) • y := by
  have hfin := Alexander.Module.finite_of_isTameKnot hK x φ hφ.1
  have hfinQ : _root_.Module.Finite ℚ[T;T⁻¹] (rationalAlexanderModule φ hφ.1) := by
    let _ : Algebra ℤ[T;T⁻¹] ℚ[T;T⁻¹] :=
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).toAlgebra
    exact _root_.Module.Finite.base_change ℤ[T;T⁻¹] ℚ[T;T⁻¹] (Alexander.Module φ hφ.1)
  obtain ⟨-, n, P, ⟨e⟩, -, hP⟩ :=
    Alexander.Module.exists_square_presentation_of_isTameKnot hK x φ hφ.1
  refine ⟨hfinQ, ⟨AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) P.det, fun h => ?_,
    mapRingHom_smul_eq_zero φ hφ.1 _ (det_smul_eq_zero_of_equiv e)⟩, ?_⟩
  · have h0 : P.det = 0 := by
      ext m
      have hm := congrArg (fun f : ℚ[T;T⁻¹] => f.coeff m) h
      simpa using hm
    have h1 := hP.eval₂_one_of_isTameKnot hK
    rw [h0, map_zero] at h1
    simp at h1
  · have hb := Alexander.Module.bijective_one_sub_T_smul φ hφ.1 hφ.2
    have hmap : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (1 - T 1) = 1 - T 1 := by
      rw [map_sub, map_one, LaurentPolynomial.mapRingHom_T]
    have hs := surjective_mapRingHom_smul φ hφ.1 (1 - T 1) hb.2
    rw [hmap] at hs
    exact bijective_smul_of_surjective hfinQ hs

/-- The group of the trefoil knot has an abelianisation map, at every base point, and its rational
Alexander module for that map is not zero. -/
theorem exists_not_subsingleton_trefoil (h : Int.gcd 2 3 = 1)
    (x : ↥(Knot.torusKnot 2 3 h).complement) :
    ∃ (φ : FundamentalGroup ↥(Knot.torusKnot 2 3 h).complement x →* Multiplicative ℤ)
      (hφ : Alexander.IsAbelianizationMap φ),
      ¬ Subsingleton (rationalAlexanderModule φ hφ.1) := by
  obtain ⟨φ, hφ, hker, -⟩ :=
    (((Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h
      (T 1 - 1 + T (-1))).2 rfl).1).forall_basepoint x
  exact ⟨φ, ⟨hφ, hker⟩, not_subsingleton_trefoil h x φ ⟨hφ, hker⟩⟩

/-- The module `ℤ[T;T⁻¹] ⧸ (T - 2)`, the group `ℤ[1/2]` on which `T` doubles. -/
abbrev doublingModule : Type := ℤ[T;T⁻¹] ⧸ Ideal.span {(T 1 - C 2 : ℤ[T;T⁻¹])}

/-- For the semidirect product of `ℤ[T;T⁻¹] ⧸ (T - 2)` by `ℤ`, with its projection onto `ℤ`, the
variable acts on the rational Alexander module as `2`, that module is not zero, and so the
variable does not act as `1 / 2`. -/
theorem doubling :
    (∀ y : rationalAlexanderModule
        (rightHom : Multiplicative doublingModule ⋊[Alexander.monomialAut doublingModule]
          Multiplicative ℤ →* Multiplicative ℤ) rightHom_surjective,
      (T 1 - C 2 : ℚ[T;T⁻¹]) • y = 0) ∧
      ∃ y : rationalAlexanderModule
        (rightHom : Multiplicative doublingModule ⋊[Alexander.monomialAut doublingModule]
          Multiplicative ℤ →* Multiplicative ℤ) rightHom_surjective,
      y ≠ 0 ∧ (C 2 * T 1 - 1 : ℚ[T;T⁻¹]) • y ≠ 0 := by
  obtain ⟨ι, -, -, hker⟩ := exists_isRationalisation
    (rightHom : Multiplicative doublingModule ⋊[Alexander.monomialAut doublingModule]
      Multiplicative ℤ →* Multiplicative ℤ) rightHom_surjective
  let e := Alexander.Module.ofSplitModule doublingModule
  have hmap : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (T 1 - C 2) = T 1 - C 2 := by
    have h := Alexander.mapRingHom_C_mul_T 2 0
    rw [T_zero, mul_one, T_zero, mul_one] at h
    rw [map_sub, h, LaurentPolynomial.mapRingHom_T]
    norm_num
  have hkill : ∀ a : Alexander.Module
      (rightHom : Multiplicative doublingModule ⋊[Alexander.monomialAut doublingModule]
        Multiplicative ℤ →* Multiplicative ℤ) rightHom_surjective,
      (T 1 - C 2 : ℤ[T;T⁻¹]) • a = 0 := fun a => by
    refine e.injective ?_
    rw [map_smul, map_zero]
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (e a)
    rw [← hp, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hT : ∀ y, (T 1 - C 2 : ℚ[T;T⁻¹]) • y = (0 : rationalAlexanderModule
      (rightHom : Multiplicative doublingModule ⋊[Alexander.monomialAut doublingModule]
        Multiplicative ℤ →* Multiplicative ℤ) rightHom_surjective) :=
    fun y => hmap ▸ mapRingHom_smul_eq_zero _ _ _ hkill y
  have hone : ι (e.symm 1) ≠ 0 := fun h0 => by
    obtain ⟨n, hn, h⟩ := (hker _).1 h0
    have h1 := congrArg e h
    rw [map_nsmul, e.apply_symm_apply, map_zero, nsmul_one, ← map_natCast (Ideal.Quotient.mk _),
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
    have h2 := map_dvd (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h1
    simp [map_ofNat] at h2
    exact hn.ne' h2
  refine ⟨hT, ι (e.symm 1), hone, fun h => hone ?_⟩
  have h3 : (C 3 : ℚ[T;T⁻¹]) • ι (e.symm 1) = 0 := by
    have hC : (C 3 : ℚ[T;T⁻¹]) = (C 2 * T 1 - 1) - C 2 * (T 1 - C 2) := by
      rw [mul_sub, ← map_mul, sub_sub_sub_cancel_left, ← map_one C, ← map_sub]
      norm_num
    rw [hC, sub_smul, h, mul_smul, hT, smul_zero, sub_zero]
  exact ((isUnit_iff_ne_zero.2 (by norm_num : (3 : ℚ) ≠ 0)).map C).smul_eq_zero.1 h3

end StandardForms.LevineModules.Sanity
