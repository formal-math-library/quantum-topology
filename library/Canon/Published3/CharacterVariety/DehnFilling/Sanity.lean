import Canon.Lemmas.Links3.CharacterVariety.DehnFilling
import Canon.Published3.CharacterVariety.DehnFilling
import Canon.Published3.CharacterVariety.TorusKnotSlope.Sanity

/-!
# Tests of the characters of a Dehn filling
-/

namespace Published3.CharacterVariety.DehnFillingSanity

open _root_.CharacterVariety Matrix

variable {G : Type*} [Group G]

/-! ### The group of the filling -/

/-- The characters of the filling are those of the representations that send `s` to the
identity. -/
theorem mem_iff_exists_apply_eq_one (s : G) (χ : characterSet G) :
    χ ∈ fillingCharacters s ↔
      ∃ σ : G →* SpecialLinearGroup (Fin 2) ℂ, σ s = 1 ∧ character σ = χ.1 := by
  obtain ⟨_, ρ, rfl⟩ := χ
  refine ⟨fun h => exists_apply_eq_one h, ?_⟩
  rintro ⟨σ, hs, hσ : character σ = character ρ⟩ g
  change character ρ (g * s) = character ρ g
  rw [← hσ, character, map_mul, hs, mul_one, character]

/-- They are the characters of the group of the filling, the quotient of `G` by `s`. -/
theorem mem_iff_exists_quotient (s : G) (χ : characterSet G) :
    χ ∈ fillingCharacters s ↔
      ∃ ψ : characterSet (G ⧸ Subgroup.normalClosure {s}), ∀ g : G, ψ.1 g = χ.1 g := by
  rw [mem_iff_exists_apply_eq_one]
  constructor
  · rintro ⟨σ, hs, hσ⟩
    have hle : Subgroup.normalClosure {s} ≤ σ.ker :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hs)
    exact ⟨characterMapB (QuotientGroup.lift _ σ hle), fun g => congrFun hσ g⟩
  · rintro ⟨⟨_, τ, rfl⟩, hψ⟩
    refine ⟨τ.comp (QuotientGroup.mk' _), ?_, funext hψ⟩
    have hs : s ∈ Subgroup.normalClosure {s} := Subgroup.subset_normalClosure rfl
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff s).2 hs, map_one]

/-- Filling along a trivial curve imposes no condition. -/
theorem fillingCharacters_one : fillingCharacters (1 : G) = Set.univ :=
  Set.eq_univ_of_forall fun χ g => by rw [mul_one]

/-- The filling of a torus knot exterior along the meridian is the 3-sphere: the only character is
the trivial one, with the value `2` everywhere. -/
theorem mem_meridian_iff (n : ℤ) (χ : characterSet (TorusKnotGroup n)) :
    χ ∈ fillingCharacters (torusKnotSlope n 1 0) ↔ ∀ g, χ.1 g = 2 := by
  rw [TorusKnotSlopeSanity.slope_one_zero]
  refine ⟨fun h g => ?_, fun h g => (h _).trans (h g).symm⟩
  obtain ⟨σ, hσ, hχ⟩ := (mem_iff_exists_apply_eq_one _ χ).1 h
  rw [← hχ, TorusKnotSlopeSanity.eq_one_of_map_meridian n σ hσ]
  simp [character]

/-! ### Abelian characters -/

/-- The diagonal matrix with the entries `t` and `t⁻¹`. -/
private def diag : ℂˣ →* SpecialLinearGroup (Fin 2) ℂ where
  toFun t := sl2Diag (t : ℂ) (t⁻¹ : ℂˣ) (Units.mul_inv t)
  map_one' := Subtype.ext (by
    rw [coe_sl2Diag, inv_one, Units.val_one, SpecialLinearGroup.coe_one, Matrix.one_fin_two])
  map_mul' t t' := by
    rw [sl2Diag_mul]
    congr 1
    rw [mul_inv, Units.val_mul]

/-- The abelian characters of the filling are the functions `u + u⁻¹` for the homomorphisms `u` of
`G` to the nonzero complex numbers that send `s` to `1`. -/
theorem mem_abelian_iff (s : G) (χ : characterSet G) :
    χ ∈ abelianFillingCharacters s ↔
      ∃ u : G →* ℂˣ, u s = 1 ∧ ∀ g, χ.1 g = (u g : ℂ) + ((u g)⁻¹ : ℂˣ) := by
  constructor
  · rintro ⟨h, ρ, hρ, hχ⟩
    have h2 : character ρ s = 2 := by
      have h1 := h 1
      change χ.1 (1 * s) = χ.1 1 at h1
      rw [← hχ, one_mul] at h1
      rw [h1]
      simp [character]
    obtain ⟨σ, hσ, hs, hσρ⟩ := exists_diagonal_apply_eq_one hρ h2
    let v : G →* ℂ :=
      { toFun := fun g => (σ g).1 0 0
        map_one' := by simp
        map_mul' := fun g h => by simp [Matrix.mul_apply, (hσ g).1] }
    refine ⟨v.toHomUnits, Units.ext ?_, fun g => ?_⟩
    · change (σ s).1 0 0 = 1
      rw [hs]
      simp
    · have hdet := sl2_det_eq (σ g)
      rw [(hσ g).1, zero_mul, sub_zero] at hdet
      have hinv : (((v.toHomUnits g)⁻¹ : ℂˣ) : ℂ) = (σ g).1 1 1 := by
        rw [Units.val_inv_eq_inv_val]
        exact inv_eq_of_mul_eq_one_right hdet
      rw [hinv, ← hχ, ← hσρ]
      exact Matrix.trace_fin_two _
  · rintro ⟨u, hs, hχ⟩
    have hc : character (diag.comp u) = χ.1 := funext fun g =>
      (trace_sl2Diag _ _ (Units.mul_inv (u g))).trans (hχ g).symm
    refine ⟨(mem_iff_exists_apply_eq_one s χ).2 ⟨diag.comp u, ?_, hc⟩,
      diag.comp u, fun g h => ?_, hc⟩
    · rw [MonoidHom.comp_apply, hs, map_one]
    · simp only [MonoidHom.comp_apply]
      rw [← map_mul, mul_comm, map_mul]

/-- The homomorphism of the group of the torus knot to the nonzero complex numbers that sends the
meridian to `t`. -/
private def homOf (n : ℤ) (t : ℂˣ) : TorusKnotGroup n →* ℂˣ :=
  PresentedGroup.toGroup (f := ![t ^ (2 * n + 1), t ^ 2]) <| by
    rintro r (rfl : r = _)
    simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_eq_one, ← zpow_natCast, ← zpow_mul]
    rw [mul_comm]

private theorem homOf_zero (n : ℤ) (t : ℂˣ) : homOf n t (PresentedGroup.of 0) = t ^ (2 * n + 1) :=
  PresentedGroup.toGroup.of _

private theorem homOf_one (n : ℤ) (t : ℂˣ) : homOf n t (PresentedGroup.of 1) = t ^ 2 :=
  PresentedGroup.toGroup.of _

private theorem zpow_aux {A : Type*} [CommGroup A] (t : A) (n : ℤ) :
    t ^ (2 * n + 1) * ((t ^ 2) ^ n)⁻¹ = t := by
  rw [← zpow_natCast, ← zpow_mul, Nat.cast_two, zpow_add, zpow_one, mul_right_comm,
    mul_inv_cancel, one_mul]

private theorem homOf_meridian (n : ℤ) (t : ℂˣ) : homOf n t (TorusKnotGroup.meridian n) = t := by
  have h := congrArg (homOf n t) (TorusKnotSlopeSanity.meridian_mul n)
  rw [map_mul, map_zpow, homOf_zero, homOf_one, ← eq_mul_inv_iff_mul_eq] at h
  exact h.trans (zpow_aux t n)

private theorem eq_homOf (n : ℤ) (u : TorusKnotGroup n →* ℂˣ) :
    u = homOf n (u (TorusKnotGroup.meridian n)) := by
  obtain ⟨h0, h1⟩ := TorusKnotSlopeSanity.map_generators n u
  refine PresentedGroup.ext fun i => ?_
  fin_cases i
  · exact h0.trans (homOf_zero n _).symm
  · exact h1.trans (homOf_one n _).symm

/-- The first homology of the filling of slope `p/q` is cyclic of order `|p|`, so it has
`⌊|p|/2⌋ + 1` abelian characters. -/
theorem ncard_abelian (n p q : ℤ) (hp : p ≠ 0) :
    (abelianFillingCharacters (torusKnotSlope n p q)).ncard = p.natAbs / 2 + 1 := by
  have hN : p.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hp
  have : NeZero p.natAbs := ⟨hN⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂˣ, IsPrimitiveRoot z p.natAbs := by
    have h := Complex.isPrimitiveRoot_exp p.natAbs hN
    exact ⟨Units.mk0 _ (Complex.exp_ne_zero _), IsPrimitiveRoot.coe_units_iff.1 h⟩
  have hpow (t : ℂˣ) : t ^ p = 1 ↔ t ^ p.natAbs = 1 := by
    rcases Int.natAbs_eq p with h | h
    · conv_lhs => rw [h, zpow_natCast]
    · conv_lhs => rw [h, zpow_neg, zpow_natCast, inv_eq_one]
  -- the character of the homomorphism that sends the meridian to a power of `z`
  let F : ℕ → characterSet (TorusKnotGroup n) := fun k =>
    characterMapB (diag.comp (homOf n (z ^ k)))
  have hF (k : ℕ) (g : TorusKnotGroup n) :
      (F k).1 g = (homOf n (z ^ k) g : ℂ) + ((homOf n (z ^ k) g)⁻¹ : ℂˣ) :=
    trace_sl2Diag _ _ (Units.mul_inv _)
  have himage : abelianFillingCharacters (torusKnotSlope n p q) =
      F '' (Finset.range (p.natAbs / 2 + 1) : Set ℕ) := by
    ext χ
    rw [mem_abelian_iff]
    constructor
    · rintro ⟨u, hs, hχ⟩
      rw [TorusKnotSlopeSanity.map_slope, hpow] at hs
      obtain ⟨i, hi, hzi⟩ := hz.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity _ _).2 hs)
      have hu : u = homOf n (z ^ i) := by rw [hzi]; exact eq_homOf n u
      rcases Nat.lt_or_ge i (p.natAbs / 2 + 1) with h | h
      · refine ⟨i, by simpa using h, Subtype.ext (funext fun g => ?_)⟩
        rw [hF, hχ, hu]
      · refine ⟨p.natAbs - i, ?_, Subtype.ext (funext fun g => ?_)⟩
        · rw [Finset.coe_range, Set.mem_Iio]
          omega
        · have hinv : z ^ (p.natAbs - i) = (u (TorusKnotGroup.meridian n))⁻¹ := by
            rw [← hzi, eq_inv_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel hi.le, hz.pow_eq_one]
          have hu' : homOf n (z ^ (p.natAbs - i)) = u⁻¹ := by
            rw [hinv, eq_homOf n u⁻¹, MonoidHom.inv_apply]
          rw [hF, hχ, hu', MonoidHom.inv_apply, inv_inv, add_comm]
    · rintro ⟨k, -, rfl⟩
      refine ⟨homOf n (z ^ k), ?_, hF k⟩
      rw [TorusKnotSlopeSanity.map_slope, homOf_meridian, hpow, ← pow_mul, mul_comm, pow_mul,
        hz.pow_eq_one, one_pow]
  have hinj : Set.InjOn F (Finset.range (p.natAbs / 2 + 1) : Set ℕ) := by
    intro k hk l hl hkl
    rw [Finset.coe_range, Set.mem_Iio] at hk hl
    have h := congrFun (congrArg Subtype.val hkl) (TorusKnotGroup.meridian n)
    rw [hF, hF, homOf_meridian, homOf_meridian] at h
    have h' : (((z ^ k : ℂˣ) : ℂ) - (z ^ l : ℂˣ)) * ((z ^ k : ℂˣ) * (z ^ l : ℂˣ) - 1) = 0 := by
      have hk1 := Units.mul_inv (z ^ k)
      have hl1 := Units.mul_inv (z ^ l)
      linear_combination ((z ^ k : ℂˣ) : ℂ) * (z ^ l : ℂˣ) * h - ((z ^ l : ℂˣ) : ℂ) * hk1 +
        ((z ^ k : ℂˣ) : ℂ) * hl1
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact hz.pow_inj (by omega) (by omega) (Units.ext (sub_eq_zero.1 h1))
    · have h2 : z ^ (k + l) = 1 := by
        rw [pow_add]
        exact Units.ext (sub_eq_zero.1 h1)
      have h3 := (hz.pow_eq_one_iff_dvd _).1 h2
      rcases Nat.eq_zero_or_pos (k + l) with h4 | h4
      · omega
      · have := Nat.le_of_dvd h4 h3
        omega
  rw [himage, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_range]

/-- The image `[[0, i], [i, 0]]` of `a` in a representation of the group of the trefoil. -/
private def matA : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, Complex.I; Complex.I, 0], by simp [Matrix.det_fin_two]⟩

/-- The image `[[1, -1], [1, 0]]` of `b` in a representation of the group of the trefoil. -/
private def matB : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private theorem matA_sq : matA ^ 2 = -1 := by
  apply Subtype.ext
  rw [sq, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one,
    matA, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp

private theorem matB_cube : matB ^ 3 = -1 := by
  apply Subtype.ext
  rw [pow_succ, sq, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one, matB, Matrix.mul_fin_two,
    Matrix.mul_fin_two, Matrix.one_fin_two]
  simp

private theorem meridian_sq : (matA * matB⁻¹) ^ 2 = -1 := by
  apply Subtype.ext
  rw [sq, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one, matA, matB, Matrix.adjugate_fin_two_of,
    Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp

private theorem trace_commutator : Matrix.trace (matA * matB * matA⁻¹ * matB⁻¹).1 = -1 := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_inv, matA, matB, Matrix.adjugate_fin_two_of,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two,
    Matrix.trace_fin_two_of]
  simp

/-- The filling of slope `4` of the trefoil has a character that is not abelian. -/
theorem not_abelian : ∃ χ : characterSet (TorusKnotGroup 1),
    χ ∈ fillingCharacters (torusKnotSlope 1 4 1) ∧
      χ ∉ abelianFillingCharacters (torusKnotSlope 1 4 1) := by
  let ρ : TorusKnotGroup 1 →* SpecialLinearGroup (Fin 2) ℂ :=
    PresentedGroup.toGroup (f := ![matA, matB]) <| by
      rintro r (rfl : r = _)
      have h : matA ^ 2 * (matB ^ 3)⁻¹ = 1 := by
        rw [matA_sq, matB_cube, mul_inv_cancel]
      simpa using h
  have h0 : ρ (PresentedGroup.of 0) = matA := PresentedGroup.toGroup.of _
  have h1 : ρ (PresentedGroup.of 1) = matB := PresentedGroup.toGroup.of _
  have hm : ρ (TorusKnotGroup.meridian 1) = matA * matB⁻¹ := by
    have h := congrArg ρ (TorusKnotSlopeSanity.meridian_mul 1)
    rw [map_mul, map_zpow, zpow_one, h0, h1] at h
    exact eq_mul_inv_of_mul_eq h
  refine ⟨characterMapB ρ, (mem_iff_exists_apply_eq_one _ _).2 ⟨ρ, ?_, rfl⟩, fun h => ?_⟩
  · change ρ (TorusKnotGroup.meridian 1 ^ (4 : ℤ) *
      (PresentedGroup.of 0 ^ 2 * TorusKnotGroup.meridian 1 ^ (-4 * 1 - 2 : ℤ)) ^ (1 : ℤ)) = 1
    have h4 : (matA * matB⁻¹) ^ (4 : ℤ) = 1 := by
      have h : (matA * matB⁻¹) ^ (2 * 2) = 1 := by rw [pow_mul, meridian_sq, neg_one_sq]
      exact_mod_cast h
    have h6 : (matA * matB⁻¹) ^ (-4 * 1 - 2 : ℤ) = -1 := by
      have h : (matA * matB⁻¹) ^ (2 * 3) = -1 := by
        rw [pow_mul, meridian_sq, pow_succ, neg_one_sq, one_mul]
      have he : (-4 * 1 - 2 : ℤ) = -((2 * 3 : ℕ) : ℤ) := by norm_num
      rw [he, zpow_neg, zpow_natCast, h, inv_neg_one]
    rw [zpow_one, map_mul, map_mul, map_pow, map_zpow, map_zpow, h0, hm, h4, h6, matA_sq, one_mul,
      neg_one_mul, neg_neg]
  · obtain ⟨u, -, hu⟩ := (mem_abelian_iff _ _).1 h
    have h2 : Matrix.trace (ρ (PresentedGroup.of 0 * PresentedGroup.of 1 *
        (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 1)⁻¹)).1 = _ := hu _
    have hu1 : u (PresentedGroup.of 0 * PresentedGroup.of 1 *
        (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 1)⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
    rw [hu1, map_mul, map_mul, map_mul, map_inv, map_inv, h0, h1, trace_commutator] at h2
    norm_num at h2

end Published3.CharacterVariety.DehnFillingSanity
