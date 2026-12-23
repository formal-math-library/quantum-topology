import Canon.Lemmas.ModularExtension.Sixteen.Std
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.StandardForms.SixteenFold.QuantumDouble
import Canon.Lemmas.TensorCat.GaussSum
import Canon.ModularExtension.SixteenFold.Proofs
import Canon.StandardForms.SixteenFold.Proofs.Kinds
import Canon.StandardForms.SixteenFold.Statements

/-!
# The sixteen-fold way in standard form: proof

Every category of the statement is placed by its braiding invariant, a sixteenth root of unity,
which is the central charge of its positive twist, a Witt invariant and a complete one.
-/

universe v u v' u'

namespace StandardForms.SixteenFold

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.Sixteen
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- The earlier sixteen-fold way for a positive ribbon structure: its twist is that of a
positive spherical structure. -/
theorem exists_charge_data {θ : 𝟭 C ≅ 𝟭 C} (hpos : IsPositiveTwist (RingHom.id ℂ) θ)
    (ι : SVec.1 ⥤ C) [ι.Braided] (hι : IsMinimalExtension ι) :
    ribbonScalarDim ℂ θ (ι.obj SVec.fermion) = 1 ∧
    twistScalar ℂ θ (ι.obj SVec.fermion) = -1 ∧
    ∀ n : ℤ, centralCharge (RingHom.id ℂ) θ =
        Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8) →
      (Odd n → ∀ σ : C, Simple σ → IsEmpty (σ ≅ 𝟙_ C) →
        IsEmpty (σ ≅ ι.obj SVec.fermion) → ribbonScalarDim ℂ θ σ = Real.sqrt 2 ∧
          twistScalar ℂ θ σ = centralCharge (RingHom.id ℂ) θ) ∧
      ((16 : ℤ) ∣ n → IsBraidedEquivalent ℂ C ToricCode.1) ∧
      ((16 : ℤ) ∣ n - 8 → IsBraidedEquivalent ℂ C ThreeFermion.1) := by
  let P : PivotalCategoryB C := twistPivotal θ hpos.1.2.1
  have hs : IsPositiveSpherical maxCyclotomicReal.toReal C :=
    (isPositiveSpherical_toReal_twistPivotal_iff hpos.1).2 hpos
  have hP : pivotalTwist C pivotalIso pivotalIso_naturality = θ :=
    hpos.1.2.1.pivotalTwist_twistPivotal
  have h := minimalExtension_sVec_of_centralCharge_proved
    (hP.symm ▸ hpos.isModular hι.hasTrivialMugerCenter) hs ι hι
  rw [hP] at h
  obtain ⟨hd, ht, -, -, hn⟩ := h
  refine ⟨hd, ht, fun n h => ?_⟩
  obtain ⟨hodd, -, h0, h8⟩ := hn n h
  refine ⟨fun ho σ hσ hσ1 hσψ => ?_, h0, h8⟩
  obtain ⟨-, -, s, hs, hall, -, hds, hts⟩ := hodd ho
  rcases hall σ hσ with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
  · exact (hσ1.false u).elim
  · exact (hσψ.false u).elim
  · rw [ribbonScalarDim_eq_of_iso ℂ θ u, twistScalar_eq_of_iso ℂ θ u, hds, hts, h]
    exact ⟨rfl, rfl⟩

end

/-- The exponent of a sixteenth root of unity with denominator sixteen, as a half-eighth. -/
theorem exp_sixteenth_eq (n : ZMod 16) :
    Complex.exp (2 * Real.pi * Complex.I * n.val / 16) =
      Complex.exp (2 * Real.pi * Complex.I * (((n.val : ℤ) : ℂ) / 2) / 8) := by
  push_cast
  congr 1
  ring

/-- The parity of the exponent of a sixteenth root of unity is read off its eighth power. -/
theorem exp_sixteenth_pow_eight (n : ZMod 16) :
    (Complex.exp (2 * Real.pi * Complex.I * n.val / 16) ^ 8 = 1 ↔ Even n.val) ∧
      (Complex.exp (2 * Real.pi * Complex.I * n.val / 16) ^ 8 = -1 ↔ Odd n.val) := by
  have h : Complex.exp (2 * Real.pi * Complex.I * n.val / 16) ^ 8 = (-1) ^ n.val := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h]
  rcases Nat.even_or_odd n.val with hn | hn
  · simp [hn.neg_one_pow, hn, Nat.not_odd_iff_even.2 hn]
    norm_num
  · simp [hn.neg_one_pow, hn, Nat.not_even_iff_odd.2 hn]
    norm_num

open Classical in
/-- **The sixteen-fold way in standard form** (Lan–Kong–Wen, Theorem 4.25).

Route: the source proves nothing itself. It quotes [Kit1], [DGNO2, Props. B.5, B.14, B.20, Cors.
B.12, B.13, B.21] for the Ising categories, [DGNO2, Example A.10, Lemma A.11] for the pointed
ones and [DGNO2, DMNO] for the Witt classes. Departures: none of these is quoted. Uniqueness of
the positive ribbon structure is `TensorCat.IsPositiveTwist.eq_of_isPremodular`, its existence
`TensorCat.IsMinimalExtension.exists_isPositiveTwist`; dimensions, twists, toric code and three
fermions come from the earlier form `TensorCat.minimalExtension_sVec_of_centralCharge_proved`.
A category `I_ζ` or `C(G_κ, q_κ)` gets an embedding of super vector spaces from its fermion
(`exists_minimalExtension_of_ising`, `exists_minimalExtension_of_pointed`), and it is classified
by the braiding invariant `ε ζ⁻¹`, respectively `κ` (`IsIsingCategory.exists_minimalExtension`,
`IsPointedCategory.exists_minimalExtension`): equal invariants give a braided equivalence
(`exists_equivalence_of_invariant_eq`, from `TensorCat.IsMinimalExtension.hasType`), the matrix
models `TensorCat.Sixteen.std` give existence, and the invariant is the central charge
(`TensorCat.IsMinimalExtension.centralCharge_eq_of_isPositiveTwist`), hence is unchanged by
braided and by Witt equivalence (`invariant_eq_of_isBraidedEquivalent`,
`invariant_eq_of_isWittEquivalent`). The toric code is the Drinfeld centre by
`isBraidedEquivalent_toricCode_drinfeldCenter`. -/
theorem minimalExtension_sVec_classification_proved :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] (ι : SVec.1 ⥤ C) [ι.Braided],
      IsMinimalExtension ι → IsPseudounitary C ∧
      ∃ θ : 𝟭 C ≅ 𝟭 C, IsPositiveTwist (RingHom.id ℂ) θ ∧
        (∀ θ' : 𝟭 C ≅ 𝟭 C, IsPositiveTwist (RingHom.id ℂ) θ' → θ' = θ) ∧
        IsModular ℂ θ ∧
        ribbonScalarDim ℂ θ (ι.obj SVec.fermion) = 1 ∧
        twistScalar ℂ θ (ι.obj SVec.fermion) = -1 ∧
        ∃ n : ZMod 16,
          centralCharge (RingHom.id ℂ) θ = Complex.exp (2 * Real.pi * Complex.I * n.val / 16) ∧
          (∀ m : ZMod 16, centralCharge (RingHom.id ℂ) θ =
            Complex.exp (2 * Real.pi * Complex.I * m.val / 16) → m = n) ∧
          ((∃ ζ : ℂ, ζ ^ 8 = -1 ∧ IsIsingCategory C ζ) ↔ Odd n.val) ∧
          (∀ ζ ζ' : ℂ, IsIsingCategory C ζ → IsIsingCategory C ζ' → ζ = ζ') ∧
          (∀ ζ : ℂ, IsIsingCategory C ζ →
            ∀ σ : C, Simple σ → IsEmpty (σ ≅ 𝟙_ C) → IsEmpty (σ ≅ ι.obj SVec.fermion) →
              ribbonScalarDim ℂ θ σ = Real.sqrt 2 ∧
              twistScalar ℂ θ σ =
                (if ζ ^ 2 + ζ ^ (-2 : ℤ) = (Real.sqrt 2 : ℂ) then 1 else -1) * ζ⁻¹ ∧
              twistScalar ℂ θ σ = centralCharge (RingHom.id ℂ) θ) ∧
          ((∃ κ : ℂ, κ ^ 8 = 1 ∧ IsPointedCategory κ θ (ι.obj SVec.fermion)) ↔ Even n.val) ∧
          ∀ (κ : ℂ) (θ' : 𝟭 C ≅ 𝟭 C) (ψ : C), IsPointedCategory κ θ' ψ →
            κ = centralCharge (RingHom.id ℂ) θ ∧ Even n.val) ∧
    (∀ ζ : ℂ, ζ ^ 8 = -1 →
      ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
        (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C),
        IsIsingCategory C ζ) ∧
    (∀ κ : ℂ, κ ^ 8 = 1 →
      ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
        (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
        (θ : 𝟭 C ≅ 𝟭 C) (ψ : C), IsPointedCategory κ θ ψ) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C],
      (∀ ζ : ℂ, IsIsingCategory C ζ → IsPseudounitary C ∧
        ∃ (ι : SVec.1 ⥤ C) (_ : ι.Braided), IsMinimalExtension ι) ∧
      ∀ (κ : ℂ) (θ : 𝟭 C ≅ 𝟭 C) (ψ : C), IsPointedCategory κ θ ψ → IsPseudounitary C ∧
        (∃ (ι : SVec.1 ⥤ C) (_ : ι.Braided), IsMinimalExtension ι ∧
          Nonempty (ι.obj SVec.fermion ≅ ψ)) ∧
        (κ = 1 → IsBraidedEquivalent ℂ C ToricCode.1 ∧ IsToricCode C) ∧
        (κ = -1 → IsBraidedEquivalent ℂ C ThreeFermion.1)) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C]
      (D : Type u') [Category.{v'} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
      [BraidedCategory D] [RightRigidCategory D],
      (∀ ζ : ℂ, IsIsingCategory C ζ → IsIsingCategory D ζ → IsBraidedEquivalent ℂ C D) ∧
      ∀ (κ : ℂ) (θ : 𝟭 C ≅ 𝟭 C) (ψ : C) (θ' : 𝟭 D ≅ 𝟭 D) (ψ' : D),
        IsPointedCategory κ θ ψ → IsPointedCategory κ θ' ψ' →
        ∃ (F : C ⥤ D) (_ : F.Braided), IsTensorFunctor ℂ F ∧ F.IsEquivalence ∧
          Nonempty (F.obj ψ ≅ ψ')) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C]
      (D : Type u') [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
      [BraidedCategory D] [RightRigidCategory D],
      (∀ ζ ζ' : ℂ, ζ ≠ ζ' → IsIsingCategory C ζ → IsIsingCategory D ζ' →
        ¬ IsBraidedEquivalent ℂ C D ∧ ¬ IsWittEquivalent ℂ C D) ∧
      (∀ (κ κ' : ℂ) (θ : 𝟭 C ≅ 𝟭 C) (ψ : C) (θ' : 𝟭 D ≅ 𝟭 D) (ψ' : D), κ ≠ κ' →
        IsPointedCategory κ θ ψ → IsPointedCategory κ' θ' ψ' →
        ¬ IsBraidedEquivalent ℂ C D ∧ ¬ IsWittEquivalent ℂ C D) ∧
      ∀ (ζ κ : ℂ) (θ : 𝟭 D ≅ 𝟭 D) (ψ : D), IsIsingCategory C ζ → IsPointedCategory κ θ ψ →
        ¬ IsBraidedEquivalent ℂ C D ∧ ¬ IsWittEquivalent ℂ C D) := by
  -- the sign and the parameter are recovered from the invariant
  have hinj : ∀ {ζ ζ' ε ε' : ℂ}, ζ ^ 8 = -1 → ζ' ^ 8 = -1 → (ε = 1 ∨ ε = -1) →
      (ε' = 1 ∨ ε' = -1) → ζ ^ 2 + (ζ ^ 2)⁻¹ = ε * (Real.sqrt 2 : ℝ) →
      ζ' ^ 2 + (ζ' ^ 2)⁻¹ = ε' * (Real.sqrt 2 : ℝ) → ε * ζ⁻¹ = ε' * ζ'⁻¹ → ζ = ζ' := by
    intro ζ ζ' ε ε' h h' hε hε' he he' heq
    have e₁ := (pow_eight_of_sign h hε).2
    have e₂ := (pow_eight_of_sign h' hε').2
    rw [heq] at e₁
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
    obtain rfl : ε = ε' := mul_right_cancel₀ hs (by rw [← he, ← e₁, e₂, he'])
    exact inv_injective (mul_left_cancel₀ (by rcases hε with rfl | rfl <;> norm_num) heq)
  refine ⟨fun C _ _ _ _ _ _ ι _ hι => ⟨isPseudounitary_of_isMinimalExtension hι, ?_⟩,
    fun ζ hζ => ?_, fun κ hκ => ?_,
    fun C _ _ _ _ _ _ => ⟨fun ζ h => ?_, fun κ θ ψ h => ?_⟩,
    fun C _ _ _ _ _ _ D _ _ _ _ _ _ => ⟨fun ζ h h' => ?_, fun κ θ ψ θ' ψ' h h' => ?_⟩,
    fun C _ _ _ _ _ _ D _ _ _ _ _ _ => ⟨fun ζ ζ' hne h h' => ?_,
      fun κ κ' θ ψ θ' ψ' hne h h' => ?_, fun ζ κ θ ψ h h' => ?_⟩⟩
  · obtain ⟨θ, hθ⟩ := hι.exists_isPositiveTwist
    have := hι.isFusion
    have huniq : ∀ θ' : 𝟭 C ≅ 𝟭 C, IsPositiveTwist (RingHom.id ℂ) θ' → θ' = θ := fun θ' hθ' =>
      IsPositiveTwist.eq_of_isPremodular hθ'.1 hθ.1 hθ' hθ
    obtain ⟨ξ, hξ⟩ := hι.exists_isInvariant
    have hc := hι.centralCharge_eq_of_isPositiveTwist hθ hξ
    obtain ⟨hd, ht, hdata⟩ := exists_charge_data hθ ι hι
    obtain ⟨i, hi, hi'⟩ := (Complex.isPrimitiveRoot_exp 16 (by norm_num)).eq_pow_of_pow_eq_one
      (hι.pow_sixteen_of_isInvariant hξ)
    have hval : (i : ZMod 16).val = i := ZMod.val_natCast_of_lt hi
    have hpow : ∀ m : ZMod 16, Complex.exp (2 * Real.pi * Complex.I * m.val / 16) =
        Complex.exp (2 * Real.pi * Complex.I / (16 : ℕ)) ^ m.val := fun m => by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hn : ξ = Complex.exp (2 * Real.pi * Complex.I * (i : ZMod 16).val / 16) := by
      rw [hpow, hval, hi']
    generalize (i : ZMod 16) = n at hn
    obtain ⟨hev, hod⟩ := exp_sixteenth_pow_eight n
    rw [← hn] at hev hod
    -- the invariant of any embedding into `C` is `ξ`
    have hany : ∀ (ι' : SVec.1 ⥤ C) [ι'.Braided], IsMinimalExtension ι' → ∀ {ξ' : ℂ},
        IsInvariant ι' ξ' → ξ' = ξ := fun ι' _ hι' ξ' h' =>
      (hι'.centralCharge_eq_of_isPositiveTwist hθ h').symm.trans hc
    have hIs : ∀ ζ, IsIsingCategory C ζ → ζ ^ 8 = -1 ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
        ζ ^ 2 + (ζ ^ 2)⁻¹ = ε * (Real.sqrt 2 : ℝ) ∧ ε * ζ⁻¹ = ξ ∧ ξ ^ 8 = -1 := by
      intro ζ hζ
      obtain ⟨ι', hB, hι', h8, ε, hε, he, h'⟩ := hζ.exists_minimalExtension
      have := hany ι' hι' h'
      exact ⟨h8, ε, hε, he, this, this ▸ (pow_eight_of_sign h8 hε).1⟩
    refine ⟨θ, hθ, huniq, hθ.isModular hι.hasTrivialMugerCenter, hd, ht, n, hc.trans hn,
      fun m hm => ?_, ⟨?_, fun ho => ?_⟩, fun ζ ζ' h h' => ?_, fun ζ hζ σ hσ hσ1 hσψ => ?_,
      ⟨?_, fun he => ⟨ξ, hev.2 he, isPointedCategory_of_isInvariant hι hξ (hev.2 he) hθ⟩⟩,
      fun κ θ' ψ h => ?_⟩
    · apply ZMod.val_injective
      refine (Complex.isPrimitiveRoot_exp 16 (by norm_num)).pow_inj m.val_lt n.val_lt ?_
      rw [← hpow, ← hpow, ← hm, hc, hn]
    · rintro ⟨ζ, -, hζ⟩
      obtain ⟨-, -, -, -, -, h8⟩ := hIs ζ hζ
      exact hod.1 h8
    · obtain ⟨ε, hε, he, -⟩ := exists_sign (hod.2 ho)
      exact ⟨_, (pow_eight_of_sign (hod.2 ho) hε).1,
        isIsingCategory_of_isInvariant hι hξ (hod.2 ho) hε he⟩
    · obtain ⟨h8, ε, hε, he, hx, -⟩ := hIs ζ h
      obtain ⟨h8', ε', hε', he', hx', -⟩ := hIs ζ' h'
      exact hinj h8 h8' hε hε' he he' (hx.trans hx'.symm)
    · obtain ⟨h8, ε, hε, he, hx, hx8⟩ := hIs ζ hζ
      obtain ⟨hdσ, htσ⟩ := (hdata n.val (by rw [hc, hn, exp_sixteenth_eq])).1
        (by exact_mod_cast hod.1 hx8) σ hσ hσ1 hσψ
      refine ⟨hdσ, ?_, htσ⟩
      rw [htσ, hc, ← hx]
      exact congrArg (· * ζ⁻¹) (ite_sign_eq h8 hε he).symm
    · rintro ⟨κ, hκ, h⟩
      obtain ⟨-, ι', hB, hι', -, h', -⟩ := h.exists_minimalExtension
      exact hev.1 (hany ι' hι' h' ▸ hκ)
    · obtain ⟨-, ι', hB, hι', -, h', hκ⟩ := h.exists_minimalExtension
      have := hany ι' hι' h'
      exact ⟨this.trans hc.symm, hev.1 (this ▸ hκ)⟩
  · exact exists_isIsingCategory hζ
  · -- existence of `C(G_κ, q_κ)`
    obtain ⟨E, hE⟩ : ∃ E : ModularExtension SVec.1, IsInvariant E.ι κ :=
      ⟨std ⟨κ, by rw [show κ ^ 16 = (κ ^ 8) ^ 2 by ring, hκ]; norm_num⟩,
        (hasType_std _).isInvariant⟩
    let _ : RightRigidCategory E.carrier :=
      (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
    obtain ⟨θ, hθ⟩ := E.isMinimalExtension.exists_isPositiveTwist
    exact ⟨E.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, θ, _, isPointedCategory_of_isInvariant E.isMinimalExtension hE hκ hθ⟩
  · obtain ⟨ι, hB, hι, -⟩ := h.exists_minimalExtension
    exact ⟨isPseudounitary_of_isMinimalExtension hι, ι, hB, hι⟩
  · obtain ⟨hpos, ι, hB, hι, hψ, hκ, -⟩ := h.exists_minimalExtension
    obtain ⟨-, -, hdata⟩ := exists_charge_data hpos ι hι
    have hc := hι.centralCharge_eq_of_isPositiveTwist hpos hκ
    refine ⟨isPseudounitary_of_isMinimalExtension hι, ⟨ι, hB, hι, hψ⟩, ?_, ?_⟩
    · rintro rfl
      have hT := (hdata 0 (by rw [hc]; simp)).2.1 (dvd_zero _)
      exact ⟨hT, hT.trans isBraidedEquivalent_toricCode_drinfeldCenter⟩
    · rintro rfl
      refine (hdata 8 ?_).2.2 (by norm_num)
      rw [hc, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      ring
  · exact h.isBraidedEquivalent h'
  · obtain ⟨-, ι, hB, hι, ⟨φ⟩, hx, -⟩ := h.exists_minimalExtension
    obtain ⟨-, ι', hB', hι', ⟨φ'⟩, hx', -⟩ := h'.exists_minimalExtension
    obtain ⟨F, hF, h₁, h₂, ⟨g⟩⟩ := exists_equivalence_of_invariant_eq hι hι' hx hx'
    exact ⟨F, hF, h₁, h₂, ⟨F.mapIso φ.symm ≪≫ g ≪≫ φ'⟩⟩
  · obtain ⟨ι, hB, hι, h8, ε, hε, he, hx⟩ := h.exists_minimalExtension
    obtain ⟨ι', hB', hι', h8', ε', hε', he', hx'⟩ := h'.exists_minimalExtension
    exact ⟨fun hE => hne (hinj h8 h8' hε hε' he he'
        (invariant_eq_of_isBraidedEquivalent hι hι' hx hx' hE)),
      fun hW => hne (hinj h8 h8' hε hε' he he'
        (invariant_eq_of_isWittEquivalent hι hι' hx hx' hW))⟩
  · obtain ⟨-, ι, hB, hι, -, hx, -⟩ := h.exists_minimalExtension
    obtain ⟨-, ι', hB', hι', -, hx', -⟩ := h'.exists_minimalExtension
    exact ⟨fun hE => hne (invariant_eq_of_isBraidedEquivalent hι hι' hx hx' hE),
      fun hW => hne (invariant_eq_of_isWittEquivalent hι hι' hx hx' hW)⟩
  · obtain ⟨ι, hB, hι, h8, ε, hε, he, hx⟩ := h.exists_minimalExtension
    obtain ⟨-, ι', hB', hι', -, hx', hκ⟩ := h'.exists_minimalExtension
    have key : ε * ζ⁻¹ ≠ κ := fun heq => by
      have h1 := (pow_eight_of_sign h8 hε).1
      rw [heq, hκ] at h1
      norm_num at h1
    exact ⟨fun hE => key (invariant_eq_of_isBraidedEquivalent hι hι' hx hx' hE),
      fun hW => key (invariant_eq_of_isWittEquivalent hι hι' hx hx' hW)⟩

end StandardForms.SixteenFold
