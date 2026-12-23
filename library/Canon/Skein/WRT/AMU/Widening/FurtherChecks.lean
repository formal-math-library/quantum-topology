import Canon.Skein.WRT.AMU

noncomputable section

namespace torusSkewForm

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- `Z_a Z_b = A^{B(a,b)} Z_{a+b}` in `T`.
See more: marche-santharoubane-asymptotics, §2.1.1, unnumbered (following Proposition 2.2).
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem monomial_mul (a b : ℤ × ℤ) :
    LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm a *
        LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm b =
      algebraMap R _ ↑(A ^ torusSkewForm a b) *
        LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (a + b) := by
  unfold LinearMap.BilinForm.QuantumTorus.monomial
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨_, _, rfl, rfl⟩)

/-- `Z_0 = 1` in `T`.
See more: marche-santharoubane-asymptotics, §2.1.1, unnumbered (following Proposition 2.2).
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem monomial_zero :
    LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- `B(a, a) = 0` on multiples, `B(m v, n v) = 0`.
See more: marche-santharoubane-asymptotics, §2.1.1, unnumbered (following Proposition 2.2).
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem apply_zsmul_zsmul (v : ℤ × ℤ) (m n : ℤ) : torusSkewForm (m • v) (n • v) = 0 := by
  simp only [torusSkewForm, LinearMap.mk₂_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- `LM = A² ML` in `T = QuantumTorus R A torusSkewForm`, with `M = Z_{(1,0)}`, `L = Z_{(0,1)}`.
See more: marche-santharoubane-asymptotics, §2.1.1, unnumbered (following Proposition 2.2).
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem quantumTorus_L_mul_M :
    LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (0, 1) *
        LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (1, 0) =
      (A : R) ^ 2 • (LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (1, 0) *
        LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (0, 1)) := by
  have h1 : torusSkewForm (0, 1) (1, 0) = 1 := rfl
  have h2 : torusSkewForm (1, 0) (0, 1) = -1 := rfl
  have h3 : ((0, 1) + (1, 0) : ℤ × ℤ) = (1, 0) + (0, 1) := add_comm _ _
  rw [monomial_mul, monomial_mul, h1, h2, h3, Algebra.smul_def, ← mul_assoc, ← map_mul,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 3
  group

/-- In a group, from `L M = c M L` with `c` central, `L^l M^m = c^{lm} M^m L^l`.
See more: marche-santharoubane-asymptotics, §2.1.1, unnumbered (following Proposition 2.2).
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem zpow_mul_zpow_of_mul_eq {G : Type*} [Group G] (c M L : G) (hc : ∀ x, Commute c x)
    (h : L * M = c * (M * L)) (l m : ℤ) : L ^ l * M ^ m = c ^ (l * m) * (M ^ m * L ^ l) := by
  have hcm : ∀ (k : ℤ) (x : G), Commute (c ^ k) x := fun k x => (hc x).zpow_left k
  have h1 : MulAut.conj L M = c * M := by
    rw [MulAut.conj_apply, h, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  have h2 : L * M ^ m = c ^ m * M ^ m * L := by
    rw [← mul_inv_eq_iff_eq_mul, ← MulAut.conj_apply, map_zpow, h1, (hc M).mul_zpow]
  have h3 : MulAut.conj (M ^ m)⁻¹ L = c ^ m * L := by
    rw [MulAut.conj_apply, inv_inv, mul_assoc, h2, mul_assoc, (hcm m (M ^ m)).left_comm,
      inv_mul_cancel_left]
  have h4 : (M ^ m)⁻¹ * L ^ l * M ^ m = c ^ (l * m) * L ^ l := by
    have h5 := map_zpow (MulAut.conj (M ^ m)⁻¹) L l
    rw [h3, MulAut.conj_apply, inv_inv, (hcm m L).mul_zpow, ← zpow_mul, mul_comm m l] at h5
    exact h5
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h4
  rw [h4]
  exact ((hcm (l * m) (M ^ m)).left_comm (L ^ l)).symm

/-- `Z_v Z_{-v} = 1` in `T`.
See more: marche-santharoubane-asymptotics, §2.1.1, unnumbered (following Proposition 2.2).
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem monomial_mul_neg (v : ℤ × ℤ) :
    LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm v *
      LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (-v) = 1 := by
  have h0 := apply_zsmul_zsmul v 1 (-1)
  rw [one_smul, neg_one_smul] at h0
  rw [monomial_mul, h0, add_neg_cancel, monomial_zero, zpow_zero, Units.val_one, map_one,
    one_mul]

/-- A unit of `T` at `Z_v` with inverse `Z_{-v}` has `m`-th power `Z_{m v}`.
See more: marche-santharoubane-asymptotics, §2.1.1, unnumbered (following Proposition 2.2).
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem val_zpow_of_val_eq (v : ℤ × ℤ)
    (U : (LinearMap.BilinForm.QuantumTorus R A torusSkewForm)ˣ)
    (hU : (U : LinearMap.BilinForm.QuantumTorus R A torusSkewForm) =
      LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm v)
    (hU' : ((U⁻¹ : (LinearMap.BilinForm.QuantumTorus R A torusSkewForm)ˣ) :
      LinearMap.BilinForm.QuantumTorus R A torusSkewForm) =
        LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (-v)) (m : ℤ) :
    ((U ^ m : (LinearMap.BilinForm.QuantumTorus R A torusSkewForm)ˣ) :
      LinearMap.BilinForm.QuantumTorus R A torusSkewForm) =
        LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (m • v) := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, zero_smul, monomial_zero]
  | succ n ih =>
    have h0 := apply_zsmul_zsmul v n 1
    rw [one_smul] at h0
    rw [zpow_add_one, Units.val_mul, ih, hU, monomial_mul, h0, add_smul, one_smul, zpow_zero,
      Units.val_one, map_one, one_mul]
  | pred n ih =>
    have h0 := apply_zsmul_zsmul v (-n) (-1)
    rw [neg_one_smul] at h0
    rw [zpow_sub_one, Units.val_mul, ih, hU', monomial_mul, h0, sub_smul, one_smul,
      sub_eq_add_neg, zpow_zero, Units.val_one, map_one, one_mul]

/-- `T = R⟨M^{±1}, L^{±1}⟩/(LM - A² ML)`: the algebra presented by generators `M, M', L, L'`
(the pairs `(false, false)`, `(false, true)`, `(true, false)`, `(true, true)`) and relations
`M M' = M' M = 1`, `L L' = L' L = 1`, `LM = A² ML` is isomorphic to
`QuantumTorus R A torusSkewForm` by `M ↦ Z_{(1,0)}`, `L ↦ Z_{(0,1)}` (so `M' ↦ Z_{(-1,0)}`,
`L' ↦ Z_{(0,-1)}`). The printed ring `ℤ[A^{±1}]` is `quantumTorus_presentation_laurent`.
See more: marche-santharoubane-asymptotics, §2.1.1, unnumbered (following Proposition 2.2).
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem quantumTorus_presentation :
    ∃ e : RingQuot (fun x y : FreeAlgebra R (Bool × Bool) =>
        (∃ b : Bool, x = FreeAlgebra.ι R (b, false) * FreeAlgebra.ι R (b, true) ∧ y = 1) ∨
        (∃ b : Bool, x = FreeAlgebra.ι R (b, true) * FreeAlgebra.ι R (b, false) ∧ y = 1) ∨
        (x = FreeAlgebra.ι R (true, false) * FreeAlgebra.ι R (false, false) ∧
          y = (A : R) ^ 2 • (FreeAlgebra.ι R (false, false) * FreeAlgebra.ι R (true, false))))
        ≃ₐ[R] LinearMap.BilinForm.QuantumTorus R A torusSkewForm,
      e (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (false, false))) =
          LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (1, 0) ∧
        e (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (false, true))) =
          LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (-1, 0) ∧
        e (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (true, false))) =
          LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (0, 1) ∧
        e (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (true, true))) =
          LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (0, -1) := by
  set r : FreeAlgebra R (Bool × Bool) → FreeAlgebra R (Bool × Bool) → Prop := fun x y =>
    (∃ b : Bool, x = FreeAlgebra.ι R (b, false) * FreeAlgebra.ι R (b, true) ∧ y = 1) ∨
    (∃ b : Bool, x = FreeAlgebra.ι R (b, true) * FreeAlgebra.ι R (b, false) ∧ y = 1) ∨
    (x = FreeAlgebra.ι R (true, false) * FreeAlgebra.ι R (false, false) ∧
      y = (A : R) ^ 2 • (FreeAlgebra.ι R (false, false) * FreeAlgebra.ι R (true, false)))
    with hr
  let gen : Bool × Bool → ℤ × ℤ := fun
    | (false, false) => (1, 0)
    | (false, true) => (-1, 0)
    | (true, false) => (0, 1)
    | (true, true) => (0, -1)
  have hgen : ∀ b : Bool, gen (b, true) = -gen (b, false) := by
    rintro (_ | _) <;> rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : RingQuot r →ₐ[R] LinearMap.BilinForm.QuantumTorus R A torusSkewForm,
      ∀ i, φ (RingQuot.mkAlgHom R r (FreeAlgebra.ι R i)) =
        LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (gen i) := by
    refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun i =>
      LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (gen i), ?_⟩, fun i => ?_⟩
    · rintro x y (⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_one, hgen]
        exact monomial_mul_neg R A _
      · rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_one, hgen]
        have h := monomial_mul_neg R A (-gen (b, false))
        rwa [neg_neg] at h
      · rw [map_mul, map_smul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
        exact quantumTorus_L_mul_M R A
    · rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  have hg1 : ∀ b : Bool, RingQuot.mkAlgHom R r (FreeAlgebra.ι R (b, false)) *
      RingQuot.mkAlgHom R r (FreeAlgebra.ι R (b, true)) = 1 := fun b => by
    rw [← map_mul, ← map_one (RingQuot.mkAlgHom R r)]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨b, rfl, rfl⟩)
  have hg2 : ∀ b : Bool, RingQuot.mkAlgHom R r (FreeAlgebra.ι R (b, true)) *
      RingQuot.mkAlgHom R r (FreeAlgebra.ι R (b, false)) = 1 := fun b => by
    rw [← map_mul, ← map_one (RingQuot.mkAlgHom R r)]
    exact RingQuot.mkAlgHom_rel R (Or.inr (Or.inl ⟨b, rfl, rfl⟩))
  have hg3 : RingQuot.mkAlgHom R r (FreeAlgebra.ι R (true, false)) *
      RingQuot.mkAlgHom R r (FreeAlgebra.ι R (false, false)) =
        (A : R) ^ 2 • (RingQuot.mkAlgHom R r (FreeAlgebra.ι R (false, false)) *
          RingQuot.mkAlgHom R r (FreeAlgebra.ι R (true, false))) := by
    rw [← map_mul, ← map_mul, ← map_smul]
    exact RingQuot.mkAlgHom_rel R (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let Mu : (RingQuot r)ˣ := ⟨_, _, hg1 false, hg2 false⟩
  let Lu : (RingQuot r)ˣ := ⟨_, _, hg1 true, hg2 true⟩
  let cu : (RingQuot r)ˣ := Units.map (algebraMap R (RingQuot r)).toMonoidHom A
  have hcu : ∀ x, Commute cu x := fun x => Units.ext (Algebra.commutes (A : R) (x : RingQuot r))
  have hLM : Lu * Mu = cu ^ 2 * (Mu * Lu) := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, ← map_pow, ← Algebra.smul_def]
    exact hg3
  have hkey : ∀ l m : ℤ, ((Lu ^ l : (RingQuot r)ˣ) : RingQuot r) * ((Mu ^ m : (RingQuot r)ˣ)) =
      ((A ^ (2 * (l * m)) : Rˣ) : R) •
        (((Mu ^ m : (RingQuot r)ˣ) : RingQuot r) * ((Lu ^ l : (RingQuot r)ˣ))) := by
    intro l m
    rw [← Units.val_mul, zpow_mul_zpow_of_mul_eq (cu ^ 2) Mu Lu
      (fun x => (hcu x).pow_left 2) hLM l m, Units.val_mul, Algebra.smul_def, Units.val_mul,
      ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
    congr 1
    rw [← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  let f : ℤ × ℤ → RingQuot r := fun a =>
    ((A ^ (a.1 * a.2) : Rˣ) : R) • ((Mu ^ a.1 * Lu ^ a.2 : (RingQuot r)ˣ) : RingQuot r)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : LinearMap.BilinForm.QuantumTorus R A torusSkewForm →ₐ[R] RingQuot r,
      ∀ a, ψ (LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm a) = f a := by
    refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, ?_⟩, fun a => ?_⟩
    · rintro x y (⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [map_mul, map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
          FreeAlgebra.lift_ι_apply]
        simp only [f, Prod.mk_add_mk, Units.val_mul, smul_mul_smul_comm, ← Algebra.smul_def,
          smul_smul]
        rw [mul_assoc ((Mu ^ a₁ : (RingQuot r)ˣ) : RingQuot r),
          ← mul_assoc _ _ ((Lu ^ b₂ : (RingQuot r)ˣ) : RingQuot r), hkey, smul_mul_assoc,
          mul_smul_comm, smul_smul]
        congr 1
        · simp only [← Units.val_mul, ← zpow_add]
          congr 2
          simp only [torusSkewForm, LinearMap.mk₂_apply]
          ring
        · have hu : Mu ^ a₁ * (Mu ^ b₁ * Lu ^ a₂ * Lu ^ b₂) = Mu ^ (a₁ + b₁) * Lu ^ (a₂ + b₂) := by
            group
          simpa only [Units.val_mul] using congrArg Units.val hu
      · rw [FreeAlgebra.lift_ι_apply, map_one]
        simp only [f, Prod.fst_zero, Prod.snd_zero, mul_zero, zpow_zero, Units.val_one, one_smul,
          mul_one]
    · exact (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply f a)
  have hφψ : φ.comp ψ = AlgHom.id R (LinearMap.BilinForm.QuantumTorus R A torusSkewForm) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext ⟨a₁, a₂⟩
    change φ (ψ (LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (a₁, a₂))) =
      LinearMap.BilinForm.QuantumTorus.monomial R A torusSkewForm (a₁, a₂)
    have hM := val_zpow_of_val_eq R A (1, 0) (Units.map φ.toMonoidHom Mu) (hφ (false, false))
      ((hφ (false, true)).trans (congrArg _ (hgen false))) a₁
    have hL := val_zpow_of_val_eq R A (0, 1) (Units.map φ.toMonoidHom Lu) (hφ (true, false))
      ((hφ (true, true)).trans (congrArg _ (hgen true))) a₂
    rw [← map_zpow, Units.coe_map] at hM hL
    rw [hψ, map_smul, Units.val_mul, map_mul]
    erw [hM, hL]
    rw [monomial_mul, ← Algebra.smul_def, smul_smul, ← Units.val_mul, ← zpow_add]
    simp only [torusSkewForm, LinearMap.mk₂_apply, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      Prod.mk_add_mk, add_zero, zero_add, zero_sub, add_neg_cancel, zpow_zero, Units.val_one]
    exact one_smul R _
  have hψφ : ψ.comp φ = AlgHom.id R (RingQuot r) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext i
    change ψ (φ (RingQuot.mkAlgHom R r (FreeAlgebra.ι R i))) =
      RingQuot.mkAlgHom R r (FreeAlgebra.ι R i)
    rw [hφ, hψ]
    obtain ⟨_ | _, _ | _⟩ := i <;>
      simp only [f, gen, mul_zero, zero_mul, zpow_zero, zpow_one, zpow_neg_one, mul_one, one_mul,
        Units.val_one, one_smul] <;> rfl
  exact ⟨AlgEquiv.ofAlgHom φ ψ hφψ hψφ, hφ (false, false), hφ (false, true), hφ (true, false),
    hφ (true, true)⟩

/-- The printed case of `quantumTorus_presentation`: over `ℤ[A^{±1}] = ℤ[T;T⁻¹]` at `A = T`,
`ℤ[A^{±1}]⟨M^{±1}, L^{±1}⟩/(LM - A² ML) ≅ T` by `M ↦ Z_{(1,0)}`, `L ↦ Z_{(0,1)}`.
See more: marche-santharoubane-asymptotics, §2.1.1, unnumbered (following Proposition 2.2).
Catalogue: qt-not-normalized-torus-skein-bracket-l-m-t. -/
theorem quantumTorus_presentation_laurent :
    ∃ e : RingQuot (fun x y : FreeAlgebra (LaurentPolynomial ℤ) (Bool × Bool) =>
        (∃ b : Bool, x = FreeAlgebra.ι _ (b, false) * FreeAlgebra.ι _ (b, true) ∧ y = 1) ∨
        (∃ b : Bool, x = FreeAlgebra.ι _ (b, true) * FreeAlgebra.ι _ (b, false) ∧ y = 1) ∨
        (x = FreeAlgebra.ι _ (true, false) * FreeAlgebra.ι _ (false, false) ∧
          y = (((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : (LaurentPolynomial ℤ)ˣ) :
            LaurentPolynomial ℤ) ^ 2 •
            (FreeAlgebra.ι _ (false, false) * FreeAlgebra.ι _ (true, false))))
        ≃ₐ[LaurentPolynomial ℤ] LinearMap.BilinForm.QuantumTorus (LaurentPolynomial ℤ)
          (LaurentPolynomial.isUnit_T 1).unit torusSkewForm,
      e (RingQuot.mkAlgHom (LaurentPolynomial ℤ) _
          (FreeAlgebra.ι (LaurentPolynomial ℤ) (false, false))) =
          LinearMap.BilinForm.QuantumTorus.monomial (LaurentPolynomial ℤ)
            (LaurentPolynomial.isUnit_T 1).unit torusSkewForm (1, 0) ∧
        e (RingQuot.mkAlgHom (LaurentPolynomial ℤ) _
          (FreeAlgebra.ι (LaurentPolynomial ℤ) (false, true))) =
          LinearMap.BilinForm.QuantumTorus.monomial (LaurentPolynomial ℤ)
            (LaurentPolynomial.isUnit_T 1).unit torusSkewForm (-1, 0) ∧
        e (RingQuot.mkAlgHom (LaurentPolynomial ℤ) _
          (FreeAlgebra.ι (LaurentPolynomial ℤ) (true, false))) =
          LinearMap.BilinForm.QuantumTorus.monomial (LaurentPolynomial ℤ)
            (LaurentPolynomial.isUnit_T 1).unit torusSkewForm (0, 1) ∧
        e (RingQuot.mkAlgHom (LaurentPolynomial ℤ) _
          (FreeAlgebra.ι (LaurentPolynomial ℤ) (true, true))) =
          LinearMap.BilinForm.QuantumTorus.monomial (LaurentPolynomial ℤ)
            (LaurentPolynomial.isUnit_T 1).unit torusSkewForm (0, -1) :=
  quantumTorus_presentation _ _

end torusSkewForm
