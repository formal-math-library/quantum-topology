import Canon.RingTheory.ClusterAlgebra.SurfaceGrading.QuantumTori

noncomputable section

namespace QuantumTwoTorus

open LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The form of `QuantumTwoTorus` is `(a, b) ↦ a₀ b₁`. -/
theorem form_apply (a b : Fin 2 → ℤ) : form a b = a 0 * b 1 := by
  simp [form, Matrix.toBilin'_apply, Fin.sum_univ_two]

/-- The product of monomials: `Z_a Z_b = q^{a₀ b₁} Z_{a+b}`. -/
theorem monomial_mul_monomial (a b : Fin 2 → ℤ) :
    (monomial R q _ a : QuantumTwoTorus R q) * monomial R q _ b =
      algebraMap R _ ↑(q ^ (a 0 * b 1)) * monomial R q _ (a + b) := by
  rw [← form_apply]
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- The monomial `Z_0` is the unit. -/
theorem monomial_zero : (monomial R q _ 0 : QuantumTwoTorus R q) = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- The relation `XY = qYX`. -/
theorem X_mul_Y : X R q * Y R q = algebraMap R _ ↑q * (Y R q * X R q) := by
  simp only [X, Y]
  rw [monomial_mul_monomial, monomial_mul_monomial, add_comm (Pi.single 1 1 : Fin 2 → ℤ)]
  simp

/-- The monomial `Z_v` as a unit, for `v` with `v₀ v₁ = 0`; its inverse is `Z_{-v}`. -/
def monomialUnit (v : Fin 2 → ℤ) (hv : v 0 * v 1 = 0) : (QuantumTwoTorus R q)ˣ where
  val := monomial R q _ v
  inv := monomial R q _ (-v)
  val_inv := by rw [monomial_mul_monomial, add_neg_cancel, monomial_zero]; simp [hv]
  inv_val := by rw [monomial_mul_monomial, neg_add_cancel, monomial_zero]; simp [hv]

/-- For `v` with `v₀ v₁ = 0`, the powers of `Z_v` are the monomials `Z_{n v}`. -/
theorem val_monomialUnit_zpow (v : Fin 2 → ℤ) (hv : v 0 * v 1 = 0) (n : ℤ) :
    ((monomialUnit (q := q) v hv ^ n : (QuantumTwoTorus R q)ˣ) : QuantumTwoTorus R q) =
      monomial R q _ (n • v) := by
  induction n using Int.induction_on with
  | zero => simp [monomial_zero]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change _ * monomial R q _ v = _
    rw [monomial_mul_monomial, add_smul, one_smul]
    simp [mul_assoc, hv]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change _ * monomial R q _ (-v) = _
    rw [monomial_mul_monomial, sub_smul, one_smul, sub_eq_add_neg]
    simp [mul_assoc, hv]

/-- The generator `X` as a unit of `QuantumTwoTorus R q`. -/
def unitX : (QuantumTwoTorus R q)ˣ := monomialUnit (Pi.single 0 1) (by simp)

/-- The generator `Y` as a unit of `QuantumTwoTorus R q`. -/
def unitY : (QuantumTwoTorus R q)ˣ := monomialUnit (Pi.single 1 1) (by simp)

/-- The unit `unitX` has value `X`. -/
theorem val_unitX : ((unitX : (QuantumTwoTorus R q)ˣ) : QuantumTwoTorus R q) = X R q := rfl

/-- The unit `unitY` has value `Y`. -/
theorem val_unitY : ((unitY : (QuantumTwoTorus R q)ˣ) : QuantumTwoTorus R q) = Y R q := rfl

/-- Every monomial is a product of powers of the generators: `Z_a = Y^{a₁} X^{a₀}`. -/
theorem monomial_eq (a : Fin 2 → ℤ) :
    (monomial R q _ a : QuantumTwoTorus R q) =
      ((unitY ^ a 1 * unitX ^ a 0 : (QuantumTwoTorus R q)ˣ) : QuantumTwoTorus R q) := by
  rw [Units.val_mul, unitX, unitY, val_monomialUnit_zpow, val_monomialUnit_zpow,
    monomial_mul_monomial]
  have h : a 1 • (Pi.single 1 1 : Fin 2 → ℤ) + a 0 • Pi.single 0 1 = a := by
    funext i; fin_cases i <;> simp
  rw [h]
  simp

/-- In a group with a central element `Q` and `x y = Q y x`, `x^m y^n = Q^{mn} y^n x^m`. -/
theorem zpow_mul_zpow_of_mul_eq {G : Type*} [Group G] {x y Q : G} (hQ : ∀ g, Commute Q g)
    (h : x * y = Q * (y * x)) (m n : ℤ) : x ^ m * y ^ n = Q ^ (m * n) * (y ^ n * x ^ m) := by
  have h1 : SemiconjBy x y (Q * y) := by
    rw [SemiconjBy, h, mul_assoc]
  have h2 : x * y ^ n = Q ^ n * y ^ n * x := by
    have := h1.zpow_right n
    rwa [SemiconjBy, (hQ y).mul_zpow] at this
  have h3 : SemiconjBy (y ^ n) x (Q ^ (-n) * x) := by
    rw [SemiconjBy, mul_assoc, h2, ← mul_assoc, ← mul_assoc, ← zpow_add, neg_add_cancel,
      zpow_zero, one_mul]
  have h4 := h3.zpow_right m
  rw [SemiconjBy, ((hQ x).zpow_left (-n)).mul_zpow, ← zpow_mul] at h4
  rw [h4, ← mul_assoc, ← mul_assoc, ← zpow_add, show m * n + -n * m = 0 by ring, zpow_zero,
    one_mul]

variable {A : Type*} [Ring A] [Algebra R A]

/-- The images `y^{a₁} x^{a₀}` of the monomials multiply as the monomials do. -/
theorem lift_mul (x y : Aˣ) (h : (x : A) * y = algebraMap R A q * (y * x)) (a b : Fin 2 → ℤ) :
    ((y ^ a 1 * x ^ a 0 : Aˣ) : A) * ((y ^ b 1 * x ^ b 0 : Aˣ) : A) =
      algebraMap R A ↑(q ^ (a 0 * b 1)) * ((y ^ (a + b) 1 * x ^ (a + b) 0 : Aˣ) : A) := by
  set Q : Aˣ := Units.map (algebraMap R A : R →* A) q with hQdef
  have hQ : ∀ g, Commute Q g := fun g => show Q * g = g * Q from
    Units.ext (by rw [Units.val_mul, Units.val_mul]; exact Algebra.commutes (q : R) (g : A))
  have hxy : x * y = Q * (y * x) :=
    Units.ext (by rw [Units.val_mul, h, Units.val_mul, Units.val_mul]; rfl)
  have hq : algebraMap R A ↑(q ^ (a 0 * b 1)) = ((Q ^ (a 0 * b 1) : Aˣ) : A) := by
    rw [hQdef, ← map_zpow]; rfl
  rw [hq, ← Units.val_mul, ← Units.val_mul]
  congr 1
  calc y ^ a 1 * x ^ a 0 * (y ^ b 1 * x ^ b 0)
      = y ^ a 1 * (x ^ a 0 * y ^ b 1) * x ^ b 0 := by simp only [mul_assoc]
    _ = y ^ a 1 * (Q ^ (a 0 * b 1) * (y ^ b 1 * x ^ a 0)) * x ^ b 0 := by
        rw [zpow_mul_zpow_of_mul_eq hQ hxy]
    _ = Q ^ (a 0 * b 1) * (y ^ a 1 * (y ^ b 1 * x ^ a 0)) * x ^ b 0 := by
        rw [((hQ (y ^ a 1)).zpow_left _).symm.left_comm]
    _ = Q ^ (a 0 * b 1) * (y ^ (a + b) 1 * x ^ (a + b) 0) := by
        simp only [Pi.add_apply, zpow_add, mul_assoc]

variable (R q) in
/-- The `R`-algebra map `QuantumTwoTorus R q → A`, `Z_a ↦ y^{a₁} x^{a₀}`, for units `x`, `y` of
`A` with `xy = q·yx`. -/
def lift (x y : Aˣ) (h : (x : A) * y = algebraMap R A q * (y * x)) :
    QuantumTwoTorus R q →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a => ((y ^ a 1 * x ^ a 0 : Aˣ) : A), by
    rintro _ _ (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [map_mul, map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply, form_apply]
      exact lift_mul x y h a b
    · simp⟩

/-- The map `lift` sends `X` to `x`. -/
theorem lift_X (x y : Aˣ) (h : (x : A) * y = algebraMap R A q * (y * x)) :
    lift R q x y h (X R q) = x := by
  rw [lift, X, monomial, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  simp

/-- The map `lift` sends `Y` to `y`. -/
theorem lift_Y (x y : Aˣ) (h : (x : A) * y = algebraMap R A q * (y * x)) :
    lift R q x y h (Y R q) = y := by
  rw [lift, Y, monomial, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  simp

/-- An `R`-algebra map sends `Z_a` to `φ(Y)^{a₁} φ(X)^{a₀}`, taken in the units of `A`. -/
theorem apply_monomial (φ : QuantumTwoTorus R q →ₐ[R] A) (a : Fin 2 → ℤ) :
    φ (monomial R q _ a) =
      ((Units.map (φ : QuantumTwoTorus R q →* A) unitY ^ a 1 *
        Units.map (φ : QuantumTwoTorus R q →* A) unitX ^ a 0 : Aˣ) : A) := by
  rw [monomial_eq, ← map_zpow, ← map_zpow, ← map_mul, Units.coe_map, MonoidHom.coe_coe]

/-- Two `R`-algebra maps out of `QuantumTwoTorus R q` that agree on `X` and `Y` are equal. -/
theorem algHom_ext {φ ψ : QuantumTwoTorus R q →ₐ[R] A} (hX : φ (X R q) = ψ (X R q))
    (hY : φ (Y R q) = ψ (Y R q)) : φ = ψ := by
  have eX : Units.map (φ : QuantumTwoTorus R q →* A) unitX =
      Units.map (ψ : QuantumTwoTorus R q →* A) unitX := Units.ext (by
    rw [Units.coe_map, Units.coe_map, MonoidHom.coe_coe, MonoidHom.coe_coe]; exact hX)
  have eY : Units.map (φ : QuantumTwoTorus R q →* A) unitY =
      Units.map (ψ : QuantumTwoTorus R q →* A) unitY := Units.ext (by
    rw [Units.coe_map, Units.coe_map, MonoidHom.coe_coe, MonoidHom.coe_coe]; exact hY)
  refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun a => ?_))
  change φ (monomial R q _ a) = ψ (monomial R q _ a)
  rw [apply_monomial, apply_monomial, eX, eY]

/-- The universal property of the presentation: for every `R`-algebra `A` with units `x`, `y`
such that `xy = q·yx`, there is a unique `R`-algebra map `QuantumTwoTorus R q → A` sending `X`
to `x` and `Y` to `y`. -/
theorem existsUnique_algHom (x y : Aˣ) (h : (x : A) * y = algebraMap R A q * (y * x)) :
    ∃! φ : QuantumTwoTorus R q →ₐ[R] A, φ (X R q) = x ∧ φ (Y R q) = y :=
  ⟨lift R q x y h, ⟨lift_X x y h, lift_Y x y h⟩, fun _ hφ =>
    algHom_ext (hφ.1.trans (lift_X x y h).symm) (hφ.2.trans (lift_Y x y h).symm)⟩

/-- The four letters of the printed presentation; `X'` and `Y'` stand for `X⁻¹` and `Y⁻¹`. -/
inductive PrintedGenerator
  /-- The letter `X`. -/
  | X
  /-- The letter `X'`, the inverse of `X`. -/
  | X'
  /-- The letter `Y`. -/
  | Y
  /-- The letter `Y'`, the inverse of `Y`. -/
  | Y'

variable (R q) in
/-- The printed relations: `XX' = X'X = 1`, `YY' = Y'Y = 1` and `XY = qYX`. -/
inductive PrintedRel :
    FreeAlgebra R PrintedGenerator → FreeAlgebra R PrintedGenerator → Prop
  /-- `XX' = 1`. -/
  | X_X' : PrintedRel (FreeAlgebra.ι R .X * FreeAlgebra.ι R .X') 1
  /-- `X'X = 1`. -/
  | X'_X : PrintedRel (FreeAlgebra.ι R .X' * FreeAlgebra.ι R .X) 1
  /-- `YY' = 1`. -/
  | Y_Y' : PrintedRel (FreeAlgebra.ι R .Y * FreeAlgebra.ι R .Y') 1
  /-- `Y'Y = 1`. -/
  | Y'_Y : PrintedRel (FreeAlgebra.ι R .Y' * FreeAlgebra.ι R .Y) 1
  /-- `XY = qYX`. -/
  | X_Y : PrintedRel (FreeAlgebra.ι R .X * FreeAlgebra.ι R .Y)
      (algebraMap R _ ↑q * (FreeAlgebra.ι R .Y * FreeAlgebra.ι R .X))

/-- The quantum 2-torus in the presentation given in the source: the quotient of the free
`R`-algebra on the letters `PrintedGenerator` by the relations `PrintedRel R q`.
See more: bonahon-wong-representations-II, §2.2, unnumbered. -/
abbrev Printed (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  RingQuot (PrintedRel R q)

variable (R q) in
/-- The image in `Printed R q` of a letter of the presentation. -/
def Printed.gen (g : PrintedGenerator) : Printed R q :=
  RingQuot.mkAlgHom R _ (FreeAlgebra.ι R g)

variable (R q) in
/-- The generator `X` of `Printed R q` as a unit, with inverse `X'`. -/
def Printed.unitX : (Printed R q)ˣ where
  val := Printed.gen R q .X
  inv := Printed.gen R q .X'
  val_inv := (by rw [Printed.gen, Printed.gen, ← map_mul]
                 exact (RingQuot.mkAlgHom_rel R PrintedRel.X_X').trans (map_one _))
  inv_val := (by rw [Printed.gen, Printed.gen, ← map_mul]
                 exact (RingQuot.mkAlgHom_rel R PrintedRel.X'_X).trans (map_one _))

variable (R q) in
/-- The generator `Y` of `Printed R q` as a unit, with inverse `Y'`. -/
def Printed.unitY : (Printed R q)ˣ where
  val := Printed.gen R q .Y
  inv := Printed.gen R q .Y'
  val_inv := (by rw [Printed.gen, Printed.gen, ← map_mul]
                 exact (RingQuot.mkAlgHom_rel R PrintedRel.Y_Y').trans (map_one _))
  inv_val := (by rw [Printed.gen, Printed.gen, ← map_mul]
                 exact (RingQuot.mkAlgHom_rel R PrintedRel.Y'_Y).trans (map_one _))

/-- The printed relation `XY = qYX` in `Printed R q`. -/
theorem Printed.gen_X_mul_gen_Y :
    ((Printed.unitX R q : (Printed R q)ˣ) : Printed R q) * (Printed.unitY R q : (Printed R q)ˣ) =
      algebraMap R _ ↑q * ((Printed.unitY R q : (Printed R q)ˣ) * (Printed.unitX R q : _)) := by
  change Printed.gen R q .X * Printed.gen R q .Y =
    algebraMap R _ ↑q * (Printed.gen R q .Y * Printed.gen R q .X)
  rw [Printed.gen, Printed.gen, ← map_mul, ← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _),
    ← map_mul]
  exact RingQuot.mkAlgHom_rel R PrintedRel.X_Y

variable (R q) in
/-- The map `QuantumTwoTorus R q → Printed R q`, `X ↦ X`, `Y ↦ Y`. -/
def toPrinted : QuantumTwoTorus R q →ₐ[R] Printed R q :=
  lift R q (Printed.unitX R q) (Printed.unitY R q) Printed.gen_X_mul_gen_Y

variable (R q) in
/-- Where `Printed R q → QuantumTwoTorus R q` sends each letter: `X ↦ X`, `X' ↦ X⁻¹`, `Y ↦ Y`,
`Y' ↦ Y⁻¹`. -/
def ofPrintedGen : PrintedGenerator → QuantumTwoTorus R q
  | .X => X R q
  | .X' => ((unitX⁻¹ : (QuantumTwoTorus R q)ˣ) : QuantumTwoTorus R q)
  | .Y => Y R q
  | .Y' => ((unitY⁻¹ : (QuantumTwoTorus R q)ˣ) : QuantumTwoTorus R q)

variable (R q) in
/-- The map `Printed R q → QuantumTwoTorus R q`, `X ↦ X`, `X' ↦ X⁻¹`, `Y ↦ Y`, `Y' ↦ Y⁻¹`. -/
def ofPrinted : Printed R q →ₐ[R] QuantumTwoTorus R q :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (ofPrintedGen R q), by
    rintro _ _ (_ | _ | _ | _ | _)
    · rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_one]
      exact Units.mul_inv unitX
    · rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_one]
      exact Units.inv_mul unitX
    · rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_one]
      exact Units.mul_inv unitY
    · rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_one]
      exact Units.inv_mul unitY
    · rw [map_mul, map_mul, map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply]
      exact X_mul_Y⟩

/-- The map `ofPrinted` on a letter. -/
theorem ofPrinted_gen (g : PrintedGenerator) :
    ofPrinted R q (Printed.gen R q g) = ofPrintedGen R q g := by
  rw [ofPrinted, Printed.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- An `R`-algebra map sends the value of the inverse of a unit to the inverse of its image. -/
theorem map_val_inv {B C : Type*} [Ring B] [Algebra R B] [Ring C] [Algebra R C] (φ : B →ₐ[R] C)
    (u : Bˣ) : φ ((u⁻¹ : Bˣ) : B) = ((Units.map (φ : B →* C) u)⁻¹ : Cˣ) := by
  rw [← map_inv, Units.coe_map, MonoidHom.coe_coe]

/-- The map `toPrinted` sends the unit `X` to the unit `X` of `Printed R q`. -/
theorem map_toPrinted_unitX :
    Units.map (toPrinted R q : QuantumTwoTorus R q →* Printed R q) unitX = Printed.unitX R q :=
  Units.ext (by rw [Units.coe_map, MonoidHom.coe_coe]; exact lift_X _ _ _)

/-- The map `toPrinted` sends the unit `Y` to the unit `Y` of `Printed R q`. -/
theorem map_toPrinted_unitY :
    Units.map (toPrinted R q : QuantumTwoTorus R q →* Printed R q) unitY = Printed.unitY R q :=
  Units.ext (by rw [Units.coe_map, MonoidHom.coe_coe]; exact lift_Y _ _ _)

variable (R q) in
/-- The `R`-algebra isomorphism between `QuantumTwoTorus R q` and the printed quantum 2-torus,
the algebra presented by `X, X', Y, Y'` with `XX' = X'X = 1`, `YY' = Y'Y = 1`, `XY = qYX`; it
sends `X` to `X` and `Y` to `Y`. -/
def equivPrinted : QuantumTwoTorus R q ≃ₐ[R] Printed R q :=
  AlgEquiv.ofAlgHom (toPrinted R q) (ofPrinted R q)
    (RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun g => by
      change toPrinted R q (ofPrinted R q (Printed.gen R q g)) = Printed.gen R q g
      rw [ofPrinted_gen]
      cases g
      · exact lift_X _ _ _
      · change toPrinted R q ((unitX⁻¹ : (QuantumTwoTorus R q)ˣ) : QuantumTwoTorus R q) = _
        rw [map_val_inv, map_toPrinted_unitX]
        rfl
      · exact lift_Y _ _ _
      · change toPrinted R q ((unitY⁻¹ : (QuantumTwoTorus R q)ˣ) : QuantumTwoTorus R q) = _
        rw [map_val_inv, map_toPrinted_unitY]
        rfl)))
    (algHom_ext
      (by rw [AlgHom.comp_apply, AlgHom.id_apply, toPrinted, lift_X]; exact ofPrinted_gen .X)
      (by rw [AlgHom.comp_apply, AlgHom.id_apply, toPrinted, lift_Y]; exact ofPrinted_gen .Y))

/-- The isomorphism `equivPrinted` sends `X` to the printed `X`. -/
theorem equivPrinted_X : equivPrinted R q (X R q) = Printed.gen R q .X :=
  lift_X _ _ _

/-- The isomorphism `equivPrinted` sends `Y` to the printed `Y`. -/
theorem equivPrinted_Y : equivPrinted R q (Y R q) = Printed.gen R q .Y :=
  lift_Y _ _ _

/-- The inverse of `equivPrinted` sends the printed `X` to `X`. -/
theorem equivPrinted_symm_X : (equivPrinted R q).symm (Printed.gen R q .X) = X R q := by
  rw [AlgEquiv.symm_apply_eq, equivPrinted_X]

/-- The inverse of `equivPrinted` sends the printed `Y` to `Y`. -/
theorem equivPrinted_symm_Y : (equivPrinted R q).symm (Printed.gen R q .Y) = Y R q := by
  rw [AlgEquiv.symm_apply_eq, equivPrinted_Y]

/-- There is an `R`-algebra isomorphism between `QuantumTwoTorus R q` and the algebra presented
by `X, X', Y, Y'` with `XX' = X'X = 1`, `YY' = Y'Y = 1`, `XY = qYX`, sending `X` and `Y` of the
presentation to `QuantumTwoTorus.X` and `QuantumTwoTorus.Y`. -/
theorem exists_algEquiv_printed :
    ∃ e : Printed R q ≃ₐ[R] QuantumTwoTorus R q,
      e (Printed.gen R q .X) = X R q ∧ e (Printed.gen R q .Y) = Y R q :=
  ⟨(equivPrinted R q).symm, equivPrinted_symm_X, equivPrinted_symm_Y⟩

end QuantumTwoTorus
