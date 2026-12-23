import Canon.AlgebraicGeometry.Stack.BunG.Stability
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion

noncomputable section

open HopfAlgebra TensorProduct AlgebraicGeometry CategoryTheory Limits

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.Stability

section GL2

variable (k : Type) [CommRing k]

/-- `det = x₀₀ x₁₁ - x₀₁ x₁₀`. -/
def det : MvPolynomial (Fin 2 × Fin 2) k :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)

/-- `k[GL₂] = k[x₀₀, x₀₁, x₁₀, x₁₁, det⁻¹]`. A `def`, so that `Module k` comes from the algebra
only (the localization's own module instance is not reducibly equal to `Algebra.toModule`). -/
def GL2 := Localization.Away (det k)

instance : CommRing (GL2 k) := inferInstanceAs (CommRing (Localization.Away (det k)))
instance : Algebra (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k) :=
  inferInstanceAs (Algebra _ (Localization.Away (det k)))
instance : IsLocalization.Away (det k) (GL2 k) :=
  inferInstanceAs (IsLocalization.Away (det k) (Localization.Away (det k)))
instance : Algebra k (GL2 k) :=
  ((algebraMap (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k)).comp (algebraMap k _)).toAlgebra
instance : IsScalarTower k (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {k}

/-- The matrix coefficient `x_{ij}`. -/
def x (i j : Fin 2) : GL2 k :=
  algebraMap (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k) (MvPolynomial.X (i, j))

/-- `det⁻¹`. -/
def dinv : GL2 k := IsLocalization.Away.invSelf (det k)

lemma algebraMap_det : algebraMap _ (GL2 k) (det k) = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  simp only [det, map_sub, map_mul, x]

lemma det_mul_dinv : (x 0 0 * x 1 1 - x 0 1 * x 1 0) * (dinv : GL2 k) = 1 := by
  rw [← algebraMap_det]; exact IsLocalization.Away.mul_invSelf (det k)

lemma algHom_ext {A : Type*} [CommRing A] [Algebra k A] {f g : GL2 k →ₐ[k] A}
    (h : ∀ i j, f (x i j) = g (x i j)) : f = g := by
  have : f.comp (IsScalarTower.toAlgHom k _ (GL2 k)) =
      g.comp (IsScalarTower.toAlgHom k _ (GL2 k)) :=
    MvPolynomial.algHom_ext fun (ij : Fin 2 × Fin 2) => h ij.1 ij.2
  exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers (det k))
    (congrArg AlgHom.toRingHom this))

/-- The `k`-algebra map `k[GL₂] → A` sending `x_{ij} ↦ v i j`, for `det v` a unit. -/
def liftGL2 {A : Type*} [CommRing A] [Algebra k A] (v : Fin 2 → Fin 2 → A)
    (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) : GL2 k →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom (det k) (f := MvPolynomial.aeval fun ij => v ij.1 ij.2)
    (by simpa only [det, map_sub, map_mul, MvPolynomial.aeval_X] using hv)

@[simp] lemma liftGL2_x {A : Type*} [CommRing A] [Algebra k A] (v : Fin 2 → Fin 2 → A)
    (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) (i j : Fin 2) :
    liftGL2 v hv (x i j : GL2 k) = v i j := by
  simp [liftGL2, x]

variable (k) in
/-- `a ↦ a ⊗ 1`. -/
abbrev iL : GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k := Algebra.TensorProduct.includeLeft
variable (k) in
/-- `b ↦ 1 ⊗ b`. -/
abbrev iR : GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k := Algebra.TensorProduct.includeRight

lemma tmul_eq (a b : GL2 k) : a ⊗ₜ[k] b = iL k a * iR k b := by
  simp

lemma isUnit_comul :
    IsUnit ((∑ l, x 0 l ⊗ₜ[k] x l 0) * (∑ l, x 1 l ⊗ₜ[k] x l 1) -
      (∑ l, x 0 l ⊗ₜ[k] x l 1) * (∑ l, x 1 l ⊗ₜ[k] x l 0) : GL2 k ⊗[k] GL2 k) := by
  refine IsUnit.of_mul_eq_one (iL k dinv * iR k dinv) ?_
  have hL := congrArg (iL k) (det_mul_dinv (k := k))
  have hR := congrArg (iR k) (det_mul_dinv (k := k))
  simp only [map_mul, map_sub, map_one] at hL hR
  simp only [Fin.sum_univ_two, tmul_eq]
  linear_combination
    ((iR k (x 0 0) * iR k (x 1 1) - iR k (x 0 1) * iR k (x 1 0)) * iR k dinv) * hL + hR

/-- The comultiplication `x_{ij} ↦ ∑_l x_{il} ⊗ x_{lj}`. -/
def comulGL2 : GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k :=
  liftGL2 (fun i j => ∑ l, x i l ⊗ₜ x l j) isUnit_comul

/-- The counit `x_{ij} ↦ δ_{ij}`. -/
def counitGL2 : GL2 k →ₐ[k] k :=
  liftGL2 (fun i j => if i = j then 1 else 0) (by simp)

instance : Bialgebra k (GL2 k) := Bialgebra.ofAlgHom comulGL2 counitGL2
  (algHom_ext fun i j => by
    simp [comulGL2, Fin.sum_univ_two, tmul_add, add_tmul]
    abel)
  (algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [comulGL2, counitGL2, Fin.sum_univ_two])
  (algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [comulGL2, counitGL2, Fin.sum_univ_two])

lemma comulAlgHom_eq : Bialgebra.comulAlgHom k (GL2 k) = comulGL2 := AlgHom.ext fun _ => rfl

lemma counitAlgHom_eq : Bialgebra.counitAlgHom k (GL2 k) = counitGL2 := AlgHom.ext fun _ => rfl

lemma comul_x (i j : Fin 2) :
    Bialgebra.comulAlgHom k (GL2 k) (x i j) = ∑ l, x i l ⊗ₜ x l j := by
  rw [comulAlgHom_eq, comulGL2, liftGL2_x]

lemma counit_x (i j : Fin 2) :
    Bialgebra.counitAlgHom k (GL2 k) (x i j) = if i = j then 1 else 0 := by
  rw [counitAlgHom_eq, counitGL2, liftGL2_x]

/-- The antipode: the adjugate times `det⁻¹`. -/
def antipodeGL2 : GL2 k →ₐ[k] GL2 k :=
  liftGL2 ![![x 1 1 * dinv, -x 0 1 * dinv], ![-x 1 0 * dinv, x 0 0 * dinv]]
    (IsUnit.of_mul_eq_one (x 0 0 * x 1 1 - x 0 1 * x 1 0) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((x 0 0 * x 1 1 - x 0 1 * x 1 0) * dinv + 1) * det_mul_dinv (k := k)))

instance : HopfAlgebra k (GL2 k) := HopfAlgebra.ofAlgHom antipodeGL2
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, comul_x, AlgHom.comp_apply, counit_x]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, antipodeGL2] <;>
      first | ring1 | linear_combination det_mul_dinv (k := k))
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, comul_x, AlgHom.comp_apply, counit_x]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, antipodeGL2] <;>
      first | ring1 | linear_combination det_mul_dinv (k := k))

end GL2

open scoped LaurentPolynomial

section Bor
variable (k : Type) [CommRing k]

/-- `a d` in `k[a, b, d]`. -/
def dB : MvPolynomial (Fin 3) k := MvPolynomial.X 0 * MvPolynomial.X 2

/-- `k[B] = k[a, b, d, (a d)⁻¹]`, the coordinate ring of the upper triangular Borel
`B = {(a, b; 0, d)} ⊆ GL₂`. -/
def Bor := Localization.Away (dB k)

instance : CommRing (Bor k) := inferInstanceAs (CommRing (Localization.Away (dB k)))
instance : Algebra (MvPolynomial (Fin 3) k) (Bor k) :=
  inferInstanceAs (Algebra _ (Localization.Away (dB k)))
instance : IsLocalization.Away (dB k) (Bor k) :=
  inferInstanceAs (IsLocalization.Away (dB k) (Localization.Away (dB k)))
instance : Algebra k (Bor k) :=
  ((algebraMap (MvPolynomial (Fin 3) k) (Bor k)).comp (algebraMap k _)).toAlgebra
instance : IsScalarTower k (MvPolynomial (Fin 3) k) (Bor k) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {k}

/-- The coordinate `a`, `b` or `d` (`i = 0, 1, 2`). -/
def y (i : Fin 3) : Bor k := algebraMap (MvPolynomial (Fin 3) k) (Bor k) (MvPolynomial.X i)

/-- `(a d)⁻¹`. -/
def uinv : Bor k := IsLocalization.Away.invSelf (dB k)

lemma ad_mul_uinv : y 0 * y 2 * (uinv : Bor k) = 1 := by
  have : algebraMap _ (Bor k) (dB k) = y 0 * y 2 := by simp [dB, y]
  rw [← this]; exact IsLocalization.Away.mul_invSelf (dB k)

lemma bor_ext {A : Type*} [CommRing A] [Algebra k A] {f g : Bor k →ₐ[k] A}
    (h : ∀ i, f (y i) = g (y i)) : f = g := by
  have : f.comp (IsScalarTower.toAlgHom k _ (Bor k)) =
      g.comp (IsScalarTower.toAlgHom k _ (Bor k)) :=
    MvPolynomial.algHom_ext h
  exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers (dB k))
    (congrArg AlgHom.toRingHom this))

/-- The `k`-algebra map `k[B] → A` sending `(a, b, d) ↦ v`, for `v 0 * v 2` a unit. -/
def liftBor {A : Type*} [CommRing A] [Algebra k A] (v : Fin 3 → A) (hv : IsUnit (v 0 * v 2)) :
    Bor k →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom (dB k) (f := MvPolynomial.aeval v)
    (by simpa only [dB, map_mul, MvPolynomial.aeval_X] using hv)

@[simp] lemma liftBor_y {A : Type*} [CommRing A] [Algebra k A] (v : Fin 3 → A)
    (hv : IsUnit (v 0 * v 2)) (i : Fin 3) : liftBor v hv (y i : Bor k) = v i := by
  simp [liftBor, y]

lemma isUnit_y0_y2 : IsUnit (y 0 * y 2 : Bor k) := IsUnit.of_mul_eq_one _ ad_mul_uinv

/-- The comultiplication `a ↦ a ⊗ a`, `b ↦ a ⊗ b + b ⊗ d`, `d ↦ d ⊗ d`. -/
def comulBor : Bor k →ₐ[k] Bor k ⊗[k] Bor k :=
  liftBor ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Algebra.TensorProduct.tmul_mul_tmul]
    exact IsUnit.of_mul_eq_one (uinv ⊗ₜ uinv) (by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ad_mul_uinv, Algebra.TensorProduct.one_def]))

/-- The counit `a, d ↦ 1`, `b ↦ 0`. -/
def counitBor : Bor k →ₐ[k] k := liftBor ![1, 0, 1] (by simp)

lemma comulBor_y (i : Fin 3) : comulBor (y i : Bor k) =
    ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] i := liftBor_y _ _ _

lemma counitBor_y (i : Fin 3) : counitBor (y i : Bor k) = ![1, 0, 1] i := liftBor_y _ _ _

instance : Bialgebra k (Bor k) := Bialgebra.ofAlgHom comulBor counitBor
  (bor_ext fun i => by
    fin_cases i <;> simp [comulBor_y, tmul_add, add_tmul, add_assoc])
  (bor_ext fun i => by
    fin_cases i <;> simp [comulBor_y, counitBor_y])
  (bor_ext fun i => by
    fin_cases i <;> simp [comulBor_y, counitBor_y])

lemma comul_y (i : Fin 3) : Bialgebra.comulAlgHom k (Bor k) (y i) =
    ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] i := comulBor_y i

@[simp] lemma coalg_comul_y (i : Fin 3) : Coalgebra.comul (R := k) (y i : Bor k) =
    ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] i := comulBor_y i

@[simp] lemma coalg_counit_y (i : Fin 3) : Coalgebra.counit (R := k) (y i : Bor k) =
    ![1, 0, 1] i := counitBor_y i

lemma counit_y (i : Fin 3) : Bialgebra.counitAlgHom k (Bor k) (y i) = ![1, 0, 1] i :=
  counitBor_y i

/-- The antipode `a ↦ a⁻¹`, `b ↦ -b (a d)⁻¹`, `d ↦ d⁻¹`. -/
def antipodeBor : Bor k →ₐ[k] Bor k :=
  liftBor ![y 2 * uinv, -y 1 * uinv, y 0 * uinv]
    (IsUnit.of_mul_eq_one (y 0 * y 2) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linear_combination (y 0 * y 2 * uinv + 1) * ad_mul_uinv (k := k)))

lemma antipodeBor_y (i : Fin 3) : antipodeBor (y i : Bor k) =
    ![y 2 * uinv, -y 1 * uinv, y 0 * uinv] i := liftBor_y _ _ _

instance : HopfAlgebra k (Bor k) := HopfAlgebra.ofAlgHom antipodeBor
  (bor_ext fun i => by
    rw [AlgHom.comp_apply, comul_y, AlgHom.comp_apply, counit_y]
    fin_cases i <;> simp [antipodeBor] <;>
      first | ring1 | linear_combination ad_mul_uinv (k := k))
  (bor_ext fun i => by
    rw [AlgHom.comp_apply, comul_y, AlgHom.comp_apply, counit_y]
    fin_cases i <;> simp [antipodeBor] <;>
      first | ring1 | linear_combination ad_mul_uinv (k := k))

lemma isUnit_π_det : IsUnit (y 0 * y 2 - y 1 * 0 : Bor k) := by
  simpa using isUnit_y0_y2 (k := k)

/-- The restriction `k[GL₂] → k[B]`, `(x₀₀, x₀₁, x₁₀, x₁₁) ↦ (a, b, 0, d)`. -/
def πAlg : GL2 k →ₐ[k] Bor k :=
  liftGL2 ![![y 0, y 1], ![0, y 2]] (by simpa using isUnit_π_det (k := k))

lemma πAlg_x (i j : Fin 2) : πAlg (x i j : GL2 k) = ![![y 0, y 1], ![0, y 2]] i j :=
  liftGL2_x _ _ _ _

/-- The restriction `k[GL₂] → k[B]` as a bialgebra map: `B ⊆ GL₂` is a subgroup. -/
def πBor : GL2 k →ₐc[k] Bor k := BialgHom.ofAlgHom πAlg
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, πAlg_x, counit_x]
    fin_cases i <;> fin_cases j <;> simp)
  (algHom_ext fun i j => by
    rw [AlgHom.comp_apply, comul_x, AlgHom.comp_apply, πAlg_x]
    fin_cases i <;> fin_cases j <;> simp [πAlg_x, Fin.sum_univ_two])

lemma πBor_apply (h : GL2 k) : πBor h = πAlg h := rfl

lemma πAlg_surjective : Function.Surjective (πAlg : GL2 k →ₐ[k] Bor k) := by
  have hX : ∀ p : MvPolynomial (Fin 3) k, algebraMap _ (Bor k) p ∈ (πAlg (k := k)).range := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨algebraMap k _ a, by
        show πAlg (algebraMap k _ a) = _
        rw [AlgHom.commutes]; rfl⟩
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp ?_
      fin_cases i
      · exact ⟨x 0 0, πAlg_x 0 0⟩
      · exact ⟨x 0 1, πAlg_x 0 1⟩
      · exact ⟨x 1 1, πAlg_x 1 1⟩
  have hu : (uinv : Bor k) ∈ (πAlg (k := k)).range := by
    refine ⟨dinv, ?_⟩
    have h1 := congrArg πAlg (det_mul_dinv (k := k))
    simp only [map_mul, map_sub, πAlg_x, map_one] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      sub_zero] at h1
    linear_combination uinv * h1 - πAlg dinv * ad_mul_uinv (k := k)
  intro z
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (dB k)) z
  obtain ⟨n, hn⟩ := s.2
  have : IsLocalization.mk' (Bor k) p s = algebraMap _ _ p * uinv ^ n := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, ← hn, map_pow, ← mul_pow]
    simp [uinv, IsLocalization.Away.invSelf]
  show ∃ a, πAlg a = IsLocalization.mk' (Bor k) p s
  rw [this]
  exact mul_mem (hX p) (pow_mem hu n)

end Bor

section TwoRho

variable {k : Type} [CommRing k]

/-- `a d⁻¹ = a² (a d)⁻¹`, a unit of `k[B]` with inverse `d a⁻¹ = d² (a d)⁻¹`. -/
def twoRhoUnit : (Bor k)ˣ where
  val := y 0 * y 0 * uinv
  inv := y 2 * y 2 * uinv
  val_inv := by linear_combination (y 0 * y 2 * uinv + 1) * ad_mul_uinv (k := k)
  inv_val := by linear_combination (y 0 * y 2 * uinv + 1) * ad_mul_uinv (k := k)

/-- The algebra map `k[t, t⁻¹] → k[B]`, `t ↦ a d⁻¹`. -/
def twoRhoAlg : AddMonoidAlgebra k ℤ →ₐ[k] Bor k :=
  AddMonoidAlgebra.lift k (Bor k) ℤ
    ((Units.coeHom (Bor k)).comp (zpowersHom (Bor k)ˣ twoRhoUnit))

lemma twoRhoAlg_T_one : twoRhoAlg (LaurentPolynomial.T 1 : k[T;T⁻¹]) = y 0 * y 0 * uinv := by
  show AddMonoidAlgebra.lift k (Bor k) ℤ _ (AddMonoidAlgebra.single 1 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, Units.coeHom_apply]
  rfl

lemma comul_uinv : Bialgebra.comulAlgHom k (Bor k) uinv = uinv ⊗ₜ uinv := by
  have h := congrArg (Bialgebra.comulAlgHom k (Bor k)) (ad_mul_uinv (k := k))
  simp only [map_mul, map_one, comul_y, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h
  have h2 : (y 0 ⊗ₜ[k] y 0) * (y 2 ⊗ₜ y 2) * (uinv ⊗ₜ uinv) = (1 : Bor k ⊗[k] Bor k) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ad_mul_uinv,
      Algebra.TensorProduct.one_def]
  linear_combination (uinv ⊗ₜ[k] uinv) * h - Bialgebra.comulAlgHom k (Bor k) uinv * h2

lemma counit_uinv : Bialgebra.counitAlgHom k (Bor k) uinv = 1 := by
  have h := congrArg (Bialgebra.counitAlgHom k (Bor k)) (ad_mul_uinv (k := k))
  simpa [counit_y] using h

@[simp] lemma coalg_comul_uinv : Coalgebra.comul (R := k) (uinv : Bor k) = uinv ⊗ₜ uinv :=
  comul_uinv

@[simp] lemma coalg_counit_uinv : Coalgebra.counit (R := k) (uinv : Bor k) = 1 :=
  counit_uinv

/-- `t ↦ a d⁻¹` is a map of bialgebras: `2ρ_B : B → 𝔾_m` is a character. -/
def twoRhoBialg : AddMonoidAlgebra k ℤ →ₐc[k] Bor k := BialgHom.ofAlgHom twoRhoAlg
  (AddMonoidAlgebra.algHom_ext' (MonoidHom.ext_mint (by
    simp [twoRhoAlg_T_one])) (Subsingleton.elim _ _))
  (AddMonoidAlgebra.algHom_ext' (MonoidHom.ext_mint (by
    simp [twoRhoAlg_T_one, Algebra.TensorProduct.tmul_mul_tmul]))
    (Subsingleton.elim _ _))

end TwoRho

section Schemes

open scoped CategoryTheory.Obj

/-- `ℚ` as a commutative ring. -/
abbrev ringQ : CommRingCat.{0} := .of ℚ

/-- `GL₂` over `Spec ℚ`. -/
abbrev gl2Hom : Spec (.of (GL2 ℚ)) ⟶ Spec ringQ := Spec (.of (GL2 ℚ)) ↘ Spec ringQ

/-- The Borel `B` over `Spec ℚ`. -/
abbrev borHom : Spec (.of (Bor ℚ)) ⟶ Spec ringQ := Spec (.of (Bor ℚ)) ↘ Spec ringQ

instance : GrpObj (Over.mk gl2Hom) :=
  inferInstanceAs (GrpObj ((Spec (.of (GL2 ℚ))).asOver (Spec ringQ)))

instance : GrpObj (Over.mk borHom) :=
  inferInstanceAs (GrpObj ((Spec (.of (Bor ℚ))).asOver (Spec ringQ)))

/-- The closed immersion `B ↪ GL₂` over `Spec ℚ`. -/
abbrev iB : Over.mk borHom ⟶ Over.mk gl2Hom :=
  (Spec.map (CommRingCat.ofHom (πAlg (k := ℚ)).toRingHom)).asOver (Spec ringQ)

instance : IsMonHom iB :=
  ((bialgSpec ringQ).map (CommBialgCat.ofHom (πBor (k := ℚ))).op).isMonHom_hom

/-- The group law of `𝔾_m` over `Spec ℚ`, the case `R = ℚ` of
`instGrpObjMultiplicativeGroup`, used below as a local instance only. -/
abbrev gmGrpObj : GrpObj (Over.mk (torusScheme ringQ ℤ ↘ Spec ringQ)) :=
  instGrpObjMultiplicativeGroup ringQ

attribute [local instance] gmGrpObj

/-- The character `2ρ_B : B → 𝔾_m` over `Spec ℚ`. -/
abbrev chi : Over.mk borHom ⟶ Over.mk (torusScheme ringQ ℤ ↘ Spec ringQ) :=
  (Spec.map (CommRingCat.ofHom (twoRhoAlg (k := ℚ)).toRingHom)).asOver (Spec ringQ)

instance : IsMonHom chi :=
  ((bialgSpec ringQ).map (CommBialgCat.ofHom (twoRhoBialg (k := ℚ))).op).isMonHom_hom

instance : IsClosedImmersion iB.left :=
  IsClosedImmersion.spec_of_surjective _ πAlg_surjective

instance : Mono iB := (Over.forget _).mono_of_mono_map (by dsimp; infer_instance)

lemma not_isIso_iB : ¬ IsIso iB := by
  intro h
  let g := CommRingCat.ofHom (πAlg (k := ℚ)).toRingHom
  have : IsIso (Scheme.Spec.map g.op) := inferInstanceAs (IsIso ((Over.forget _).map iB))
  have : IsIso g.op := isIso_of_fully_faithful Scheme.Spec g.op
  have : IsIso g := (isIso_op_iff g).mp this
  have hinj : Function.Injective (πAlg (k := ℚ)) :=
    (asIso g).commRingCatIsoToRingEquiv.injective
  have h0 : (x 1 0 : GL2 ℚ) = 0 := hinj (by rw [πAlg_x, map_zero]; rfl)
  have h1 := congrArg (liftGL2 (k := ℚ) (A := ℚ) ![![1, 0], ![1, 1]] (by simp)) h0
  simp at h1

/-- The curve `𝔸¹_ℚ → Spec ℚ`. -/
abbrev curve : Spec (.of (Polynomial ℚ)) ⟶ Spec ringQ :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))

/-- The origin `0 : Spec ℚ → 𝔸¹_ℚ`, a section of the curve. -/
abbrev origin : Spec ringQ ⟶ Spec (.of (Polynomial ℚ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ)))

lemma origin_curve : origin ≫ curve = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext r
  simp

attribute [local instance] Over.grpObjMkPullbackSnd

/-- The constant group scheme `GL₂ ×_ℚ 𝔸¹` over `𝔸¹_ℚ`. -/
abbrev gl2C : Over (Spec (.of (Polynomial ℚ))) := Over.mk (pullback.snd gl2Hom curve)

/-- The constant Borel `B ×_ℚ 𝔸¹` over `𝔸¹_ℚ`. -/
abbrev borC : Over (Spec (.of (Polynomial ℚ))) := Over.mk (pullback.snd borHom curve)

/-- The inclusion `B ×_ℚ 𝔸¹ ↪ GL₂ ×_ℚ 𝔸¹`. -/
abbrev inclC : borC ⟶ gl2C := (Over.pullback curve).map iB

/-- `2ρ_B : B ×_ℚ 𝔸¹ → 𝔾_m ×_ℚ 𝔸¹`. -/
abbrev twoRhoC : borC ⟶ Over.mk (pullback.snd (torusScheme ringQ ℤ ↘ Spec ringQ) curve) :=
  (Over.pullback curve).map chi

instance : IsMonHom inclC :=
  Functor.map.instIsMonHom (F := Over.pullback curve) (Over.mk borHom) (Over.mk gl2Hom) (f := iB)

instance : IsMonHom twoRhoC :=
  Functor.map.instIsMonHom (F := Over.pullback curve) (Over.mk borHom) _ (f := chi)

lemma not_isIso_inclC : ¬ IsIso inclC := by
  intro h
  have key : ∀ f : Spec ringQ ⟶ Spec ringQ, f = 𝟙 _ → IsIso ((Over.pullback f).map iB) →
      IsIso iB := by
    rintro f rfl hf
    exact (NatIso.isIso_map_iff Over.pullbackId iB).mp hf
  have : IsIso ((Over.pullback curve ⋙ Over.pullback origin).map iB) := by
    rw [Functor.comp_map]; infer_instance
  exact not_isIso_iB (key _ origin_curve
    ((NatIso.isIso_map_iff (Over.pullbackComp origin curve).symm iB).mp this))

end Schemes

attribute [local instance] Over.grpObjMkPullbackSnd gmGrpObj

/-- The stability datum of `GL₂` on the curve `𝔸¹_ℚ → Spec ℚ`: the constant group scheme
`GL₂ ×_ℚ 𝔸¹`, its proper parabolics (up to conjugacy one, the upper triangular Borel
`B ×_ℚ 𝔸¹`, indexed by the single simple root `α = e₁ - e₂`), the character
`2ρ_B = α : (a, b; 0, d) ↦ a d⁻¹`, and the degree of line bundles on `𝔸¹_K`, identically `0`
(`Pic 𝔸¹_K = 0`). See more: glc-v-multiplicity-one, §4.3.4 (the source's `G` reductive with its
proper parabolics). -/
def gl2StabilityDatum : Bun.StabilityDatum curve gl2C where
  Idx := Fin 1
  parabolic _ := borC
  incl _ := inclC
  mono_incl _ := inferInstance
  not_isIso_incl _ := not_isIso_inclC
  twoRho _ := twoRhoC
  deg _ := 0
  deg_map _ _ _ := rfl

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.Stability
