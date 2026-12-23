import Canon.Soergel.Singular.SquareBimodule
import Canon.Lemmas.Soergel.Singular.SymmetricDivision

/-!
# The maps between the singular Soergel bimodules of a crossing

`M_i` and `M_(i+1)` are joined by the correspondence in which one root is split off.  Over
`M_(i+1)` it is the projective bundle of a root `z` of the common polynomial; over `M_i` it is
cut out, in the projective bundle of a root `z` of the rest of the left polynomial, by the
equation `D z = 0`.  Pulling back and integrating over the fibres gives `squareUp` and
`squareDown`.

## Main definitions

* `Soergel.Singular.squareUp`: the map `M_i → M_(i+1)`.
* `Soergel.Singular.squareDown`: the map `M_(i+1) → M_i`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

section Images

variable {T U : Type*} [CommRing T] [CommRing U] (a b i : ℕ) (Y A B C' D : T[X]) (z : T)

/-- The generators of `M_i` in the correspondence, in terms of the polynomials of `M_(i+1)`: a
root leaves the common alphabet for the two remaining ones. -/
def upImage : SquareGen a b i → T
  | .common r => (Y /ₘ (X - C z)).coeff r
  | .leftFirst r => ((X - C z) * A).coeff r
  | .leftSecond r => B.coeff r
  | .rightFirst r => ((X - C z) * C').coeff r
  | .rightSecond r => D.coeff r

/-- The generators of `M_(i+1)` in the correspondence, in terms of the polynomials of `M_i`: a
root moves from the two remaining alphabets to the common one. -/
def downImage : SquareGen a b (i + 1) → T
  | .common r => ((X - C z) * Y).coeff r
  | .leftFirst r => (A /ₘ (X - C z)).coeff r
  | .leftSecond r => B.coeff r
  | .rightFirst r => (C' /ₘ (X - C z)).coeff r
  | .rightSecond r => D.coeff r

theorem map_upImage (φ : T →+* U) (g : SquareGen a b i) :
    φ (upImage a b i Y A B C' D z g) =
      upImage a b i (Y.map φ) (A.map φ) (B.map φ) (C'.map φ) (D.map φ) (φ z) g := by
  have hX : (X - C z).map φ = X - C (φ z) := by rw [Polynomial.map_sub, map_X, map_C]
  rcases g with r | r | r | r | r <;>
    simp only [upImage, ← coeff_map, Polynomial.map_mul, map_divByMonic φ (monic_X_sub_C z), hX]

theorem map_downImage (φ : T →+* U) (g : SquareGen a b (i + 1)) :
    φ (downImage a b i Y A B C' D z g) =
      downImage a b i (Y.map φ) (A.map φ) (B.map φ) (C'.map φ) (D.map φ) (φ z) g := by
  have hX : (X - C z).map φ = X - C (φ z) := by rw [Polynomial.map_sub, map_X, map_C]
  rcases g with r | r | r | r | r <;>
    simp only [downImage, ← coeff_map, Polynomial.map_mul, map_divByMonic φ (monic_X_sub_C z), hX]

end Images

variable (k : Type) [CommRing k] {a b i : ℕ}

theorem hasTop_squarePoly {n : ℕ} (g : Fin n → SquareGen a b i) :
    HasTop n (squarePoly k a b i g) :=
  hasTop_monicOf _

/-- A map of the free ring sends the polynomial of an alphabet to that of the images. -/
theorem map_freePoly {T : Type*} [CommRing T] [Algebra k T] (f : SquareGen a b i → T) {n : ℕ}
    (g : Fin n → SquareGen a b i) :
    (freePoly k a b i g).map (MvPolynomial.aeval f).toRingHom = monicOf fun r => f (g r) := by
  simp [freePoly, map_monicOf]

/-- The quotient map sends the free polynomial of an alphabet to its polynomial in the
bimodule. -/
theorem map_mk_freePoly {n : ℕ} (g : Fin n → SquareGen a b i) :
    (freePoly k a b i g).map (Ideal.Quotient.mk (squareIdeal k a b i)) =
      squarePoly k a b i g :=
  map_monicOf _ _

/-- An algebra map out of the bimodule sends the polynomial of an alphabet to that of the
images. -/
theorem map_squarePoly {T : Type*} [CommRing T] (φ : SquareRing k a b i →+* T) {n : ℕ}
    (g : Fin n → SquareGen a b i) :
    (squarePoly k a b i g).map φ =
      monicOf fun r => φ (Ideal.Quotient.mk _ (MvPolynomial.X (g r))) :=
  map_monicOf _ _

section Up

variable (a b i)

/-- The ring of the correspondence over `M_(i+1)`. -/
abbrev UpRing : Type := AdjoinRoot (squarePoly k a b (i + 1) .common)

variable {a b i}

/-- The polynomial of an alphabet of `M_(i+1)` in the ring of the correspondence. -/
def upPoly {n : ℕ} (g : Fin n → SquareGen a b (i + 1)) : (UpRing k a b i)[X] :=
  (squarePoly k a b (i + 1) g).map (algebraMap _ _)

theorem hasTop_upPoly {n : ℕ} (g : Fin n → SquareGen a b (i + 1)) :
    HasTop n (upPoly k g) :=
  (hasTop_squarePoly k g).map _

/-- The images of the generators of `M_i`. -/
def upGen : SquareGen a b i → UpRing k a b i :=
  upImage a b i (upPoly k .common) (upPoly k .leftFirst) (upPoly k .leftSecond)
    (upPoly k .rightFirst) (upPoly k .rightSecond) (AdjoinRoot.root _)

theorem monicOf_upGen_common :
    monicOf (fun r => upGen k (.common r : SquareGen a b i)) =
      upPoly k .common /ₘ (X - C (AdjoinRoot.root _)) :=
  monicOf_coeff ((hasTop_upPoly k _).divByMonic_X_sub_C _)

theorem monicOf_upGen_leftFirst (ha : i < a) :
    monicOf (fun r => upGen k (.leftFirst r : SquareGen a b i)) =
      (X - C (AdjoinRoot.root _)) * upPoly k .leftFirst :=
  monicOf_coeff (show 1 + (a - (i + 1)) = a - i by omega ▸
    (hasTop_X_sub_C _).mul (hasTop_upPoly k _))

theorem monicOf_upGen_leftSecond :
    monicOf (fun r => upGen k (.leftSecond r : SquareGen a b i)) = upPoly k .leftSecond :=
  monicOf_coeff (hasTop_upPoly k _)

theorem monicOf_upGen_rightFirst (hb : i < b) :
    monicOf (fun r => upGen k (.rightFirst r : SquareGen a b i)) =
      (X - C (AdjoinRoot.root _)) * upPoly k .rightFirst :=
  monicOf_coeff (show 1 + (b - (i + 1)) = b - i by omega ▸
    (hasTop_X_sub_C _).mul (hasTop_upPoly k _))

theorem monicOf_upGen_rightSecond :
    monicOf (fun r => upGen k (.rightSecond r : SquareGen a b i)) = upPoly k .rightSecond :=
  monicOf_coeff (hasTop_upPoly k _)

theorem squareIdeal_le_ker_upGen (ha : i < a) (hb : i < b) :
    ∀ f ∈ squareIdeal k a b i, MvPolynomial.aeval (upGen k) f = 0 := by
  change squareIdeal k a b i ≤ RingHom.ker (MvPolynomial.aeval (upGen k)).toRingHom
  rw [squareIdeal, Ideal.span_le]
  rintro _ ⟨t, rfl⟩
  have h : (squareRelation k a b i).map (MvPolynomial.aeval (upGen k)).toRingHom = 0 := by
    simp only [squareRelation, Polynomial.map_sub, Polynomial.map_mul, map_freePoly,
      monicOf_upGen_leftFirst k ha, monicOf_upGen_leftSecond k, monicOf_upGen_rightFirst k hb,
      monicOf_upGen_rightSecond k, mul_assoc]
    rw [← mul_sub, upPoly, upPoly, upPoly, upPoly, ← Polynomial.map_mul, ← Polynomial.map_mul,
      squarePoly_relation, sub_self, mul_zero]
  rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, h, coeff_zero]

/-- The pullback from `M_i` to the correspondence. -/
def upHom (ha : i < a) (hb : i < b) : SquareRing k a b i →ₐ[k] UpRing k a b i :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (upGen k)) (squareIdeal_le_ker_upGen k ha hb)

@[simp] theorem upHom_mk (ha : i < a) (hb : i < b) (f : MvPolynomial (SquareGen a b i) k) :
    upHom k ha hb (Ideal.Quotient.mk _ f) = MvPolynomial.aeval (upGen k) f := rfl

theorem map_upHom (ha : i < a) (hb : i < b) {n : ℕ} (g : Fin n → SquareGen a b i) :
    (squarePoly k a b i g).map (upHom k ha hb).toRingHom = monicOf fun r => upGen k (g r) := by
  rw [map_squarePoly]
  simp

/-- The map `M_i → M_(i+1)`: pullback to the correspondence, then the coefficient of the top
power of the root. -/
def squareUp (ha : i < a) (hb : i < b) : SquareRing k a b i →ₗ[k] SquareRing k a b (i + 1) :=
  (rootCoeff (hasTop_squarePoly k _).monic i).restrictScalars k ∘ₗ (upHom k ha hb).toLinearMap

theorem squareUp_apply (ha : i < a) (hb : i < b) (x : SquareRing k a b i) :
    squareUp k ha hb x = rootCoeff (hasTop_squarePoly k _).monic i (upHom k ha hb x) := rfl

/-- A scalar of `M_i` whose pullback is a scalar of `M_(i+1)` passes through `squareUp`. -/
theorem squareUp_mul (ha : i < a) (hb : i < b) {r : SquareRing k a b i}
    {r' : SquareRing k a b (i + 1)} (h : upHom k ha hb r = algebraMap _ _ r')
    (x : SquareRing k a b i) : squareUp k ha hb (r * x) = r' * squareUp k ha hb x := by
  rw [squareUp_apply, map_mul, h, rootCoeff_algebraMap_mul, squareUp_apply]

end Up

section Down

variable (a b i)

/-- The ring of the projective bundle of the rest of the left alphabet over `M_i`. -/
abbrev DownRing : Type := AdjoinRoot (squarePoly k a b i .leftFirst)

variable {a b i}

/-- The polynomial of an alphabet of `M_i` in the ring of the bundle. -/
def downPoly {n : ℕ} (g : Fin n → SquareGen a b i) : (DownRing k a b i)[X] :=
  (squarePoly k a b i g).map (algebraMap _ _)

theorem hasTop_downPoly {n : ℕ} (g : Fin n → SquareGen a b i) : HasTop n (downPoly k g) :=
  (hasTop_squarePoly k g).map _

/-- The images of the generators of `M_(i+1)`, right up to annihilators of `downClass`. -/
def downGen : SquareGen a b (i + 1) → DownRing k a b i :=
  downImage a b i (downPoly k .common) (downPoly k .leftFirst) (downPoly k .leftSecond)
    (downPoly k .rightFirst) (downPoly k .rightSecond) (AdjoinRoot.root _)

variable (a b i) in
/-- The class of the correspondence in the bundle: the value `D z`. -/
def downClass : DownRing k a b i :=
  (downPoly k (SquareGen.rightSecond : Fin a → SquareGen a b i)).eval (AdjoinRoot.root _)

theorem eval_downPoly_leftFirst :
    (downPoly k (SquareGen.leftFirst : Fin (a - i) → SquareGen a b i)).eval
      (AdjoinRoot.root _) = 0 := by
  rw [downPoly, eval_map, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]

/-- The class annihilates the value at the root of the rest of the right polynomial. -/
theorem downClass_mul_eval_rightFirst :
    downClass k a b i * (downPoly k (SquareGen.rightFirst : Fin (b - i) → SquareGen a b i)).eval
      (AdjoinRoot.root _) = 0 := by
  rw [downClass, mul_comm, ← eval_mul, downPoly, downPoly, ← Polynomial.map_mul,
    ← squarePoly_relation, Polynomial.map_mul, eval_mul, ← downPoly, eval_downPoly_leftFirst,
    zero_mul]

theorem monicOf_downGen_common :
    monicOf (fun r => downGen k (.common r : SquareGen a b (i + 1))) =
      (X - C (AdjoinRoot.root _)) * downPoly k .common :=
  monicOf_coeff (add_comm 1 i ▸ (hasTop_X_sub_C _).mul (hasTop_downPoly k _))

theorem monicOf_downGen_leftFirst (ha : i < a) :
    monicOf (fun r => downGen k (.leftFirst r : SquareGen a b (i + 1))) =
      downPoly k .leftFirst /ₘ (X - C (AdjoinRoot.root _)) :=
  monicOf_coeff (HasTop.divByMonic_X_sub_C (by
    have h := hasTop_downPoly k (SquareGen.leftFirst : Fin (a - i) → SquareGen a b i)
    unfold HasTop at h ⊢
    rwa [show a - (i + 1) + 1 = a - i by omega]) _)

theorem monicOf_downGen_leftSecond :
    monicOf (fun r => downGen k (.leftSecond r : SquareGen a b (i + 1))) =
      downPoly k .leftSecond :=
  monicOf_coeff (hasTop_downPoly k _)

theorem monicOf_downGen_rightFirst (hb : i < b) :
    monicOf (fun r => downGen k (.rightFirst r : SquareGen a b (i + 1))) =
      downPoly k .rightFirst /ₘ (X - C (AdjoinRoot.root _)) :=
  monicOf_coeff (HasTop.divByMonic_X_sub_C (by
    have h := hasTop_downPoly k (SquareGen.rightFirst : Fin (b - i) → SquareGen a b i)
    unfold HasTop at h ⊢
    rwa [show b - (i + 1) + 1 = b - i by omega]) _)

theorem monicOf_downGen_rightSecond :
    monicOf (fun r => downGen k (.rightSecond r : SquareGen a b (i + 1))) =
      downPoly k .rightSecond :=
  monicOf_coeff (hasTop_downPoly k _)

/-- The linear map `f ↦ downClass * f` on the free ring. -/
def downFree : MvPolynomial (SquareGen a b (i + 1)) k →ₗ[k] DownRing k a b i :=
  LinearMap.mulLeft k (downClass k a b i) ∘ₗ (MvPolynomial.aeval (downGen k)).toLinearMap

theorem squareIdeal_le_ker_downFree (ha : i < a) (hb : i < b) :
    (squareIdeal k a b (i + 1)).restrictScalars k ≤ LinearMap.ker (downFree k) := by
  intro f hf
  change downClass k a b i * MvPolynomial.aeval (downGen k) f = 0
  have hle : squareIdeal k a b (i + 1) ≤
      (Ideal.span {downClass k a b i}).annihilator.comap
        (MvPolynomial.aeval (downGen k)).toRingHom := by
    rw [squareIdeal, Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, ← coeff_map]
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm, ← coeff_C_mul]
    have h : (X - C (AdjoinRoot.root _)) * (C (downClass k a b i) *
        (squareRelation k a b (i + 1)).map (MvPolynomial.aeval (downGen k)).toRingHom) = 0 := by
      simp only [squareRelation, Polynomial.map_sub, Polynomial.map_mul, map_freePoly,
        monicOf_downGen_leftFirst k ha, monicOf_downGen_leftSecond k,
        monicOf_downGen_rightFirst k hb, monicOf_downGen_rightSecond k]
      have hA := mul_divByMonic_eq_iff_isRoot.mpr
        (eval_downPoly_leftFirst k (a := a) (b := b) (i := i))
      have hC := modByMonic_add_div
        (downPoly k (SquareGen.rightFirst : Fin (b - i) → SquareGen a b i))
        (X - C (AdjoinRoot.root (squarePoly k a b i .leftFirst)))
      rw [modByMonic_X_sub_C_eq_C_eval] at hC
      have hrel : downPoly k (SquareGen.leftFirst : Fin (a - i) → SquareGen a b i) *
          downPoly k .leftSecond = downPoly k .rightFirst * downPoly k .rightSecond := by
        simp only [downPoly, ← Polynomial.map_mul, squarePoly_relation]
      have hzero : C (downClass k a b i) *
          C ((downPoly k (SquareGen.rightFirst : Fin (b - i) → SquareGen a b i)).eval
            (AdjoinRoot.root _)) = 0 := by
        rw [← C_mul, downClass_mul_eval_rightFirst, C_0]
      linear_combination (C (downClass k a b i) * downPoly k .leftSecond) * hA -
        (C (downClass k a b i) * downPoly k .rightSecond) * hC +
        downPoly k .rightSecond * hzero + C (downClass k a b i) * hrel
    rw [(monic_X_sub_C _).mul_right_eq_zero_iff.mp h, coeff_zero]
  have := hle hf
  rw [Ideal.mem_comap, Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm] at this
  exact this

/-- The map `M_(i+1) → M_i`: pullback to the correspondence, whose class in the bundle is
`downClass`, then the coefficient of the top power of the root. -/
def squareDown (ha : i < a) (hb : i < b) : SquareRing k a b (i + 1) →ₗ[k] SquareRing k a b i :=
  (rootCoeff (hasTop_squarePoly k _).monic (a - i - 1)).restrictScalars k ∘ₗ
    ((squareIdeal k a b (i + 1)).restrictScalars k).liftQ (downFree k)
      (squareIdeal_le_ker_downFree k ha hb) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k (squareIdeal k a b (i + 1))).symm.toLinearMap

theorem squareDown_mk (ha : i < a) (hb : i < b) (f : MvPolynomial (SquareGen a b (i + 1)) k) :
    squareDown k ha hb (Ideal.Quotient.mk _ f) = rootCoeff (hasTop_squarePoly k _).monic
      (a - i - 1) (downClass k a b i * MvPolynomial.aeval (downGen k) f) := rfl

/-- A scalar of `M_(i+1)` whose pullback is a scalar of `M_i` up to annihilators of the class
passes through `squareDown`. -/
theorem squareDown_mul (ha : i < a) (hb : i < b) {r : MvPolynomial (SquareGen a b (i + 1)) k}
    {r' : SquareRing k a b i}
    (h : downClass k a b i * MvPolynomial.aeval (downGen k) r =
      downClass k a b i * algebraMap _ _ r')
    (x : SquareRing k a b (i + 1)) :
    squareDown k ha hb (Ideal.Quotient.mk _ r * x) = r' * squareDown k ha hb x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, squareDown_mk, squareDown_mk, map_mul (MvPolynomial.aeval (downGen k)),
    ← mul_assoc, h, mul_assoc, mul_left_comm, rootCoeff_algebraMap_mul]

end Down

end Soergel.Singular
