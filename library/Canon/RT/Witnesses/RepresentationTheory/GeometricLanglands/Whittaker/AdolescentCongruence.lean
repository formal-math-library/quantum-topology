import Canon.RepresentationTheory.GeometricLanglands.Whittaker.AdolescentCongruence
import Mathlib.RingTheory.HopfAlgebra.Quotient

noncomputable section

open CategoryTheory HopfAlgebra TensorProduct

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Whittaker.AdolescentCongruence

section GL2

variable (k : Type) [CommRing k]

/-- `det = x₀₀ x₁₁ - x₀₁ x₁₀`. -/
def det : MvPolynomial (Fin 2 × Fin 2) k :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)

/-- `k[GL₂] = k[x₀₀, x₀₁, x₁₀, x₁₁, det⁻¹]`. -/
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

theorem algebraMap_det : algebraMap _ (GL2 k) (det k) = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  simp only [det, map_sub, map_mul, x]

theorem det_mul_dinv : (x 0 0 * x 1 1 - x 0 1 * x 1 0) * (dinv : GL2 k) = 1 := by
  rw [← algebraMap_det]; exact IsLocalization.Away.mul_invSelf (det k)

theorem algHom_ext {A : Type*} [CommRing A] [Algebra k A] {f g : GL2 k →ₐ[k] A}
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

@[simp] theorem liftGL2_x {A : Type*} [CommRing A] [Algebra k A] (v : Fin 2 → Fin 2 → A)
    (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) (i j : Fin 2) :
    liftGL2 v hv (x i j : GL2 k) = v i j := by
  simp [liftGL2, x]

variable (k) in
/-- `a ↦ a ⊗ 1`. -/
abbrev iL : GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k := Algebra.TensorProduct.includeLeft
variable (k) in
/-- `b ↦ 1 ⊗ b`. -/
abbrev iR : GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k := Algebra.TensorProduct.includeRight

theorem tmul_eq (a b : GL2 k) : a ⊗ₜ[k] b = iL k a * iR k b := by
  simp

theorem isUnit_comul :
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

theorem comul_x (i j : Fin 2) :
    Bialgebra.comulAlgHom k (GL2 k) (x i j) = ∑ l, x i l ⊗ₜ x l j := by
  change comulGL2 (x i j) = _
  rw [comulGL2, liftGL2_x]

theorem counit_x (i j : Fin 2) :
    Bialgebra.counitAlgHom k (GL2 k) (x i j) = if i = j then 1 else 0 := by
  change counitGL2 (x i j) = _
  rw [counitGL2, liftGL2_x]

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

theorem mul_val {R : Type*} [CommRing R] [Algebra k R] (p q : Points k (GL2 k) R) (i j : Fin 2) :
    (p * q).val.ofConv (x i j) = ∑ l, p.val.ofConv (x i l) * q.val.ofConv (x l j) := by
  rw [Units.val_mul, AlgHom.convMul_def]
  simp only [AlgHom.comp_apply, comul_x, map_sum, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

end GL2

section Ga

variable (k : Type) [CommRing k]

/-- `k[N] = k[𝔾_a] = k[y]`, `y` primitive. -/
def Ga := Polynomial k

instance : CommRing (Ga k) := inferInstanceAs (CommRing (Polynomial k))
instance : Algebra k (Ga k) := inferInstanceAs (Algebra k (Polynomial k))

variable {k}

/-- The coordinate `y` of `𝔾_a`. -/
def y : Ga k := (Polynomial.X : Polynomial k)

/-- The `k`-algebra map `k[y] → A`, `y ↦ a`. -/
def liftGa {A : Type*} [CommRing A] [Algebra k A] (a : A) : Ga k →ₐ[k] A :=
  Polynomial.aeval (R := k) a

@[simp] theorem liftGa_y {A : Type*} [CommRing A] [Algebra k A] (a : A) :
    liftGa a (y : Ga k) = a :=
  Polynomial.aeval_X a

theorem Ga.algHom_ext {A : Type*} [CommRing A] [Algebra k A] {f g : Ga k →ₐ[k] A}
    (h : f y = g y) : f = g :=
  Polynomial.algHom_ext (R := k) h

instance : Bialgebra k (Ga k) := Bialgebra.ofAlgHom (liftGa (y ⊗ₜ 1 + 1 ⊗ₜ y)) (liftGa 0)
  (Ga.algHom_ext (by simp [tmul_add, add_tmul, add_assoc, Algebra.TensorProduct.one_def]))
  (Ga.algHom_ext (by simp))
  (Ga.algHom_ext (by simp))

theorem comul_y : Bialgebra.comulAlgHom k (Ga k) y = y ⊗ₜ 1 + 1 ⊗ₜ y := by
  change liftGa _ y = _
  rw [liftGa_y]

theorem counit_y : Bialgebra.counitAlgHom k (Ga k) y = 0 := by
  change liftGa _ y = _
  rw [liftGa_y]

@[simp] theorem comul_y' : CoalgebraStruct.comul (R := k) (y : Ga k) = y ⊗ₜ 1 + 1 ⊗ₜ y :=
  comul_y

@[simp] theorem counit_y' : CoalgebraStruct.counit (R := k) (y : Ga k) = 0 :=
  counit_y

instance : HopfAlgebra k (Ga k) := HopfAlgebra.ofAlgHom (liftGa (-y))
  (Ga.algHom_ext <| by
    rw [AlgHom.comp_apply, comul_y, AlgHom.comp_apply, counit_y, map_add]
    erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    simp)
  (Ga.algHom_ext <| by
    rw [AlgHom.comp_apply, comul_y, AlgHom.comp_apply, counit_y, map_add]
    erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    simp)

end Ga

section BorelMinus

variable (k : Type) [CommRing k]

/-- `k[B^-] = k[GL₂]/(x₀₁)`, the lower triangular Borel. -/
def BorelMinus := GL2 k ⧸ Ideal.span {(x 0 1 : GL2 k)}

instance : CommRing (BorelMinus k) := inferInstanceAs (CommRing (GL2 k ⧸ Ideal.span {x 0 1}))
instance : Algebra k (BorelMinus k) :=
  inferInstanceAs (Algebra k (GL2 k ⧸ Ideal.span {x 0 1}))

/-- The restriction `k[GL₂] → k[B^-]`. -/
def mkB : GL2 k →ₐ[k] BorelMinus k := Ideal.Quotient.mkₐ k _

variable {k}

/-- The matrix coefficient `b_{ij}` on `B^-`. -/
def b (i j : Fin 2) : BorelMinus k := mkB k (x i j)

@[simp] theorem mkB_x (i j : Fin 2) : mkB k (x i j) = b i j := rfl

@[simp] theorem b_zero_one : (b 0 1 : BorelMinus k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem algHom_ext_B {A : Type*} [CommRing A] [Algebra k A]
    {f g : BorelMinus k →ₐ[k] A} (h : ∀ i j, f (b i j) = g (b i j)) : f = g :=
  Ideal.Quotient.algHom_ext k
    (show f.comp (mkB k) = g.comp (mkB k) from algHom_ext fun i j => h i j)

/-- A `k`-algebra map out of `k[GL₂]` killing `x₀₁` descends to `k[B^-]`. -/
def liftB {A : Type*} [CommRing A] [Algebra k A] (f : GL2 k →ₐ[k] A) (hf : f (x 0 1) = 0) :
    BorelMinus k →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ f fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hf, mul_zero]

@[simp] theorem liftB_b {A : Type*} [CommRing A] [Algebra k A] (f : GL2 k →ₐ[k] A)
    (hf : f (x 0 1) = 0) (i j : Fin 2) : liftB f hf (b i j) = f (x i j) := rfl

/-- The comultiplication of `k[B^-]`. -/
def comulB : BorelMinus k →ₐ[k] BorelMinus k ⊗[k] BorelMinus k :=
  liftB ((Algebra.TensorProduct.map (mkB k) (mkB k)).comp (Bialgebra.comulAlgHom k (GL2 k)))
    (by rw [AlgHom.comp_apply, comul_x]; simp [Fin.sum_univ_two])

@[simp] theorem comulB_b (i j : Fin 2) : comulB (b i j : BorelMinus k) = ∑ l, b i l ⊗ₜ b l j := by
  rw [comulB, liftB_b, AlgHom.comp_apply, comul_x]
  simp

/-- The counit of `k[B^-]`. -/
def counitB : BorelMinus k →ₐ[k] k :=
  liftB (Bialgebra.counitAlgHom k (GL2 k)) (by rw [counit_x]; simp)

@[simp] theorem counitB_b (i j : Fin 2) :
    counitB (b i j : BorelMinus k) = if i = j then 1 else 0 := by
  rw [counitB, liftB_b, counit_x]

instance : Bialgebra k (BorelMinus k) := Bialgebra.ofAlgHom comulB counitB
  (algHom_ext_B fun i j => by
    simp [Fin.sum_univ_two, tmul_add, add_tmul]
    abel)
  (algHom_ext_B fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two])
  (algHom_ext_B fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two])

theorem comul_b (i j : Fin 2) :
    Bialgebra.comulAlgHom k (BorelMinus k) (b i j) = ∑ l, b i l ⊗ₜ b l j :=
  comulB_b i j

theorem counit_b (i j : Fin 2) :
    Bialgebra.counitAlgHom k (BorelMinus k) (b i j) = if i = j then 1 else 0 :=
  counitB_b i j

variable (k) in
/-- The closed embedding `B^- → GL₂` as a bialgebra map `qB : k[GL₂] → k[B^-]`. -/
def qB : GL2 k →ₐc[k] BorelMinus k :=
  BialgHom.ofAlgHom (mkB k)
    (algHom_ext fun i j => by rw [AlgHom.comp_apply, mkB_x, counit_b, counit_x])
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comul_x, mkB_x, comul_b, map_sum]
      simp)

/-- The antipode of `k[B^-]`, induced by that of `k[GL₂]`. -/
def antipodeB : BorelMinus k →ₐ[k] BorelMinus k :=
  liftB ((mkB k).comp antipodeGL2) (by simp [antipodeGL2])

instance : HopfAlgebraStruct k (BorelMinus k) :=
  { (inferInstance : Bialgebra k (BorelMinus k)) with antipode := antipodeB.toLinearMap }

instance : HopfAlgebra k (BorelMinus k) :=
  HopfAlgebra.ofSurjective (qB k) Ideal.Quotient.mk_surjective (LinearMap.ext fun _ => rfl)

end BorelMinus

section Character

open AlgebraicGeometry

variable (k : Type) [CommRing k]

/-- The upper unitriangular `N = {[[1, y], [0, 1]]} ⊆ GL₂` as a bialgebra map `k[GL₂] → k[y]`. -/
def qN : GL2 k →ₐc[k] Ga k :=
  BialgHom.ofAlgHom (liftGL2 ![![1, y], ![0, 1]] (by simp))
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, liftGL2_x, counit_x]
      fin_cases i <;> fin_cases j <;> simp)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, liftGL2_x, comul_x]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, ← Algebra.TensorProduct.one_def, add_comm])

theorem qN_x (i j : Fin 2) : qN k (x i j) = ![![1, y], ![0, 1]] i j :=
  liftGL2_x (![![1, y], ![0, 1]] : Fin 2 → Fin 2 → Ga k) (by simp) i j

/-- `2ρ̌ = α^∨ : t ↦ diag(t, t⁻¹)`, the sum of the positive coroots of `GL₂`, as a bialgebra map
`k[GL₂] → k[T, T⁻¹]`. -/
def twoRhoCheck : GL2 k →ₐc[k] LaurentPolynomial k :=
  BialgHom.ofAlgHom
    (liftGL2 ![![LaurentPolynomial.T 1, 0], ![0, LaurentPolynomial.T (-1)]]
      (IsUnit.of_mul_eq_one 1 (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, mul_one]
        rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])))
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, liftGL2_x, counit_x]
      fin_cases i <;> fin_cases j <;> simp [Bialgebra.counitAlgHom_apply])
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, liftGL2_x, comul_x]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.sum_univ_two, Bialgebra.comulAlgHom_apply, map_add,
          Algebra.TensorProduct.map_tmul, liftGL2_x, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_tmul, tmul_zero,
          add_zero, zero_add, LaurentPolynomial.comul_T, map_zero])

variable {k}

theorem comap_qN_val (u : Points k (Ga k) (LaurentSeries k)) (h : GL2 k) :
    (Points.comap k (qN k) (LaurentSeries k) u).val.ofConv h = u.val.ofConv (qN k h) :=
  rfl

/-- The coordinates `g₀₀ = g₁₁ = 1` of a point of `N(K)`. -/
theorem diag_of_mem {g : LoopGroup k (GL2 k) k} (hg : g ∈ subgroupLoops (qN k)) :
    g.val.ofConv (x 0 0) = 1 ∧ g.val.ofConv (x 1 1) = 1 := by
  obtain ⟨u, rfl⟩ := hg
  simp [comap_qN_val, qN_x]

/-- The residue `Res(g₀₁ dt)` of the `(0,1)`-coordinate of a loop. -/
def residue (g : LoopGroup k (GL2 k) k) : k := (g.val.ofConv (x 0 1)).coeff (-1)

theorem residue_mul {g h : LoopGroup k (GL2 k) k} (hg : g ∈ subgroupLoops (qN k))
    (hh : h ∈ subgroupLoops (qN k)) : residue (g * h) = residue g + residue h := by
  rw [residue, mul_val, Fin.sum_univ_two, (diag_of_mem hg).1, (diag_of_mem hh).2, one_mul,
    mul_one, HahnSeries.coeff_add, add_comm]
  rfl

theorem residue_one : residue (1 : LoopGroup k (GL2 k) k) = 0 := by
  have h := residue_mul (Subgroup.one_mem (subgroupLoops (qN k)))
    (Subgroup.one_mem (subgroupLoops (qN k)))
  rw [mul_one] at h
  exact left_eq_add.mp h

variable (k) in
/-- The Whittaker character `ψ : N(K) → 𝔾_a(k)` of `GL₂`, `ψ(u) = Res(u₀₁ dt)`. -/
def residueCharacter : subgroupLoops (qN k) →* Multiplicative k where
  toFun g := Multiplicative.ofAdd (residue g.1)
  map_one' := by rw [Subgroup.coe_one, residue_one, ofAdd_zero]
  map_mul' g h := by rw [Subgroup.coe_mul, residue_mul g.2 h.2, ofAdd_add]

variable (k) in
/-- The adolescent Whittaker character `ψ°_∞ = ψ` of `GL₂` on `I°_∞ = N(K)`, trivial on
`B^-(O) ∩ N(K)` because the `(0,1)`-coordinate vanishes on `B^-`. -/
def gl2WhittakerCharacter :
    AdolescentWhittakerCharacter (qN k) (qB k) (twoRhoCheck k) (residueCharacter k) ⊤ where
  toHom := residueCharacter k
  eq_whittaker _ _ _ := rfl
  eq_one_of_opposite g hB _ := by
    obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hB
    change Multiplicative.ofAdd ((LaurentSeries.ofPowerSeriesAlgHom k k
      (u.val.ofConv (mkB k (x 0 1)))).coeff (-1)) = 1
    rw [mkB_x, b_zero_one, map_zero, map_zero, HahnSeries.coeff_zero, ofAdd_zero]

/-- The point `u(t⁻¹) = [[1, t⁻¹], [0, 1]] ∈ N(K)`. -/
def unipotentInvT : LoopGroup k (GL2 k) k :=
  Points.comap k (qN k) (LaurentSeries k)
    (Points.ofAlgHom k (Ga k) (liftGa (HahnSeries.single (-1) 1)))

theorem unipotentInvT_mem : (unipotentInvT : LoopGroup k (GL2 k) k) ∈ subgroupLoops (qN k) :=
  ⟨_, rfl⟩

/-- `ψ°_∞` is non-trivial: `ψ°(u(t⁻¹)) = Res(t⁻¹ dt) = 1`. -/
theorem gl2WhittakerCharacter_apply_unipotentInvT [Nontrivial k] :
    (gl2WhittakerCharacter k).toHom ⟨unipotentInvT, unipotentInvT_mem⟩ ≠ 1 := by
  change Multiplicative.ofAdd (residue unipotentInvT) ≠ 1
  have : residue (unipotentInvT : LoopGroup k (GL2 k) k) = 1 := by
    change ((liftGa (HahnSeries.single (-1) 1)) (qN k (x 0 1))).coeff (-1) = 1
    rw [qN_x]
    simp
  rw [this, ← ofAdd_zero]
  exact Multiplicative.ofAdd.injective.ne one_ne_zero

/-- `ψ°_∞` for `GL₂` over `ℚ`: the adolescent Whittaker character at `n = ∞`, `ψ°_∞ = ψ` on
`I°_∞ = N(ℚ((t)))` with `ψ(u) = Res(u₀₁ dt)`, trivial on `B^-(O) ∩ N(K)`.
See more: raskin-w-algebras-whittaker, §2.4, Definition 2.4.1 (pdf p. 15); §2.2, Notation 2.2.3.
Catalogue: rt-def-adolescent-whittaker-category. -/
def whitGL2Q :
    AdolescentWhittakerCharacter (qN ℚ) (qB ℚ) (twoRhoCheck ℚ) (residueCharacter ℚ) ⊤ :=
  gl2WhittakerCharacter ℚ

end Character

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Whittaker.AdolescentCongruence
