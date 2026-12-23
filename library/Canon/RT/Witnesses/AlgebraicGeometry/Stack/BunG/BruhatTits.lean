import Canon.AlgebraicGeometry.Stack.BunG.BruhatTits
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Flat.Localization

noncomputable section

open HopfAlgebra TensorProduct
open AlgebraicGeometry CategoryTheory

namespace RT.Witnesses.AlgebraicGeometry.Stack.BunG.BruhatTits

section GL2

variable (k : Type)
  [CommRing k]

/-- The generic `2 × 2` determinant, `x₀₀ x₁₁ - x₀₁ x₁₀`. -/
def det :
    MvPolynomial (Fin 2 × Fin 2) k :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
    MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)

/-- Functions on `GL₂` over `k`: polynomials in the entries `x_{ij}`, with `det` made invertible.
We use a `def` here so that `k` acts only through the algebra structure: the module instance
that a localization carries is not reducibly equal to `Algebra.toModule`. -/
def GL2 :=
  Localization.Away (det k)

instance : CommRing (GL2 k) :=
  inferInstanceAs (CommRing <| Localization.Away <| det k)

instance :
    Algebra (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k) :=
  inferInstanceAs (Algebra _ <| Localization.Away <| det k)

instance :
    IsLocalization.Away (det k) (GL2 k) :=
  inferInstanceAs (IsLocalization.Away (det k) <| Localization.Away <| det k)

instance :
    Algebra k (GL2 k) :=
  ((algebraMap (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k)).comp
    (algebraMap k _)).toAlgebra

instance :
    IsScalarTower k (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k) :=
  .of_algebraMap_eq fun _ => rfl

variable {k}

/-- The function on `GL₂` that reads off the entry `x_{ij}`. -/
def x (i j : Fin 2) :
    GL2 k :=
  algebraMap (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k)
    (MvPolynomial.X (i, j))

/-- The function `det⁻¹` on `GL₂`. -/
def dinv : GL2 k :=
  IsLocalization.Away.invSelf (det k)

lemma algebraMap_det :
    algebraMap _ (GL2 k) (det k) =
      x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  simp only [det, x, map_sub, map_mul]

lemma det_mul_dinv :
    (x 0 0 * x 1 1 - x 0 1 * x 1 0) * (dinv : GL2 k) = 1 := by
  rw [← algebraMap_det (k := k)]
  exact IsLocalization.Away.mul_invSelf (det k)

lemma algHom_ext {A : Type*} [CommRing A] [Algebra k A]
    {f g : GL2 k →ₐ[k] A} (h : ∀ r s, f (x r s) = g (x r s)) :
    f = g := by
  have hpoly :
      f.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k)) = g.comp
        (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2 × Fin 2) k) (GL2 k)) :=
    MvPolynomial.algHom_ext fun (c : Fin 2 × Fin 2) => h c.1 c.2
  apply AlgHom.coe_ringHom_injective
  exact IsLocalization.ringHom_ext (Submonoid.powers (det k))
    (congrArg AlgHom.toRingHom hpoly)

/-- The `k`-algebra map `k[GL₂] → A` that sends `x_{ij}` to `v i j`, for a `2 × 2` matrix `v`
over `A` whose determinant is a unit. -/
def liftGL2 {A : Type*} [CommRing A] [Algebra k A]
    (v : Fin 2 → Fin 2 → A) (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) :
    GL2 k →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom (det k)
    (f := MvPolynomial.aeval fun c => v c.1 c.2)
    (by simpa only [det, map_sub, map_mul, MvPolynomial.aeval_X] using hv)

@[simp] lemma liftGL2_x {A : Type*} [CommRing A] [Algebra k A]
    (v : Fin 2 → Fin 2 → A) (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0))
    (i j : Fin 2) : liftGL2 v hv (x i j : GL2 k) = v i j := by
  simp [liftGL2, x]

variable (k) in
/-- The map `a ↦ a ⊗ 1` into the tensor square. -/
abbrev iL : GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k :=
  Algebra.TensorProduct.includeLeft

variable (k) in
/-- The map `b ↦ 1 ⊗ b` into the tensor square. -/
abbrev iR : GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k :=
  Algebra.TensorProduct.includeRight

lemma tmul_eq (a b : GL2 k) :
    a ⊗ₜ[k] b = iL k a * iR k b := by simp

lemma isUnit_comul :
    IsUnit ((∑ c, x 0 c ⊗ₜ[k] x c 0) * (∑ c, x 1 c ⊗ₜ[k] x c 1) -
      (∑ c, x 0 c ⊗ₜ[k] x c 1) * (∑ c, x 1 c ⊗ₜ[k] x c 0) : GL2 k ⊗[k] GL2 k) := by
  have hl := congrArg (iL k) (det_mul_dinv (k := k))
  have hr := congrArg (iR k) (det_mul_dinv (k := k))
  simp only [map_one, map_mul, map_sub] at hl hr
  refine .of_mul_eq_one (iL k dinv * iR k dinv) ?_
  simp only [tmul_eq, Fin.sum_univ_two]
  linear_combination hl +
    ((iL k (x 0 0) * iL k (x 1 1) - iL k (x 0 1) * iL k (x 1 0)) * iL k dinv) * hr

/-- The comultiplication `x_{ij} ↦ ∑_l x_{il} ⊗ x_{lj}`, dual to the product of matrices. -/
def comulGL2 :
    GL2 k →ₐ[k] GL2 k ⊗[k] GL2 k :=
  liftGL2 (fun r s => ∑ c, x r c ⊗ₜ x c s) isUnit_comul

/-- The counit `x_{ij} ↦ δ_{ij}`, which evaluates at the identity matrix. -/
def counitGL2 :
    GL2 k →ₐ[k] k :=
  liftGL2 (fun r s => if r = s then 1 else 0) (by simp)

instance : Bialgebra k (GL2 k) :=
  Bialgebra.ofAlgHom comulGL2 counitGL2
    (algHom_ext fun r s => by
      simp [tmul_add, add_tmul, comulGL2, Fin.sum_univ_two]; abel)
    (algHom_ext fun r s => by
      fin_cases r <;> fin_cases s <;> simp [comulGL2, counitGL2, Fin.sum_univ_two])
    (algHom_ext fun r s => by
      fin_cases r <;> fin_cases s <;> simp [comulGL2, counitGL2, Fin.sum_univ_two])

lemma comulAlgHom_eq :
    Bialgebra.comulAlgHom k (GL2 k) = comulGL2 :=
  AlgHom.ext fun _ => rfl

lemma counitAlgHom_eq :
    Bialgebra.counitAlgHom k (GL2 k) = counitGL2 :=
  AlgHom.ext fun _ => rfl

lemma comul_x (i j : Fin 2) : Bialgebra.comulAlgHom k (GL2 k) (x i j) =
    ∑ c, x i c ⊗ₜ x c j := by
  rw [comulAlgHom_eq, comulGL2, liftGL2_x]

lemma counit_x (i j : Fin 2) : Bialgebra.counitAlgHom k (GL2 k) (x i j) =
    if i = j then 1 else 0 := by
  rw [counitAlgHom_eq, counitGL2, liftGL2_x]

/-- The antipode, dual to inversion of matrices: the image of `x_{ij}` is the `ij` entry of the
adjugate, times `det⁻¹`. -/
def antipodeGL2 :
    GL2 k →ₐ[k] GL2 k :=
  liftGL2
    ![![x 1 1 * dinv, -x 0 1 * dinv],
      ![-x 1 0 * dinv, x 0 0 * dinv]]
    (IsUnit.of_mul_eq_one (x 0 0 * x 1 1 - x 0 1 * x 1 0) <| by
      have hd := det_mul_dinv (k := k)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination hd + ((x 0 0 * x 1 1 - x 0 1 * x 1 0) * dinv) * hd)

instance : HopfAlgebra k (GL2 k) :=
  HopfAlgebra.ofAlgHom antipodeGL2
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comul_x, counit_x]
      fin_cases r <;> fin_cases s <;>
        simp [antipodeGL2, Fin.sum_univ_two] <;>
        first | linear_combination det_mul_dinv (k := k) | ring1)
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comul_x, counit_x]
      fin_cases r <;> fin_cases s <;>
        simp [antipodeGL2, Fin.sum_univ_two] <;>
        first | linear_combination det_mul_dinv (k := k) | ring1)

lemma point_ext {R : Type*} [CommRing R] [Algebra k R]
    {p q : Points k (GL2 k) R}
    (h : ∀ r s, p.val.ofConv (x r s) = q.val.ofConv (x r s)) : p = q := by
  apply Units.ext
  exact WithConv.ofConv_injective (algHom_ext h)

lemma mul_val {R : Type*} [CommRing R] [Algebra k R]
    (p q : Points k (GL2 k) R) (i j : Fin 2) :
    (p * q).val.ofConv (x i j) = ∑ c, p.val.ofConv (x i c) * q.val.ofConv (x c j) := by
  rw [Units.val_mul]
  rw [AlgHom.convMul_def]
  simp only [AlgHom.comp_apply, comul_x, map_sum, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

lemma ofAlgHom_val {R : Type*} [CommRing R] [Algebra k R]
    (f : GL2 k →ₐ[k] R) (h : GL2 k) :
    (Points.ofAlgHom k (GL2 k) f).val.ofConv h = f h :=
  rfl

/-- The root `e₁ - e₂`, which we take as the positive root of `GL₂`. -/
abbrev αGL : Module.Dual ℤ (ℤ × ℤ) :=
  LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ

/-- The roots `±(e₁ - e₂)` and coroots `±(1, -1)` of `GL₂`, as a root datum. Cocharacters form
the lattice `Y = ℤ²`, and characters form the dual lattice `X = Hom(ℤ², ℤ)`. -/
def gl2Datum :
    RootPairing Bool ℤ (Module.Dual ℤ (ℤ × ℤ)) (ℤ × ℤ) where
  toLinearMap :=
    LinearMap.id
  isPerfPair_toLinearMap :=
    LinearMap.IsPerfPair.id
  root := ⟨fun b => if b then αGL else -αGL, by
    intro b c hbc
    cases b <;> cases c <;>
      first | rfl | (have h₀ := LinearMap.congr_fun hbc (1, 0); simp at h₀)⟩
  coroot := ⟨fun b => if b then (1, -1) else (-1, 1), by
    intro b c hbc
    cases b <;> cases c <;> simp_all⟩
  root_coroot_two b := by cases b <;> rfl
  reflectionPerm := fun _ => Equiv.swap true false
  reflectionPerm_root b c := by
    cases b <;> cases c <;> ext <;> simp <;> rfl
  reflectionPerm_coroot b c := by
    cases b <;> cases c <;> simp <;> rfl

/-- The base of `gl2Datum` that consists of `e₁ - e₂` alone. -/
def gl2Base :
    gl2Datum.Base where
  support :=
    {true}
  linearIndepOn_root := by
    simpa using
      LinearIndepOn.singleton (R := ℤ) (i := true)
        (v := gl2Datum.root) (gl2Datum.ne_zero true)
  linearIndepOn_coroot := by
    simpa using
      LinearIndepOn.singleton (R := ℤ) (i := true)
        (v := gl2Datum.coroot) (gl2Datum.ne_zero' true)
  root_mem_or_neg_mem b := by
    cases b with
    | true =>
      left
      exact AddSubmonoid.subset_closure
        ⟨true, Finset.mem_singleton_self true, rfl⟩
    | false =>
      have hneg : -gl2Datum.root false = gl2Datum.root true := by
        change - -αGL = αGL
        exact neg_neg αGL
      right
      rw [hneg]
      exact AddSubmonoid.subset_closure
        ⟨true, Finset.mem_singleton_self true, rfl⟩
  coroot_mem_or_neg_mem b := by
    cases b with
    | true =>
      left
      exact AddSubmonoid.subset_closure
        ⟨true, Finset.mem_singleton_self true, rfl⟩
    | false =>
      have hneg : -gl2Datum.coroot false = gl2Datum.coroot true := by
        change -((-1, 1) : ℤ × ℤ) = (1, -1); simp
      right
      rw [hneg]
      exact AddSubmonoid.subset_closure
        ⟨true, Finset.mem_singleton_self true, rfl⟩

lemma gl2Base_isPos_iff (i : Bool) :
    gl2Base.IsPos i ↔ i = true := by
  have htrue : gl2Base.IsPos true := by
    refine RootPairing.Base.isPos_of_mem_support ?_
    simp only [Finset.mem_singleton, gl2Base]
  cases i with
  | true => exact ⟨fun _ => rfl, fun _ => htrue⟩
  | false =>
    refine ⟨fun hfalse => ?_, fun h => (Bool.false_ne_true h).elim⟩
    refine False.elim
      ((RootPairing.Base.IsPos.neg_iff_not gl2Base true).mp ?_ htrue)
    exact hfalse

/-- The character `e₁`, projection to the first coordinate. -/
abbrev e₁ : Module.Dual ℤ (ℤ × ℤ) :=
  LinearMap.fst ℤ ℤ ℤ

/-- The character `e₂`, projection to the second coordinate. -/
abbrev e₂ : Module.Dual ℤ (ℤ × ℤ) :=
  LinearMap.snd ℤ ℤ ℤ

/-- The character lattice `X` of the torus of diagonal matrices in `GL₂`. -/
abbrev XG :=
  Module.Dual ℤ (ℤ × ℤ)

lemma single_mul_neg
    (χ : XG) :
    (AddMonoidAlgebra.single χ 1 : AddMonoidAlgebra k XG) *
      AddMonoidAlgebra.single (-χ) 1 = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, mul_one, add_neg_cancel, AddMonoidAlgebra.one_def]

variable (k) in
/-- The map `k[GL₂] → k[X]` that restricts a function to the diagonal torus. It sends `x₀₀` to
`e₁` and `x₁₁` to `e₂`, and kills the off-diagonal coordinates. -/
def torusAlgHom :
    GL2 k →ₐ[k] AddMonoidAlgebra k XG :=
  liftGL2
    ![![AddMonoidAlgebra.single e₁ 1, 0],
      ![0, AddMonoidAlgebra.single e₂ 1]]
    (IsUnit.of_mul_eq_one
      (AddMonoidAlgebra.single (-e₂) 1 * AddMonoidAlgebra.single (-e₁) 1) (by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, mul_zero]
        linear_combination single_mul_neg (k := k) e₂ +
          (AddMonoidAlgebra.single e₂ 1 * AddMonoidAlgebra.single (-e₂) 1 :
            AddMonoidAlgebra k XG) * single_mul_neg (k := k) e₁))

lemma torusAlgHom_x (i j : Fin 2) :
    torusAlgHom k (x i j) =
      ![![AddMonoidAlgebra.single e₁ 1, 0],
        ![0, AddMonoidAlgebra.single e₂ 1]] i j := by
  simp only [torusAlgHom, liftGL2_x]

variable (k) in
/-- The bialgebra map underlying `torusAlgHom`: it is compatible with counit and
comultiplication. -/
def torusGL2 : GL2 k →ₐc[k] AddMonoidAlgebra k XG := BialgHom.ofAlgHom (torusAlgHom k)
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply, counit_x, torusAlgHom_x]
      fin_cases r <;> fin_cases s <;> simp)
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comul_x, torusAlgHom_x]
      fin_cases r <;> fin_cases s <;>
        simp [Bialgebra.comulAlgHom_apply, torusAlgHom_x, Fin.sum_univ_two])

variable (k) in
/-- Pullback of functions along the two root homomorphisms `𝔾ₐ → GL₂`. The image is the upper
unitriangular group for `true` and the lower one for `false`. -/
def rootHomGL2 :
    Bool → (GL2 k →ₐ[k] Polynomial k)
  | true =>
    liftGL2 ![![1, Polynomial.X], ![0, 1]] (by simp)
  | false =>
    liftGL2 ![![1, 0], ![Polynomial.X, 1]] (by simp)

lemma rootPoint_val {R : Type*} [CommRing R] [Algebra k R]
    (u : GL2 k →ₐ[k] Polynomial k) (y : R) (h : GL2 k) :
    (rootPoint u y).val.ofConv h = Polynomial.aeval y (u h) := rfl

lemma torusPoint_val {R : Type*} [CommRing R] [Algebra k R]
    (t : Multiplicative XG →* R) (h : GL2 k) :
    (torusPoint (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) t).val.ofConv h =
      AddMonoidAlgebra.lift k R XG t (torusAlgHom k h) :=
  rfl

lemma rootHomGL2_true_x (i j : Fin 2) : rootHomGL2 k true (x i j) =
    ![![1, Polynomial.X], ![0, 1]] i j := by
  simp only [rootHomGL2, liftGL2_x]

lemma rootHomGL2_false_x (i j : Fin 2) : rootHomGL2 k false (x i j) =
    ![![1, 0], ![Polynomial.X, 1]] i j := by
  simp only [rootHomGL2, liftGL2_x]

lemma gl2Datum_root (b : Bool) :
    gl2Datum.root b = if b then αGL else -αGL := rfl

@[simp] lemma gl2Datum_coroot (b : Bool) : gl2Datum.coroot b =
    if b then ((1 : ℤ), (-1 : ℤ)) else (-1, 1) := rfl

@[simp] lemma gl2Datum_toLinearMap :
    gl2Datum.toLinearMap = LinearMap.id := rfl

lemma gl2Datum_coroot' (b : Bool) (χ : XG) : gl2Datum.coroot' b χ =
    χ (if b then (1, -1) else (-1, 1)) := rfl

lemma isRootHom_gl2 (b : Bool) : IsRootHom
    (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG)
    (gl2Datum.root b) (rootHomGL2 k b) := by
  refine ⟨fun q => ⟨Polynomial.aeval (if b then x 0 1 else x 1 0) q, ?_⟩, ?_, ?_⟩
  -- The variable is the image of an off-diagonal coordinate, so the map is onto.
  · cases b
    · rw [← Polynomial.aeval_algHom_apply, if_neg Bool.false_ne_true, rootHomGL2_false_x]
      exact Polynomial.aeval_X_left_apply q
    · rw [← Polynomial.aeval_algHom_apply, if_pos rfl, rootHomGL2_true_x]
      exact Polynomial.aeval_X_left_apply q
  -- Sums go to products: compare the four matrix entries.
  · refine point_ext fun i j => ?_
    simp only [rootPoint_val, mul_val, Fin.sum_univ_two]
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [rootHomGL2_false_x, rootHomGL2_true_x] <;> ring1
  -- For conjugation by the torus, move the inverse to the other side first.
  · refine mul_inv_eq_iff_eq_mul.mpr ?_
    have hα :
        universalTorusPoint k XG (Multiplicative.ofAdd (gl2Datum.root b)) *
          universalTorusPoint k XG
            (Multiplicative.ofAdd (if b then e₂ else e₁)) =
          universalTorusPoint k XG
            (Multiplicative.ofAdd (if b then e₁ else e₂)) := by
      rw [← map_mul, ← ofAdd_add]; congr 2
      cases b <;>
        simp [gl2Datum_root]
    refine point_ext fun i j => ?_
    simp only [torusPoint_val, rootPoint_val, torusAlgHom_x, mul_val, Fin.sum_univ_two]
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [AddMonoidAlgebra.lift_single, rootHomGL2_true_x, rootHomGL2_false_x] at hα ⊢ <;>
      first | ring1
            | linear_combination Polynomial.X * hα
            | linear_combination -Polynomial.X * hα

lemma coroot_gl2 (c : Bool) :
    (rootPoint (rootHomGL2 k c)
          (universalUnit k : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k (!c))
          (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (rootHomGL2 k c)
          (universalUnit k : LaurentPolynomial k)) *
      (rootPoint (rootHomGL2 k c)
          (1 : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k (!c))
          (-1 : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k c)
          (1 : LaurentPolynomial k))⁻¹ =
      torusPoint (torusGL2 k : GL2 k →ₐ[k] _) (cocharacterPoint
        (gl2Datum.coroot' c) (universalUnit k)) := by
  have cancel : (universalUnit k : LaurentPolynomial k) * ↑(universalUnit k)⁻¹ = 1 :=
    Units.mul_inv _
  rw [mul_inv_eq_iff_eq_mul]
  refine point_ext fun r s => ?_
  simp only [torusAlgHom_x, torusPoint_val, rootPoint_val, mul_val, Fin.sum_univ_two]
  cases c <;> fin_cases r <;> fin_cases s <;>
    simp [cocharacterPoint, gl2Datum_coroot', AddMonoidAlgebra.lift_single,
      rootHomGL2_true_x, rootHomGL2_false_x] <;>
    first
      | ring1
      | linear_combination cancel
      | linear_combination -cancel
      | linear_combination (universalUnit k : LaurentPolynomial k) * cancel
      | linear_combination -(universalUnit k : LaurentPolynomial k) * cancel
      | linear_combination (↑(universalUnit k)⁻¹ : LaurentPolynomial k) * cancel
      | linear_combination -(↑(universalUnit k)⁻¹ : LaurentPolynomial k) * cancel

lemma torus_surjective :
    Function.Surjective (torusGL2 k) := by
  -- the image of the relation `det * det⁻¹ = 1` on the torus
  have rel := congrArg (torusAlgHom k) (det_mul_dinv (k := k))
  simp only [torusAlgHom_x, map_one, map_sub, map_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero, sub_zero, mul_zero] at rel
  have closed (v w : XG) (hv : AddMonoidAlgebra.single v (1 : k) ∈ (torusAlgHom k).range)
      (hw : AddMonoidAlgebra.single w (1 : k) ∈ (torusAlgHom k).range) :
      AddMonoidAlgebra.single (v + w) (1 : k) ∈ (torusAlgHom k).range := by
    have prod := Subalgebra.mul_mem _ hv hw
    rwa [AddMonoidAlgebra.single_mul_single, mul_one] at prod
  -- the characters which, together with their inverses, are hit by the torus map
  let H : AddSubgroup XG :=
    { carrier :=
        {w | AddMonoidAlgebra.single w (1 : k) ∈ (torusAlgHom k).range ∧
          AddMonoidAlgebra.single (-w) (1 : k) ∈ (torusAlgHom k).range}
      add_mem' := fun {v w} hv hw => by
        refine ⟨closed v w hv.1 hw.1, ?_⟩
        have opp := closed (-v) (-w) hv.2 hw.2
        rw [← neg_add] at opp
        exact opp
      zero_mem' := by
        simp only [← AddMonoidAlgebra.one_def, neg_zero, and_self, Set.mem_ofPred_eq]
        exact Subalgebra.one_mem _
      neg_mem' := fun {w} hw => ⟨hw.2, by simpa only [neg_neg] using hw.1⟩ }
  have fst_mem : e₁ ∈ H := by
    refine ⟨⟨x 0 0, by simp [torusAlgHom_x]⟩, ⟨x 1 1 * dinv, ?_⟩⟩
    change torusAlgHom k (x 1 1 * dinv) = _
    simp only [map_mul, torusAlgHom_x, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination AddMonoidAlgebra.single (-e₁) (1 : k) * rel +
      (-(AddMonoidAlgebra.single e₂ (1 : k) * torusAlgHom k dinv)) * single_mul_neg (k := k) e₁
  have snd_mem : e₂ ∈ H := by
    refine ⟨⟨x 1 1, by simp [torusAlgHom_x]⟩, ⟨x 0 0 * dinv, ?_⟩⟩
    change torusAlgHom k (x 0 0 * dinv) = _
    simp only [map_mul, torusAlgHom_x, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination AddMonoidAlgebra.single (-e₂) (1 : k) * rel +
      (-(AddMonoidAlgebra.single e₁ (1 : k) * torusAlgHom k dinv)) * single_mul_neg (k := k) e₂
  have every (w : XG) : AddMonoidAlgebra.single w (1 : k) ∈ (torusAlgHom k).range := by
    have expand : w = w (1, 0) • e₁ + w (0, 1) • e₂ := by
      ext <;> simp
    rw [expand]
    exact (H.add_mem (H.zsmul_mem fst_mem _) (H.zsmul_mem snd_mem _)).1
  intro z
  have hz : z ∈ (torusAlgHom k).range := by
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add f₁ f₂ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
    | single w a =>
      have scaled := Subalgebra.smul_mem _ (every w) a
      rwa [AddMonoidAlgebra.smul_single', mul_one] at scaled
  exact hz

variable (k) in
/-- Functions on the big cell `U⁻ × T × U⁺`: the polynomial ring `k[X][x_α, x_{-α}]`. -/
abbrev LG :=
  MvPolynomial Bool (AddMonoidAlgebra k XG)

variable (k) in
/-- The comorphism of the multiplication map from the big cell to `GL₂`. -/
abbrev bigCell :
    GL2 k →ₐ[k] LG k :=
  bigCellMap
    (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG)
    (rootHomGL2 k) [false] [true]

variable (k) in
/-- The character `χ` viewed as the constant `e_χ` of `k[X][x_α, x_{-α}]`. -/
abbrev cs (w : XG) :
    LG k :=
  MvPolynomial.C (AddMonoidAlgebra.single w 1)

lemma cs_mul_neg (w : XG) :
    cs k w * cs k (-w) = 1 := by
  rw [← map_mul, single_mul_neg]
  exact map_one _

lemma bigCell_x (r s : Fin 2) :
    bigCell k (x r s) =
      ![![cs k e₁,
          cs k e₁ * MvPolynomial.X true],
        ![MvPolynomial.X false * cs k e₁,
          MvPolynomial.X false * cs k e₁ *
            MvPolynomial.X true + cs k e₂]] r s := by
  simp only [bigCellMap, bigCell, List.prod_nil, List.prod_cons, List.map_nil, List.map_cons,
    mul_one]
  -- evaluate the product of the three points entry by entry
  change (_ * _ * _ : Points k (GL2 k) (LG k)).val.ofConv (x r s) = _
  simp only [mul_val, Fin.sum_univ_two, torusPoint_val, rootPoint_val, torusAlgHom_x]
  fin_cases r <;> fin_cases s <;>
    simp [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.lift_single,
      rootHomGL2_false_x, rootHomGL2_true_x] <;>
    ring1

variable (k) in
/-- The coordinate ring `k[x_{ij}]` of `2 × 2` matrices. -/
abbrev P2 :=
  MvPolynomial (Fin 2 × Fin 2) k

variable (k) in
/-- The equation `x₀₀ · det` whose nonvanishing cuts out the big cell. -/
abbrev fP :
    P2 k :=
  MvPolynomial.X (0, 0) * det k

variable (k) in
/-- The localization `k[x_{ij}][(x₀₀ det)⁻¹]`; it is isomorphic to `k[X][x_α, x_{-α}]` through
the big cell. -/
abbrev QG :=
  Localization.Away (fP k)

/-- The image of `x_{ij}` in `QG`. -/
abbrev q (r s : Fin 2) :
    QG k :=
  algebraMap (P2 k) (QG k) (MvPolynomial.X (r, s))

/-- The determinant as an element of `QG`. -/
abbrev qD :
    QG k :=
  q 0 0 * q 1 1 -
    q 0 1 * q 1 0

/-- The element `(x₀₀ det)⁻¹` of `QG`. -/
abbrev qv :
    QG k :=
  IsLocalization.Away.invSelf (fP k)

lemma hqv :
    q 0 0 * qD * (qv : QG k) = 1 := by
  have key := IsLocalization.Away.mul_invSelf (S := QG k) (fP k)
  simp only [det, fP, map_sub, map_mul] at key
  exact key

/-- The unit `x₀₀` of `QG`, with inverse `det · (x₀₀ det)⁻¹`. -/
def us : (QG k)ˣ where
  val := q 0 0
  inv := qD * qv
  val_inv := by linear_combination hqv (k := k)
  inv_val := by linear_combination hqv (k := k)

/-- The unit `det / x₀₀` of `QG`. -/
def ut : (QG k)ˣ where
  val := qD * qD * qv
  inv := q 0 0 * q 0 0 * qv
  val_inv := by linear_combination (q 0 0 * qD * qv + 1) * hqv (k := k)
  inv_val := by linear_combination (q 0 0 * qD * qv + 1) * hqv (k := k)

/-- The character `χ` goes to `s^{χ(1,0)} t^{χ(0,1)}`, where `s = x₀₀` and `t = det / x₀₀`. -/
def ψ :
    Multiplicative XG →* (QG k)ˣ where
  toFun w := us ^ (Multiplicative.toAdd w (1, 0)) * ut ^ (Multiplicative.toAdd w (0, 1))
  map_one' := by simp
  map_mul' v w := by
    simp only [zpow_add, LinearMap.add_apply, toAdd_mul]
    exact mul_mul_mul_comm _ _ _ _

variable (k) in
/-- The algebra map `k[X] → QG` induced by `ψ`. -/
def ρA :
    AddMonoidAlgebra k XG →ₐ[k] QG k :=
  AddMonoidAlgebra.lift k (QG k) XG
    ((Units.coeHom (QG k)).comp ψ)

variable (k) in
/-- The extension of `ρA` to `k[X][x_α, x_{-α}] → QG` with `x_α ↦ x₀₁/x₀₀` and
`x_{-α} ↦ x₁₀/x₀₀`. -/
def ρ :
    LG k →ₐ[k] QG k :=
  { MvPolynomial.eval₂Hom
      (ρA k).toRingHom
      (fun c => if c then q 0 1 * qD * qv else q 1 0 * qD * qv) with
    commutes' := fun r => by
      show MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap k _ r)) = _
      rw [MvPolynomial.eval₂Hom_C]
      exact (ρA k).commutes r }

lemma ρ_X (c : Bool) :
    ρ k (MvPolynomial.X c) =
      if c then q 0 1 * qD * qv else q 1 0 * qD * qv := by
  simp [ρ]

lemma ρ_cs (w : XG) :
    ρ k (cs k w) =
      ((ψ (Multiplicative.ofAdd w) : (QG k)ˣ) : QG k) := by
  simp [ρA, ρ, AddMonoidAlgebra.lift_single]

lemma ρ_cs_e₁ :
    ρ k (cs k e₁) = q 0 0 := by
  rw [ρ_cs]
  simp [ψ, us]

lemma ρ_cs_e₂ :
    ρ k (cs k e₂) = qD * qD * qv := by
  rw [ρ_cs]
  simp [ψ, ut]

lemma ρ_bigCell (f : P2 k) :
    ρ k (bigCell k (algebraMap (P2 k) (GL2 k) f)) =
      algebraMap (P2 k) (QG k) f := by
  -- both sides are algebra maps in `f`, so it suffices to compare them on the variables
  have agree :
      (ρ k).comp ((bigCell k).comp
        (IsScalarTower.toAlgHom k (P2 k) (GL2 k))) = IsScalarTower.toAlgHom k (P2 k) (QG k) := by
    refine MvPolynomial.algHom_ext fun idx => ?_
    rcases idx with ⟨r, s⟩
    simp only [IsScalarTower.toAlgHom_apply, AlgHom.comp_apply]
    rw [show algebraMap (P2 k) (GL2 k) (MvPolynomial.X (r, s)) = x r s from rfl, bigCell_x]
    fin_cases r <;> fin_cases s <;>
      simp [ρ_X, ρ_cs_e₁, ρ_cs_e₂] <;>
      first
        | ring1
        | linear_combination (q 0 1 : QG k) * hqv (k := k)
        | linear_combination (q 1 0 : QG k) * hqv (k := k)
        | linear_combination (q 1 0 * q 0 1 * qD * qv + q 1 1 : QG k) * hqv (k := k)
  exact DFunLike.congr_fun agree f

lemma bigCell_fP :
    bigCell k (algebraMap (P2 k) (GL2 k) (fP k)) = cs k e₁ *
      (cs k e₁ * cs k e₂) := by
  have coord : ∀ r s : Fin 2,
      algebraMap (P2 k) (GL2 k) (MvPolynomial.X (r, s)) = x r s := fun _ _ => rfl
  simp only [det, fP, map_sub, map_mul]
  rw [coord, coord, coord, coord]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, bigCell_x]
  ring

lemma isUnit_bigCell_fP :
    IsUnit (bigCell k (algebraMap (P2 k) (GL2 k) (fP k))) := by
  have unit_cs (w : XG) : IsUnit (cs k w) :=
    IsUnit.of_mul_eq_one (cs k (-w)) (cs_mul_neg w)
  rw [bigCell_fP]
  exact (unit_cs e₁).mul ((unit_cs e₁).mul (unit_cs e₂))

variable (k) in
/-- The map `QG → k[X][x_α, x_{-α}]` inverse to `ρ`, obtained by localizing the big cell. -/
def ρinv :
    QG k →ₐ[k] LG k :=
  IsLocalization.Away.liftAlgHom (fP k) (f := (bigCell k).comp
    (IsScalarTower.toAlgHom k (P2 k) (GL2 k))) isUnit_bigCell_fP

lemma ρinv_algebraMap (f : P2 k) :
    ρinv k (algebraMap (P2 k) (QG k) f) =
      bigCell k (algebraMap (P2 k) (GL2 k) f) :=
  IsLocalization.Away.lift_eq (fP k) (S := QG k) isUnit_bigCell_fP f

lemma ρinv_q (r s : Fin 2) :
    ρinv k (q r s) = bigCell k (x r s) :=
  ρinv_algebraMap _

lemma ρinv_qv :
    bigCell k (algebraMap (P2 k) (GL2 k) (fP k)) *
      ρinv k qv = 1 := by
  have key := congrArg (ρinv k) (IsLocalization.Away.mul_invSelf (S := QG k) (fP k))
  rwa [map_mul, map_one, ρinv_algebraMap] at key

/-- The characters as units of `k[X][x_α, x_{-α}]`, `χ ↦ e_χ`. -/
def φ :
    Multiplicative XG →* (LG k)ˣ :=
  (Units.map
      (MvPolynomial.C : AddMonoidAlgebra k XG →+* LG k).toMonoidHom).comp
    (MonoidHom.toHomUnits
      (AddMonoidAlgebra.of k XG))

lemma ρinv_ρ :
    (ρinv k).comp (ρ k) = AlgHom.id k (LG k) := by
  have key := ρinv_qv (k := k)
  rw [bigCell_fP] at key
  -- `ρinv` takes the two units `s`, `t` to the characters `e₁`, `e₂`
  have map_us : Units.map (ρinv k).toMonoidHom us = φ (Multiplicative.ofAdd e₁) := by
    refine Units.ext ?_
    simp only [Units.coe_map, us]
    change ρinv k (q 0 0) = _
    rw [ρinv_q, bigCell_x]
    rfl
  have map_ut : Units.map (ρinv k).toMonoidHom ut = φ (Multiplicative.ofAdd e₂) := by
    refine Units.ext ?_
    simp only [Units.coe_map, ut]
    change ρinv k (qD * qD * qv) = _
    simp only [ρinv_q, bigCell_x, map_sub, map_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    change _ = cs k e₂
    linear_combination (cs k e₂) * key
  refine MvPolynomial.algHom_ext'
    (AddMonoidAlgebra.algHom_ext (fun w => ?_) (Subsingleton.elim _ _)) fun c => ?_
  · have expand : w (1, 0) • e₁ + w (0, 1) • e₂ = w := by ext <;> simp
    simp only [AlgHom.id_apply, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
    rw [show algebraMap (AddMonoidAlgebra k XG) (LG k)
      (AddMonoidAlgebra.single w 1) = cs k w from rfl, ρ_cs]
    change ((Units.map (ρinv k).toMonoidHom
      (ψ (Multiplicative.ofAdd w)) : (LG k)ˣ) : LG k) = _
    simp only [ψ, toAdd_ofAdd, OneHom.coe_mk, MonoidHom.coe_mk]
    rw [map_mul, map_zpow, map_zpow, map_us, map_ut,
      ← map_zpow φ, ← map_zpow φ, ← map_mul φ, ← ofAdd_zsmul,
      ← ofAdd_zsmul, ← ofAdd_add, expand]
    rfl
  · simp only [ρ_X, AlgHom.id_apply, AlgHom.comp_apply]
    cases c <;> simp only [Bool.false_eq_true, if_true, if_false, ρinv_q, bigCell_x,
      map_sub, map_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    · linear_combination (MvPolynomial.X false : LG k) * key
    · linear_combination (MvPolynomial.X true : LG k) * key

variable [IsDomain k]

lemma det_ne_zero :
    det k ≠ 0 := by
  intro vanish
  -- the determinant of the identity matrix is `1`
  have at_one := congrArg
    (MvPolynomial.eval fun s : Fin 2 × Fin 2 => if s.1 = s.2 then (1 : k) else 0) vanish
  simp [det] at at_one

lemma algebraMap_QG_injective : Function.Injective (algebraMap (P2 k) (QG k)) := by
  have nonzero : fP k ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero ((0, 0) : Fin 2 × Fin 2)) det_ne_zero
  exact IsLocalization.injective (QG k) (M := Submonoid.powers (fP k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors nonzero)

lemma bigCell_injective :
    Function.Injective (bigCell k) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  obtain ⟨⟨f, d⟩, hfd⟩ := IsLocalization.surj (Submonoid.powers (det k)) g
  have image_zero : algebraMap (P2 k) (QG k) f = 0 := by
    rw [← ρ_bigCell, ← hfd, map_mul, hg, zero_mul, map_zero]
  have f_zero : f = 0 := algebraMap_QG_injective (image_zero.trans (map_zero _).symm)
  rw [f_zero, map_zero] at hfd
  exact (IsLocalization.map_units (GL2 k) d).mul_left_eq_zero.mp hfd

lemma bigCell_isDense :
    IsDenseBasicOpenImmersion (bigCell k) := by
  refine ⟨bigCell_injective, algebraMap (P2 k) (GL2 k) (fP k), isUnit_bigCell_fP, fun y => ?_⟩
  -- clear the denominator of `ρ y`, then go back along `ρinv`
  obtain ⟨⟨f, d⟩, hfd⟩ := IsLocalization.surj (Submonoid.powers (fP k)) (ρ k y)
  obtain ⟨m, hm⟩ := d.prop
  refine ⟨algebraMap (P2 k) (GL2 k) f, m, ?_⟩
  have key := congrArg (ρinv k) hfd
  rw [map_mul, ← AlgHom.comp_apply, ρinv_ρ, AlgHom.id_apply] at key
  rw [ρinv_algebraMap, ρinv_algebraMap, ← hm, map_pow, map_pow] at key
  simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, map_pow] using key

/-- The split reductive group `GL₂` over a domain, with its diagonal torus and the root datum
`gl2Datum`. -/
def gl2Split :
    SplitReductiveGroup k (GL2 k) Bool XG (ℤ × ℤ) where
  rootDatum := gl2Datum
  torus := torusGL2 k
  torus_surjective :=
    torus_surjective
  exists_rootHom :=
    ⟨rootHomGL2 k, isRootHom_gl2,
      fun c => by cases c <;> exact coroot_gl2 _,
      gl2Base, [false], [true],
      by simp, by simp,
      fun c => by cases c <;> simp [gl2Base_isPos_iff],
      fun c => by cases c <;> simp [gl2Base_isPos_iff],
      bigCell_isDense⟩

end GL2

section Borel

variable {k : Type} [CommRing k]

variable (k) in
/-- The ideal generated by `x₁₀`, which defines the upper triangular Borel in `GL₂`. -/
abbrev IB :
    Ideal (GL2 k) :=
  Ideal.span {x 1 0}

variable (k) in
/-- The coordinate ring `k[B] = k[GL₂]/(x₁₀)` of the Borel `B ⊆ GL₂` of upper triangular
matrices. -/
abbrev BorelRing :=
  GL2 k ⧸ IB k

variable (k) in
/-- Restriction of functions from `GL₂` to `B`, the quotient map `k[GL₂] → k[B]`. -/
def πB :
    GL2 k →ₐ[k] BorelRing k :=
  Ideal.Quotient.mkₐ k (IB k)

lemma πB_x10 : πB k (x 1 0) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

lemma ker_le {A : Type*} [CommRing A] [Algebra k A]
    (u : GL2 k →ₐ[k] A) (hu : u (x 1 0) = 0) :
    ∀ b ∈ IB k, u b = 0 := by
  intro b hb
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  rw [map_mul, hu, zero_mul]

/-- The map `k[B] → A` induced by a `k`-algebra map `u : k[GL₂] → A` that kills `x₁₀`. -/
def liftB {A : Type*} [CommRing A] [Algebra k A]
    (u : GL2 k →ₐ[k] A) (hu : u (x 1 0) = 0) :
    BorelRing k →ₐ[k] A :=
  Ideal.Quotient.liftₐ (IB k) u (ker_le u hu)

@[simp] lemma liftB_mk {A : Type*} [CommRing A] [Algebra k A]
    (u : GL2 k →ₐ[k] A) (hu : u (x 1 0) = 0) (b : GL2 k) :
    liftB u hu (πB k b) = u b :=
  rfl

lemma algHom_extB {A : Type*} [CommRing A] [Algebra k A]
    {u v : BorelRing k →ₐ[k] A}
    (huv : ∀ r s, u (πB k (x r s)) = v (πB k (x r s))) : u = v := by
  have agree : u.comp (πB k) = v.comp (πB k) := algHom_ext fun r s => huv r s
  exact Ideal.Quotient.algHom_ext k agree

/-- Comultiplication on `k[B]`, induced by the one on `k[GL₂]`. -/
def comulB :
    BorelRing k →ₐ[k] BorelRing k ⊗[k] BorelRing k :=
  liftB
    ((Algebra.TensorProduct.map (πB k) (πB k)).comp
      (Bialgebra.comulAlgHom k (GL2 k)))
    (by
      rw [AlgHom.comp_apply, comul_x, Fin.sum_univ_two]
      simp [πB_x10])

/-- Counit on `k[B]`, induced by the one on `k[GL₂]`. -/
def counitB :
    BorelRing k →ₐ[k] k :=
  liftB (Bialgebra.counitAlgHom k (GL2 k)) (by
    rw [counit_x]
    exact if_neg (by decide))

lemma comulB_x (r s : Fin 2) :
    comulB (πB k (x r s)) =
      ∑ c, πB k (x r c) ⊗ₜ πB k (x c s) := by
  rw [comulB, liftB_mk,
    AlgHom.comp_apply, comul_x, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma counitB_x (r s : Fin 2) :
    counitB (πB k (x r s)) = if r = s then 1 else 0 := by
  rw [counitB, liftB_mk]
  exact counit_x ..

/-- The bialgebra structure on `k[B]` as a quotient of `k[GL₂]`. -/
instance :
    Bialgebra k (BorelRing k) :=
  Bialgebra.ofAlgHom comulB counitB
    (by
      refine algHom_extB (A := BorelRing k ⊗[k] (BorelRing k ⊗[k] BorelRing k)) fun r s => ?_
      simp [comulB_x (k := k), Fin.sum_univ_two,
        tmul_add, add_tmul]
      abel)
    (by
      refine algHom_extB fun r s => ?_
      fin_cases r <;> fin_cases s <;> simp [comulB_x, counitB_x, Fin.sum_univ_two])
    (by
      refine algHom_extB fun r s => ?_
      fin_cases r <;> fin_cases s <;> simp [comulB_x, counitB_x, Fin.sum_univ_two])

end Borel

/-- A split reductive model of `GL₂ = Spec ℚ[GL₂]` over `Spec ℚ`: the group itself, together with
its diagonal torus, the `GL₂` root datum (with roots `±(e₁ - e₂)`) and the root homomorphisms
`u_{±α}`. -/
def inhabitant_SplitReductiveModel : SplitReductiveModel
    ((Spec (.of (GL2 ℚ))).asOver (Spec (.of ℚ))) where
  H := GL2 ℚ
  ι := Bool
  X := XG
  Y := ℤ × ℤ
  split := gl2Split
  iso := Iso.refl _
  isMonHom := by
    rw [Iso.refl_hom]
    infer_instance

section Trivial

open Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

variable {𝒱 : Type*} [Category 𝒱]
  [CartesianMonoidalCategory 𝒱] (H W : 𝒱) [GrpObj H]

/-- The action of `H` on `H ⊗ W` given by left translation of the `H`-coordinate. -/
abbrev trivialModObj : ModObj H (H ⊗ W) where
  smul := (α_ H H W).inv ≫ μ ▷ W
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftUnitor_hom, MonObj.one_eq_one,
      MonObj.mul_eq_mul, MonObj.comp_one, MonObj.comp_mul]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [mul_assoc, MonObj.mul_eq_mul,
      MonObj.comp_mul]

attribute [local instance]
  trivialModObj in
lemma trivial_smul :
    ModObj.smul (M := H) (X := H ⊗ W) =
      (α_ H H W).inv ≫ μ ▷ W :=
  rfl

attribute [local instance]
  trivialModObj in
lemma trivial_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ W) ≫ snd H W =
      snd H (H ⊗ W) ≫ snd H W := by
  rw [trivial_smul]
  simp

attribute [local instance]
  trivialModObj in
/-- For the trivial torsor, the shear map `(g, h, y) ↦ ((g h, y), (h, y))` is invertible. -/
lemma isIso_trivial_shear
    [HasPullbacks 𝒱] :
    IsIso (pullback.lift
      (ModObj.smul (M := H) (X := H ⊗ W)) (snd H (H ⊗ W)) (trivial_smul_snd H W)) := by
  -- The inverse is `((g, y), (h, y)) ↦ (g h⁻¹, h, y)`.
  refine ⟨⟨lift ((pullback.fst (snd H W) (snd H W) ≫ fst H W) *
      (pullback.snd (snd H W) (snd H W) ≫ fst H W)⁻¹) (pullback.snd _ _), ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, Category.id_comp,
      MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    simp [MonObj.mul_eq_mul, MonObj.comp_mul, trivial_smul]
  · apply pullback.hom_ext <;> simp only [Category.assoc, Category.id_comp, lift_snd,
      pullback.lift_fst, pullback.lift_snd]
    apply CartesianMonoidalCategory.hom_ext <;> first
      | (simp [MonObj.mul_eq_mul, MonObj.comp_mul, trivial_smul]; done)
      | simp [pullback.condition, trivial_smul]

/-- `H` acting on `H ⊗ W` through `(φ, (h, y)) ↦ (h φ⁻¹, y)`; this commutes with left
translation. -/
abbrev autAct :
    H ⊗ (H ⊗ W) ⟶ H ⊗ W :=
  lift
    ((snd _ _ ≫ fst _ _) * (fst _ _)⁻¹)
    (snd _ _ ≫ snd _ _)

lemma autAct_one :
    η[H] ▷ (H ⊗ W) ≫ autAct H W = (λ_ (H ⊗ W)).hom := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftUnitor_hom, MonObj.one_eq_one,
    MonObj.comp_one, MonObj.comp_mul, GrpObj.comp_inv]

lemma autAct_mul :
    μ[H] ▷ (H ⊗ W) ≫ autAct H W =
      (α_ H H (H ⊗ W)).hom ≫ H ◁ autAct H W ≫ autAct H W := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [mul_assoc, MonObj.mul_eq_mul,
    MonObj.comp_mul, GrpObj.comp_inv]

attribute [local instance]
  trivialModObj in
lemma autAct_smul :
    H ◁ autAct H W ≫ ModObj.smul (M := H) (X := H ⊗ W) =
      CartesianMonoidalCategory.lift
          (snd _ _ ≫ fst _ _)
          (CartesianMonoidalCategory.lift
            (fst _ _) (snd _ _ ≫ snd _ _)) ≫
        H ◁ ModObj.smul (M := H) (X := H ⊗ W) ≫
          autAct H W := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [mul_assoc, trivial_smul,
    MonObj.mul_eq_mul, MonObj.comp_mul, GrpObj.comp_inv]

/-- If `W` is subterminal (for instance terminal), then `(φ, p) ↦ (p φ⁻¹, p)` is an isomorphism;
its inverse is `(q, p) ↦ (q⁻¹ p, p)`. -/
lemma isIso_autAct
    (hW : ∀ {S : 𝒱} (a b : S ⟶ W), a = b) :
    IsIso (lift (autAct H W) (snd H (H ⊗ W))) := by
  refine ⟨⟨lift ((fst _ _ ≫ fst _ _)⁻¹ * (snd _ _ ≫ fst _ _)) (snd _ _), ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp [mul_assoc, MonObj.comp_mul,
      GrpObj.comp_inv]
  · apply CartesianMonoidalCategory.hom_ext <;> first
      | (simp; done)
      | apply CartesianMonoidalCategory.hom_ext <;> first
          | exact hW _ _
          | simp [GrpObj.comp_inv, MonObj.comp_mul]

variable {S : Scheme.{0}}
  (𝒦 V : Over S) [GrpObj 𝒦]

lemma surjective_snd :
    Surjective (snd 𝒦 V).left := by
  rw [Over.snd_left]
  -- The unit section of `𝒦` splits the projection.
  let e : V.left ⟶ pullback 𝒦.hom V.hom :=
    pullback.lift (V.hom ≫ (η[𝒦]).left) (𝟙 V.left) (by simp)
  have he : e ≫ pullback.snd 𝒦.hom V.hom = 𝟙 V.left := pullback.lift_snd _ _ _
  have : Surjective (e ≫ pullback.snd 𝒦.hom V.hom) := by
    rw [he]
    infer_instance
  exact Surjective.of_comp e _

/-- The projection `𝒦 ×_S V → V` as the trivial `𝒦`-torsor, where `𝒦` is flat and locally of
finite presentation. -/
def trivialTorsor [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom] :
    Scheme.Torsor 𝒦 V :=
  letI := trivialModObj 𝒦 V
  { tot := 𝒦 ⊗ V
    proj := snd 𝒦 V
    smul_proj := trivial_smul_snd 𝒦 V
    isIso_act := isIso_trivial_shear 𝒦 V
    flat := by
      rw [Over.snd_left]
      infer_instance
    surjective := surjective_snd 𝒦 V
    locallyOfFinitePresentation := by
      rw [Over.snd_left]
      infer_instance }

variable {B : Scheme.{0}} (K : Over B) [GrpObj K]
  [Flat K.hom] [LocallyOfFinitePresentation K.hom]

/-- The automorphism group scheme `Aut_K(P/B)` for the trivial torsor `P = K ×_B B`. It is `K`,
with `φ` acting as right multiplication by `φ⁻¹`: `(φ, (h, y)) ↦ (h φ⁻¹, y)`. -/
def trivialAut :
    Scheme.Torsor.AutGroupScheme (trivialTorsor K (Over.mk (𝟙 B))) where
  grp := K
  act := autAct K (Over.mk (𝟙 B))
  one_act := autAct_one K _
  mul_act := autAct_mul K _
  act_smul := autAct_smul K _
  isIso_act := isIso_autAct K _ fun a b => Over.mkIdTerminal.hom_ext a b

end Trivial

/-- `GL₂ → Spec ℚ`, the structure morphism. -/
abbrev gl2Hom :
    Spec (.of (GL2 ℚ)) ⟶ Spec (.of ℚ) :=
  Spec (.of (GL2 ℚ)) ↘ Spec (.of ℚ)

instance :
    GrpObj (Over.mk gl2Hom) :=
  inferInstanceAs (GrpObj <|
    (Spec (.of (GL2 ℚ))).asOver (Spec (.of ℚ)))

instance :
    Algebra.FinitePresentation ℚ (GL2 ℚ) := by
  have over_poly : Algebra.FinitePresentation (MvPolynomial (Fin 2 × Fin 2) ℚ) (GL2 ℚ) :=
    IsLocalization.Away.finitePresentation <| det ℚ
  exact Algebra.FinitePresentation.trans ℚ
    (MvPolynomial (Fin 2 × Fin 2) ℚ) (GL2 ℚ)

instance : Flat gl2Hom :=
  HasRingHomProperty.Spec_iff.mpr <|
    RingHom.flat_algebraMap_iff.mpr inferInstance

instance :
    LocallyOfFinitePresentation gl2Hom :=
  HasRingHomProperty.Spec_iff.mpr <|
    RingHom.finitePresentation_algebraMap.mpr inferInstance

/-- The curve `C`: the affine line `𝔸¹_ℚ = Spec ℚ[t]`. -/
abbrev A1 :
    Scheme.{0} :=
  Spec (.of (Polynomial ℚ))

/-- `𝒢 = GL₂ ×_ℚ 𝔸¹`, the constant group scheme with fibre `GL₂` over `𝔸¹_ℚ`. -/
abbrev constGL2 :
    Over A1 :=
  constantGroupScheme gl2Hom (A1 ↘ Spec (.of ℚ))

instance : Flat constGL2.hom :=
  inferInstanceAs (Flat <|
    Limits.pullback.snd gl2Hom (A1 ↘ Spec (.of ℚ)))

instance :
    LocallyOfFinitePresentation constGL2.hom :=
  inferInstanceAs (LocallyOfFinitePresentation <|
    Limits.pullback.snd gl2Hom (A1 ↘ Spec (.of ℚ)))

/-- The group scheme `Aut_𝒢(P/𝔸¹)`, where `𝒢 = GL₂ ×_ℚ 𝔸¹` is constant over `𝔸¹_ℚ` and `P = 𝒢` is
the trivial torsor: it is `𝒢`, acting on `P` via `(φ, p) ↦ p φ⁻¹`. -/
def inhabitant_AutGroupScheme :
    Scheme.Torsor.AutGroupScheme
      (trivialTorsor constGL2 (Over.mk (𝟙 A1))) :=
  trivialAut constGL2

open scoped LaurentPolynomial

section Bor
variable (k : Type) [CommRing k]

/-- The element `a d` of the polynomial ring `k[a, b, d]`. -/
def dB :
    MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 * MvPolynomial.X 2

/-- The coordinate ring `k[B] = k[a, b, d, (a d)⁻¹]` of the Borel subgroup
`B = {(a, b; 0, d)} ⊆ GL₂` of upper triangular matrices. -/
def Bor :=
  Localization.Away (dB k)

instance : CommRing (Bor k) :=
  inferInstanceAs (CommRing <| Localization.Away <| dB k)

instance :
    Algebra (MvPolynomial (Fin 3) k) (Bor k) :=
  inferInstanceAs (Algebra _ <| Localization.Away <| dB k)

instance :
    IsLocalization.Away (dB k) (Bor k) :=
  inferInstanceAs (IsLocalization.Away (dB k) <| Localization.Away <| dB k)

instance : Algebra k (Bor k) :=
  ((algebraMap (MvPolynomial (Fin 3) k) (Bor k)).comp
    (algebraMap k _)).toAlgebra

instance :
    IsScalarTower k (MvPolynomial (Fin 3) k) (Bor k) :=
  .of_algebraMap_eq fun _ => rfl

variable {k}

/-- The coordinate functions on `B`: `y 0 = a`, `y 1 = b`, `y 2 = d`. -/
def y (r : Fin 3) : Bor k :=
  algebraMap (MvPolynomial (Fin 3) k) (Bor k) (MvPolynomial.X r)

/-- The inverse `(a d)⁻¹` in `k[B]`. -/
def uinv : Bor k :=
  IsLocalization.Away.invSelf (dB k)

lemma ad_mul_uinv :
    y 0 * y 2 * (uinv : Bor k) = 1 := by
  calc y 0 * y 2 * (uinv : Bor k)
      = algebraMap (MvPolynomial (Fin 3) k) (Bor k) (dB k) * uinv := by
        simp only [dB, y, map_mul]
    _ = 1 := IsLocalization.Away.mul_invSelf (dB k)

lemma bor_ext {A : Type*} [CommRing A] [Algebra k A]
    {u v : Bor k →ₐ[k] A}
    (huv : ∀ r, u (y r) = v (y r)) : u = v := by
  have agree : u.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin 3) k) (Bor k)) =
      v.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin 3) k) (Bor k)) :=
    MvPolynomial.algHom_ext huv
  refine AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers (dB k)) ?_)
  exact congrArg AlgHom.toRingHom agree

/-- For `c` with `c 0 * c 2` invertible, the `k`-algebra map `k[B] → A` with
`(a, b, d) ↦ c`. -/
def liftBor {A : Type*} [CommRing A] [Algebra k A]
    (c : Fin 3 → A) (hc : IsUnit (c 0 * c 2)) :
    Bor k →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom (dB k) (f := MvPolynomial.aeval c)
    (by simpa only [dB, MvPolynomial.aeval_X, map_mul] using hc)

@[simp] lemma liftBor_y {A : Type*} [CommRing A] [Algebra k A]
    (c : Fin 3 → A) (hc : IsUnit (c 0 * c 2)) (r : Fin 3) :
    liftBor c hc (y r : Bor k) = c r := by
  simp [y, liftBor]

lemma isUnit_y0_y2 : IsUnit (y 0 * y 2 : Bor k) := IsUnit.of_mul_eq_one uinv ad_mul_uinv

/-- Comultiplication on `k[B]`: `a ↦ a ⊗ a`, `d ↦ d ⊗ d` and `b ↦ a ⊗ b + b ⊗ d`. -/
def comulBor :
    Bor k →ₐ[k] Bor k ⊗[k] Bor k :=
  liftBor
    ![y 0 ⊗ₜ y 0,
      y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2,
      y 2 ⊗ₜ y 2]
    (by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine IsUnit.of_mul_eq_one (uinv ⊗ₜ uinv) ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, ad_mul_uinv, Algebra.TensorProduct.one_def])

/-- Counit on `k[B]`: `a` and `d` go to `1`, and `b` goes to `0`. -/
def counitBor :
    Bor k →ₐ[k] k :=
  liftBor ![1, 0, 1] (by simp)

lemma comulBor_y (r : Fin 3) :
    comulBor (y r : Bor k) =
      ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] r :=
  liftBor_y ..

lemma counitBor_y (r : Fin 3) :
    counitBor (y r : Bor k) = ![1, 0, 1] r :=
  liftBor_y ..

instance :
    Bialgebra k (Bor k) :=
  Bialgebra.ofAlgHom comulBor counitBor
    (bor_ext fun r => by
      fin_cases r <;> simp [comulBor_y, tmul_add, add_tmul, add_assoc])
    (bor_ext fun r => by
      fin_cases r <;> simp [comulBor_y, counitBor_y])
    (bor_ext fun r => by
      fin_cases r <;> simp [comulBor_y, counitBor_y])

lemma comul_y (r : Fin 3) :
    Bialgebra.comulAlgHom k (Bor k) (y r) =
      ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] r :=
  comulBor_y r

@[simp] lemma coalg_comul_y (r : Fin 3) :
    Coalgebra.comul (R := k) (y r : Bor k) =
      ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] r :=
  comulBor_y r

@[simp] lemma coalg_counit_y (r : Fin 3) :
    Coalgebra.counit (R := k) (y r : Bor k) = ![1, 0, 1] r :=
  counitBor_y r

lemma counit_y (r : Fin 3) :
    Bialgebra.counitAlgHom k (Bor k) (y r) = ![1, 0, 1] r :=
  counitBor_y r

/-- Antipode on `k[B]`: `a ↦ a⁻¹`, `d ↦ d⁻¹` and `b ↦ -b (a d)⁻¹`. -/
def antipodeBor :
    Bor k →ₐ[k] Bor k :=
  liftBor ![y 2 * uinv, -y 1 * uinv, y 0 * uinv] (by
    refine IsUnit.of_mul_eq_one (y 0 * y 2) ?_
    simp only [Matrix.cons_val_two, Matrix.cons_val_zero,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (y 0 * y 2 * uinv + 1) * ad_mul_uinv (k := k))

lemma antipodeBor_y (r : Fin 3) :
    antipodeBor (y r : Bor k) =
      ![y 2 * uinv, -y 1 * uinv, y 0 * uinv] r :=
  liftBor_y ..

instance :
    HopfAlgebra k (Bor k) :=
  HopfAlgebra.ofAlgHom antipodeBor
    (bor_ext fun r => by
      rw [AlgHom.comp_apply, comul_y]
      rw [AlgHom.comp_apply, counit_y]
      fin_cases r <;> simp [antipodeBor] <;>
        first | linear_combination ad_mul_uinv (k := k) | ring1)
    (bor_ext fun r => by
      rw [AlgHom.comp_apply, comul_y]
      rw [AlgHom.comp_apply, counit_y]
      fin_cases r <;> simp [antipodeBor] <;>
        first | linear_combination ad_mul_uinv (k := k) | ring1)

lemma isUnit_π_det :
    IsUnit (y 0 * y 2 - y 1 * 0 : Bor k) := by
  simpa only [mul_zero, sub_zero] using isUnit_y0_y2 (k := k)

/-- Restriction of functions from `GL₂` to `B`: the map `k[GL₂] → k[B]` with `x₀₀ ↦ a`,
`x₀₁ ↦ b`, `x₁₀ ↦ 0`, `x₁₁ ↦ d`. -/
def πAlg :
    GL2 k →ₐ[k] Bor k :=
  liftGL2
    ![![y 0, y 1], ![0, y 2]]
    (by simpa using isUnit_π_det (k := k))

lemma πAlg_x (r s : Fin 2) :
    πAlg (x r s : GL2 k) =
      ![![y 0, y 1], ![0, y 2]] r s :=
  liftGL2_x ..

/-- Since `B` is a subgroup of `GL₂`, the restriction `k[GL₂] → k[B]` respects the bialgebra
structures. -/
def πBor :
    GL2 k →ₐc[k] Bor k :=
  BialgHom.ofAlgHom πAlg
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply]
      rw [πAlg_x, counit_x]
      fin_cases r <;> fin_cases s <;> simp)
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply, comul_x]
      rw [AlgHom.comp_apply, πAlg_x]
      fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_two, πAlg_x])

lemma πBor_apply (f : GL2 k) :
    πBor f = πAlg f :=
  rfl

lemma πAlg_surjective :
    Function.Surjective (πAlg : GL2 k →ₐ[k] Bor k) := by
  -- `det⁻¹` restricts to the inverse of `a d`
  have img_dinv : πAlg (dinv : GL2 k) = uinv := by
    have rel := congrArg πAlg (det_mul_dinv (k := k))
    simp only [map_one, map_sub, map_mul, πAlg_x, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, mul_zero, sub_zero] at rel
    exact (isUnit_y0_y2 (k := k)).mul_left_cancel (rel.trans ad_mul_uinv.symm)
  have uinv_mem : (uinv : Bor k) ∈ (πAlg (k := k)).range := ⟨dinv, img_dinv⟩
  -- the image contains all polynomials in `a, b, d`
  have poly_mem (q : MvPolynomial (Fin 3) k) :
      algebraMap _ (Bor k) q ∈ (πAlg (k := k)).range := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      refine ⟨algebraMap k _ a, ?_⟩
      show πAlg (algebraMap k _ a) = _
      rw [AlgHom.commutes]
      rfl
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add]
      exact add_mem h₁ h₂
    | mul_X q r hq =>
      rw [map_mul]
      refine mul_mem hq ?_
      fin_cases r
      · exact ⟨x 0 0, πAlg_x 0 0⟩
      · exact ⟨x 0 1, πAlg_x 0 1⟩
      · exact ⟨x 1 1, πAlg_x 1 1⟩
  intro z
  obtain ⟨⟨q, u⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (dB k)) z
  obtain ⟨e, he⟩ := u.2
  have as_prod : IsLocalization.mk' (Bor k) q u = algebraMap _ _ q * uinv ^ e := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc]
    rw [← he, map_pow, ← mul_pow]
    simp [IsLocalization.Away.mul_invSelf, IsLocalization.Away.invSelf, uinv]
  show ∃ f, πAlg f = IsLocalization.mk' (Bor k) q u
  rw [as_prod]
  exact mul_mem (poly_mem q) (pow_mem uinv_mem e)

instance :
    Module.Flat k (Bor k) := by
  have over_poly : Module.Flat (MvPolynomial (Fin 3) k) (Bor k) :=
    IsLocalization.flat (Bor k) <| Submonoid.powers (dB k)
  exact Module.Flat.trans k
    (MvPolynomial (Fin 3) k) (Bor k)

end Bor

section BorelPoints
variable {k : Type}
  [CommRing k] [IsDomain k]

lemma twoRhoCheck_gl2 :
    (gl2Split (k := k)).twoRhoCheck gl2Base =
      ((1 : ℤ), (-1 : ℤ)) := by
  show ∑ᶠ (a) (_ : gl2Base.IsPos a), gl2Datum.coroot a = _
  simp_rw [gl2Base_isPos_iff]
  rw [finsum_eq_single _ true (fun a ha => by simp [ha])]
  simp

variable {R : Type}
  [CommRing R] [Algebra k R]

/-- The matrix entries of `λ(u)` for `λ = 2ρ̌` and a unit `u`: it is `diag(u, u⁻¹)`. -/
lemma cocharPoint_val (u : Rˣ) (r s : Fin 2) :
    (torusPoint
      (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG)
      (cocharacterPoint
        ((gl2Split (k := k)).rootDatum.toLinearMap.flip
          ((gl2Split (k := k)).twoRhoCheck gl2Base))
        u)).val.ofConv (x r s) =
      ![![(u : R), 0], ![0, ((u⁻¹ : Rˣ) : R)]] r s := by
  rw [torusPoint_val, torusAlgHom_x]
  rw [twoRhoCheck_gl2]
  fin_cases r <;> fin_cases s <;> simp [gl2Split, cocharacterPoint]

/-- The point `diag(u, u⁻¹)` of `GL₂`, i.e. the value at `u` of the cocharacter
`λ = 2ρ̌ : 𝔾_m → T`. -/
abbrev lpt {Q : Type} [CommRing Q] [Algebra k Q]
    (u : Qˣ) : Points k (GL2 k) Q :=
  torusPoint
    (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG)
    (cocharacterPoint
      ((gl2Split (k := k)).rootDatum.toLinearMap.flip
        ((gl2Split (k := k)).twoRhoCheck gl2Base))
      u)

lemma one_val (r s : Fin 2) :
    (1 : Points k (GL2 k) R).val.ofConv (x r s) =
      if r = s then 1 else 0 := by
  rw [Units.val_one]
  rw [AlgHom.convOne_def]
  simp only [Algebra.ofId_apply, AlgHom.comp_apply]
  rw [counit_x]
  by_cases hrs : r = s <;> simp [hrs]

lemma lpt_inv (u : Rˣ) :
    (lpt u : Points k (GL2 k) R)⁻¹ = lpt u⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  refine point_ext fun r s => ?_
  rw [mul_val, one_val]
  fin_cases r <;> fin_cases s <;> simp [lpt, cocharPoint_val, Fin.sum_univ_two]

lemma T_one_mul_T_neg_one :
    (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : R[T;T⁻¹]) = 1 := by
  rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

lemma T_neg_one_mul_T_neg_one :
    (LaurentPolynomial.T (-1) *
      LaurentPolynomial.T (-1) : R[T;T⁻¹]) = LaurentPolynomial.T (-2) := by
  have two : (-2 : ℤ) = -1 + -1 := by norm_num
  rw [two, LaurentPolynomial.T_add]

lemma universalUnit_inv :
    (↑(universalUnit R)⁻¹ : R[T;T⁻¹]) =
      LaurentPolynomial.T (-1) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  exact T_one_mul_T_neg_one

lemma conj_val (p : Points k (GL2 k) R) (r s : Fin 2) :
    ((gl2Split (k := k)).conjTwoRhoCheck gl2Base p).val.ofConv (x r s) =
      ![![LaurentPolynomial.C (p.val.ofConv (x 0 0)),
          LaurentPolynomial.T 2 * LaurentPolynomial.C (p.val.ofConv (x 0 1))],
        ![LaurentPolynomial.T (-2) * LaurentPolynomial.C (p.val.ofConv (x 1 0)),
          LaurentPolynomial.C (p.val.ofConv (x 1 1))]] r s := by
  have inv_eq := universalUnit_inv (R := R)
  simp only [universalUnit] at inv_eq
  change (lpt (universalUnit R) *
    pointsMap k (GL2 k) (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) p *
      (lpt (universalUnit R))⁻¹).val.ofConv (x r s) = _
  rw [lpt_inv]
  simp only [lpt, mul_val, cocharPoint_val, Fin.sum_univ_two]
  fin_cases r <;> fin_cases s <;> simp [pointsMap, universalUnit, inv_eq]

lemma isUnit_det_point (p : Points k (GL2 k) R) :
    IsUnit (p.val.ofConv (x 0 0) * p.val.ofConv (x 1 1) -
      p.val.ofConv (x 0 1) * p.val.ofConv (x 1 0)) := by
  have rel := congrArg p.val.ofConv (det_mul_dinv (k := k))
  exact IsUnit.of_mul_eq_one (p.val.ofConv dinv) (by simpa using rel)

/-- For `GL₂` with base `{e₁ - e₂}`, a point lies in `B(R)` exactly when its lower left entry
`x₁₀` vanishes, i.e. when the matrix is upper triangular. -/
lemma mem_borel_iff (p : Points k (GL2 k) R) :
    p ∈ (gl2Split (k := k)).borel gl2Base R ↔ p.val.ofConv (x 1 0) = 0 := by
  constructor
  · -- `t⁻² x₁₀` is a polynomial in `t`, so the constant `x₁₀` is divisible by `t²`
    rintro ⟨φ, hφ⟩
    have entry := hφ (x 1 0)
    rw [conj_val] at entry
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at entry
    have laurent_eq : Polynomial.toLaurent (Polynomial.X ^ 2 * φ (x 1 0)) =
        Polynomial.toLaurent (Polynomial.C (p.val.ofConv (x 1 0))) := by
      rw [map_mul, entry, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, ← mul_assoc,
        ← LaurentPolynomial.T_add]
      norm_num
    have const_eq := congrArg (Polynomial.coeff · 0) (Polynomial.toLaurent_injective laurent_eq)
    simpa using const_eq.symm
  · -- the conjugate `(x₀₀, t² x₀₁; 0, x₁₁)` is already defined over `R[t]`
    intro h0
    have hu : IsUnit (Polynomial.C (p.val.ofConv (x 0 0)) * Polynomial.C (p.val.ofConv (x 1 1)) -
        Polynomial.X ^ 2 * Polynomial.C (p.val.ofConv (x 0 1)) * 0 : Polynomial R) := by
      have const_unit := (isUnit_det_point p).map (Polynomial.C : R →+* Polynomial R)
      simpa [h0] using const_unit
    have extends_conj : ((Polynomial.toLaurentAlg (R := R)).restrictScalars k).comp
        (liftGL2 (k := k)
          ![![Polynomial.C (p.val.ofConv (x 0 0)),
            Polynomial.X ^ 2 * Polynomial.C (p.val.ofConv (x 0 1))],
          ![0, Polynomial.C (p.val.ofConv (x 1 1))]] hu) =
        ((gl2Split (k := k)).conjTwoRhoCheck gl2Base p).val.ofConv := by
      refine algHom_ext fun r s => ?_
      rw [AlgHom.comp_apply, conj_val]
      erw [liftGL2_x]
      fin_cases r <;> fin_cases s <;> simp [h0, Polynomial.toLaurent_X_pow]
    refine ⟨fun f => liftGL2 (k := k) ![![Polynomial.C (p.val.ofConv (x 0 0)),
        Polynomial.X ^ 2 * Polynomial.C (p.val.ofConv (x 0 1))],
        ![0, Polynomial.C (p.val.ofConv (x 1 1))]] hu f, fun f => ?_⟩
    exact AlgHom.congr_fun extends_conj f

end BorelPoints

section BaseChange
open Limits
open scoped CategoryTheory.Obj
variable (D : Type) [CommRing D] (F : Type) [Field F] [Algebra D F]

lemma isUnit_det_tmul :
    IsUnit ((1 : F) ⊗ₜ[D] x 0 0 * (1 ⊗ₜ[D] x 1 1) -
      (1 ⊗ₜ[D] x 0 1) * (1 ⊗ₜ[D] x 1 0) : F ⊗[D] GL2 D) := by
  have rel := congrArg (Algebra.TensorProduct.includeRight (R := D) (A := F))
    (det_mul_dinv (k := D))
  rw [map_mul, map_sub, map_mul, map_mul, map_one] at rel
  refine IsUnit.of_mul_eq_one (1 ⊗ₜ[D] dinv) ?_
  exact rel

/-- The comparison map `F[GL₂] → F ⊗_D D[GL₂]` given by `x_{ij} ↦ 1 ⊗ x_{ij}`. -/
def bcAlg :
    GL2 F →ₐ[F] F ⊗[D] GL2 D :=
  liftGL2 (fun r s => 1 ⊗ₜ x r s) (isUnit_det_tmul D F)

lemma bcAlg_x (r s : Fin 2) :
    bcAlg D F (x r s) = 1 ⊗ₜ x r s :=
  liftGL2_x ..

/-- The map `F ⊗_D D[GL₂] → F[GL₂]` in the other direction, `c ⊗ x_{ij} ↦ c x_{ij}`. -/
def bcInv :
    F ⊗[D] GL2 D →ₐ[F] GL2 F :=
  letI : Algebra D (GL2 F) := ((algebraMap F (GL2 F)).comp (algebraMap D F)).toAlgebra
  haveI : IsScalarTower D F (GL2 F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  Algebra.TensorProduct.lift (Algebra.ofId F (GL2 F))
    (liftGL2 (k := D) (fun r s => x r s) (IsUnit.of_mul_eq_one _ det_mul_dinv))
    (fun _ _ => Commute.all _ _)

lemma bcInv_tmul (a : F) (r s : Fin 2) :
    bcInv D F (a ⊗ₜ x r s) = algebraMap F _ a * x r s := by
  simp [bcInv]

lemma bc_comul (r s : Fin 2) :
    Bialgebra.comulAlgHom F (F ⊗[D] GL2 D) (1 ⊗ₜ x r s) =
      ∑ c, ((1 : F) ⊗ₜ[D] x r c) ⊗ₜ[F] ((1 : F) ⊗ₜ[D] x c s) := by
  have incl := RingHom.congr_fun
    (Bialgebra.comul_includeRight (R := D) (A := F) (B := GL2 D)) (x r s)
  refine incl.trans ?_
  simp only [Function.comp_apply, RingHom.coe_comp, RingHom.coe_coe,
    Algebra.TensorProduct.mapRingHom_tmul, comul_x, map_sum]
  rfl

lemma bc_counit (r s : Fin 2) :
    Bialgebra.counitAlgHom F (F ⊗[D] GL2 D) (1 ⊗ₜ x r s) =
      if r = s then 1 else 0 := by
  have incl := AlgHom.congr_fun
    (Bialgebra.counitAlgHom_comp_includeRight (R := D) (A := F) (B := GL2 D)) (x r s)
  simp only [counit_x, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
    AlgHom.restrictScalars_apply] at incl
  rw [incl]
  split_ifs <;> simp

/-- Forming `GL₂` commutes with base change: `F[GL₂] → F ⊗_D D[GL₂]` as a map of bialgebras. -/
def bcBialg :
    GL2 F →ₐc[F] F ⊗[D] GL2 D :=
  BialgHom.ofAlgHom (bcAlg D F)
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply, bcAlg_x]
      rw [bc_counit, counit_x])
    (algHom_ext fun r s => by
      rw [AlgHom.comp_apply, comul_x]
      rw [AlgHom.comp_apply, bcAlg_x, bc_comul]
      simp [bcAlg_x])

/-- The two maps above are mutually inverse, so `F[GL₂] ≅ F ⊗_D D[GL₂]` as `F`-algebras. -/
def bcEquiv :
    GL2 F ≃ₐ[F] F ⊗[D] GL2 D :=
  AlgEquiv.ofAlgHom (bcAlg D F) (bcInv D F)
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (algHom_ext fun r s => by
      simp [bcAlg_x, bcInv_tmul]))
    (algHom_ext fun r s => by simp [bcInv_tmul, bcAlg_x])

end BaseChange

section Schemes
open Limits
open scoped CategoryTheory.Obj
variable (A : Type) [CommRing A]

/-- The `Spec A`-scheme `GL₂ = Spec A[GL₂]`. -/
abbrev GS :
    Over (Spec (.of A)) :=
  (Spec (.of (GL2 A))).asOver (Spec (.of A))

/-- The `Spec A`-scheme `B = Spec A[B]` of upper triangular invertible matrices. -/
abbrev BS :
    Over (Spec (.of A)) :=
  (Spec (.of (Bor A))).asOver (Spec (.of A))

/-- The inclusion `B ↪ GL₂` of schemes over `Spec A`, a closed immersion. -/
abbrev iB :
    BS A ⟶ GS A :=
  (Spec.map
    (CommRingCat.ofHom (πAlg (k := A)).toRingHom)).asOver
      (Spec (.of A))

instance : IsMonHom (iB A) :=
  ((bialgSpec (.of A)).map <|
    (CommBialgCat.ofHom (πBor (k := A))).op).isMonHom_hom

variable (K : Type)
  [Field K] [Algebra A K]

/-- For an `A`-algebra `Q`, the pullback of `Spec Q` along `Spec K → Spec A` is
`Spec (K ⊗_A Q)`, as schemes over `Spec K`. -/
abbrev bcIso (Q : Type) [CommRing Q] [Algebra A Q] :
    (Over.pullback (Spec (.of K) ↘ Spec (.of A))).obj ((Spec (.of Q)).asOver (Spec (.of A))) ≅
      (Spec (.of (K ⊗[A] Q))).asOver (Spec (.of K)) :=
  (pullbackSymmetry _ _ ≪≫
    pullbackSpecIso' A K Q).asOver (Spec (.of K))

/-- The morphism `Spec (K ⊗_A A[GL₂]) → Spec K[GL₂]` over `Spec K` induced by `bcAlg`. -/
abbrev bcHom :
    (Spec (.of (K ⊗[A] GL2 A))).asOver (Spec (.of K))
      ⟶ (Spec (.of (GL2 K))).asOver (Spec (.of K)) :=
  (Spec.map
    (CommRingCat.ofHom (bcAlg A K).toRingHom)).asOver
      (Spec (.of K))

instance : IsMonHom (bcHom A K) :=
  ((bialgSpec (.of K)).map <|
    (CommBialgCat.ofHom (bcBialg A K)).op).isMonHom_hom

instance : IsIso (bcHom A K) := by
  let e := (bcEquiv A K).toRingEquiv.toCommRingCatIso
  have ring_iso : IsIso (CommRingCat.ofHom (bcAlg A K).toRingHom) := e.isIso_hom
  have left_iso : IsIso (bcHom A K).left := inferInstanceAs (IsIso (Spec.map _))
  exact isIso_of_reflects_iso (bcHom A K) <| Over.forget _

/-- The fibre of `GL₂` over a geometric point `Spec K → Spec A` is the split reductive group
`GL₂` over `K`. -/
def gl2Model :
    SplitReductiveModel
      ((Over.pullback (Spec (.of K) ↘ Spec (.of A))).obj (GS A)) where
  H := GL2 K
  ι := Bool
  X := XG
  Y := ℤ × ℤ
  split := gl2Split
  iso :=
    bcIso A K (GL2 A) ≪≫ asIso (bcHom A K)
  isMonHom := by
    rw [Iso.trans_hom, asIso_hom]
    have mon_bc : IsMonHom (bcIso A K (GL2 A)).hom :=
      inferInstanceAs (IsMonHom <|
        (pullbackSymmetry .. ≪≫ pullbackSpecIso' A K (GL2 A)).hom.asOver (Spec (.of K)))
    infer_instance

/-- The base change to `K` of the restriction map: `K ⊗_A A[GL₂] → K ⊗_A A[B]`. -/
abbrev bcπ :
    K ⊗[A] GL2 A →ₐ[K] K ⊗[A] Bor A :=
  Algebra.TensorProduct.map
    (AlgHom.id K K) (πAlg (k := A))

lemma psi_hom_fst (Q : Type) [CommRing Q] [Algebra A Q] :
    (pullbackSpecIso' A K Q).hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := K) (B := Q))) =
      pullback.fst _ _ :=
  pullbackSpecIso_hom_fst A K Q

lemma psi_hom_snd (Q : Type) [CommRing Q] [Algebra A Q] :
    (pullbackSpecIso' A K Q).hom ≫ Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := Q)))) =
      pullback.snd _ _ :=
  pullbackSpecIso_hom_snd A K Q

lemma psi_inv_fst (Q : Type) [CommRing Q] [Algebra A Q] :
    (pullbackSpecIso' A K Q).inv ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := K) (B := Q))) :=
  pullbackSpecIso_inv_fst A K Q

lemma psi_inv_snd (Q : Type) [CommRing Q] [Algebra A Q] :
    (pullbackSpecIso' A K Q).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := Q)))) := by
  refine (Iso.inv_comp_eq (pullbackSpecIso' A K Q)).mpr ?_
  exact (psi_hom_snd A K Q).symm

lemma bc_natural_left :
    pullback.lift
        (pullback.fst _ _ ≫
          Spec.map (CommRingCat.ofHom (πAlg (k := A)).toRingHom))
        (pullback.snd (Spec (.of (Bor A)) ↘ Spec (.of A))
          (Spec (.of K) ↘ Spec (.of A)))
        (by
          rw [Category.assoc,
            ← pullback.condition]
          simp [specOverSpec_over, ← Spec.map_comp,
            ← CommRingCat.ofHom_comp]) ≫
      (pullbackSymmetry _ _ ≪≫
        pullbackSpecIso' A K (GL2 A)).hom =
    (pullbackSymmetry _ _ ≪≫
        pullbackSpecIso' A K (Bor A)).hom ≫
      Spec.map
        (CommRingCat.ofHom (bcπ A K).toRingHom) := by
  -- `bcπ` respects the inclusion of either tensor factor.
  have right_factor :
      CommRingCat.ofHom (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := GL2 A))) ≫
        CommRingCat.ofHom (bcπ A K).toRingHom =
      CommRingCat.ofHom (πAlg (k := A)).toRingHom ≫ CommRingCat.ofHom
        (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight (R := A) (A := K) (B := Bor A))) := by
    ext q
    simp
  have left_factor :
      CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := K) (B := GL2 A)) ≫
        CommRingCat.ofHom (bcπ A K).toRingHom =
      CommRingCat.ofHom
        Algebra.TensorProduct.includeLeftRingHom := by
    ext q
    simp
  -- It is enough to compare both projections from the fibre product.
  refine (cancel_mono (pullbackSpecIso' A K (GL2 A)).inv).mp ?_
  simp only [Category.comp_id, Category.assoc, Iso.trans_hom, Iso.hom_inv_id]
  apply pullback.hom_ext <;> simp only [Category.assoc]
  · simp only [psi_inv_fst, ← Spec.map_comp, left_factor, pullback.lift_snd,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_fst_assoc]
    rw [psi_hom_fst A K (Bor A), pullbackSymmetry_hom_comp_fst]
  · simp only [psi_inv_snd, ← Spec.map_comp, right_factor]
    simp only [reassoc_of% (psi_hom_snd A K (Bor A)), Spec.map_comp,
      pullback.lift_fst, pullback.lift_fst_assoc, pullbackSymmetry_hom_comp_fst_assoc,
      pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_snd_assoc]

lemma bc_natural :
    (Over.pullback (Spec (.of K) ↘ Spec (.of A))).map (iB A) ≫ (bcIso A K (GL2 A)).hom =
      (bcIso A K (Bor A)).hom ≫
        (Spec.map (CommRingCat.ofHom (bcπ A K).toRingHom)).asOver
          (Spec (.of K)) := by
  ext : 1
  exact bc_natural_left A K

open scoped MonObj in
lemma bc_key {S : Type} [CommRing S] [Algebra K S]
    (bor : K ⊗[A] Bor A →ₐ[K] S) :
    (Spec.mapMulEquiv (WithConv.toConv bor) ≫ (bcIso A K (Bor A)).inv) ≫
        (Over.pullback (Spec (.of K) ↘ Spec (.of A))).map (iB A) ≫
          (gl2Model A K).iso.hom =
      Spec.mapMulEquiv
        (WithConv.toConv (bor.comp ((bcπ A K).comp (bcAlg A K)))) := by
  have square := (Iso.inv_comp_eq (bcIso A K (Bor A))).mpr (bc_natural A K)
  change _ ≫ (_ ≫ ((bcIso A K (GL2 A)).hom ≫ bcHom A K)) = _
  simp only [Category.assoc]
  rw [reassoc_of% square]
  ext1
  simp only [Over.comp_left]
  -- Only an equation between maps of spectra remains.
  change Spec.map _ ≫ (Spec.map _ ≫ Spec.map _) = Spec.map _
  iterate 2 rw [← Spec.map_comp]
  rfl

open scoped MonObj in
/-- After base change to a field `K`, the inclusion `B ↪ GL₂` becomes the Borel subgroup of `GL₂`
that belongs to the positive root `e₁ - e₂`. -/
theorem isSplitBorel_bc :
    IsSplitBorelSubgroup
      ((Over.pullback (Spec (.of K) ↘ Spec (.of A))).map (iB A)) := by
  refine ⟨gl2Model A K, gl2Base, fun S _ _ p => ?_⟩
  refine (mem_borel_iff (k := K) (R := S) p).trans ?_
  refine ⟨fun hlow => ?_, ?_⟩
  · -- If the lower left entry is zero, the point comes from `B`.
    have diag_unit := isUnit_det_point (k := K) (R := S) p
    rw [hlow, mul_zero, sub_zero] at diag_unit
    have hdiag : IsUnit
        (![p.val.ofConv (x 0 0), p.val.ofConv (x 0 1), p.val.ofConv (x 1 1)] 0 *
          ![p.val.ofConv (x 0 0), p.val.ofConv (x 0 1), p.val.ofConv (x 1 1)] 2) :=
      diag_unit
    letI : Algebra A S := ((algebraMap K S).comp (algebraMap A K)).toAlgebra
    haveI : IsScalarTower A K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let bor : K ⊗[A] Bor A →ₐ[K] S :=
      Algebra.TensorProduct.lift (Algebra.ofId K S) (liftBor _ hdiag)
        (fun _ _ => Commute.all _ _)
    refine ⟨Spec.mapMulEquiv (WithConv.toConv bor) ≫ (bcIso A K (Bor A)).inv, ?_⟩
    rw [bc_key]
    congr 1
    refine WithConv.ofConv_injective (algHom_ext fun r s => ?_)
    simp only [WithConv.ofConv_toConv, AlgHom.comp_apply, bcAlg_x]
    simp only [bor, bcπ, πAlg_x, AlgHom.id_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lift_tmul, one_mul, map_one]
    fin_cases r <;> fin_cases s <;> simp [hlow] <;> rfl
  · -- Conversely, the lower left entry is zero on every point of `B`.
    rintro ⟨z, hz⟩
    set bor := (Spec.mapMulEquiv.symm (z ≫ (bcIso A K (Bor A)).hom)).ofConv
    have hbor : Spec.mapMulEquiv (WithConv.toConv bor) = z ≫ (bcIso A K (Bor A)).hom := by
      simp only [bor, MulEquiv.apply_symm_apply, WithConv.toConv_ofConv]
    have z_eq : z = Spec.mapMulEquiv (WithConv.toConv bor) ≫ (bcIso A K (Bor A)).inv := by
      rw [hbor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [z_eq, bc_key] at hz
    have entry := congrArg (fun f => f.ofConv (x 1 0)) (Spec.mapMulEquiv.injective hz)
    simp only [WithConv.ofConv_toConv, AlgHom.comp_apply, bcAlg_x] at entry
    rw [← entry]
    simp [bcπ, πAlg_x]

end Schemes

section Instance
open Limits
open scoped CategoryTheory.Obj

lemma ker_specMap_eq_bot {P Q : CommRingCat.{0}} (f : P ⟶ Q)
    (hf : Function.Injective f) :
    (Spec.map f).ker = ⊥ := by
  have top_inj : Function.Injective (Spec.map f).appTop := by
    intro a b hab
    have image_eq : (Scheme.ΓSpecIso Q).hom ((Spec.map f).appTop a) =
        (Scheme.ΓSpecIso Q).hom ((Spec.map f).appTop b) := by rw [hab]
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality f,
      CommRingCat.comp_apply, CommRingCat.comp_apply] at image_eq
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso P).hom).1 (hf image_eq)
  rw [Scheme.ker_of_isAffine, (RingHom.injective_iff_ker_eq_bot _).mp top_inj]
  refine le_antisymm ?_ bot_le
  refine Scheme.IdealSheafData.le_of_isAffine ?_
  simp

variable (D : Type) [CommRing D] [IsDomain D]

lemma ker_fst_eq_bot (Q : Type) [CommRing Q] [Algebra D Q]
    (inj : Function.Injective (algebraMap D Q)) :
    (pullback.fst
      (Spec.map (CommRingCat.ofHom (algebraMap D (Bor D))))
      (Spec.map (CommRingCat.ofHom (algebraMap D Q)))).ker = ⊥ := by
  -- `D[B]` is flat, so `D → Q` stays injective after tensoring with it.
  have tensor_inj := Module.Flat.lTensor_preserves_injective_linearMap (M := Bor D)
    (Algebra.linearMap D Q) inj
  rw [← pullbackSpecIso_hom_fst D (Bor D) Q, Scheme.Hom.ker_comp_of_isIso]
  apply ker_specMap_eq_bot
  intro a b hab
  apply (TensorProduct.rid D (Bor D)).symm.injective
  apply tensor_inj
  simpa using hab

theorem ker_generic_eq_bot :
    (pullback.fst (BS D).hom
      ((Spec (.of D)).fromSpecResidueField (genericPoint (Spec (.of D))))).ker = ⊥ := by
  obtain ⟨θ, hθ⟩ : ∃ θ, (Spec (.of D)).fromSpecResidueField (genericPoint (Spec (.of D))) =
      Spec.map θ := ⟨_, (Spec.map_preimage _).symm⟩
  -- `Spec θ` hits the zero ideal, which forces the kernel of `θ` to vanish.
  have θ_inj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨pt⟩ : Nonempty (Spec ((Spec (.of D)).residueField (genericPoint (Spec (.of D))))) :=
      inferInstance
    have hpt := Scheme.fromSpecResidueField_apply (X := Spec (.of D)) _ pt
    have image_bot : (Spec.map θ) pt = (⊥ : PrimeSpectrum D) :=
      (hθ ▸ hpt).trans (genericPoint_eq_bot_of_affine (.of D))
    have d_mem : d ∈ ((Spec.map θ) pt).asIdeal := by
      show θ d ∈ pt.asIdeal
      rw [hd]
      exact zero_mem _
    rw [image_bot] at d_mem
    simpa using d_mem
  rw [hθ]
  let _ : Algebra D ((Spec (.of D)).residueField (genericPoint (Spec (.of D)))) :=
    θ.hom.toAlgebra
  have ker_bot := ker_fst_eq_bot D _ θ_inj
  exact ker_bot

/-- The curve is `C = 𝔸¹_ℚ = Spec ℚ[t]`, with the constant group scheme `GL₂ ×_ℚ 𝔸¹` over it.
The upper triangular subgroup `B ×_ℚ 𝔸¹` is closed, and it is flat over `ℚ[t]`, so it is the
schematic closure of its generic fibre. On the geometric generic fibre it is the Borel subgroup
that belongs to the positive root `e₁ - e₂`. -/
theorem inhabitant_IsBorelSubgroup : IsBorelSubgroup
    (C := Spec (.of (Polynomial ℚ)))
    (iB (Polynomial ℚ)) where
  isClosedImmersion :=
    IsClosedImmersion.spec_of_surjective _ πAlg_surjective
  ker_eq_bot := ker_generic_eq_bot _
  isSplitBorel := by
    obtain ⟨θ, hθ⟩ : ∃ θ, geometricPointAt (Spec (.of (Polynomial ℚ)))
        (genericPoint (Spec (.of (Polynomial ℚ)))) = Spec.map θ :=
      ⟨_, (Spec.map_preimage _).symm⟩
    rw [hθ]
    let _ : Algebra (Polynomial ℚ)
        (AlgebraicClosure ((Spec (.of (Polynomial ℚ))).residueField
          (genericPoint (Spec (.of (Polynomial ℚ)))))) :=
      θ.hom.toAlgebra
    exact isSplitBorel_bc _ _

end Instance

end RT.Witnesses.AlgebraicGeometry.Stack.BunG.BruhatTits
