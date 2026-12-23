import Canon.RepresentationTheory.GeometricLanglands.TameLocalSystem
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RingHom.StandardSmooth

noncomputable section

universe u

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.TameLocalSystem

section GL2

open HopfAlgebra TensorProduct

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

lemma point_ext {R : Type*} [CommRing R] [Algebra k R] {p q : Points k (GL2 k) R}
    (h : ∀ i j, p.val.ofConv (x i j) = q.val.ofConv (x i j)) : p = q :=
  Units.ext (WithConv.ofConv_injective (algHom_ext h))

lemma mul_val {R : Type*} [CommRing R] [Algebra k R] (p q : Points k (GL2 k) R) (i j : Fin 2) :
    (p * q).val.ofConv (x i j) = ∑ l, p.val.ofConv (x i l) * q.val.ofConv (x l j) := by
  rw [Units.val_mul, AlgHom.convMul_def]
  simp only [AlgHom.comp_apply, comul_x, map_sum, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

lemma ofAlgHom_val {R : Type*} [CommRing R] [Algebra k R] (f : GL2 k →ₐ[k] R) (h : GL2 k) :
    (Points.ofAlgHom k (GL2 k) f).val.ofConv h = f h := rfl

/-- The character (and cocharacter) lattice `ℤ²` of the diagonal torus of `GL₂`. -/
abbrev XG := ℤ × ℤ

/-- `e₁ = (1, 0)`. -/
abbrev e₁ : XG := ((1 : ℤ), (0 : ℤ))
/-- `e₂ = (0, 1)`. -/
abbrev e₂ : XG := ((0 : ℤ), (1 : ℤ))

/-- The root `e₁ - e₂ = (1, -1)`, which is also the coroot. -/
abbrev αGL : XG := ((1 : ℤ), (-1 : ℤ))

/-- The standard pairing `⟨a, b⟩ = a₁ b₁ + a₂ b₂` of `X^*(T) = ℤ²` with `X_*(T) = ℤ²`. -/
def dot : XG →ₗ[ℤ] XG →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun a b => a.1 * b.1 + a.2 * b.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

lemma dot_apply (a b : XG) : dot a b = a.1 * b.1 + a.2 * b.2 := rfl

lemma dot_flip : dot.flip = dot :=
  LinearMap.ext fun a => LinearMap.ext fun b => by
    simp only [LinearMap.flip_apply, dot_apply]; ring

lemma eq_e (χ : XG) : χ = χ.1 • e₁ + χ.2 • e₂ := by
  ext <;> simp

lemma dot_bijective : Function.Bijective dot := by
  refine ⟨fun a b h => ?_, fun f => ⟨(f e₁, f e₂), LinearMap.ext fun y => ?_⟩⟩
  · have h1 := LinearMap.congr_fun h e₁
    have h2 := LinearMap.congr_fun h e₂
    simp only [dot_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · conv_rhs => rw [eq_e y]
    simp only [dot_apply, map_add, map_zsmul, smul_eq_mul]
    ring

instance : dot.IsPerfPair :=
  ⟨dot_bijective, by rw [dot_flip]; exact dot_bijective⟩

/-- The roots (and coroots) `±(1, -1)`. -/
def rootEmb : Bool ↪ XG :=
  ⟨fun b => if b then αGL else -αGL, by
    intro a b h
    cases a <;> cases b <;> first | rfl | (have := congrArg Prod.fst h; simp at this)⟩

/-- The root datum of `GL₂`: `X = Y = ℤ²` with the dot product, roots and coroots `±(1, -1)`.
It is self-dual: `gl2Datum.flip = gl2Datum`. -/
def gl2Datum : RootPairing Bool ℤ XG XG where
  toLinearMap := dot
  root := rootEmb
  coroot := rootEmb
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> ext <;> simp [rootEmb, dot_apply]
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> ext <;> simp [rootEmb, dot_apply]

/-- Root pairings on `(M, M)` with the same pairing, roots, coroots and reflections agree. -/
lemma rootPairing_eq {ι M : Type*} [AddCommGroup M] [Module ℤ M] {P Q : RootPairing ι ℤ M M}
    (h1 : P.toLinearMap = Q.toLinearMap) (h2 : P.root = Q.root) (h3 : P.coroot = Q.coroot)
    (h4 : P.reflectionPerm = Q.reflectionPerm) : P = Q := by
  cases P
  cases Q
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

/-- `GL₂` is Langlands self-dual: the dual root datum is the root datum itself. -/
theorem gl2Datum_flip : gl2Datum.flip = gl2Datum :=
  rootPairing_eq dot_flip rfl rfl rfl

/-- The base `{e₁ - e₂}`. -/
def gl2Base : gl2Datum.Base where
  support := {true}
  linearIndepOn_root := by
    simpa using LinearIndepOn.singleton (R := ℤ) (v := gl2Datum.root) (i := true)
      (gl2Datum.ne_zero true)
  linearIndepOn_coroot := by
    simpa using LinearIndepOn.singleton (R := ℤ) (v := gl2Datum.coroot) (i := true)
      (gl2Datum.ne_zero' true)
  root_mem_or_neg_mem i := by
    cases i
    · have h : -gl2Datum.root false = gl2Datum.root true := neg_neg αGL
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩)
  coroot_mem_or_neg_mem i := by
    cases i
    · have h : -gl2Datum.coroot false = gl2Datum.coroot true := neg_neg αGL
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩)

lemma gl2Base_isPos_iff (i : Bool) : gl2Base.IsPos i ↔ i = true := by
  have h1 : gl2Base.IsPos true :=
    RootPairing.Base.isPos_of_mem_support (by simp only [gl2Base, Finset.mem_singleton])
  cases i
  · refine ⟨fun hn => ((RootPairing.Base.IsPos.neg_iff_not gl2Base true).mp ?_ h1).elim,
      fun h => absurd h (by decide)⟩
    exact hn
  · simpa only [iff_true] using h1

lemma single_mul_neg (χ : XG) :
    (AddMonoidAlgebra.single χ 1 : AddMonoidAlgebra k XG) * AddMonoidAlgebra.single (-χ) 1 =
      1 := by
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]

variable (k) in
/-- The diagonal torus `k[GL₂] → k[X]`, `x₀₀ ↦ e₁`, `x₁₁ ↦ e₂`. -/
def torusAlgHom : GL2 k →ₐ[k] AddMonoidAlgebra k XG :=
  liftGL2 ![![AddMonoidAlgebra.single e₁ 1, 0], ![0, AddMonoidAlgebra.single e₂ 1]]
    (IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-e₂) 1 * AddMonoidAlgebra.single (-e₁) 1) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
      linear_combination (AddMonoidAlgebra.single e₁ 1 * AddMonoidAlgebra.single (-e₁) 1 :
        AddMonoidAlgebra k XG) * single_mul_neg (k := k) e₂ + single_mul_neg (k := k) e₁))

lemma torusAlgHom_x (i j : Fin 2) : torusAlgHom k (x i j) =
    ![![AddMonoidAlgebra.single e₁ 1, 0], ![0, AddMonoidAlgebra.single e₂ 1]] i j :=
  liftGL2_x _ _ i j

variable (k) in
/-- The diagonal torus as a bialgebra map. -/
def torusGL2 : GL2 k →ₐc[k] AddMonoidAlgebra k XG :=
  BialgHom.ofAlgHom (torusAlgHom k)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, torusAlgHom_x, counit_x]
      fin_cases i <;> fin_cases j <;> simp)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, torusAlgHom_x, comul_x]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, torusAlgHom_x, Bialgebra.comulAlgHom_apply])

variable (k) in
/-- The root homomorphisms: `u_true(y)` upper, `u_false(y)` lower unitriangular. -/
def rootHomGL2 : Bool → (GL2 k →ₐ[k] Polynomial k)
  | true => liftGL2 ![![1, Polynomial.X], ![0, 1]] (by simp)
  | false => liftGL2 ![![1, 0], ![Polynomial.X, 1]] (by simp)

lemma rootPoint_val {R : Type*} [CommRing R] [Algebra k R] (u : GL2 k →ₐ[k] Polynomial k)
    (y : R) (h : GL2 k) : (rootPoint u y).val.ofConv h = Polynomial.aeval y (u h) := rfl

lemma torusPoint_val {R : Type*} [CommRing R] [Algebra k R] (t : Multiplicative XG →* R)
    (h : GL2 k) : (torusPoint (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) t).val.ofConv h =
      AddMonoidAlgebra.lift k R XG t (torusAlgHom k h) := rfl

lemma rootHomGL2_true_x (i j : Fin 2) :
    rootHomGL2 k true (x i j) = ![![1, Polynomial.X], ![0, 1]] i j := by
  rw [rootHomGL2, liftGL2_x]

lemma rootHomGL2_false_x (i j : Fin 2) :
    rootHomGL2 k false (x i j) = ![![1, 0], ![Polynomial.X, 1]] i j := by
  rw [rootHomGL2, liftGL2_x]

lemma gl2Datum_root (b : Bool) : gl2Datum.root b = if b then αGL else -αGL := rfl

@[simp] lemma gl2Datum_coroot (b : Bool) : gl2Datum.coroot b = if b then αGL else -αGL := rfl

@[simp] lemma gl2Datum_toLinearMap : gl2Datum.toLinearMap = dot := rfl

lemma gl2Datum_coroot' (b : Bool) (χ : XG) :
    gl2Datum.coroot' b χ = if b then χ.1 - χ.2 else χ.2 - χ.1 := by
  change dot χ (rootEmb b) = _
  cases b <;> simp [rootEmb, dot_apply] <;> ring

lemma isRootHom_gl2 (b : Bool) :
    IsRootHom (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) (gl2Datum.root b)
      (rootHomGL2 k b) := by
  refine ⟨fun p => ⟨Polynomial.aeval (if b then x 0 1 else x 1 0) p, ?_⟩, ?_, ?_⟩
  · rw [← Polynomial.aeval_algHom_apply]
    cases b
    · rw [if_neg (by decide), rootHomGL2_false_x]; exact Polynomial.aeval_X_left_apply p
    · rw [if_pos rfl, rootHomGL2_true_x]; exact Polynomial.aeval_X_left_apply p
  · refine point_ext fun i j => ?_
    simp only [mul_val, Fin.sum_univ_two, rootPoint_val]
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [rootHomGL2_true_x, rootHomGL2_false_x] <;> ring1
  · rw [mul_inv_eq_iff_eq_mul]
    refine point_ext fun i j => ?_
    have hα : universalTorusPoint k XG (Multiplicative.ofAdd (gl2Datum.root b)) *
        universalTorusPoint k XG (Multiplicative.ofAdd (if b then e₂ else e₁)) =
        universalTorusPoint k XG (Multiplicative.ofAdd (if b then e₁ else e₂)) := by
      rw [← map_mul, ← ofAdd_add]
      congr 2
      cases b <;> simp [gl2Datum_root]
    simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [rootHomGL2_true_x, rootHomGL2_false_x, AddMonoidAlgebra.lift_single] at hα ⊢ <;>
      first | ring1 | linear_combination Polynomial.X * hα | linear_combination -Polynomial.X * hα

lemma coroot_gl2 (b : Bool) :
    (rootPoint (rootHomGL2 k b) (universalUnit k : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k (!b)) (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (rootHomGL2 k b) (universalUnit k : LaurentPolynomial k)) *
      (rootPoint (rootHomGL2 k b) (1 : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k (!b)) (-1 : LaurentPolynomial k) *
        rootPoint (rootHomGL2 k b) (1 : LaurentPolynomial k))⁻¹ =
      torusPoint (torusGL2 k : GL2 k →ₐ[k] _)
        (cocharacterPoint (gl2Datum.coroot' b) (universalUnit k)) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine point_ext fun i j => ?_
  have hX : (universalUnit k : LaurentPolynomial k) * ↑(universalUnit k)⁻¹ = 1 :=
    Units.mul_inv _
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [rootHomGL2_true_x, rootHomGL2_false_x, AddMonoidAlgebra.lift_single, cocharacterPoint,
      dot_apply]

lemma torus_surjective : Function.Surjective (torusGL2 k) := by
  have hd := congrArg (torusAlgHom k) (det_mul_dinv (k := k))
  simp only [map_mul, map_sub, map_one, torusAlgHom_x, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, sub_zero] at hd
  let G : AddSubgroup XG :=
    { carrier := {χ | AddMonoidAlgebra.single χ (1 : k) ∈ (torusAlgHom k).range ∧
        AddMonoidAlgebra.single (-χ) (1 : k) ∈ (torusAlgHom k).range}
      add_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · have := Subalgebra.mul_mem _ ha.1 hb.1
          rwa [AddMonoidAlgebra.single_mul_single, mul_one] at this
        · have := Subalgebra.mul_mem _ ha.2 hb.2
          rwa [AddMonoidAlgebra.single_mul_single, mul_one, ← neg_add] at this
      zero_mem' := by
        simp only [Set.mem_setOf_eq, neg_zero, and_self, ← AddMonoidAlgebra.one_def]
        exact Subalgebra.one_mem _
      neg_mem' := fun {a} ha => by simpa only [Set.mem_setOf_eq, neg_neg, and_comm] using ha }
  have h1 : e₁ ∈ G := ⟨⟨x 0 0, by simp [torusAlgHom_x]⟩, ⟨x 1 1 * dinv, by
    show torusAlgHom k (x 1 1 * dinv) = _
    rw [map_mul, torusAlgHom_x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-(AddMonoidAlgebra.single e₂ (1 : k) * torusAlgHom k dinv)) *
      single_mul_neg (k := k) e₁ + AddMonoidAlgebra.single (-e₁) (1 : k) * hd⟩⟩
  have h2 : e₂ ∈ G := ⟨⟨x 1 1, by simp [torusAlgHom_x]⟩, ⟨x 0 0 * dinv, by
    show torusAlgHom k (x 0 0 * dinv) = _
    rw [map_mul, torusAlgHom_x]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-(AddMonoidAlgebra.single e₁ (1 : k) * torusAlgHom k dinv)) *
      single_mul_neg (k := k) e₂ + AddMonoidAlgebra.single (-e₂) (1 : k) * hd⟩⟩
  have key : ∀ χ : XG, AddMonoidAlgebra.single χ (1 : k) ∈ (torusAlgHom k).range := by
    intro χ
    rw [eq_e χ]
    exact (G.add_mem (G.zsmul_mem h1 _) (G.zsmul_mem h2 _)).1
  intro y
  have : y ∈ (torusAlgHom k).range := by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact Subalgebra.zero_mem _
    | add f g hf hg => exact Subalgebra.add_mem _ hf hg
    | single χ c =>
      have := Subalgebra.smul_mem _ (key χ) c
      rwa [AddMonoidAlgebra.smul_single', mul_one] at this
  exact this

variable (k) in
/-- The coordinate ring `k[X][x_α, x_{-α}]` of the big cell `U⁻ × T × U⁺`. -/
abbrev LG := MvPolynomial Bool (AddMonoidAlgebra k XG)

variable (k) in
/-- The big-cell comorphism of `GL₂`. -/
abbrev bigCell : GL2 k →ₐ[k] LG k :=
  bigCellMap (torusGL2 k : GL2 k →ₐ[k] AddMonoidAlgebra k XG) (rootHomGL2 k) [false] [true]

variable (k) in
/-- `e_χ ∈ k[X] ⊆ k[X][x_α, x_{-α}]`. -/
abbrev cs (χ : XG) : LG k := MvPolynomial.C (AddMonoidAlgebra.single χ 1)

lemma cs_mul_neg (χ : XG) : cs k χ * cs k (-χ) = 1 := by
  rw [← map_mul, single_mul_neg, map_one]

lemma bigCell_x (i j : Fin 2) : bigCell k (x i j) =
    ![![cs k e₁, cs k e₁ * MvPolynomial.X true],
      ![MvPolynomial.X false * cs k e₁,
        MvPolynomial.X false * cs k e₁ * MvPolynomial.X true + cs k e₂]] i j := by
  simp only [bigCell, bigCellMap, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  change ((_ * _ * _ : Points k (GL2 k) (LG k)).val.ofConv) (x i j) = _
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, torusAlgHom_x]
  fin_cases i <;> fin_cases j <;>
    simp [rootHomGL2_true_x, rootHomGL2_false_x, AddMonoidAlgebra.lift_single,
      AddMonoidAlgebra.of_apply] <;> ring1

variable (k) in
/-- `k[x_{ij}]`. -/
abbrev P2 := MvPolynomial (Fin 2 × Fin 2) k

variable (k) in
/-- `x₀₀ · det`. -/
abbrev fP : P2 k := MvPolynomial.X (0, 0) * det k

variable (k) in
/-- `k[x_{ij}][(x₀₀ det)⁻¹] ≅ k[X][x_α, x_{-α}]` (the inverse of the big cell). -/
abbrev QG := Localization.Away (fP k)

/-- `x_{ij} ∈ QG`. -/
abbrev q (i j : Fin 2) : QG k := algebraMap (P2 k) (QG k) (MvPolynomial.X (i, j))

/-- `det ∈ QG`. -/
abbrev qD : QG k := q 0 0 * q 1 1 - q 0 1 * q 1 0

/-- `(x₀₀ det)⁻¹ ∈ QG`. -/
abbrev qv : QG k := IsLocalization.Away.invSelf (fP k)

lemma hqv : q 0 0 * qD * (qv : QG k) = 1 := by
  have := IsLocalization.Away.mul_invSelf (S := QG k) (fP k)
  simp only [fP, det, map_mul, map_sub] at this
  exact this

/-- `x₀₀` as a unit of `QG`. -/
def us : (QG k)ˣ :=
  ⟨q 0 0, qD * qv, by linear_combination hqv (k := k), by linear_combination hqv (k := k)⟩

/-- `det / x₀₀` as a unit of `QG`. -/
def ut : (QG k)ˣ := ⟨qD * qD * qv, q 0 0 * q 0 0 * qv,
  by linear_combination (q 0 0 * qD * qv + 1) * hqv (k := k),
  by linear_combination (q 0 0 * qD * qv + 1) * hqv (k := k)⟩

/-- `χ ↦ s^{χ(1,0)} t^{χ(0,1)}`. -/
def ψ : Multiplicative XG →* (QG k)ˣ where
  toFun χ := us ^ (Multiplicative.toAdd χ).1 * ut ^ (Multiplicative.toAdd χ).2
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    exact mul_mul_mul_comm _ _ _ _

variable (k) in
/-- `k[X] → QG`. -/
def ρA : AddMonoidAlgebra k XG →ₐ[k] QG k :=
  AddMonoidAlgebra.lift k (QG k) XG ((Units.coeHom (QG k)).comp ψ)

variable (k) in
/-- `k[X][x_α, x_{-α}] → QG`: `x_α ↦ x₀₁/x₀₀`, `x_{-α} ↦ x₁₀/x₀₀`. -/
def ρ : LG k →ₐ[k] QG k :=
  { MvPolynomial.eval₂Hom (ρA k).toRingHom
      (fun b => if b then q 0 1 * qD * qv else q 1 0 * qD * qv) with
    commutes' := fun c => by
      show MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (algebraMap k _ c)) = _
      rw [MvPolynomial.eval₂Hom_C]
      exact (ρA k).commutes c }

lemma ρ_X (b : Bool) :
    ρ k (MvPolynomial.X b) = if b then q 0 1 * qD * qv else q 1 0 * qD * qv := by
  simp [ρ]

lemma ρ_cs (χ : XG) :
    ρ k (cs k χ) = ((ψ (Multiplicative.ofAdd χ) : (QG k)ˣ) : QG k) := by
  simp [ρ, ρA, AddMonoidAlgebra.lift_single]

lemma ρ_cs_e₁ : ρ k (cs k e₁) = q 0 0 := by
  rw [ρ_cs]; simp [ψ, us]

lemma ρ_cs_e₂ : ρ k (cs k e₂) = qD * qD * qv := by
  rw [ρ_cs]; simp [ψ, ut]

lemma ρ_bigCell (p : P2 k) :
    ρ k (bigCell k (algebraMap (P2 k) (GL2 k) p)) = algebraMap (P2 k) (QG k) p := by
  have : (ρ k).comp ((bigCell k).comp (IsScalarTower.toAlgHom k (P2 k) (GL2 k))) =
      IsScalarTower.toAlgHom k (P2 k) (QG k) := by
    refine MvPolynomial.algHom_ext fun ij => ?_
    obtain ⟨i, j⟩ := ij
    simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
    rw [show algebraMap (P2 k) (GL2 k) (MvPolynomial.X (i, j)) = x i j from rfl, bigCell_x]
    fin_cases i <;> fin_cases j <;>
      simp [ρ_X, ρ_cs_e₁, ρ_cs_e₂] <;>
      first | ring1 | linear_combination (q 0 1 : QG k) * hqv (k := k) |
        linear_combination (q 1 0 : QG k) * hqv (k := k) |
        linear_combination (q 1 0 * q 0 1 * qD * qv + q 1 1 : QG k) * hqv (k := k)
  exact congrArg (fun f => f p) this

lemma bigCell_fP : bigCell k (algebraMap (P2 k) (GL2 k) (fP k)) =
    cs k e₁ * (cs k e₁ * cs k e₂) := by
  simp only [fP, det, map_mul, map_sub]
  rw [show algebraMap (P2 k) (GL2 k) (MvPolynomial.X (0, 0)) = x 0 0 from rfl,
    show algebraMap (P2 k) (GL2 k) (MvPolynomial.X (0, 1)) = x 0 1 from rfl,
    show algebraMap (P2 k) (GL2 k) (MvPolynomial.X (1, 0)) = x 1 0 from rfl,
    show algebraMap (P2 k) (GL2 k) (MvPolynomial.X (1, 1)) = x 1 1 from rfl]
  simp only [bigCell_x, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma isUnit_bigCell_fP : IsUnit (bigCell k (algebraMap (P2 k) (GL2 k) (fP k))) := by
  rw [bigCell_fP]
  refine IsUnit.of_mul_eq_one (cs k (-e₁) * (cs k (-e₁) * cs k (-e₂))) ?_
  linear_combination
    (cs k e₁ * cs k (-e₁) + 1) * (cs k e₂ * cs k (-e₂)) * cs_mul_neg (k := k) e₁ +
      cs_mul_neg (k := k) e₂

variable (k) in
/-- The inverse `QG → k[X][x_α, x_{-α}]` of `ρ`. -/
def ρinv : QG k →ₐ[k] LG k :=
  IsLocalization.Away.liftAlgHom (fP k)
    (f := (bigCell k).comp (IsScalarTower.toAlgHom k (P2 k) (GL2 k))) isUnit_bigCell_fP

lemma ρinv_algebraMap (p : P2 k) :
    ρinv k (algebraMap (P2 k) (QG k) p) = bigCell k (algebraMap (P2 k) (GL2 k) p) :=
  IsLocalization.Away.lift_eq (S := QG k) (fP k) isUnit_bigCell_fP p

lemma ρinv_q (i j : Fin 2) : ρinv k (q i j) = bigCell k (x i j) :=
  ρinv_algebraMap _

lemma ρinv_qv : bigCell k (algebraMap (P2 k) (GL2 k) (fP k)) * ρinv k qv = 1 := by
  have := congrArg (ρinv k) (IsLocalization.Away.mul_invSelf (S := QG k) (fP k))
  rwa [map_mul, map_one, ρinv_algebraMap] at this

/-- `χ ↦ e_χ ∈ k[X][x_α, x_{-α}]ˣ`. -/
def φ : Multiplicative XG →* (LG k)ˣ :=
  (Units.map (MvPolynomial.C : AddMonoidAlgebra k XG →+* LG k).toMonoidHom).comp
    (MonoidHom.toHomUnits (AddMonoidAlgebra.of k XG))

lemma ρinv_ρ : (ρinv k).comp (ρ k) = AlgHom.id k (LG k) := by
  have hv := ρinv_qv (k := k)
  rw [bigCell_fP] at hv
  have hs : Units.map (ρinv k).toMonoidHom us = φ (Multiplicative.ofAdd e₁) := Units.ext (by
    simp only [Units.coe_map, us]
    change ρinv k (q 0 0) = _
    rw [ρinv_q, bigCell_x]; rfl)
  have ht : Units.map (ρinv k).toMonoidHom ut = φ (Multiplicative.ofAdd e₂) := Units.ext (by
    simp only [Units.coe_map, ut]
    change ρinv k (qD * qD * qv) = _
    simp only [map_mul, map_sub, ρinv_q, bigCell_x, Matrix.cons_val_zero, Matrix.cons_val_one]
    change _ = cs k e₂
    linear_combination (cs k e₂) * hv)
  refine MvPolynomial.algHom_ext'
    (AddMonoidAlgebra.algHom_ext (fun χ => ?_) (Subsingleton.elim _ _)) fun b => ?_
  · simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, AlgHom.id_apply]
    rw [show algebraMap (AddMonoidAlgebra k XG) (LG k) (AddMonoidAlgebra.single χ 1) = cs k χ
      from rfl, ρ_cs]
    change ((Units.map (ρinv k).toMonoidHom (ψ (Multiplicative.ofAdd χ)) : (LG k)ˣ) : LG k) = _
    simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [map_mul, map_zpow, map_zpow, hs, ht, ← map_zpow φ, ← map_zpow φ, ← map_mul φ,
      ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    rw [← eq_e χ]; rfl
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, ρ_X]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, map_mul, map_sub, ρinv_q,
      bigCell_x, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination (MvPolynomial.X false : LG k) * hv
    · linear_combination (MvPolynomial.X true : LG k) * hv

variable [IsDomain k]

lemma det_ne_zero : det k ≠ 0 := by
  intro h
  have := congrArg
    (MvPolynomial.eval fun ij : Fin 2 × Fin 2 => if ij.1 = ij.2 then (1 : k) else 0) h
  simp [det] at this

lemma algebraMap_QG_injective : Function.Injective (algebraMap (P2 k) (QG k)) :=
  IsLocalization.injective (QG k) (M := Submonoid.powers (fP k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (mul_ne_zero (MvPolynomial.X_ne_zero ((0, 0) : Fin 2 × Fin 2)) det_ne_zero))

lemma bigCell_injective : Function.Injective (bigCell k) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers (det k)) z
  have hp : algebraMap (P2 k) (QG k) p = 0 := by
    rw [← ρ_bigCell, ← hps, map_mul, hz, zero_mul, map_zero]
  have : p = 0 := algebraMap_QG_injective (hp.trans (map_zero _).symm)
  rw [this, map_zero] at hps
  exact (IsLocalization.map_units (GL2 k) s).mul_left_eq_zero.mp hps

lemma bigCell_isDense : IsDenseBasicOpenImmersion (bigCell k) := by
  refine ⟨bigCell_injective, algebraMap (P2 k) (GL2 k) (fP k), isUnit_bigCell_fP, fun ℓ => ?_⟩
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers (fP k)) (ρ k ℓ)
  obtain ⟨n, hn⟩ := s.prop
  refine ⟨algebraMap (P2 k) (GL2 k) p, n, ?_⟩
  have := congrArg (ρinv k) hps
  rw [map_mul, ← AlgHom.comp_apply, ρinv_ρ, AlgHom.id_apply] at this
  rw [ρinv_algebraMap, ρinv_algebraMap, ← hn, map_pow, map_pow] at this
  simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, map_pow] using this

/-- `GL₂` over a domain is split reductive, with the root datum of `GL₂`. -/
def gl2Split : SplitReductiveGroup k (GL2 k) Bool XG XG where
  rootDatum := gl2Datum
  torus := torusGL2 k
  torus_surjective := torus_surjective
  exists_rootHom := ⟨rootHomGL2 k, isRootHom_gl2, fun b => by cases b <;> exact coroot_gl2 _,
    gl2Base, [false], [true], by simp, by simp,
    fun i => by cases i <;> simp [gl2Base_isPos_iff],
    fun i => by cases i <;> simp [gl2Base_isPos_iff], bigCell_isDense⟩

/-- The pinning of `GL₂`: the upper triangular Borel and `u_α(y) = [[1, y], [0, 1]]`. -/
def gl2Pinning : (gl2Split (k := k)).Pinning where
  base := gl2Base
  rootHom i := rootHomGL2 k i
  isRootHom i := isRootHom_gl2 i

end GL2

section ProjectiveLine

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

variable (F : Type u) [Field F]

/-- `F[t]` presented over `F` by one variable and no relations. -/
noncomputable def polynomialSubmersivePresentation :
    Algebra.SubmersivePresentation F (MvPolynomial Unit F) Unit PEmpty.{1} where
  toGenerators := Algebra.Generators.mvPolynomial F Unit
  relation := PEmpty.elim
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_mvPolynomial, Set.range_eq_empty, Ideal.span_empty]
  map := PEmpty.elim
  map_inj a := a.elim
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
      map_one]
    exact isUnit_one

/-- `F → F[t]` is standard smooth of relative dimension one. -/
theorem isStandardSmoothOfRelativeDimension_polynomial :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap F (MvPolynomial Unit F)) := by
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact (polynomialSubmersivePresentation F).isStandardSmoothOfRelativeDimension
    (by simp [Algebra.Presentation.dimension])

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `F[X₀, X₁]` by total degree. -/
abbrev grading : ℕ → Submodule F (MvPolynomial (Fin 2) F) := homogeneousSubmodule (Fin 2) F

lemma X_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) F) ∈ grading F 1 :=
  isHomogeneous_X F i

lemma algebraMap_gradeZero_bijective :
    Function.Bijective (algebraMap F (grading F 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) F (congrArg Subtype.val h), fun p => ?_⟩
  have hp : (p : MvPolynomial (Fin 2) F) ∈ (1 : Submodule F (MvPolynomial (Fin 2) F)) := by
    rw [← homogeneousSubmodule_zero]; exact p.2
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 hp
  exact ⟨c, Subtype.ext hc⟩

lemma adjoin_X : Algebra.adjoin (grading F 0)
    (Set.range (X : Fin 2 → MvPolynomial (Fin 2) F)) = ⊤ := by
  refine eq_top_iff.2 fun p hp' => ?_
  clear hp'
  have hp : p ∈ Algebra.adjoin F (Set.range (X : Fin 2 → MvPolynomial (Fin 2) F)) := by
    rw [adjoin_range_X]; trivial
  induction hp using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap c => exact Subalgebra.algebraMap_mem _ (algebraMap F (grading F 0) c)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- `F ≅ 𝒜₀`, the constants of `F[X₀, X₁]`. -/
noncomputable def gradeZeroEquiv : F ≃+* grading F 0 :=
  RingEquiv.ofBijective _ (algebraMap_gradeZero_bijective F)

variable {F}

/-- The coordinate `X_{i+1}/X_i` on the chart `D₊(X_i)` of `ℙ¹`. -/
noncomputable def chartCoord (i : Fin 2) : Away (grading F) (X i) :=
  Away.mk (grading F) (X_mem F i) 1 (X (i + 1)) (by simpa using X_mem F (i + 1))

/-- The constants `F → (F[X₀, X₁]_{X_i})₀`. -/
noncomputable def chartConst (i : Fin 2) : F →+* Away (grading F) (X i) :=
  (fromZeroRingHom (grading F) _).comp (algebraMap F (grading F 0))

/-- `F[t] → (F[X₀, X₁]_{X_i})₀`, `t ↦ X_{i+1}/X_i`. -/
noncomputable def chartInv (i : Fin 2) : MvPolynomial Unit F →+* Away (grading F) (X i) :=
  eval₂Hom (chartConst i) fun _ => chartCoord i

/-- Dehomogenisation `F[X₀, X₁] → F[t]`, `X_i ↦ 1`, `X_{i+1} ↦ t`. -/
noncomputable def dehom (i : Fin 2) : MvPolynomial (Fin 2) F →+* MvPolynomial Unit F :=
  (aeval (R := F) fun k : Fin 2 => if k = i then 1 else X ()).toRingHom

/-- `(F[X₀, X₁]_{X_i})₀ → F[t]`, induced by dehomogenisation. -/
noncomputable def chartFwd (i : Fin 2) : Away (grading F) (X i) →+* MvPolynomial Unit F :=
  (IsLocalization.Away.lift (S := Localization.Away (X i : MvPolynomial (Fin 2) F)) (X i)
    (g := dehom i) (by simp [dehom])).comp
    (algebraMap (Away (grading F) (X i)) (Localization.Away (X i)))

lemma chartFwd_chartInv (i : Fin 2) (p : MvPolynomial Unit F) : chartFwd i (chartInv i p) = p := by
  suffices h : (chartFwd i).comp (chartInv i) = RingHom.id _ from RingHom.congr_fun h p
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun _ => ?_)
  · simp only [chartFwd, chartInv, chartConst, RingHom.comp_apply, eval₂Hom_C]
    change IsLocalization.Away.lift _ _ (Localization.mk _ 1) = _
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift, IsLocalization.lift_eq]
    simp [dehom]
  · simp only [chartFwd, chartInv, chartCoord, RingHom.comp_apply, eval₂Hom_X']
    change IsLocalization.Away.lift _ _ (Localization.mk _ _) = _
    rw [Localization.mk_eq_mk'_apply, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    fin_cases i <;> simp [dehom]

lemma chartInv_surjective (i : Fin 2) : Function.Surjective (chartInv (F := F) i) := by
  let S : Subalgebra (grading F 0) (Away (grading F) (X i)) :=
    { (chartInv i).range with
      algebraMap_mem' := fun r => by
        obtain ⟨c, rfl⟩ := (algebraMap_gradeZero_bijective F).2 r
        exact ⟨C c, by simp [chartInv, chartConst]; rfl⟩ }
  have htop := Away.adjoin_mk_prod_pow_eq_top (X_mem F i) (Fin 2) X (adjoin_X F) (fun _ => 1)
    (fun k => X_mem F k)
  have hle : (⊤ : Subalgebra (grading F 0) (Away (grading F) (X i))) ≤ S := by
    rw [← htop, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ai, hai, -, rfl⟩
    refine ⟨X () ^ ai (i + 1), ?_⟩
    ext
    simp only [smul_eq_mul, mul_one, Fin.sum_univ_two] at hai
    subst hai
    simp [chartInv, chartCoord, Localization.mk_pow]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    fin_cases i <;> simp <;> ring
  intro x
  exact hle (Algebra.mem_top (x := x))

lemma chartInv_bijective (i : Fin 2) : Function.Bijective (chartInv (F := F) i) :=
  ⟨Function.LeftInverse.injective (chartFwd_chartInv i), chartInv_surjective i⟩

/-- The chart `F[t] ≅ (F[X₀, X₁]_{X_i})₀`. -/
noncomputable def chartEquiv (i : Fin 2) : MvPolynomial Unit F ≃+* Away (grading F) (X i) :=
  RingEquiv.ofBijective _ (chartInv_bijective i)

lemma isStandardSmoothOfRelativeDimension_chartConst (i : Fin 2) :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (chartConst (F := F) i) := by
  have h : chartConst (F := F) i = (chartEquiv (F := F) i).toRingHom.comp (algebraMap F _) := by
    ext c
    simp [chartEquiv, chartInv]
  have := (RingHom.IsStandardSmoothOfRelativeDimension.equiv (chartEquiv (F := F) i)).comp
    (isStandardSmoothOfRelativeDimension_polynomial F)
  rw [zero_add] at this
  rwa [h]

variable (F)

/-- The projective line `ℙ¹_F = Proj F[X₀, X₁]`. -/
noncomputable abbrev projectiveLine : Scheme.{u} := Proj (grading F)

/-- The structure morphism `ℙ¹_F → Spec F`. -/
noncomputable def projectiveLineHom : projectiveLine F ⟶ Spec (CommRingCat.of F) :=
  Proj.toSpecZero (grading F) ≫ Spec.map (gradeZeroEquiv F).toCommRingCatIso.hom

instance : Algebra.FiniteType (grading F 0) (MvPolynomial (Fin 2) F) :=
  by classical exact ⟨⟨Finset.univ.image X, by simp [adjoin_X]⟩⟩

instance : IsProper (projectiveLineHom F) := by
  unfold projectiveLineHom
  infer_instance

lemma basicOpen_ι (i : Fin 2) : (Proj.basicOpen (grading F) (X i)).ι =
    (Proj.basicOpenIsoSpec _ _ (X_mem F i) one_pos).hom ≫
      Proj.awayι _ _ (X_mem F i) one_pos := by
  rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]

lemma iSup_basicOpen : ⨆ i : Fin 2, Proj.basicOpen (grading F) (X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, X_mem F i⟩) (adjoin_X F)

instance : SmoothOfRelativeDimension 1 (projectiveLineHom F) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) _
    (iSup_basicOpen F) fun i => ?_
  rw [basicOpen_ι, Category.assoc, projectiveLineHom, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} 1) ?_ _
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (isStandardSmoothOfRelativeDimension_chartConst i)

/-- The generic point of `ℙ¹_F`: the zero ideal of `F[X₀, X₁]`. -/
noncomputable def genericPt : ProjectiveSpectrum (grading F) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le h := by
    have hX : (X 0 : MvPolynomial (Fin 2) F) ∈ HomogeneousIdeal.irrelevant (grading F) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (X_mem F 0) one_ne_zero]
    have := h hX
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this
    exact X_ne_zero _ this

instance (i : Fin 2) : IsDomain (Away (grading F) (X i)) :=
  Function.Injective.isDomain (chartEquiv (F := F) i).symm (chartEquiv i).symm.injective

instance : ConnectedSpace (projectiveLine F) := by
  have hU (i : Fin 2) :
      _root_.IsConnected ((Proj.basicOpen (grading F) (X i) : Set (projectiveLine F))) := by
    rw [← Proj.opensRange_awayι _ _ (X_mem F i) one_pos]
    exact isConnected_range (Proj.awayι _ _ (X_mem F i) one_pos).continuous
  let x : projectiveLine F := genericPt F
  have hx (i : Fin 2) : x ∈ Proj.basicOpen (grading F) (X i) := by
    show X i ∉ (genericPt F).asHomogeneousIdeal
    intro h
    change X i ∈ (⊥ : HomogeneousIdeal (grading F)).toIdeal at h
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h
    exact X_ne_zero _ h
  rw [connectedSpace_iff_univ]
  convert (hU 0).union ⟨_, hx 0, hx 1⟩ (hU 1)
  refine (Set.eq_univ_of_forall fun y => ?_).symm
  have hy : y ∈ ⨆ i : Fin 2, Proj.basicOpen (grading F) (X i) := by
    rw [iSup_basicOpen F]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
  fin_cases i
  exacts [Or.inl hi, Or.inr hi]

end ProjectiveLine

section Model

open AlgebraicGeometry CategoryTheory

/-- The standing players of geometric Langlands at their smallest standard values: `k = ℂ`
(algebraically closed, characteristic `0`), `X = ℙ¹_ℂ = Proj ℂ[X₀, X₁]` (a smooth projective
connected curve over `ℂ`), and `G = Ǧ = GL₂` with its diagonal torus, whose root datum
`(ℤ², ±(1, -1), ℤ², ±(1, -1))` is its own dual (`GL₂` is Langlands self-dual).
See more: glc-ii-kac-moody-fle, §0.4.1, unnumbered (prose), p. 13 (the setting `(k, X, G, Ǧ)`).
Catalogue: rt-not-standing-players-k-x-g. -/
theorem isGeometricLanglandsSetting_projectiveLine_gl2 :
    IsGeometricLanglandsSetting ℂ (Over.mk (projectiveLineHom ℂ)) (gl2Split (k := ℂ))
      (gl2Split (k := ℂ)) where
  isAlgClosed := Complex.isAlgClosed
  charZero := inferInstance
  isProper := inferInstanceAs (IsProper (projectiveLineHom ℂ))
  smoothOfRelativeDimension :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (projectiveLineHom ℂ))
  connectedSpace := inferInstanceAs (ConnectedSpace (projectiveLine ℂ))
  rootDatum_dual := gl2Datum_flip.symm

end Model

end RT.Witnesses.RepresentationTheory.GeometricLanglands.TameLocalSystem
