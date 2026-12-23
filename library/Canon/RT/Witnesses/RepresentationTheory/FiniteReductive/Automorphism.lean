import Canon.RepresentationTheory.FiniteReductive.Automorphism
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section

open HopfAlgebra TensorProduct

namespace RT.Witnesses.RepresentationTheory.FiniteReductive.Automorphism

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

/-- The character `e₁ - e₂`. -/
abbrev αGL : Module.Dual ℤ (ℤ × ℤ) := LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ

/-- The root datum of `GL₂`: `X = Hom(ℤ², ℤ)`, `Y = ℤ²`, roots `±(e₁ - e₂)`, coroots
`±(1, -1)`. -/
def gl2Datum : RootPairing Bool ℤ (Module.Dual ℤ (ℤ × ℤ)) (ℤ × ℤ) where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨fun b => if b then αGL else -αGL, by
    intro a b h
    cases a <;> cases b <;>
      first | rfl | (have := LinearMap.congr_fun h (1, 0); simp at this)⟩
  coroot := ⟨fun b => if b then (1, -1) else (-1, 1), by
    intro a b h; cases a <;> cases b <;> simp_all⟩
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> ext <;> simp <;> rfl
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> simp <;> rfl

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
    · right; simpa [gl2Datum] using AddSubmonoid.subset_closure (Set.mem_image_of_mem
        gl2Datum.root (by simp : true ∈ (({true} : Finset Bool) : Set Bool)))
    · left; exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp))
  coroot_mem_or_neg_mem i := by
    cases i
    · have h : -gl2Datum.coroot false = gl2Datum.coroot true := by
        show -((-1 : ℤ), (1 : ℤ)) = ((1 : ℤ), (-1 : ℤ)); simp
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

/-- `e₁ ∈ X`. -/
abbrev e₁ : Module.Dual ℤ (ℤ × ℤ) := LinearMap.fst ℤ ℤ ℤ
/-- `e₂ ∈ X`. -/
abbrev e₂ : Module.Dual ℤ (ℤ × ℤ) := LinearMap.snd ℤ ℤ ℤ

/-- The character lattice of `GL₂`. -/
abbrev XG := Module.Dual ℤ (ℤ × ℤ)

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

@[simp] lemma gl2Datum_coroot (b : Bool) :
    gl2Datum.coroot b = if b then ((1 : ℤ), (-1 : ℤ)) else (-1, 1) := rfl

@[simp] lemma gl2Datum_toLinearMap : gl2Datum.toLinearMap = LinearMap.id := rfl

lemma gl2Datum_coroot' (b : Bool) (χ : XG) :
    gl2Datum.coroot' b χ = χ (if b then (1, -1) else (-1, 1)) := rfl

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
      gl2Datum_coroot'] <;>
    first | ring1 | linear_combination hX | linear_combination -hX |
      linear_combination (universalUnit k : LaurentPolynomial k) * hX |
      linear_combination -(universalUnit k : LaurentPolynomial k) * hX |
      linear_combination (↑(universalUnit k)⁻¹ : LaurentPolynomial k) * hX |
      linear_combination -(↑(universalUnit k)⁻¹ : LaurentPolynomial k) * hX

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
    have : χ = χ (1, 0) • e₁ + χ (0, 1) • e₂ := by
      ext <;> simp
    rw [this]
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
  toFun χ := us ^ (Multiplicative.toAdd χ (1, 0)) * ut ^ (Multiplicative.toAdd χ (0, 1))
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, LinearMap.add_apply, zpow_add]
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
    have : χ (1, 0) • e₁ + χ (0, 1) • e₂ = χ := by ext <;> simp
    rw [this]; rfl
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
def gl2Split : SplitReductiveGroup k (GL2 k) Bool XG (ℤ × ℤ) where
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

section Frob

variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
/-- A `K`-algebra with a `K`-point has characteristic `p`. -/
lemma charP_of_algHom {A : Type*} [CommRing A] [Algebra K A] (f : A →ₐ[K] K) : CharP A p := by
  have : Nontrivial A := f.toRingHom.domain_nontrivial
  exact charP_of_injective_algebraMap (algebraMap K A).injective p

lemma det_pow : x 0 0 ^ p * x 1 1 ^ p - x 0 1 ^ p * x 1 0 ^ p =
    (x 0 0 * x 1 1 - x 0 1 * x 1 0 : GL2 K) ^ p := by
  have := charP_of_algHom K p (counitGL2 (k := K))
  rw [sub_pow_char, mul_pow, mul_pow]

lemma isUnit_det_pow : IsUnit (x 0 0 ^ p * x 1 1 ^ p - x 0 1 ^ p * x 1 0 ^ p : GL2 K) := by
  rw [det_pow]
  exact (IsUnit.of_mul_eq_one _ det_mul_dinv).pow p

/-- The algebra map `x_{ij} ↦ x_{ij}^p`. -/
def frobAlgHom : GL2 K →ₐ[K] GL2 K :=
  liftGL2 (fun i j => x i j ^ p) (isUnit_det_pow K p)

lemma frobAlgHom_x (i j : Fin 2) : frobAlgHom K p (x i j) = x i j ^ p := liftGL2_x _ _ i j

/-- The comorphism `F^* : x_{ij} ↦ x_{ij}^p` of the standard Frobenius `F_p` of `GL₂`. -/
def frobGL2 : GL2 K →ₐc[K] GL2 K :=
  BialgHom.ofAlgHom (frobAlgHom K p)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, frobAlgHom_x, map_pow, counit_x]
      split_ifs <;> simp [(Fact.out : p.Prime).ne_zero])
    (algHom_ext fun i j => by
      have := charP_of_algHom K p
        ((Algebra.TensorProduct.lmul' K).comp
          (Algebra.TensorProduct.map (counitGL2 (k := K)) (counitGL2 (k := K))))
      rw [AlgHom.comp_apply, comul_x, AlgHom.comp_apply, frobAlgHom_x, map_pow, comul_x]
      simp only [Fin.sum_univ_two, map_add, Algebra.TensorProduct.map_tmul, frobAlgHom_x]
      rw [add_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow])

lemma frobGL2_apply (h : GL2 K) : frobGL2 K p h = frobAlgHom K p h := rfl

/-- The `F_p`-rational functions `{h | F^* h = h^p}`. -/
def rational : Set (GL2 K) := {h | frobGL2 K p h = h ^ p}

lemma mul_mem_rational {a b : GL2 K} (ha : a ∈ rational K p) (hb : b ∈ rational K p) :
    a * b ∈ rational K p := by
  simp only [rational, Set.mem_ofPred_eq] at *
  rw [map_mul, ha, hb, mul_pow]

lemma one_mem_rational : (1 : GL2 K) ∈ rational K p := by
  simp [rational]

lemma x_mem_rational (i j : Fin 2) : x i j ∈ rational K p := frobAlgHom_x K p i j

lemma dinv_mem_rational : (dinv : GL2 K) ∈ rational K p := by
  change frobAlgHom K p dinv = dinv ^ p
  have h1 := congrArg (frobAlgHom K p) (det_mul_dinv (k := K))
  rw [map_one, map_mul, map_sub, map_mul, map_mul, frobAlgHom_x, frobAlgHom_x, frobAlgHom_x,
    frobAlgHom_x, det_pow] at h1
  have h2 : (x 0 0 * x 1 1 - x 0 1 * x 1 0 : GL2 K) ^ p * dinv ^ p = 1 := by
    rw [← mul_pow, det_mul_dinv, one_pow]
  calc frobAlgHom K p dinv
      = frobAlgHom K p dinv * ((x 0 0 * x 1 1 - x 0 1 * x 1 0) ^ p * dinv ^ p) := by
        rw [h2, mul_one]
    _ = dinv ^ p := by rw [← mul_assoc, mul_comm (frobAlgHom K p dinv), h1, one_mul]

lemma span_rational : Submodule.span K (rational K p) = ⊤ := by
  set M := Submodule.span K (rational K p)
  have hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := by
    intro a ha b hb
    have : a * b ∈ M * M := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact mul_mem_rational K p hu hv
  have hpoly : ∀ P : MvPolynomial (Fin 2 × Fin 2) K,
      algebraMap (MvPolynomial (Fin 2 × Fin 2) K) (GL2 K) P ∈ M := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
        Algebra.algebraMap_eq_smul_one]
      exact M.smul_mem c (Submodule.subset_span (one_mem_rational K p))
    | add P Q hP hQ => rw [map_add]; exact M.add_mem hP hQ
    | mul_X P ij hP =>
      rw [map_mul]
      exact hmul _ hP _ (Submodule.subset_span (x_mem_rational K p ij.1 ij.2))
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (det K)) z
  have hd : (algebraMap _ (GL2 K) (det K)) * dinv = 1 := IsLocalization.Away.mul_invSelf (det K)
  have : z = algebraMap _ (GL2 K) a * dinv ^ n := by
    rw [← hz, map_pow, mul_assoc, ← mul_pow, hd, one_pow, mul_one]
  rw [this]
  exact hmul _ (hpoly a) _ (Submodule.subset_span
    (Submonoid.pow_mem ⟨⟨rational K p, fun ha hb => mul_mem_rational K p ha hb⟩,
      one_mem_rational K p⟩ (dinv_mem_rational K p) n))

/-- `x_{ij} ↦ x_{ij}^p` is the Frobenius of the split `F_p`-structure of `GL₂` (`q = p`). -/
theorem isFrobenius_frobGL2 : IsFrobeniusEndomorphism p (frobGL2 K p) := by
  have hp : ringChar K = p := ringChar.eq K p
  refine ⟨hp ▸ Fact.out, ⟨1, le_rfl, by rw [hp, pow_one]⟩, ?_⟩
  exact span_rational K p

/-- `(GL₂, F_p)` over an algebraically closed field of characteristic `p`. -/
def gl2WithFrobenius [IsAlgClosed K] : ReductiveGroupWithFrobenius K (GL2 K) Bool XG (ℤ × ℤ) where
  group := gl2Split
  frobenius := frobGL2 K p
  q := p
  isFrobenius := isFrobenius_frobGL2 K p

end Frob

/-- `GL₂` over `F̄₂ = AlgebraicClosure (ZMod 2)` with its standard Frobenius `x_{ij} ↦ x_{ij}^2`,
`q = 2`: the §8 setup with `G^F = GL₂(F₂)`.
Catalogue: rt-con-standing-setup-8-connected-reductive-g-steinberg-f-no-suzuki. -/
def gl2FrobeniusModel :
    ReductiveGroupWithFrobenius (AlgebraicClosure (ZMod 2)) (GL2 (AlgebraicClosure (ZMod 2))) Bool
      XG (ℤ × ℤ) :=
  gl2WithFrobenius (AlgebraicClosure (ZMod 2)) 2

section Regular

variable {K : Type} [Field K]

/-- The scalar point `μ · 1 ∈ GL₂(K)`. -/
def scalarPoint (μ : Kˣ) : Points K (GL2 K) K :=
  Points.ofAlgHom K (GL2 K) (liftGL2 (fun i j => if i = j then (μ : K) else 0)
    (by simp))

lemma scalarPoint_val (μ : Kˣ) (i j : Fin 2) :
    (scalarPoint μ).val.ofConv (x i j) = if i = j then (μ : K) else 0 := by
  rw [scalarPoint, ofAlgHom_val, liftGL2_x]

lemma scalarPoint_comm (μ : Kˣ) (w : Points K (GL2 K) K) :
    w * scalarPoint μ = scalarPoint μ * w := by
  refine point_ext fun i j => ?_
  rw [mul_val, mul_val]
  fin_cases i <;> fin_cases j <;> simp [scalarPoint_val] <;> ring

lemma scalarPoint_mem_center (μ : Kˣ) : scalarPoint μ ∈ Subgroup.center (Points K (GL2 K) K) :=
  Subgroup.mem_center_iff.mpr fun w => scalarPoint_comm μ w

lemma scalarPoint_pow (μ : Kˣ) (n : ℕ) : scalarPoint μ ^ n = scalarPoint (μ ^ n) := by
  induction n with
  | zero =>
    refine point_ext fun i j => ?_
    rw [pow_zero, pow_zero, scalarPoint_val]
    change counitGL2 (x i j) = _
    rw [counitGL2, liftGL2_x]
    simp
  | succ n ih =>
    refine point_ext fun i j => ?_
    rw [pow_succ, mul_val, ih]
    fin_cases i <;> fin_cases j <;> simp [scalarPoint_val, pow_succ]

/-- The unipotent point `[[1, 1], [0, 1]]` (`true`) or its transpose (`false`). -/
def elemPoint (b : Bool) : Points K (GL2 K) K :=
  Points.ofAlgHom K (GL2 K) (liftGL2
    (if b then ![![1, 1], ![0, 1]] else ![![1, 0], ![1, 1]]) (by cases b <;> simp))

lemma elemPoint_val (b : Bool) (i j : Fin 2) : (elemPoint (K := K) b).val.ofConv (x i j) =
    (if b then ![![1, 1], ![0, 1]] else ![![1, 0], ![1, 1]] : Fin 2 → Fin 2 → K) i j := by
  rw [elemPoint, ofAlgHom_val, liftGL2_x]

/-- A central point of `GL₂(K)` is scalar. -/
lemma exists_eq_scalarPoint {z : Points K (GL2 K) K}
    (hz : z ∈ Subgroup.center (Points K (GL2 K) K)) : ∃ μ : Kˣ, z = scalarPoint μ := by
  have hU := Subgroup.mem_center_iff.mp hz (elemPoint true)
  have hL := Subgroup.mem_center_iff.mp hz (elemPoint false)
  have h10 := congrArg (fun p : Points K (GL2 K) K => p.val.ofConv (x 0 0)) hU
  have h00 := congrArg (fun p : Points K (GL2 K) K => p.val.ofConv (x 0 1)) hU
  have h01 := congrArg (fun p : Points K (GL2 K) K => p.val.ofConv (x 0 0)) hL
  simp only [mul_val, elemPoint_val, Fin.sum_univ_two] at h10 h00 h01
  simp at h10 h00 h01
  have hd := congrArg z.val.ofConv (det_mul_dinv (k := K))
  rw [map_mul, map_sub, map_mul, map_mul, map_one] at hd
  set a := z.val.ofConv (x 0 0)
  have hb : z.val.ofConv (x 1 0) = 0 := by linear_combination h10
  have hc : z.val.ofConv (x 0 1) = 0 := by linear_combination h01
  have hd' : z.val.ofConv (x 1 1) = a := by linear_combination h00
  have ha : a ≠ 0 := fun h => by rw [hd', hb, h] at hd; simp at hd
  refine ⟨Units.mk0 a ha, point_ext fun i j => ?_⟩
  rw [scalarPoint_val]
  fin_cases i <;> fin_cases j <;> simp [hb, hc, hd', a]

/-- The identity comorphism induces the identity on points. -/
lemma pointsComap_id (g : Points K (GL2 K) K) :
    pointsComap (BialgHom.id K (GL2 K)) K g = g :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))

lemma isRegularEmbedding_id [IsAlgClosed K] :
    (pointsComap (BialgHom.id K (GL2 K)) K).IsRegularEmbedding := by
  refine ⟨fun a b h => by rwa [pointsComap_id, pointsComap_id] at h, fun z hz n hn => ?_,
    fun w => ⟨w, 1, Subgroup.one_mem _, by rw [pointsComap_id, mul_one]⟩⟩
  obtain ⟨μ, rfl⟩ := exists_eq_scalarPoint hz
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq (μ : K) (Nat.pos_of_ne_zero hn)
  have hν0 : ν ≠ 0 := fun h => μ.ne_zero (by rw [← hν, h, zero_pow hn])
  refine ⟨scalarPoint (Units.mk0 ν hν0), scalarPoint_mem_center _, ?_⟩
  rw [scalarPoint_pow]
  congr 1
  exact Units.ext (by simp [hν])

end Regular

/-- The regular embedding `G = GL₂ ≤ G̃ = GL₂` over `F̄₂ = AlgebraicClosure (ZMod 2)`, both with
the standard Frobenius `x_{ij} ↦ x_{ij}^2` (`q = 2`), comorphism the identity: `Z(GL₂) = 𝔾_m` is
connected, the case `G̃ = G` of the source (cabanes-spath-mckay, §2.C, p. 13); on `F̄₂`-points
`Z(GL₂(F̄₂)) = F̄₂^×` is divisible (`F̄₂` algebraically closed) and `GL₂ = i(GL₂) Z`.
Catalogue: rt-con-regular-embedding. -/
def gl2RegularEmbeddingModel :
    RegularEmbedding (AlgebraicClosure (ZMod 2)) (GL2 (AlgebraicClosure (ZMod 2)))
      (GL2 (AlgebraicClosure (ZMod 2))) Bool XG (ℤ × ℤ) Bool XG (ℤ × ℤ) where
  source := gl2FrobeniusModel
  target := gl2FrobeniusModel
  comorphism := BialgHom.id _ _
  surjective := fun h => ⟨h, rfl⟩
  frobenius_comp := AlgHom.ext fun _ => rfl
  isRegular := isRegularEmbedding_id

end RT.Witnesses.RepresentationTheory.FiniteReductive.Automorphism
