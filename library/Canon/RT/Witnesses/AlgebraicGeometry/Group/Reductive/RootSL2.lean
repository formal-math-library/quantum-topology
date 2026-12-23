import Canon.AlgebraicGeometry.Group.Reductive.RootSL2

noncomputable section

universe w

open HopfAlgebra TensorProduct

namespace RT.Witnesses.AlgebraicGeometry.Group.Reductive.RootSL2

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

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- The point of `GL₂(R)` of `g ∈ SL₂(R)`: `x_{ij} ↦ g i j`. -/
def slPoint {R : Type*} [CommRing R] [Algebra k R] (g : SL(2, R)) : Points k (GL2 k) R :=
  Points.ofAlgHom k (GL2 k) (liftGL2 (fun i j => g i j) (by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    rw [h]
    exact isUnit_one))

omit [IsDomain k] in
lemma slPoint_val {R : Type*} [CommRing R] [Algebra k R] (g : SL(2, R)) (i j : Fin 2) :
    (slPoint (k := k) g).val.ofConv (x i j) = g i j := by
  rw [slPoint, ofAlgHom_val, liftGL2_x]

variable (k) in
/-- `SL₂(R) ⊆ GL₂(R)`, as a group homomorphism into the points of `Spec k[GL₂]`. -/
def slHom (R : Type*) [CommRing R] [Algebra k R] : SL(2, R) →* Points k (GL2 k) R where
  toFun := slPoint
  map_one' := point_ext fun i j => by
    rw [slPoint_val]
    change _ = algebraMap k R (Bialgebra.counitAlgHom k (GL2 k) (x i j))
    rw [counit_x]
    fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := point_ext fun i j => by
    simp only [mul_val, slPoint_val]
    simp [Matrix.mul_apply]

/-- The root `SL₂` of `α = e₁ - e₂` in `GL₂` over a domain: `SL₂ ⊆ GL₂`, with `u_α` the upper and
`u_{-α}` the lower unitriangular matrices and `α^∨(t) = diag(t, t⁻¹)`. -/
def rootSL2 : (gl2Split (k := k)).RootSL2.{w} true where
  toHom R _ _ := slHom k R
  toHom_map f g := point_ext fun i j => by
    change f ((slPoint g).val.ofConv (x i j)) = (slPoint _).val.ofConv (x i j)
    rw [slPoint_val, slPoint_val]
    rfl
  rootHom := rootHomGL2 k true
  negRootHom := rootHomGL2 k false
  isRootHom := isRootHom_gl2 true
  isRootHom_neg := isRootHom_gl2 false
  toHom_upper R _ _ y := point_ext fun i j => by
    change (slPoint _).val.ofConv (x i j) = _
    rw [slPoint_val, rootPoint_val, rootHomGL2_true_x]
    fin_cases i <;> fin_cases j <;> simp [rootUpperUnipotent]
  toHom_lower R _ _ y := point_ext fun i j => by
    change (slPoint _).val.ofConv (x i j) = _
    rw [slPoint_val, rootPoint_val, rootHomGL2_false_x]
    fin_cases i <;> fin_cases j <;> simp [rootLowerUnipotent]
  toHom_coroot R _ _ t := point_ext fun i j => by
    change (slPoint _).val.ofConv (x i j) = (torusPoint (torusGL2 k : GL2 k →ₐ[k] _)
      (cocharacterPoint (gl2Datum.coroot' true) t)).val.ofConv (x i j)
    rw [slPoint_val, torusPoint_val, torusAlgHom_x]
    fin_cases i <;> fin_cases j <;>
      simp [AddMonoidAlgebra.lift_single, cocharacterPoint]

/-- The root `SL₂` of `GL₂` over `ℚ` for the root `α = e₁ - e₂`: the inclusion
`SL₂(R) ⊆ GL₂(R)`, `u_α(x) = !![1, x; 0, 1]`, `u_{-α}(x) = !![1, 0; x, 1]`,
`α^∨(t) = diag(t, t⁻¹)` (the `G^α ≅ SL₂` of donagi-pantev-langlands-hitchin §A.1.3, pp. 69-70,
for `G = GL₂`). Catalogue: rt-con-root-sl2-subgroup -/
def rootGL2Q : (gl2Split (k := ℚ)).RootSL2.{0} true :=
  rootSL2

end RT.Witnesses.AlgebraicGeometry.Group.Reductive.RootSL2
