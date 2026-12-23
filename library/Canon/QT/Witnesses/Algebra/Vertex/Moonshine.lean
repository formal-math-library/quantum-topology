import Canon.Algebra.Vertex.Moonshine
import Canon.Algebra.Vertex.Moonshine.Sanity

open DirectSum TensorProduct SemiInfiniteForms SemiInfiniteForms.Sanity

noncomputable section

namespace QT.Witnesses.Algebra.Vertex.Moonshine

variable (K : Type*) [Field K]

/-- The one-dimensional abelian Lie algebra over `K`. -/
def LineAlg : Type _ := K

instance : AddCommGroup (LineAlg K) := inferInstanceAs (AddCommGroup K)

instance : Module K (LineAlg K) := inferInstanceAs (Module K K)

instance : FiniteDimensional K (LineAlg K) := inferInstanceAs (FiniteDimensional K K)

instance : LieRing (LineAlg K) where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero _).symm
  lie_add _ _ _ := (add_zero _).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero _).symm

instance : LieAlgebra K (LineAlg K) where
  lie_smul t _ _ := (smul_zero t).symm

variable {K} in
/-- The underlying scalar of an element of the line. -/
def LineAlg.val (x : LineAlg K) : K := x

variable {K} in
lemma LineAlg.val_add (x y : LineAlg K) : (x + y).val = x.val + y.val := rfl

variable {K} in
lemma LineAlg.val_smul (t : K) (x : LineAlg K) : (t • x).val = t * x.val := rfl

lemma lie_eq_zero (x y : LineAlg K) : ⁅x, y⁆ = 0 := rfl

/-- The grading of the line: everything in degree `0`. -/
def lineGrading : ℤ → Submodule K (LineAlg K) := fun n => if n = 0 then ⊤ else ⊥

lemma mem_lineGrading_zero (x : LineAlg K) : x ∈ lineGrading K 0 := by
  simp [lineGrading]

variable {K} in
lemma lineGrading_eq_zero {n : ℤ} (hn : n ≠ 0) (v : lineGrading K n) : v = 0 := by
  have hv := v.2
  simp only [lineGrading, if_neg hn, Submodule.mem_bot] at hv
  exact Subtype.ext hv

instance gradedLieAlgebraLine : GradedLieAlgebra (lineGrading K) where
  bracket_mem := fun ⦃_ _⦄ {x y} _ _ => by rw [lie_eq_zero]; exact zero_mem _
  decompose' x := DirectSum.of (fun n => lineGrading K n) 0 ⟨x, mem_lineGrading_zero K x⟩
  left_inv x := by simp [DirectSum.coeAddMonoidHom_of]
  right_inv d := by
    have hd : d = DirectSum.of (fun n => lineGrading K n) 0 (d 0) := by
      refine DirectSum.ext fun i => ?_
      by_cases hi : i = 0
      · subst hi; simp
      · exact (lineGrading_eq_zero hi _).trans (lineGrading_eq_zero hi _).symm
    generalize d 0 = y at hd
    subst hd
    simp [DirectSum.coeAddMonoidHom_of]

/-- The character `K₁` of the line: `x` acts on `v ∈ K` by `x * v`. -/
def CharLine : Type _ := K

instance : AddCommGroup (CharLine K) := inferInstanceAs (AddCommGroup K)

instance : Module K (CharLine K) := inferInstanceAs (Module K K)

instance : LieRingModule (LineAlg K) (CharLine K) where
  bracket x v := x.val • v
  add_lie x y v := by
    change (x + y).val • v = x.val • v + y.val • v
    rw [LineAlg.val_add, add_smul]
  lie_add x v w := smul_add x.val v w
  leibniz_lie x y v := by
    change x.val • y.val • v = (0 : K) • v + y.val • x.val • v
    rw [zero_smul, zero_add, smul_smul, smul_smul, mul_comm]

instance : LieModule K (LineAlg K) (CharLine K) where
  smul_lie t x v := by
    change (t • x).val • v = t • x.val • v
    rw [LineAlg.val_smul, mul_smul]
  lie_smul t x v := by
    change x.val • t • v = t • x.val • v
    rw [smul_smul, smul_smul, mul_comm]

lemma toEnd_charLine (x : LineAlg K) :
    LieModule.toEnd K (LineAlg K) (CharLine K) x = x.val • LinearMap.id :=
  LinearMap.ext fun _ => rfl

/-- Shorthand: semi-infinite forms of the line, cut at `1`. -/
abbrev LineForms : Type _ := SemiInfiniteForms K (fun n => lineGrading K n) 1

/-- The coordinate `φ₀ ∈ g₀^*` of the line. -/
def coordinate : Module.Dual K (lineGrading K 0) where
  toFun y := (y : LineAlg K).val
  map_add' _ _ := rfl
  map_smul' t y := LineAlg.val_smul t (y : LineAlg K)

/-- Wedging the coordinate, `i*(φ₀)`, on `Λ^{∞/2} g^∨` cut at `1`. -/
abbrev wedgeCoordinate : Module.End K (LineForms K) :=
  creation K (fun n => lineGrading K n) 1 0 (coordinate K)

lemma wedgeCoordinate_apply (u : LineForms K) :
    wedgeCoordinate K u = ExteriorAlgebra.ι K
      (DirectSum.lof K {n : ℤ // n < 1} (fun m => Module.Dual K (lineGrading K m))
        ⟨0, by norm_num⟩ (coordinate K), (0 : ⨁ m : {n : ℤ // 1 ≤ n}, lineGrading K m)) *
      u := by
  simp [creation]

lemma wedgeCoordinate_wedgeCoordinate (u : LineForms K) :
    wedgeCoordinate K (wedgeCoordinate K u) = 0 := by
  rw [wedgeCoordinate_apply, wedgeCoordinate_apply, ← mul_assoc, ExteriorAlgebra.ι_sq_zero,
    zero_mul]

lemma wedgeCoordinate_mem_charge {c : ℤ} {u : LineForms K}
    (hu : u ∈ charge K (fun n => lineGrading K n) 1 c) :
    wedgeCoordinate K u ∈ charge K (fun n => lineGrading K n) 1 (c + 1) := by
  have hle : charge K (fun n => lineGrading K n) 1 c ≤
      (charge K (fun n => lineGrading K n) 1 (c + 1)).comap (wedgeCoordinate K) := by
    refine iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_
    intro v hv
    rw [Submodule.mem_comap, wedgeCoordinate_apply]
    refine Submodule.mem_iSup_of_mem (a + 1) (Submodule.mem_iSup_of_mem b
      (Submodule.mem_iSup_of_mem (by push_cast; omega) ?_))
    rw [pow_succ', mul_assoc]
    exact Submodule.mul_mem_mul ⟨_, rfl⟩ hv
  exact hle hu

/-- The Clifford relation for the coordinate: `i*(φ₀) i(y) + i(y) i*(φ₀) = y`. -/
lemma wedgeCoordinate_annihilation (y : lineGrading K 0) (u : LineForms K) :
    wedgeCoordinate K (annihilation K (fun n => lineGrading K n) 1 0 y u) +
      annihilation K (fun n => lineGrading K n) 1 0 y (wedgeCoordinate K u) =
        (y : LineAlg K).val • u := by
  have := LinearMap.congr_fun
    (annihilation_mul_creation_add (K := K) (fun n => lineGrading K n) 1 0 y (coordinate K)) u
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply] at this
  rw [add_comm]
  exact this

/-- The BRST differential `d = i*(φ₀) ⊗ 1` of the line with coefficients in `K₁`. -/
abbrev lineD : Module.End K (LineForms K ⊗[K] CharLine K) :=
  (wedgeCoordinate K).rTensor (CharLine K)

lemma lineD_lineD (w : LineForms K ⊗[K] CharLine K) : lineD K (lineD K w) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul u v =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, wedgeCoordinate_wedgeCoordinate,
      TensorProduct.zero_tmul]
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]

lemma diagonal_line (y : LineAlg K) (w : LineForms K ⊗[K] CharLine K) :
    semiInfiniteDiagonal (lineGrading K) 1 (CharLine K) 0 y w = y.val • w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | tmul u v =>
    rw [semiInfiniteDiagonal, LinearMap.add_apply, LinearMap.zero_apply, LinearMap.rTensor_tmul,
      LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add, LinearMap.lTensor_tmul,
      toEnd_charLine, LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.tmul_smul]
  | add w₁ w₂ h₁ h₂ => rw [map_add, h₁, h₂, smul_add]

omit [Field K] in
/-- Anticommutation relations tensor up: `{f, a} = c` on `M` gives `{f ⊗ 1, a ⊗ 1} = c` on
`M ⊗ V`. -/
lemma rTensor_anticomm {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f a : Module.End R M) (c : R)
    (h : ∀ u, f (a u) + a (f u) = c • u) (w : M ⊗[R] N) :
    f.rTensor N (a.rTensor N w) + a.rTensor N (f.rTensor N w) = c • w := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, add_zero, smul_zero]
  | tmul u v =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, ← TensorProduct.add_tmul, h, TensorProduct.smul_tmul']
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, h₁, h₂, smul_add]

lemma lineD_annihilation {n : ℤ} (y : lineGrading K n) (w : LineForms K ⊗[K] CharLine K) :
    lineD K ((annihilation K (fun n => lineGrading K n) 1 n y).rTensor (CharLine K) w) +
      (annihilation K (fun n => lineGrading K n) 1 n y).rTensor (CharLine K) (lineD K w) =
        semiInfiniteDiagonal (lineGrading K) 1 (CharLine K) 0 y w := by
  rw [diagonal_line]
  by_cases hn : n = 0
  · subst hn
    exact rTensor_anticomm _ _ _ (wedgeCoordinate_annihilation K y) w
  · rw [lineGrading_eq_zero hn y, annihilation_zero, LinearMap.rTensor_zero,
      LinearMap.zero_apply, map_zero, LinearMap.zero_apply, add_zero, ZeroMemClass.coe_zero]
    exact (zero_smul K w).symm

lemma lineD_charge (c : ℤ) :
    (semiInfiniteComplexCharge (lineGrading K) 1 (CharLine K) c).map (lineD K) ≤
      semiInfiniteComplexCharge (lineGrading K) 1 (CharLine K) (c + 1) := by
  rintro _ ⟨w, ⟨t, rfl⟩, rfl⟩
  refine ⟨((LinearMap.codRestrict _ (wedgeCoordinate K ∘ₗ
    (charge K (fun n => lineGrading K n) 1 c).subtype)
      fun u => wedgeCoordinate_mem_charge K u.2)).rTensor (CharLine K) t, ?_⟩
  rw [← LinearMap.rTensor_comp_apply, LinearMap.subtype_comp_codRestrict,
    LinearMap.rTensor_comp_apply]

set_option maxHeartbeats 1000000 in
/-- The Chevalley–Eilenberg complex of the one-dimensional abelian Lie algebra (degree `0`,
cut `1`) with coefficients in the character `K₁`, as a semi-infinite complex:
`spin = 0`, `d = i*(φ₀) ⊗ 1`. When `g` sits in one degree, semi-infinite cohomology is Lie
algebra cohomology (Frenkel–Gaitsgory §18.1). -/
def lineComplex : SemiInfiniteComplex (lineGrading K) 1 (CharLine K) where
  spin := 0
  spin_annihilation {m n} x y := by
    have : GradedLieAlgebra.adRestrict (lineGrading K) x _ y = 0 :=
      Subtype.ext (lie_eq_zero K _ _)
    rw [this, annihilation_zero (fun n => lineGrading K n) 1 (m + n), LinearMap.zero_apply,
      zero_mul, mul_zero, sub_zero]
  spin_creation {m n} x φ := by
    have : -(φ ∘ₗ GradedLieAlgebra.adRestrict (lineGrading K) x _) = 0 :=
      LinearMap.ext fun v => by
        have : GradedLieAlgebra.adRestrict (lineGrading K) x _ v = 0 :=
          Subtype.ext (lie_eq_zero K _ _)
        rw [LinearMap.neg_apply, LinearMap.comp_apply, this, map_zero, neg_zero,
          LinearMap.zero_apply]
    rw [this, creation_zero (fun n => lineGrading K n) 1 n, LinearMap.zero_apply, zero_mul,
      mul_zero, sub_zero]
  diagonal_lie x y w := by
    rw [diagonal_line K y w, diagonal_line K x w, diagonal_line K x (y.val • w),
      diagonal_line K y (x.val • w), diagonal_line K ⁅x, y⁆ w, lie_eq_zero, smul_smul, smul_smul,
      mul_comm, sub_self]
    exact (zero_smul K w).symm
  d := lineD K
  d_d := lineD_lineD K
  d_annihilation := lineD_annihilation K
  d_charge := lineD_charge K

/-- The differential of `lineComplex` is nonzero: it sends `1 ⊗ 1` to `φ₀ ⊗ 1 ≠ 0`. -/
theorem lineComplex_d_ne_zero : (lineComplex K).d ≠ 0 := by
  intro h
  let one : CharLine K := (1 : K)
  let e : CharLine K →ₗ[K] K := (LinearEquiv.refl K K : CharLine K ≃ₗ[K] K).toLinearMap
  have h1 := congrArg ((TensorProduct.rid K (LineForms K)).toLinearMap ∘ₗ e.lTensor _)
    (LinearMap.congr_fun h ((1 : LineForms K) ⊗ₜ[K] one))
  simp only [LinearMap.zero_apply, map_zero] at h1
  change (TensorProduct.rid K (LineForms K)) ((wedgeCoordinate K 1) ⊗ₜ[K] (1 : K)) = 0 at h1
  rw [TensorProduct.rid_tmul, one_smul, wedgeCoordinate_apply, mul_one,
    ExteriorAlgebra.ι_eq_zero_iff] at h1
  have h2 := congrArg (fun p => DirectSum.component K {n : ℤ // n < 1}
    (fun m => Module.Dual K (lineGrading K m)) ⟨0, by norm_num⟩ p.1
      ⟨(1 : K), mem_lineGrading_zero K _⟩) h1
  simp only [DirectSum.lof_eq_of, Prod.fst_zero, map_zero,
    LinearMap.zero_apply] at h2
  exact one_ne_zero (α := K) h2

/-- The semi-infinite complex of the line over `ℚ` with coefficients in the character `ℚ₁`:
the Chevalley–Eilenberg complex `Λ(g₀^*) ⊗ ℚ₁` of the one-dimensional abelian Lie algebra in
degree `0`, cut at `1`, with `d = i*(φ₀) ⊗ 1 ≠ 0`. When `g` sits in one degree, semi-infinite
cohomology is Lie algebra cohomology (Frenkel–Gaitsgory §18.1). -/
def ratLineCE : SemiInfiniteComplex (lineGrading ℚ) 1 (CharLine ℚ) := lineComplex ℚ

/-- The differential of `ratLineCE` is nonzero. -/
theorem ratLineCE_d_ne_zero : ratLineCE.d ≠ 0 := lineComplex_d_ne_zero ℚ

end QT.Witnesses.Algebra.Vertex.Moonshine
