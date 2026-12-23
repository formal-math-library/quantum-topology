import Canon.NumberTheory.Automorphic.LGroup.Parameter.Basic
import Canon.NumberTheory.Automorphic.LGroup.Parameter.Basic.Sanity
import Mathlib.Algebra.Polynomial.SpecificDegree

noncomputable section

open HopfAlgebra TensorProduct

namespace RT.Witnesses.NumberTheory.Automorphic.LGroup.Parameter.Basic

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

/-- The point of `GL₂(k)` with matrix `v`. -/
def mat (v : Fin 2 → Fin 2 → k) (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0)) :
    Points k (GL2 k) k :=
  Points.ofAlgHom k (GL2 k) (liftGL2 v hv)

@[simp] lemma mat_val (v : Fin 2 → Fin 2 → k) (hv : IsUnit (v 0 0 * v 1 1 - v 0 1 * v 1 0))
    (i j : Fin 2) : (mat v hv).val.ofConv (x i j) = v i j :=
  liftGL2_x v hv i j

/-- Induction principle for `k[GL₂]`: a predicate closed under `+` and `*`, holding on scalars,
on the coordinates and on `det⁻¹`, holds everywhere. -/
lemma induction {P : GL2 k → Prop} (hc : ∀ c : k, P (algebraMap k _ c))
    (hx : ∀ i j, P (x i j)) (hd : P dinv) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) (z : GL2 k) : P z := by
  have hpoly : ∀ p : MvPolynomial (Fin 2 × Fin 2) k, P (algebraMap _ (GL2 k) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact hc a
    | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
    | mul_X p ij hp => rw [map_mul]; exact hmul _ _ hp (hx ij.1 ij.2)
  have hpow : ∀ n : ℕ, P (dinv ^ n) := by
    intro n
    induction n with
    | zero => simpa using hc 1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hd
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (det k) z
  have hz : z = algebraMap _ (GL2 k) a * dinv ^ n := by
    rw [← h, algebraMap_det, mul_assoc, ← mul_pow, det_mul_dinv, one_pow, mul_one]
  rw [hz]
  exact hmul _ _ (hpoly a) (hpow n)

end GL2

section Translation

variable {E : Type} [Field E] {Hv : Type} [CommRing Hv] [HopfAlgebra E Hv]

/-- The right translation `ρ_g`, as an `E`-algebra endomorphism of `E[Ǧ]`. -/
def rightTranslationAlgHom (g : Points E Hv E) : Hv →ₐ[E] Hv :=
  (Algebra.TensorProduct.rid E E Hv).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id E Hv) (g : WithConv (Hv →ₐ[E] E)).ofConv).comp
      (Bialgebra.comulAlgHom E Hv))

lemma rightTranslationAlgHom_apply (g : Points E Hv E) (f : Hv) :
    rightTranslationAlgHom g f = LanglandsDual.rightTranslation g f := rfl

end Translation

section Criteria

/-- An endomorphism whose eigenvectors span is semisimple. -/
theorem isSemisimple_of_iSup_eigenspace_eq_top {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {f : Module.End K M} (h : ⨆ μ, f.eigenspace μ = ⊤) : f.IsSemisimple := by
  have hinv : ∀ μ, f.eigenspace μ ∈ f.invtSubmodule := fun μ =>
    (Module.End.mem_invtSubmodule f).mpr fun v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv
      rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff, hv, map_smul, hv]
  have hres : ∀ μ, Module.End.IsSemisimple (LinearMap.restrict (p := f.eigenspace μ)
      (q := f.eigenspace μ) f (hinv μ)) := fun μ => by
    have : LinearMap.restrict (p := f.eigenspace μ) (q := f.eigenspace μ) f (hinv μ) =
        μ • LinearMap.id := by
      ext ⟨v, hv⟩
      exact Module.End.mem_eigenspace_iff.mp hv
    rw [this]
    exact Module.End.IsSemisimple_smul μ Module.End.isSemisimple_id
  unfold Module.End.IsSemisimple
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun μ => Module.AEval.mapSubmodule K M f ⟨f.eigenspace μ, hinv μ⟩)
    (fun μ => (Module.AEval.restrict_equiv_mapSubmodule f _ (hinv μ)).isSemisimpleModule_iff.mp
      (hres μ)) ?_
  rw [eq_top_iff]
  rintro m -
  have hm : (Module.AEval.of K M f).symm m ∈ ⨆ μ, f.eigenspace μ := h ▸ Submodule.mem_top
  rw [← (Module.AEval.of K M f).apply_symm_apply m]
  refine Submodule.iSup_induction (fun μ => f.eigenspace μ)
    (motive := fun v => Module.AEval.of K M f v ∈ _) hm (fun μ v hv => ?_) (by simp)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
  exact Submodule.mem_iSup_of_mem μ
    ((Module.AEval.mem_mapSubmodule_apply ..).mpr (by simpa using hv))

/-- For an algebra endomorphism `φ`, `D = φ - 1` satisfies `D^(m+n) (ab) = 0` once
`D^m a = 0` and `D^n b = 0`. -/
theorem pow_sub_one_mul_eq_zero {K H : Type*} [Field K] [CommRing H] [Algebra K H]
    (φ : H →ₐ[K] H) : ∀ (m n : ℕ) (a b : H), ((φ.toLinearMap - 1) ^ m) a = 0 →
      ((φ.toLinearMap - 1) ^ n) b = 0 → ((φ.toLinearMap - 1) ^ (m + n)) (a * b) = 0 := by
  set D : Module.End K H := φ.toLinearMap - 1 with hD
  have hDmul : ∀ a b, D (a * b) = D a * b + φ a * D b := fun a b => by
    simp only [hD, LinearMap.sub_apply, AlgHom.toLinearMap_apply, Module.End.one_apply, map_mul]
    ring
  have hcomm : ∀ k a, (D ^ k) (φ a) = φ ((D ^ k) a) := fun k a => by
    have : Commute (D ^ k) φ.toLinearMap := by
      refine Commute.pow_left ?_ k
      simp only [hD]
      exact (Commute.refl _).sub_left (Commute.one_left _)
    exact congrArg (· a) this.eq
  intro m
  induction m with
  | zero => intro n a b ha _; simp_all
  | succ m ihm =>
    intro n
    induction n with
    | zero => intro a b _ hb; simp_all
    | succ n ihn =>
      intro a b ha hb
      rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by omega, pow_succ, Module.End.mul_apply,
        hDmul, map_add]
      have h1 := ihm (n + 1) (D a) b (by rwa [← Module.End.mul_apply, ← pow_succ]) hb
      have h2 := ihn (φ a) (D b) (by rw [hcomm, ha, map_zero])
        (by rwa [← Module.End.mul_apply, ← pow_succ])
      rw [show m + (n + 1) = m + n + 1 by omega] at h1
      rw [show m + 1 + n = m + n + 1 by omega] at h2
      rw [h1, h2, add_zero]

/-- For an algebra endomorphism, products of eigenvectors are eigenvectors. -/
theorem mul_mem_iSup_eigenspace {K H : Type*} [Field K] [CommRing H] [Algebra K H]
    (φ : H →ₐ[K] H) {a b : H} (ha : a ∈ ⨆ μ, Module.End.eigenspace φ.toLinearMap μ)
    (hb : b ∈ ⨆ μ, Module.End.eigenspace φ.toLinearMap μ) :
    a * b ∈ ⨆ μ, Module.End.eigenspace φ.toLinearMap μ := by
  refine Submodule.iSup_induction (fun μ => Module.End.eigenspace φ.toLinearMap μ)
    (motive := fun a => a * b ∈ _) ha (fun μ a ha => ?_) (by simp)
    (fun a a' h h' => by rw [add_mul]; exact add_mem h h')
  refine Submodule.iSup_induction (fun μ => Module.End.eigenspace φ.toLinearMap μ)
    (motive := fun b => a * b ∈ _) hb (fun ν b hb => ?_) (by simp)
    (fun b b' h h' => by rw [mul_add]; exact add_mem h h')
  refine Submodule.mem_iSup_of_mem (μ * ν) (Module.End.mem_eigenspace_iff.mpr ?_)
  rw [Module.End.mem_eigenspace_iff] at ha hb
  simp only [AlgHom.toLinearMap_apply] at ha hb ⊢
  rw [map_mul, ha, hb, smul_mul_smul_comm]

end Criteria

section GL2Translation

variable {E : Type} [Field E]

lemma rightTranslationAlgHom_x (g : Points E (GL2 E) E) (i j : Fin 2) :
    rightTranslationAlgHom g (x i j) =
      ∑ l, (g : WithConv (GL2 E →ₐ[E] E)).ofConv (x l j) • x i l := by
  rw [rightTranslationAlgHom, AlgHom.comp_apply, AlgHom.comp_apply, comul_x]
  simp

lemma rightTranslationAlgHom_algebraMap (g : Points E (GL2 E) E) (c : E) :
    rightTranslationAlgHom g (algebraMap E _ c) = algebraMap E _ c :=
  (rightTranslationAlgHom g).commutes c

end GL2Translation

section Steinberg

/-- `γ = diag(2, 1) ∈ GL₂(ℚ)`, the Frobenius image (`q = 2`). -/
def stGamma : Points ℚ (GL2 ℚ) ℚ := mat ![![2, 0], ![0, 1]] (by norm_num)

/-- `N = [[1, 1], [0, 1]] ∈ GL₂(ℚ)`, the monodromy image. -/
def stN : Points ℚ (GL2 ℚ) ℚ := mat ![![1, 1], ![0, 1]] (by norm_num)

lemma stGamma_conj : stGamma * stN * stGamma⁻¹ = stN ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul]
  refine point_ext fun i j => ?_
  simp only [pow_two, mul_val, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [stGamma, stN]; norm_num

lemma rt_stGamma_x (i : Fin 2) (j : Fin 2) :
    rightTranslationAlgHom stGamma (x i j) = (if j = 0 then (2 : ℚ) else 1) • x i j := by
  rw [rightTranslationAlgHom_x]
  fin_cases j <;> simp [Fin.sum_univ_two, stGamma]

lemma rt_stGamma_dinv :
    rightTranslationAlgHom stGamma (dinv : GL2 ℚ) = (2⁻¹ : ℚ) • dinv := by
  have h := congrArg (rightTranslationAlgHom stGamma) (det_mul_dinv (k := ℚ))
  simp only [map_mul, map_sub, map_one, rt_stGamma_x] at h
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Algebra.smul_def, map_one, one_mul] at h ⊢
  have hc : algebraMap ℚ (GL2 ℚ) 2 * algebraMap ℚ (GL2 ℚ) 2⁻¹ = 1 := by
    rw [← map_mul]; norm_num
  linear_combination (-(rightTranslationAlgHom stGamma dinv)) * det_mul_dinv (k := ℚ) +
    (algebraMap ℚ (GL2 ℚ) 2⁻¹ * dinv) * h -
    (rightTranslationAlgHom stGamma dinv * (x 0 0 * x 1 1 - x 0 1 * x 1 0) * dinv) * hc

lemma isSemisimplePoint_stGamma : LanglandsDual.IsSemisimplePoint stGamma := by
  set φ := rightTranslationAlgHom stGamma
  have hφ : LanglandsDual.rightTranslation stGamma = φ.toLinearMap := LinearMap.ext fun _ => rfl
  rw [LanglandsDual.IsSemisimplePoint, hφ]
  refine isSemisimple_of_iSup_eigenspace_eq_top (eq_top_iff.mpr fun z _ => ?_)
  have hev : ∀ (μ : ℚ) (f : GL2 ℚ), φ f = μ • f →
      f ∈ ⨆ μ, Module.End.eigenspace φ.toLinearMap μ := fun μ f hf =>
    Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.mpr hf)
  refine induction (fun c => hev 1 _ ?_) (fun i j => hev _ _ (rt_stGamma_x i j))
    (hev _ _ rt_stGamma_dinv) (fun a b ha hb => add_mem ha hb)
    (fun a b ha hb => mul_mem_iSup_eigenspace φ ha hb) z
  rw [one_smul]; exact rightTranslationAlgHom_algebraMap _ c

lemma rt_stN_x (i : Fin 2) :
    rightTranslationAlgHom stN (x i 0) = x i 0 ∧
      rightTranslationAlgHom stN (x i 1) = x i 0 + x i 1 := by
  simp [rightTranslationAlgHom_x, Fin.sum_univ_two, stN]

lemma rt_stN_dinv : rightTranslationAlgHom stN (dinv : GL2 ℚ) = dinv := by
  have h := congrArg (rightTranslationAlgHom stN) (det_mul_dinv (k := ℚ))
  simp only [map_mul, map_sub, map_one, (rt_stN_x _).1, (rt_stN_x _).2] at h
  linear_combination (-(rightTranslationAlgHom stN dinv)) * det_mul_dinv (k := ℚ) + dinv * h

lemma isUnipotentPoint_stN : LanglandsDual.IsUnipotentPoint stN := by
  set φ := rightTranslationAlgHom stN
  have hφ : LanglandsDual.rightTranslation stN = φ.toLinearMap := LinearMap.ext fun _ => rfl
  rw [LanglandsDual.IsUnipotentPoint, hφ, eq_top_iff]
  intro z _
  rw [Module.End.mem_maxGenEigenspace, one_smul]
  have h1 : ∀ f : GL2 ℚ, φ f = f →
      ∃ k, (((φ.toLinearMap - 1 : Module.End ℚ (GL2 ℚ))) ^ k) f = 0 := fun f hf =>
    ⟨1, by simp [hf]⟩
  refine induction (P := fun f => ∃ k, (((φ.toLinearMap - 1 : Module.End ℚ (GL2 ℚ))) ^ k) f = 0)
    (fun c => h1 _ (rightTranslationAlgHom_algebraMap _ c)) (fun i j => ?_)
    (h1 _ rt_stN_dinv) (fun a b ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k + l, ?_⟩)
    (fun a b ⟨k, hk⟩ ⟨l, hl⟩ => ⟨k + l, pow_sub_one_mul_eq_zero φ k l a b hk hl⟩) z
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact h1 _ (rt_stN_x i).1
    · refine ⟨2, ?_⟩
      simp only [pow_two, Module.End.mul_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
        Module.End.one_apply]
      rw [show φ (x i 1) = x i 0 + x i 1 from (rt_stN_x i).2, add_sub_cancel_right,
        show φ (x i 0) = x i 0 from (rt_stN_x i).1, sub_self]
  · have ha' : (((φ.toLinearMap - 1 : Module.End ℚ (GL2 ℚ))) ^ (k + l)) a = 0 := by
      rw [add_comm, pow_add, Module.End.mul_apply, hk, map_zero]
    have hb' : (((φ.toLinearMap - 1 : Module.End ℚ (GL2 ℚ))) ^ (k + l)) b = 0 := by
      rw [pow_add, Module.End.mul_apply, hl, map_zero]
    rw [map_add, ha', hb', add_zero]

/-- The admissible tame parameter of the Steinberg representation of `GL₂(F)`, `F` with residue
field `𝔽₂` (up to the unramified twist `|·|^{1/2}`): `γ = diag(2, 1)` (semisimple),
`N = [[1, 1], [0, 1]]` (unipotent, `≠ 1`), `γ N γ⁻¹ = N²`, in `ᴸG(ℚ) = GL₂(ℚ)`. -/
def steinbergTameParameter : LanglandsDual.AdmissibleTameParameter ℚ (GL2 ℚ) 2 where
  frob := stGamma
  monodromy := stN
  conj_eq := stGamma_conj
  isSemisimple := isSemisimplePoint_stGamma
  isUnipotent := isUnipotentPoint_stN

/-- The monodromy of `steinbergTameParameter` is not trivial. -/
theorem steinbergTameParameter_monodromy_ne_one : steinbergTameParameter.monodromy ≠ 1 := by
  intro h
  have := congrArg (fun p : Points ℚ (GL2 ℚ) ℚ => p.val.ofConv (x 0 1)) h
  have h2 : (CoalgebraStruct.counit (x 0 1 : GL2 ℚ) : ℚ) = 0 := by
    simpa using counit_x (k := ℚ) 0 1
  simp [steinbergTameParameter, stN, h2] at this

end Steinberg

section Quadratic

open scoped Pointwise

/-- The function field `F = 𝔽₂(t)` of `ℙ¹` over `𝔽₂`. -/
abbrev Ft := RatFunc (ZMod 2)

/-- An algebraic closure `F̄` of `F = 𝔽₂(t)`. -/
abbrev Fbar := AlgebraicClosure Ft

lemma two_eq_zero_Ft : (2 : Ft) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) Ft) 2]
  exact (map_eq_zero_iff _ (algebraMap (ZMod 2) Ft).injective).mpr rfl

lemma two_eq_zero_Fbar : (2 : Fbar) = 0 := by
  rw [← map_ofNat (algebraMap Ft Fbar) 2, two_eq_zero_Ft, map_zero]

lemma exists_omega : ∃ w : Fbar, w ^ 2 + w + 1 = 0 := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial Fbar).degree = 2 := by
    compute_degree!
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial Fbar)
    (by rw [hdeg]; decide)
  exact ⟨w, by simpa using hw⟩

/-- A primitive cube root of unity `ω ∈ F̄` (a root of `X² + X + 1`), generating `𝔽₄ ⊂ F̄`. -/
def omega : Fbar := exists_omega.choose

lemma omega_sq : omega ^ 2 + omega + 1 = 0 := exists_omega.choose_spec

lemma omega_add_one_ne : omega + 1 ≠ omega := by
  intro h; exact one_ne_zero (add_eq_left.mp h)

/-- The roots of `X² + X + 1` are `ω` and `ω + 1`. -/
lemma eq_omega_or (r : Fbar) (hr : r ^ 2 + r + 1 = 0) : r = omega ∨ r = omega + 1 := by
  have h : (r - omega) * (r - (omega + 1)) = 0 := by
    linear_combination hr + omega_sq - (1 + omega * r + r) * two_eq_zero_Fbar
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

lemma apply_omega (g : Fbar ≃ₐ[Ft] Fbar) : g omega = omega ∨ g omega = omega + 1 :=
  eq_omega_or _ (by rw [← map_pow, ← map_add, ← map_one g, ← map_add, omega_sq, map_zero])

open Classical in
/-- The quadratic character `η : Gal(F̄/F) → {±1}`, `η(g) = 1` iff `g` fixes `ω`: the character
of the constant field extension `𝔽₄(t) / 𝔽₂(t)`. -/
def eta (g : Fbar ≃ₐ[Ft] Fbar) : ℚ := if g omega = omega then 1 else -1

lemma eta_mul (g h : Fbar ≃ₐ[Ft] Fbar) : eta (g * h) = eta g * eta h := by
  have hgh : (g * h) omega = g (h omega) := rfl
  rcases apply_omega h with hh | hh <;> rcases apply_omega g with hg | hg
  · simp [eta, hgh, hh, hg]
  · simp [eta, hgh, hh, hg]
  · simp [eta, hgh, hh, hg, map_add]
  · have : g (h omega) = omega := by
      rw [hh, map_add, hg, map_one, add_assoc, one_add_one_eq_two, two_eq_zero_Fbar, add_zero]
    simp only [eta, hgh, this, if_true]
    rw [if_neg (by rw [hg]; exact omega_add_one_ne), if_neg (by rw [hh]; exact omega_add_one_ne)]
    norm_num

lemma eta_ne_zero (g : Fbar ≃ₐ[Ft] Fbar) : eta g ≠ 0 := by
  unfold eta; split_ifs <;> norm_num

/-- `diag(a, 1) ∈ GL₂(ℚ)`. -/
def diag1 (a : ℚ) (ha : a ≠ 0) : Points ℚ (GL2 ℚ) ℚ := mat ![![a, 0], ![0, 1]] (by simpa using ha)

lemma one_val (i j : Fin 2) :
    (1 : Points ℚ (GL2 ℚ) ℚ).val.ofConv (x i j) = if i = j then 1 else 0 := by
  have h : (CoalgebraStruct.counit (x i j : GL2 ℚ) : ℚ) = if i = j then 1 else 0 := by
    simpa using counit_x (k := ℚ) i j
  simpa using h

lemma diag1_one : diag1 1 one_ne_zero = 1 :=
  point_ext fun i j => by rw [one_val]; fin_cases i <;> fin_cases j <;> simp [diag1]

/-- The L-parameter `σ_η = η ⊕ 1 : Gal(F̄/F) → GL₂(ℚ)`, `g ↦ diag(η(g), 1)`. -/
def sigmaEta : (Fbar ≃ₐ[Ft] Fbar) →* Points ℚ (GL2 ℚ) ℚ :=
  MonoidHom.mk' (fun g => diag1 (eta g) (eta_ne_zero g)) fun g h =>
    point_ext fun i j => by
      simp only [mul_val, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [diag1, eta_mul]

lemma sigmaEta_of_fix {g : Fbar ≃ₐ[Ft] Fbar} (hg : g omega = omega) : sigmaEta g = 1 := by
  have : eta g = 1 := by simp [eta, hg]
  simp only [sigmaEta, MonoidHom.mk'_apply]
  convert diag1_one

lemma omega_isIntegral : IsIntegral Ft omega :=
  ⟨Polynomial.X ^ 2 + Polynomial.X + 1, by monicity!, by simpa using omega_sq⟩

lemma continuous_sigmaEta :
    @Continuous _ _ _ (LanglandsDual.pointsTopology ℚ (GL2 ℚ)) sigmaEta := by
  let _ := LanglandsDual.pointsTopology ℚ (GL2 ℚ)
  let K : IntermediateField Ft Fbar := IntermediateField.adjoin Ft {omega}
  have : FiniteDimensional Ft K := IntermediateField.adjoin.finiteDimensional omega_isIntegral
  have hU := K.fixingSubgroup_isOpen
  refine continuous_def.mpr fun S _ => isOpen_iff_forall_mem_open.mpr fun g hg =>
    ⟨g • (K.fixingSubgroup : Set (Fbar ≃ₐ[Ft] Fbar)), ?_, hU.smul g, ⟨1, one_mem _, mul_one g⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu' : u omega = omega :=
    (IntermediateField.mem_fixingSubgroup_iff K u).mp hu omega
      (IntermediateField.mem_adjoin_simple_self Ft omega)
  change sigmaEta (g * u) ∈ S
  rwa [map_mul, sigmaEta_of_fix hu', mul_one]

/-- `ω` lies in every valuation subring of `F̄` (it is integral over `𝔽₂`). -/
lemma omega_mem (B : ValuationSubring Fbar) : omega ∈ B := by
  rcases B.mem_or_inv_mem omega with h | h
  · exact h
  · have hne : omega ≠ 0 := by
      intro h0; have := omega_sq; rw [h0] at this; simp at this
    have : omega = -1 - omega⁻¹ := by
      field_simp
      linear_combination omega_sq
    rw [this]
    exact sub_mem (neg_mem (one_mem B)) h

open Classical in
/-- On the residue field `k(B)`, an element of the decomposition group sends `ω̄` to `ω̄` if it
fixes `ω`, and to `ω̄ + 1` otherwise. -/
lemma smul_residue_omega (B : ValuationSubring Fbar) (g : B.decompositionSubgroup Ft) :
    g • IsLocalRing.residue B ⟨omega, omega_mem B⟩ =
      if (g : Fbar ≃ₐ[Ft] Fbar) omega = omega then IsLocalRing.residue B ⟨omega, omega_mem B⟩
      else IsLocalRing.residue B ⟨omega, omega_mem B⟩ + 1 := by
  rw [← IsLocalRing.ResidueField.residue_smul]
  rcases apply_omega g with h | h
  · rw [if_pos h]; congr 1; exact Subtype.ext h
  · rw [if_neg (by rw [h]; exact omega_add_one_ne), ← map_one (IsLocalRing.residue B),
      ← map_add]
    congr 1; exact Subtype.ext h

lemma residue_omega_add_one_ne (B : ValuationSubring Fbar) :
    IsLocalRing.residue B ⟨omega, omega_mem B⟩ + 1 ≠ IsLocalRing.residue B ⟨omega, omega_mem B⟩ :=
  fun h => one_ne_zero (add_eq_left.mp h)

lemma isUnramifiedAt_sigmaEta (v : ValuationSubring Ft) :
    LanglandsDual.IsUnramifiedAt sigmaEta v := by
  intro B _ g hg
  have h1 : g • IsLocalRing.residue B ⟨omega, omega_mem B⟩ =
      IsLocalRing.residue B ⟨omega, omega_mem B⟩ := by
    have := congrArg (fun φ => φ (IsLocalRing.residue B ⟨omega, omega_mem B⟩))
      ((MonoidHom.mem_ker).mp hg)
    exact this
  rw [smul_residue_omega] at h1
  split_ifs at h1 with hfix
  · exact sigmaEta_of_fix hfix
  · exact absurd h1 (residue_omega_add_one_ne B)

/-- The L-parameter `σ_η = η ⊕ 1 : Gal(F̄/F) → GL₂(ℚ)` of `F = 𝔽₂(t)`, `η` the quadratic
character of the constant field extension `𝔽₄(t)/𝔽₂(t)`: continuous (it factors through
`Gal(F(ω)/F)`), and unramified at every place. -/
def quadraticLParameter : LanglandsDual.LParameter ℚ (GL2 ℚ) Ft Fbar where
  toHom := sigmaEta
  continuous := continuous_sigmaEta
  finite_ramified := Set.finite_empty.subset fun v hv => hv (isUnramifiedAt_sigmaEta v)

/-- `X² + X + 1` has no root in `𝔽₂(t)`: write `r = a / b` with `a, b` coprime; then
`a² + ab + b² = 0`, and at `t = 0` the values of `a, b` are not both `0`. -/
lemma no_root_Ft (r : Ft) : r ^ 2 + r + 1 ≠ 0 := by
  intro hr
  have hq : algebraMap (Polynomial (ZMod 2)) Ft r.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective (ZMod 2))).mpr (RatFunc.denom_ne_zero r)
  rw [← RatFunc.num_div_denom r] at hr
  field_simp at hr
  have key : r.num ^ 2 + r.num * r.denom + r.denom ^ 2 = 0 := by
    apply RatFunc.algebraMap_injective (ZMod 2)
    simp only [map_add, map_mul, map_pow, map_zero]
    linear_combination hr
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom r
  have h1 := congrArg (Polynomial.eval 0) key
  have h2 := congrArg (Polynomial.eval 0) huv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_zero,
    Polynomial.eval_one] at h1 h2
  revert h1 h2
  generalize Polynomial.eval 0 r.num = a
  generalize Polynomial.eval 0 r.denom = b
  generalize Polynomial.eval 0 u = c
  generalize Polynomial.eval 0 v = d
  revert a b c d
  decide

/-- Some `g ∈ Gal(F̄/F)` moves `ω` to `ω + 1` (`X² + X + 1` is irreducible over `𝔽₂(t)`). -/
lemma exists_move_omega : ∃ g : Fbar ≃ₐ[Ft] Fbar, g omega = omega + 1 := by
  have hmon : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial Ft).Monic := by monicity!
  have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial Ft) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr => ?_
    · have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial Ft).natDegree = 2 := by
        compute_degree!
      simp [this]
    · exact no_root_Ft r (by simpa using hr)
  have h1 := minpoly.eq_of_irreducible_of_monic (x := omega) hirr (by simpa using omega_sq) hmon
  have h2 := minpoly.eq_of_irreducible_of_monic (x := omega + 1) hirr (by
      simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
      linear_combination omega_sq + (omega + 1) * two_eq_zero_Fbar) hmon
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := Ft) (E := Fbar)).mp (h2.symm.trans h1)
  exact ⟨g, hg⟩

/-- `quadraticLParameter` is not the trivial homomorphism. -/
theorem quadraticLParameter_ne_one : quadraticLParameter.toHom ≠ 1 := by
  intro h
  obtain ⟨g, hg⟩ := exists_move_omega
  have h1 := congrArg (fun σ => (σ g : Points ℚ (GL2 ℚ) ℚ).val.ofConv (x 0 0)) h
  have he : eta g = -1 := by simp [eta, hg]
  simp only [quadraticLParameter, sigmaEta, MonoidHom.mk'_apply, MonoidHom.one_apply,
    one_val] at h1
  simp [diag1, he] at h1
  norm_num at h1

/-- The degree `deg v = log₂ #k(v)` of a place `v` of `𝔽₂(t)`. -/
def placeDeg (v : ValuationSubring Ft) : ℕ := Nat.log 2 (Nat.card (IsLocalRing.ResidueField v))

lemma neg_one_pow_ne_zero (n : ℕ) : ((-1 : ℚ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)

/-- The Hecke (Satake) classes of the two unramified principal series `π = I(η, 1)` (`true`) and
`π = I(1, 1)` (`false`) of `GL₂(𝔸_F)`, `η` the unramified quadratic idele class character of
`F = 𝔽₂(t)`, `η_v(ϖ_v) = (-1)^{deg v}`: `γ_v(I(η, 1)) = diag((-1)^{deg v}, 1)`,
`γ_v(I(1, 1)) = 1`. -/
def heckeEta (b : Bool) (v : ValuationSubring Ft) : ConjClasses (Points ℚ (GL2 ℚ) ℚ) :=
  if b then ConjClasses.mk (diag1 ((-1) ^ placeDeg v) (neg_one_pow_ne_zero _))
  else ConjClasses.mk 1

lemma residue_two_eq_zero {R : Type*} [CommRing R] [IsLocalRing R] (h : (2 : R) = 0) :
    (2 : IsLocalRing.ResidueField R) = 0 := by
  rw [← map_ofNat (IsLocalRing.residue R) 2, h, map_zero]

lemma residue_omega_sq (B : ValuationSubring Fbar) :
    IsLocalRing.residue B ⟨omega, omega_mem B⟩ ^ 2 =
      IsLocalRing.residue B ⟨omega, omega_mem B⟩ + 1 := by
  have h2 := residue_two_eq_zero (R := B) (Subtype.ext two_eq_zero_Fbar)
  have h : IsLocalRing.residue B ⟨omega, omega_mem B⟩ ^ 2 +
      IsLocalRing.residue B ⟨omega, omega_mem B⟩ + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one (IsLocalRing.residue B), ← map_add]
    rw [show (⟨omega, omega_mem B⟩ : B) ^ 2 + ⟨omega, omega_mem B⟩ + 1 = 0 from
      Subtype.ext omega_sq, map_zero]
  linear_combination h - (IsLocalRing.residue B ⟨omega, omega_mem B⟩ + 1) * h2

lemma residue_omega_pow_two_pow (B : ValuationSubring Fbar) (n : ℕ) :
    IsLocalRing.residue B ⟨omega, omega_mem B⟩ ^ (2 ^ n) =
      if Even n then IsLocalRing.residue B ⟨omega, omega_mem B⟩
      else IsLocalRing.residue B ⟨omega, omega_mem B⟩ + 1 := by
  have h2 := residue_two_eq_zero (R := B) (Subtype.ext two_eq_zero_Fbar)
  have hsq := residue_omega_sq B
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih]
    by_cases hn : Even n
    · rw [if_pos hn, if_neg (Nat.not_even_iff_odd.mpr hn.add_one), hsq]
    · rw [if_neg hn, if_pos (Nat.not_even_iff_odd.mp hn).add_one]
      linear_combination hsq + (IsLocalRing.residue B ⟨omega, omega_mem B⟩ + 1) * h2

/-- At a geometric Frobenius `g` at a place `B | v`, `η(g) = (-1)^{deg v}`. -/
lemma eta_of_isGeomFrobAt (B : ValuationSubring Fbar) (g : B.decompositionSubgroup Ft)
    (hg : B.IsGeomFrobAt g) : eta g = (-1) ^ placeDeg (B.comap (algebraMap Ft Fbar)) := by
  replace hg := (LGroupParameterBasicSanity.isGeomFrobAt_iff_residue B g).mp hg
  set v := B.comap (algebraMap Ft Fbar)
  have hq : Nat.card (IsLocalRing.ResidueField v) ≠ 0 := by
    intro h0
    have := hg 0
    rw [h0, pow_zero, smul_one] at this
    exact one_ne_zero this
  have : Finite (IsLocalRing.ResidueField v) := Nat.finite_of_card_ne_zero hq
  have : Fintype (IsLocalRing.ResidueField v) := Fintype.ofFinite _
  have : CharP (IsLocalRing.ResidueField v) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero
    one_ne_zero (residue_two_eq_zero (R := v) (Subtype.ext two_eq_zero_Ft))
  obtain ⟨n, -, hn⟩ := FiniteField.card (IsLocalRing.ResidueField v) 2
  have hcard : Nat.card (IsLocalRing.ResidueField v) = 2 ^ (n : ℕ) := by
    rw [Nat.card_eq_fintype_card, hn]
  have hdeg : placeDeg v = n := by
    rw [placeDeg, hcard, Nat.log_pow (by norm_num)]
  have hfr := hg (IsLocalRing.residue B ⟨omega, omega_mem B⟩)
  rw [hcard, residue_omega_pow_two_pow] at hfr
  rw [hdeg]
  have hs := smul_residue_omega B g
  by_cases hn : Even (n : ℕ)
  · rw [if_pos hn] at hfr
    rw [hfr] at hs
    split_ifs at hs with hfix
    · simp [eta, hfix, hn.neg_one_pow]
    · exact absurd hs.symm (residue_omega_add_one_ne B)
  · rw [if_neg hn, smul_add, smul_one] at hfr
    rw [Nat.not_even_iff_odd] at hn
    split_ifs at hs with hfix
    · rw [hs] at hfr; exact absurd hfr (residue_omega_add_one_ne B)
    · simp [eta, hfix, hn.neg_one_pow]

/-- The trivial L-parameter `1 ⊕ 1 : Gal(F̄/F) → GL₂(ℚ)` of `F = 𝔽₂(t)`, the parameter of
`I(1, 1)`. -/
def trivialLParameter : LanglandsDual.LParameter ℚ (GL2 ℚ) Ft Fbar where
  toHom := 1
  continuous := by
    let _ := LanglandsDual.pointsTopology ℚ (GL2 ℚ)
    exact continuous_const
  finite_ramified := Set.finite_empty.subset fun _ hv => hv fun _ _ _ _ => rfl

lemma diag1_congr {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a = b) : diag1 a ha = diag1 b hb := by
  subst h; rfl

/-- The Langlands correspondence for `GL₂` over `F = 𝔽₂(t)` on the two unramified principal
series `I(η, 1)` and `I(1, 1)` (`η` the unramified quadratic character): `I(η, 1) ↔ η ⊕ 1`,
`I(1, 1) ↔ 1 ⊕ 1`. Compatibility holds at every place: at a geometric Frobenius over `v`,
`η ⊕ 1` takes the value `diag((-1)^{deg v}, 1)`, the Satake class of `I(η, 1)` at `v`. -/
def quadraticCorrespondence :
    LanglandsDual.LanglandsCorrespondence ℚ (GL2 ℚ) Ft Fbar heckeEta where
  Corresponds b σ := σ.toHom = if b then sigmaEta else 1
  compatible b σ hσ := Filter.Eventually.of_forall fun v => by
    rintro _ ⟨B, g, hB, hg, rfl⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, if_false] at hσ
      simp [heckeEta, hσ]
    | true =>
      simp only [if_true] at hσ
      subst hB
      simp only [heckeEta, if_true, hσ, sigmaEta, MonoidHom.mk'_apply]
      rw [diag1_congr _ _ (eta_of_isGeomFrobAt B g hg)]
  exists_corresponds b := by
    cases b with
    | false => exact ⟨trivialLParameter, rfl⟩
    | true => exact ⟨quadraticLParameter, rfl⟩

/-- `I(η, 1)` corresponds to the L-parameter `quadraticLParameter`. -/
theorem quadraticCorrespondence_eta :
    quadraticCorrespondence.Corresponds true quadraticLParameter := rfl

end Quadratic

end RT.Witnesses.NumberTheory.Automorphic.LGroup.Parameter.Basic
