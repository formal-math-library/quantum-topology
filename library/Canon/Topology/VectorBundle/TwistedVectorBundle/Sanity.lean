/-
Tests for twisted vector bundles.
-/
import Canon.Topology.VectorBundle.CliffordBundle.Sanity
import Canon.Topology.VectorBundle.GradedAlgebraBundle.Sanity
import Canon.Topology.VectorBundle.TwistedVectorBundle
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.VectorBundle.Hom
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Tests for `Bundle.TwistedVectorBundle`

* The laws: every fibre is a left module over the fibre of the bundle of algebras
  (`act_mul_apply_and_act_one_apply`), the degrees add (`gradeInvolution_act_of_homogeneous`),
  and every fibre is the direct sum of its even part and its odd part
  (`existsUnique_even_add_odd`).
* The trivial twistings: a graded vector bundle `E` is twisted by the bundle `End(E)` of the
  algebras of its endomorphisms (`exists_act_eq_apply`).
* Clifford modules: the trivial bundle with fibre `ℂ^{1|1}` and the Clifford generators
  `γ₁ = [[0, i], [i, 0]]`, `γ₂ = [[0, 1], [-1, 0]]` (`exists_cliffordPlane`); the modules
  twisted by this bundle of algebras are graded Clifford modules
  (`act_act_eq_neg_smul_and_gradeInvolution_act_eq_neg`), none of them purely even or purely odd
  (`gradeInvolution_ne_id_and_ne_neg_id`); the same bundle is a module over the bundle of the
  Clifford algebras of the trivial plane bundle (`exists_cliffordBundle_plane`).
* The trivial bundle of algebras `M × ℂ`: the twisted vector bundles are the graded vector
  bundles (`act_apply_of_trivial`, `exists_gradeInvolution_eq_of_trivial`).
* What fails: an action which jumps between two module structures (`not_exists_act_eq_ite`), a
  grading which jumps from even to odd (`not_exists_gradeInvolution_eq_ite`).
-/

namespace Bundle.TwistedVectorBundle

section General

variable {M : Type*} [TopologicalSpace M]
  {FA : Type*} [NormedAddCommGroup FA] [NormedSpace ℂ FA]
  {A : M → Type*} [∀ x, Ring (A x)] [∀ x, Algebra ℂ (A x)]
  [TopologicalSpace (TotalSpace FA A)] [∀ x, TopologicalSpace (A x)] [FiberBundle FA A]
  [VectorBundle ℂ FA A] {G : GradedAlgebraBundle FA A}
  {FE : Type*} [NormedAddCommGroup FE] [NormedSpace ℂ FE]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace FE E)] [∀ x, TopologicalSpace (E x)] [FiberBundle FE E]
  [VectorBundle ℂ FE E] (T : TwistedVectorBundle FA A G FE E)

/-- Every fibre of a twisted vector bundle is a left module over the fibre of the bundle of
algebras: `(a b) · e = a · (b · e)` and `1 · e = e`. -/
theorem act_mul_apply_and_act_one_apply (x : M) (a b : A x) (e : E x) :
    T.act x (a * b) e = T.act x a (T.act x b e) ∧ T.act x 1 e = e := by
  refine ⟨?_, ?_⟩
  · rw [map_mul]
    rfl
  · rw [map_one]
    rfl

/-- The degrees add: a homogeneous element `a` of the algebra `A x`, of degree `s = ±1` for the
grade involution, sends a homogeneous vector `e` of degree `t` to a vector of degree `s t`.  So
the even elements preserve the even part and the odd part of `E x`, and the odd elements
exchange them. -/
theorem gradeInvolution_act_of_homogeneous (x : M) (a : A x) (e : E x) (s t : ℤˣ)
    (ha : G.gradeInvolution x a = s • a) (he : T.gradeInvolution x e = t • e) :
    T.gradeInvolution x (T.act x a e) = (s * t) • T.act x a e := by
  rw [← T.act_gradeInvolution, ha, he, mul_smul]
  simp only [Units.smul_def, map_zsmul, LinearMap.smul_apply]
  exact smul_comm _ _ _

/-- Every fibre is the direct sum of its even part and its odd part: every vector is in a
unique way the sum of a vector fixed by the grade involution and a vector sent to its
negative. -/
theorem existsUnique_even_add_odd (x : M) (e : E x) :
    ∃! p : E x × E x, T.gradeInvolution x p.1 = p.1 ∧ T.gradeInvolution x p.2 = -p.2 ∧
      e = p.1 + p.2 := by
  set P := T.gradeInvolution x with hP
  have hPP : ∀ v, P (P v) = v := T.gradeInvolution_gradeInvolution x
  refine ⟨((1 / 2 : ℂ) • (e + P e), (1 / 2 : ℂ) • (e - P e)), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [map_smul, map_add, hPP, add_comm]
  · simp only [map_smul, map_sub, hPP, ← smul_neg, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ e, smul_smul]
    norm_num
  · rintro ⟨u, v⟩ ⟨hu, hv, rfl⟩
    simp only at hu hv
    simp only [map_add, hu, hv, Prod.mk.injEq]
    constructor
    · rw [show u + v + (u + -v) = (2 : ℂ) • u by rw [two_smul]; abel, smul_smul]
      norm_num
    · rw [show u + v - (u + -v) = (2 : ℂ) • v by rw [two_smul]; abel, smul_smul]
      norm_num

end General

/-! ### The bundle of the algebras of endomorphisms -/

section Endomorphisms

section Fibre

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℂ W]

/-- The grading of the algebra of endomorphisms of a graded space: conjugation by the grade
involution `P₀`. -/
private def conjAlgEquiv (P₀ : W →L[ℂ] W) (h : P₀ * P₀ = 1) : (W →L[ℂ] W) ≃ₐ[ℂ] (W →L[ℂ] W) where
  toFun a := P₀ * a * P₀
  invFun a := P₀ * a * P₀
  left_inv a := by
    simp only [mul_assoc, h, mul_one]
    rw [← mul_assoc, h, one_mul]
  right_inv a := by
    simp only [mul_assoc, h, mul_one]
    rw [← mul_assoc, h, one_mul]
  map_mul' a b := by
    simp only [mul_assoc]
    rw [← mul_assoc P₀ P₀, h, one_mul]
  map_add' a b := by simp only [mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, h]

/-- The action of the continuous endomorphisms of `W` on `W`. -/
private def applyAlgHom : (W →L[ℂ] W) →ₐ[ℂ] Module.End ℂ W where
  toFun a := a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end Fibre

variable {M : Type*} [TopologicalSpace M]
  {FE : Type*} [NormedAddCommGroup FE] [NormedSpace ℂ FE]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace FE E)] [∀ x, TopologicalSpace (E x)] [FiberBundle FE E]
  [VectorBundle ℂ FE E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]
  [FiniteDimensional ℂ FE]

/-- **The bundle of algebras `End(E)` acts on `E`.**  Let `E` be a graded vector bundle: a
vector bundle with a continuous family `P` of linear involutions of its fibres.  The bundle
`End(E)` of the algebras of endomorphisms of the fibres, Mathlib's bundle of continuous linear
maps from `E` to `E`, is a bundle of graded algebras, graded by the conjugation by `P`, and `E`
is a vector bundle twisted by `End(E)`: an endomorphism acts on a vector by evaluation.  These
are the trivial twistings. -/
theorem exists_act_eq_apply (P : ∀ x, E x →L[ℂ] E x) (hP : ∀ x, P x * P x = 1)
    (hPc : Continuous fun p : TotalSpace FE E => (⟨p.proj, P p.proj p.snd⟩ : TotalSpace FE E)) :
    ∃ (G : GradedAlgebraBundle (FE →L[ℂ] FE) (fun x => E x →L[ℂ] E x))
      (T : TwistedVectorBundle (FE →L[ℂ] FE) (fun x => E x →L[ℂ] E x) G FE E),
      (∀ x a, G.gradeInvolution x a = P x * a * P x) ∧ (∀ x a (e : E x), T.act x a e = a e) ∧
        ∀ x (e : E x), T.gradeInvolution x e = P x e := by
  obtain ⟨G, hG⟩ := GradedAlgebraBundle.exists_end P hP hPc
  refine ⟨G,
    { gradeInvolution := fun x => (P x : E x →ₗ[ℂ] E x)
      gradeInvolution_gradeInvolution := fun x e => by
        change (P x * P x) e = e
        rw [hP]
        rfl
      continuous_gradeInvolution := hPc
      act := fun x => applyAlgHom
      act_gradeInvolution := fun x a e => by
        rw [hG]
        change (P x * a * P x * P x) e = (P x * a) e
        rw [mul_assoc, hP, mul_one]
      continuous_act := ?_ }, hG, fun x a e => rfl, fun x e => rfl⟩
  have hd :=
    (FiberBundle.Prod.isInducing_diag (FE →L[ℂ] FE) (fun x => E x →L[ℂ] E x) FE E).continuous
  exact Continuous.clm_bundle_apply (F₁ := FE) (F₂ := FE) (E₁ := E) (E₂ := E)
    (b := fun p : TotalSpace ((FE →L[ℂ] FE) × FE) ((fun x => E x →L[ℂ] E x) ×ᵇ E) => p.proj)
    (ϕ := fun p => p.snd.1) (v := fun p => p.snd.2) (continuous_fst.comp hd)
    (continuous_snd.comp hd)

end Endomorphisms

/-! ### Trivial bundles -/

section Trivial

section Continuity

variable {M : Type*} [TopologicalSpace M] {FE : Type*} [TopologicalSpace FE]

/-- On a trivial bundle a fibrewise map `E → E` is continuous exactly when it is continuous as a
map of two variables. -/
private lemma continuous_trivial_iff (f : M → FE → FE) :
    (Continuous fun p : TotalSpace FE (Trivial M FE) =>
      (⟨p.proj, f p.proj p.snd⟩ : TotalSpace FE (Trivial M FE))) ↔
      Continuous fun p : M × FE => f p.1 p.2 := by
  constructor
  · intro h
    have h' : Continuous fun p : M × FE => ((p.1, f p.1 p.2) : M × FE) :=
      (Bundle.Trivial.isInducing_toProd M FE).continuous.comp
        (h.comp (Bundle.Trivial.homeomorphProd M FE).symm.continuous)
    exact continuous_snd.comp h'
  · intro h
    rw [(Bundle.Trivial.isInducing_toProd M FE).continuous_iff]
    exact (continuous_fst.comp (Bundle.Trivial.isInducing_toProd M FE).continuous).prodMk
      (h.comp (Bundle.Trivial.isInducing_toProd M FE).continuous)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A map into the total space of the bundle of the endomorphisms of a trivial bundle is
continuous exactly when its two components are. -/
private lemma continuous_end_trivial_iff {X : Type*} [TopologicalSpace X]
    (f : X → TotalSpace (W →L[ℂ] W) (fun _ : M => W →L[ℂ] W)) :
    Continuous f ↔ Continuous (fun x => (f x).proj) ∧ Continuous (fun x => (f x).snd) := by
  have key : ∀ (x₀ x y₀ y : M) (ϕ : W →L[ℂ] W),
      ContinuousLinearMap.inCoordinates W (Trivial M W) W (Trivial M W) x₀ x y₀ y ϕ = ϕ := by
    intro x₀ x y₀ y ϕ
    ext v
    simp [ContinuousLinearMap.inCoordinates]
  simp only [continuous_iff_continuousAt, ← forall_and]
  refine forall_congr' fun x₀ => ?_
  rw [continuousAt_hom_bundle]
  simp only [key]

/-- For a vector bundle twisted by the bundle of the algebras of endomorphisms of a trivial
bundle, the action of a fixed endomorphism on a fixed vector depends continuously on the
point. -/
private lemma continuous_act_apply {G : GradedAlgebraBundle (W →L[ℂ] W) (fun _ : M => W →L[ℂ] W)}
    (T : TwistedVectorBundle (W →L[ℂ] W) (fun _ : M => W →L[ℂ] W) G W (Trivial M W))
    (a : W →L[ℂ] W) (e : W) : Continuous fun x => (T.act x a e : W) := by
  have h1 : Continuous fun x : M => (⟨x, (a, e)⟩ :
      TotalSpace ((W →L[ℂ] W) × W) ((fun _ : M => W →L[ℂ] W) ×ᵇ Trivial M W)) := by
    rw [(FiberBundle.Prod.isInducing_diag (W →L[ℂ] W) (fun _ : M => W →L[ℂ] W) W
      (Trivial M W)).continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_end_trivial_iff]
      exact ⟨continuous_id, continuous_const⟩
    · rw [(Bundle.Trivial.isInducing_toProd M W).continuous_iff]
      exact continuous_id.prodMk continuous_const
  have h2 := (Bundle.Trivial.isInducing_toProd M W).continuous.comp (T.continuous_act.comp h1)
  exact continuous_snd.comp h2

end Continuity

section CliffordPlane

open Matrix

/-- The algebra `End(ℂ^{1|1})` of the endomorphisms of `ℂ^{1|1}`. -/
abbrev EndPlane : Type := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)

/-- The grading operator `diag(1, -1)` of `ℂ^{1|1}`. -/
noncomputable def gradeOp : EndPlane := toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1]

/-- The vector `(s, t)` of the plane in the algebra `End(ℂ^{1|1})`: the matrix `s γ₁ + t γ₂`, for
the Clifford generators `γ₁ = [[0, i], [i, 0]]` and `γ₂ = [[0, 1], [-1, 0]]`. -/
noncomputable def cliffordVec (s t : ℝ) : EndPlane :=
  toEuclideanCLM (𝕜 := ℂ) !![0, s * Complex.I + t; s * Complex.I - t, 0]

private lemma clm_mul (a b : Matrix (Fin 2) (Fin 2) ℂ) :
    toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a * toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) b =
      toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (a * b) :=
  (map_mul _ a b).symm

private lemma clm_neg (a : Matrix (Fin 2) (Fin 2) ℂ) :
    -toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a = toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (-a) :=
  (map_neg _ a).symm

private lemma clm_one :
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) 1 :=
  (map_one _).symm

/-- The matrix `diag(1, -1)` is an involution. -/
private lemma grade_mul_grade :
    toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] * toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] = 1 := by
  rw [clm_mul, clm_one]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The first Clifford generator has square `-1`. -/
private lemma gamma_mul_gamma :
    toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0] *
      toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0] = -1 := by
  rw [clm_mul, clm_one, clm_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The first Clifford generator is odd. -/
private lemma grade_mul_gamma_mul_grade :
    toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] *
        toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0] *
        toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] =
      -toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0] := by
  rw [clm_mul, clm_mul, clm_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The Clifford multiplication by the vector `(s, t)` of the plane has square
`-(s ^ 2 + t ^ 2)`. -/
private lemma cliffordMul_mul_cliffordMul (s t : ℝ) :
    toEuclideanCLM (𝕜 := ℂ) !![0, s * Complex.I + t; s * Complex.I - t, 0] *
        toEuclideanCLM (𝕜 := ℂ) !![0, s * Complex.I + t; s * Complex.I - t, 0] =
      (-((s ^ 2 + t ^ 2 : ℝ) : ℂ)) • 1 := by
  rw [clm_mul, clm_one, ← map_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

/-- The Clifford multiplication by a vector of the plane is odd. -/
private lemma grade_mul_cliffordMul_mul_grade (s t : ℝ) :
    toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] *
        toEuclideanCLM (𝕜 := ℂ) !![0, s * Complex.I + t; s * Complex.I - t, 0] *
        toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] =
      -toEuclideanCLM (𝕜 := ℂ) !![0, s * Complex.I + t; s * Complex.I - t, 0] := by
  rw [clm_mul, clm_mul, clm_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **A bundle of graded Clifford modules.**  Over any space `M` the trivial bundle
`M × ℂ^{1|1}`, graded by `diag(1, -1)`, is twisted by the bundle of the algebras
`End(ℂ^{1|1})` of its endomorphisms, the complex Clifford algebras of the trivial plane bundle,
with the Clifford generators `γ₁ = [[0, i], [i, 0]]` and `γ₂ = [[0, 1], [-1, 0]]` acting by
these matrices. -/
theorem exists_cliffordPlane (M : Type*) [TopologicalSpace M] :
    ∃ (G : GradedAlgebraBundle (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (fun _ : M => EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (T : TwistedVectorBundle (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (fun _ : M => EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) G
        (EuclideanSpace ℂ (Fin 2)) (Trivial M (EuclideanSpace ℂ (Fin 2)))),
      (∀ x a, G.gradeInvolution x a = toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] * a *
        toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1]) ∧
      (∀ x (u v : ℂ), T.act x (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0])
        !₂[u, v] = !₂[Complex.I * v, Complex.I * u]) ∧
      (∀ x (u v : ℂ), T.act x (toEuclideanCLM (𝕜 := ℂ) !![0, 1; -1, 0]) !₂[u, v] =
        !₂[v, -u]) ∧
      ∀ x (u v : ℂ), T.gradeInvolution x !₂[u, v] = !₂[u, -v] := by
  obtain ⟨G, T, hα, hact, hP⟩ := exists_act_eq_apply (E := Trivial M (EuclideanSpace ℂ (Fin 2)))
    (fun _ => toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1]) (fun _ => grade_mul_grade)
    ((continuous_trivial_iff fun _ e => toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] e).2
      (by fun_prop))
  refine ⟨G, T, hα, fun x u v => ?_, fun x u v => ?_, fun x u v => ?_⟩
  · rw [hact, toEuclideanCLM_toLp]
    congr 1
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hact, toEuclideanCLM_toLp]
    congr 1
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hP, toEuclideanCLM_toLp]
    congr 1
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

variable {M : Type*} [TopologicalSpace M]
  {FE : Type*} [NormedAddCommGroup FE] [NormedSpace ℂ FE]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace FE E)] [∀ x, TopologicalSpace (E x)] [FiberBundle FE E]
  [VectorBundle ℂ FE E]

/-- **The Clifford relation.**  Every vector bundle `E` twisted by the trivial bundle of the
algebras `End(ℂ^{1|1})`, graded by the conjugation by `diag(1, -1)`, is a bundle of graded
modules over the Clifford algebras of the plane: in every fibre the vector `(s, t)` of the
plane, the endomorphism `s γ₁ + t γ₂ = [[0, s i + t], [s i - t, 0]]`, acts by a map of square
`-(s ^ 2 + t ^ 2)` which anticommutes with the grade involution. -/
theorem act_act_eq_neg_smul_and_gradeInvolution_act_eq_neg
    {G : GradedAlgebraBundle EndPlane (fun _ : M => EndPlane)}
    (hα : ∀ x a, G.gradeInvolution x a = gradeOp * a * gradeOp)
    (T : TwistedVectorBundle EndPlane (fun _ : M => EndPlane) G FE E)
    (x : M) (s t : ℝ) (e : E x) :
    T.act x (cliffordVec s t) (T.act x (cliffordVec s t) e) = (-((s ^ 2 + t ^ 2 : ℝ) : ℂ)) • e ∧
    T.gradeInvolution x (T.act x (cliffordVec s t) e) =
      -T.act x (cliffordVec s t) (T.gradeInvolution x e) := by
  constructor
  · rw [← Module.End.mul_apply, ← map_mul, cliffordVec, cliffordMul_mul_cliffordMul, map_smul,
      map_one]
    rfl
  · rw [← T.act_gradeInvolution x _ e, hα, gradeOp, cliffordVec, grade_mul_cliffordMul_mul_grade,
      map_neg]
    rfl

/-- **No purely even or purely odd module.**  A non-zero fibre of a vector bundle twisted by the
trivial bundle of the algebras `End(ℂ^{1|1})`, graded by the conjugation by `diag(1, -1)`, has a
non-zero even part and a non-zero odd part: its grade involution is neither the identity nor
minus the identity, since the odd generator `γ₁` is invertible and exchanges the two parts. -/
theorem gradeInvolution_ne_id_and_ne_neg_id
    {G : GradedAlgebraBundle (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (fun _ : M => EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))}
    (hα : ∀ x a, G.gradeInvolution x a = toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] * a *
      toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1])
    (T : TwistedVectorBundle (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (fun _ : M => EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) G FE E)
    (x : M) [Nontrivial (E x)] :
    T.gradeInvolution x ≠ LinearMap.id ∧ T.gradeInvolution x ≠ -LinearMap.id := by
  obtain ⟨e, he⟩ := exists_ne (0 : E x)
  have h1 : T.act x (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0])
      (T.act x (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0]) e) = -e := by
    rw [← Module.End.mul_apply, ← map_mul, gamma_mul_gamma, map_neg, map_one]
    rfl
  have h4 : T.gradeInvolution x
      (T.act x (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0]) e) =
      -T.act x (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0])
        (T.gradeInvolution x e) := by
    rw [← T.act_gradeInvolution x _ e, hα, grade_mul_gamma_mul_grade, map_neg]
    rfl
  have key : T.act x (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0]) e ≠ 0 :=
    fun h0 => he (by
      rw [h0, map_zero] at h1
      exact neg_eq_zero.1 h1.symm)
  have two : ∀ v : E x, v = -v → v = 0 := fun v hv => by
    have h2 : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hv]
      exact neg_add_cancel v
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  constructor
  · intro h
    rw [h] at h4
    simp only [LinearMap.id_coe, id_eq] at h4
    exact key (two _ h4)
  · intro h
    rw [h] at h4
    simp only [LinearMap.neg_apply, LinearMap.id_coe, id_eq, map_neg, neg_neg] at h4
    exact key (two _ h4.symm)

/-- **A discontinuous action is not a twisted vector bundle.**  Over the real line let the
algebra `End(ℂ^{1|1})`, graded by the conjugation `α` by `diag(1, -1)`, act on `ℂ^{1|1}` by
evaluation over the points `x ≤ 0`, and through its grade involution `α` over the points
`x > 0`.  Every fibre is a graded module, but the odd elements act with opposite signs on the
two sides of `0`: no structure of twisted vector bundle has this action. -/
theorem not_exists_act_eq_ite
    {G : GradedAlgebraBundle (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (fun _ : ℝ => EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))}
    (hα : ∀ x a, G.gradeInvolution x a = toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1] * a *
      toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, -1]) :
    ¬∃ T : TwistedVectorBundle (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (fun _ : ℝ => EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) G
        (EuclideanSpace ℂ (Fin 2)) (Trivial ℝ (EuclideanSpace ℂ (Fin 2))),
      ∀ (x : ℝ) (a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (e : EuclideanSpace ℂ (Fin 2)), T.act x a e = if x ≤ 0 then a e else G.gradeInvolution x a e := by
  rintro ⟨T, hT⟩
  have hg : Continuous fun x : ℝ =>
      (T.act x (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0]) !₂[(1 : ℂ), 0]) 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1).comp
      (continuous_act_apply T (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0])
        !₂[(1 : ℂ), 0])
  have hval : (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0] !₂[(1 : ℂ), 0]) 1 =
      Complex.I := by
    rw [toEuclideanCLM_toLp]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : Filter.Tendsto (fun x : ℝ =>
      (T.act x (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0]) !₂[(1 : ℂ), 0]) 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Complex.I) := by
    have h := (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [hT 0, if_pos le_rfl, hval] at h
  have h1 : Filter.Tendsto (fun x : ℝ =>
      (T.act x (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0]) !₂[(1 : ℂ), 0]) 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Complex.I)) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    change -Complex.I =
      (T.act x (toEuclideanCLM (𝕜 := ℂ) !![0, Complex.I; Complex.I, 0]) !₂[(1 : ℂ), 0]) 1
    rw [hT, if_neg (not_le.2 hx), hα, grade_mul_gamma_mul_grade, _root_.neg_apply,
      PiLp.neg_apply, hval]
  have h := tendsto_nhds_unique h0 h1
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h
  simp at h2

/-! #### The bundle of Clifford algebras of a plane -/

section Clifford

/-- A vector of the plane acting on `ℂ^{1|1}`. -/
private noncomputable def spinorLinear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EndPlane where
  toFun v := cliffordVec (v 0) (v 1)
  map_add' v w := by
    rw [cliffordVec, cliffordVec, cliffordVec, ← map_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c v := by
    rw [cliffordVec, cliffordVec, RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) (E := EndPlane),
      ← map_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- A family of homomorphisms of algebras from the Clifford algebras to a fixed algebra is
continuous as soon as it is continuous on vectors. -/
theorem continuous_cliffordAlgHom {B : Type*} [TopologicalSpace B] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : B → Type*}
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [IsContinuousRiemannianBundle F V] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (φ : ∀ x, CliffordFibre V x →ₐ[ℂ] A)
    (hφ : Continuous fun p : TotalSpace F V => φ p.proj (cliffordVector p.proj p.snd)) :
    Continuous fun p : TotalSpace (CliffordModel F) (CliffordFibre V) => φ p.proj p.snd := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have hU := (exists_continuousOn_orthonormalFrames (F := F) (E := V) p₀.proj).choose_spec
  set S := cliffordFrames F V p₀.proj
  have key : ∀ a : StdClifford (Module.finrank ℝ F),
      ContinuousAt (fun x => φ x (cliffordCongr (S x).repr.symm a)) p₀.proj := by
    intro a
    induction a using CliffordAlgebra.induction with
    | algebraMap r =>
      refine (continuousAt_const (y := algebraMap ℂ A r)).congr (Filter.Eventually.of_forall fun x => ?_)
      exact ((congrArg (φ x) ((cliffordCongr (S x).repr.symm).commutes r)).trans
        ((φ x).commutes r)).symm
    | ι m =>
      induction m using TensorProduct.induction_on with
      | zero =>
        refine (continuousAt_const (y := (0 : A))).congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [map_zero]
        exact (map_zero (φ x)).symm
      | tmul z v =>
        have hv : ContinuousAt (fun x => (⟨x, (S x).repr.symm v⟩ : TotalSpace F V)) p₀.proj := by
          have h := ((continuousOn_totalSpace_sum_smul (F := F) (E := V) Finset.univ (U := _)
            (c := fun j _ => v j) (v := fun j x => S x j) (fun j _ => continuousOn_const)
            (fun j _ => hU.2.2.choose_spec j)).continuousAt (hU.1.mem_nhds hU.2.1))
          refine h.congr (Filter.Eventually.of_forall fun x => ?_)
          simp only [← (S x).sum_repr_symm]
        refine ((hφ.continuousAt.comp hv).const_smul z).congr (Filter.Eventually.of_forall fun x => ?_)
        refine ((map_smul (φ x) z _).symm).trans (congrArg (φ x) ?_)
        rw [cliffordCongr_ι]
        change z • CliffordAlgebra.ι (complexCliffordForm (V x)) (1 ⊗ₜ[ℝ] (S x).repr.symm v) =
          CliffordAlgebra.ι (complexCliffordForm (V x)) (z ⊗ₜ[ℝ] (S x).repr.symm v)
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add u w hu hw =>
        refine (hu.add hw).congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply, map_add]
        exact (map_add (φ x) _ _).symm
    | mul a b ha hb =>
      refine (ha.mul hb).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply, map_mul]
      exact (map_mul (φ x) _ _).symm
    | add a b ha hb =>
      refine (ha.add hb).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, map_add]
      exact (map_add (φ x) _ _).symm
  let bas := Pi.basisFun ℂ (Finset (Fin (Module.finrank ℝ F)))
  have hc := continuousAt_clifford_coord F V (f := id) (continuousAt_id (x := p₀))
  have hproj := (FiberBundle.continuous_proj (CliffordModel F) (CliffordFibre V)).continuousAt
    (x := p₀)
  have hsum : ContinuousAt (fun p : TotalSpace (CliffordModel F) (CliffordFibre V) => ∑ s,
      stdCliffordCoord _ (cliffordCongr (S p.proj).repr p.snd) s •
        φ p.proj (cliffordCongr (S p.proj).repr.symm ((stdCliffordCoord _).symm (bas s)))) p₀ :=
    tendsto_finsetSum _ fun s _ => ((continuous_apply s).continuousAt.comp hc).smul
      ((key ((stdCliffordCoord _).symm (bas s))).comp (f := TotalSpace.proj) hproj)
  refine hsum.congr (Filter.Eventually.of_forall fun p => ?_)
  have h := congrArg (fun c => φ p.proj (cliffordCongr (S p.proj).repr.symm
    ((stdCliffordCoord _).symm c)))
    (bas.sum_repr (stdCliffordCoord _ (cliffordCongr (S p.proj).repr p.snd)))
  simp only [map_sum, map_smul] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [bas, Pi.basisFun_repr]
    exact ((map_sum (φ p.proj) _ _).trans
      (Finset.sum_congr rfl fun s _ => map_smul (φ p.proj) _ _)).symm
  · rw [LinearEquiv.symm_apply_apply, ← cliffordCongr_symm]
    exact congrArg (φ p.proj) ((cliffordCongr (S p.proj).repr).symm_apply_apply p.snd)

/-- **A bundle of graded Clifford modules.**  The trivial bundle `M × ℂ^{1|1}` is twisted by the
bundle of the Clifford algebras of the trivial plane bundle, the vector `(s, t)` acting by
`s γ₁ + t γ₂`, and the action identifies every algebra with `End(ℂ^{1|1})`. -/
theorem exists_cliffordBundle_plane (M : Type*) [TopologicalSpace M] :
    ∃ T : TwistedVectorBundle (CliffordModel (EuclideanSpace ℝ (Fin 2)))
        (CliffordFibre (Trivial M (EuclideanSpace ℝ (Fin 2))))
        (cliffordBundle (EuclideanSpace ℝ (Fin 2)) (Trivial M (EuclideanSpace ℝ (Fin 2))))
        (EuclideanSpace ℂ (Fin 2)) (Trivial M (EuclideanSpace ℂ (Fin 2))),
      (∀ (x : M) (v : EuclideanSpace ℝ (Fin 2)) (e : EuclideanSpace ℂ (Fin 2)),
        T.act x (cliffordVector (E := Trivial M (EuclideanSpace ℝ (Fin 2))) x v) e =
          cliffordVec (v 0) (v 1) e) ∧
      (∀ (x : M) (e : EuclideanSpace ℂ (Fin 2)), T.gradeInvolution x e = gradeOp e) ∧
      ∀ x, Function.Bijective (T.act x) := by
  have hrel : ∀ v, spinorLinear v * spinorLinear v = (-(‖v‖ ^ 2 : ℝ) : ℂ) • 1 := fun v => by
    change cliffordVec (v 0) (v 1) * cliffordVec (v 0) (v 1) = _
    rw [cliffordVec, cliffordMul_mul_cliffordMul]
    congr 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hex : ∀ x : M, ∃ φ : CliffordFibre (Trivial M (EuclideanSpace ℝ (Fin 2))) x →ₐ[ℂ] EndPlane,
      ∀ v, φ (cliffordVector x v) = spinorLinear v := fun x =>
    (CliffordBundleSanity.existsUnique_algHom (E := Trivial M (EuclideanSpace ℝ (Fin 2))) (x := x)
      spinorLinear hrel).exists
  choose φ hφ using hex
  have hc : Continuous fun p : TotalSpace (CliffordModel (EuclideanSpace ℝ (Fin 2)))
      (CliffordFibre (Trivial M (EuclideanSpace ℝ (Fin 2)))) => φ p.proj p.snd := by
    refine continuous_cliffordAlgHom φ ?_
    simp only [hφ]
    exact (LinearMap.continuous_of_finiteDimensional spinorLinear).comp
      (continuous_snd.comp (Bundle.Trivial.isInducing_toProd M _).continuous)
  have hgrade : ∀ x a, φ x (CliffordAlgebra.involute
      (Q := complexCliffordForm (Trivial M (EuclideanSpace ℝ (Fin 2)) x)) a) =
      gradeOp * φ x a * gradeOp := by
    intro x a
    let c : EndPlane →ₐ[ℂ] EndPlane := (conjAlgEquiv gradeOp grade_mul_grade : _ →ₐ[ℂ] _)
    have e : (φ x).comp CliffordAlgebra.involute = c.comp (φ x) := by
      refine CliffordAlgebra.hom_ext ?_
      refine TensorProduct.AlgebraTensorModule.curry_injective
        (LinearMap.ext_ring (LinearMap.ext fun v => ?_))
      change φ x (CliffordAlgebra.involute (cliffordVector x v)) =
        gradeOp * φ x (cliffordVector x v) * gradeOp
      rw [show CliffordAlgebra.involute (cliffordVector x v) = -cliffordVector x v from
        CliffordAlgebra.involute_ι _]
      rw [show φ x (-cliffordVector x v) = -φ x (cliffordVector x v) from map_neg (φ x) _, hφ]
      exact (grade_mul_cliffordMul_mul_grade (v 0) (v 1)).symm
    exact DFunLike.congr_fun e a
  have hd := (FiberBundle.Prod.isInducing_diag (CliffordModel (EuclideanSpace ℝ (Fin 2)))
    (CliffordFibre (Trivial M (EuclideanSpace ℝ (Fin 2)))) (EuclideanSpace ℂ (Fin 2))
    (Trivial M (EuclideanSpace ℂ (Fin 2)))).continuous
  have hp := (Bundle.Trivial.isInducing_toProd M (EuclideanSpace ℂ (Fin 2))).continuous
  let T : TwistedVectorBundle (CliffordModel (EuclideanSpace ℝ (Fin 2)))
      (CliffordFibre (Trivial M (EuclideanSpace ℝ (Fin 2))))
      (cliffordBundle (EuclideanSpace ℝ (Fin 2)) (Trivial M (EuclideanSpace ℝ (Fin 2))))
      (EuclideanSpace ℂ (Fin 2)) (Trivial M (EuclideanSpace ℂ (Fin 2))) :=
    { gradeInvolution := fun _ => (gradeOp : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      gradeInvolution_gradeInvolution := fun _ e => by
        change (gradeOp * gradeOp) e = e
        rw [gradeOp, grade_mul_grade]
        rfl
      continuous_gradeInvolution :=
        (continuous_trivial_iff fun _ e => gradeOp e).2 (gradeOp.continuous.comp continuous_snd)
      act := fun x => applyAlgHom.comp (φ x)
      act_gradeInvolution := fun x a e => by
        change (φ x (CliffordAlgebra.involute
          (Q := complexCliffordForm (Trivial M (EuclideanSpace ℝ (Fin 2)) x)) a) * gradeOp) e =
          (gradeOp * φ x a) e
        refine (congrArg (fun m : EndPlane => (m * gradeOp) e) (hgrade x a)).trans ?_
        rw [mul_assoc _ gradeOp gradeOp, gradeOp, grade_mul_grade, mul_one]
      continuous_act := by
        refine (Bundle.Trivial.isInducing_toProd M (EuclideanSpace ℂ (Fin 2))).continuous_iff.2 ?_
        exact (continuous_fst.comp (hp.comp hd.snd)).prodMk
          ((hc.comp hd.fst).clm_apply (continuous_snd.comp (hp.comp hd.snd))) }
  refine ⟨T, fun x v e => ?_, fun _ _ => rfl, fun x => ?_⟩
  · change φ x (cliffordVector (E := Trivial M (EuclideanSpace ℝ (Fin 2))) x v) e = _
    rw [hφ]
    rfl
  have hfin : FiniteDimensional ℂ (CliffordFibre (Trivial M (EuclideanSpace ℝ (Fin 2))) x) :=
    (cliffordCoord (cliffordFrames (EuclideanSpace ℝ (Fin 2))
      (Trivial M (EuclideanSpace ℝ (Fin 2))) x x)).symm.finiteDimensional
  have hsurj : Function.Surjective (φ x) := by
    intro m
    obtain ⟨A, rfl⟩ : ∃ A : Matrix (Fin 2) (Fin 2) ℂ, toEuclideanCLM (𝕜 := ℂ) A = m :=
      ⟨_, (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).apply_symm_apply m⟩
    let u := cliffordVector (E := Trivial M (EuclideanSpace ℝ (Fin 2))) x !₂[(1 : ℝ), 0]
    let w := cliffordVector (E := Trivial M (EuclideanSpace ℝ (Fin 2))) x !₂[(0 : ℝ), 1]
    refine ⟨((A 0 0 + A 1 1) / 2) • 1 + ((A 0 1 + A 1 0) / (2 * Complex.I)) • u +
      ((A 0 1 - A 1 0) / 2) • w + ((A 1 1 - A 0 0) / (2 * Complex.I)) • (u * w), ?_⟩
    simp only [u, w, map_add, map_smul, map_one, map_mul, hφ]
    simp only [spinorLinear, LinearMap.coe_mk, AddHom.coe_mk, cliffordVec, ← map_mul, ← map_smul,
      ← map_one (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)), ← map_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp <;> field_simp <;> ring_nf
  have happ : Function.Bijective (applyAlgHom (W := EuclideanSpace ℂ (Fin 2))) :=
    ⟨fun a b h => ContinuousLinearMap.ext fun e => LinearMap.congr_fun h e,
      fun f => ⟨LinearMap.toContinuousLinearMap f, rfl⟩⟩
  have hdim : Module.finrank ℂ (CliffordFibre (Trivial M (EuclideanSpace ℝ (Fin 2))) x) =
      Module.finrank ℂ EndPlane := by
    rw [CliffordBundleSanity.finrank_cliffordFibre (EuclideanSpace ℝ (Fin 2))
      (Trivial M (EuclideanSpace ℝ (Fin 2))) x,
      ← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℂ)
        (E := EuclideanSpace ℂ (Fin 2)) (F' := EuclideanSpace ℂ (Fin 2))),
      Module.finrank_linearMap, finrank_euclideanSpace_fin]
    norm_num
  exact happ.comp ⟨((φ x).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj,
    hsurj⟩

end Clifford


end CliffordPlane

end Trivial

/-! ### The trivial twisting -/

section TrivialAlgebra

variable {M : Type*} [TopologicalSpace M]
  {FE : Type*} [NormedAddCommGroup FE] [NormedSpace ℂ FE]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace FE E)] [∀ x, TopologicalSpace (E x)] [FiberBundle FE E]
  [VectorBundle ℂ FE E]

/-- The multiplication of the vectors of a vector bundle by scalars is continuous. -/
private lemma continuous_smul_totalSpace :
    Continuous fun p : TotalSpace (ℂ × FE) (Trivial M ℂ ×ᵇ E) =>
      (⟨p.proj, (p.snd.1 : ℂ) • p.snd.2⟩ : TotalSpace FE E) := by
  have hd := (FiberBundle.Prod.isInducing_diag ℂ (Trivial M ℂ) FE E).continuous
  have hproj : Continuous fun p : TotalSpace (ℂ × FE) (Trivial M ℂ ×ᵇ E) => p.proj :=
    (FiberBundle.continuous_proj FE E).comp (continuous_snd.comp hd)
  have hc : Continuous fun p : TotalSpace (ℂ × FE) (Trivial M ℂ ×ᵇ E) => (p.snd.1 : ℂ) := by
    have h' : Continuous fun p : TotalSpace (ℂ × FE) (Trivial M ℂ ×ᵇ E) =>
        ((p.proj, p.snd.1) : M × ℂ) :=
      (Bundle.Trivial.isInducing_toProd M ℂ).continuous.comp (continuous_fst.comp hd)
    exact continuous_snd.comp h'
  have hv : Continuous fun p : TotalSpace (ℂ × FE) (Trivial M ℂ ×ᵇ E) =>
      (⟨p.proj, p.snd.2⟩ : TotalSpace FE E) := continuous_snd.comp hd
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hproj.continuousAt, ?_⟩
  set e := trivializationAt FE E p₀.proj with he
  have hmem : ∀ᶠ p in nhds p₀, p.proj ∈ e.baseSet :=
    hproj.continuousAt (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt FE E _))
  have h1 : ContinuousAt (fun p : TotalSpace (ℂ × FE) (Trivial M ℂ ×ᵇ E) =>
      (p.snd.1 : ℂ) • (e ⟨p.proj, p.snd.2⟩).2) p₀ := by
    have hcomp : ContinuousAt (fun p : TotalSpace (ℂ × FE) (Trivial M ℂ ×ᵇ E) =>
        e (⟨p.proj, p.snd.2⟩ : TotalSpace FE E)) p₀ :=
      ContinuousAt.comp
        (f := fun p : TotalSpace (ℂ × FE) (Trivial M ℂ ×ᵇ E) =>
          (⟨p.proj, p.snd.2⟩ : TotalSpace FE E)) (g := e)
        (e.continuousAt (FiberBundle.mem_trivializationAt_proj_source
          (x := (⟨p₀.proj, p₀.snd.2⟩ : TotalSpace FE E)))) hv.continuousAt
    exact hc.continuousAt.smul (continuous_snd.continuousAt.comp hcomp)
  refine h1.congr (hmem.mono fun p hp => ?_)
  exact ((e.linear ℂ hp).map_smul _ _).symm

/-- **The trivial twisting gives the graded vector bundles back**: a vector bundle twisted by
the trivial bundle of algebras `M × ℂ`, trivially graded, is a graded vector bundle and nothing
more, since a scalar can only act by the multiplication by itself. -/
theorem act_apply_of_trivial {G : GradedAlgebraBundle ℂ (Trivial M ℂ)}
    (T : TwistedVectorBundle ℂ (Trivial M ℂ) G FE E) (x : M) (c : ℂ)
    (e : E x) : T.act x c e = c • e := by
  have h := (T.act x).commutes c
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [h]
  rfl

/-- Conversely every grading of a vector bundle `E`, a continuous family `P` of linear
involutions of the fibres, is the grading of a structure of twisted vector bundle for the trivial
bundle of algebras `M × ℂ`. -/
theorem exists_gradeInvolution_eq_of_trivial (G : GradedAlgebraBundle ℂ (Trivial M ℂ)) (P : ∀ x, E x →ₗ[ℂ] E x)
    (hP : ∀ x (e : E x), P x (P x e) = e)
    (hPc : Continuous fun p : TotalSpace FE E => (⟨p.proj, P p.proj p.snd⟩ : TotalSpace FE E)) :
    ∃ T : TwistedVectorBundle ℂ (Trivial M ℂ) G FE E,
      T.gradeInvolution = P :=
  ⟨{ gradeInvolution := P
     gradeInvolution_gradeInvolution := hP
     continuous_gradeInvolution := hPc
     act := fun x => Algebra.ofId ℂ (Module.End ℂ (E x))
     act_gradeInvolution := fun x a e => by
       have hfix : G.gradeInvolution x a = a := (G.gradeInvolution x).commutes (a : ℂ)
       rw [hfix]
       change (algebraMap ℂ (Module.End ℂ (E x)) a) (P x e) =
         P x ((algebraMap ℂ (Module.End ℂ (E x)) a) e)
       rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
     continuous_act := by
       refine continuous_smul_totalSpace.congr fun p => ?_
       rfl }, rfl⟩

/-- **A discontinuous grading is not a twisted vector bundle.**  Over the real line let the
fibres of the trivial line bundle be even over the points `x ≤ 0` and odd over the points
`x > 0`.  Every fibre is a graded module over the trivial algebra, but the even part is not a
subbundle: no structure of twisted vector bundle has this grading. -/
theorem not_exists_gradeInvolution_eq_ite (G : GradedAlgebraBundle ℂ (Trivial ℝ ℂ)) :
    ¬∃ T : TwistedVectorBundle ℂ (Trivial ℝ ℂ) G ℂ (Trivial ℝ ℂ),
      ∀ (x : ℝ) (e : ℂ), T.gradeInvolution x e = if x ≤ 0 then e else -e := by
  rintro ⟨T, hT⟩
  have hc : Continuous fun p : ℝ × ℂ => T.gradeInvolution p.1 p.2 :=
    (continuous_trivial_iff fun x e => T.gradeInvolution x e).1 T.continuous_gradeInvolution
  have hg : Continuous fun x : ℝ => T.gradeInvolution x (1 : ℂ) :=
    hc.comp (continuous_id.prodMk continuous_const : Continuous fun x : ℝ => (x, (1 : ℂ)))
  have h0 : Filter.Tendsto (fun x : ℝ => T.gradeInvolution x (1 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℂ)) := by
    have h := (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [hT 0, if_pos le_rfl] at h
  have h1 : Filter.Tendsto (fun x : ℝ => T.gradeInvolution x (1 : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 : ℂ)) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    change (-1 : ℂ) = T.gradeInvolution x (1 : ℂ)
    rw [hT, if_neg (not_le.2 hx)]
  have h := tendsto_nhds_unique h0 h1
  norm_num at h

end TrivialAlgebra

end Bundle.TwistedVectorBundle
