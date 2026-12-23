import Canon.AlgebraicTopology.TQFT.OpenClosed.BoundaryExtension
import Canon.AlgebraicTopology.TQFT.OpenClosed.BoundaryExtension.Sanity
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic

universe u

open CategoryTheory DirectSum BoundaryExtension BoundaryExtensionSanity Matrix

namespace QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.BoundaryExtension

section Even

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A]

/-- The grading of a `k`-algebra `A` with everything even. -/
def evenGradingOf : ZMod 2 → Submodule k A := fun i => if i = 0 then ⊤ else ⊥

variable {k A}

lemma evenGradingOf_zero : evenGradingOf k A 0 = ⊤ := if_pos rfl

lemma evenGradingOf_one : evenGradingOf k A 1 = ⊥ := if_neg (by decide)

lemma mem_evenGradingOf_zero (a : A) : a ∈ evenGradingOf k A 0 := by
  rw [evenGradingOf_zero]; trivial

lemma eq_zero_of_mem_evenGradingOf {i : ZMod 2} {a : A} (ha : a ∈ evenGradingOf k A i)
    (hi : i ≠ 0) : a = 0 := by
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
  · exact (hi rfl).elim
  · rwa [evenGradingOf_one, Submodule.mem_bot] at ha

instance : SetLike.GradedMonoid (evenGradingOf k A) where
  one_mem := mem_evenGradingOf_zero 1
  mul_mem := fun i j a b ha hb => by
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · subst hi0 hj0; exact mem_evenGradingOf_zero _
      · rw [eq_zero_of_mem_evenGradingOf hb hj0, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_evenGradingOf ha hi0, zero_mul]; exact zero_mem _

lemma isInternal_evenGradingOf : DirectSum.IsInternal (evenGradingOf k A) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (eq_top_iff.2 (le_iSup_of_le 0 evenGradingOf_zero.ge))
  intro i
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
  · refine disjoint_bot_right.mono_right (le_of_eq ?_)
    exact iSup_eq_bot.2 fun j => iSup_eq_bot.2 fun hj => if_neg hj
  · rw [evenGradingOf_one]; exact disjoint_bot_left

noncomputable instance : GradedAlgebra (evenGradingOf k A) :=
  { (inferInstance : SetLike.GradedMonoid (evenGradingOf k A)),
    isInternal_evenGradingOf.chooseDecomposition with }

lemma superParity_evenGradingOf : superParity (evenGradingOf k A) = LinearMap.id :=
  LinearMap.ext fun x => by
    rw [superParity_of_mem (mem_evenGradingOf_zero x), ZMod.val_zero, pow_zero, one_smul,
      LinearMap.id_apply]

lemma decompose_evenGradingOf_mem {p : Submodule k A} {x : A} (hx : x ∈ p) (i : ZMod 2) :
    (decompose (evenGradingOf k A) x i : A) ∈ p := by
  by_cases hi : i = 0
  · subst hi; rwa [decompose_of_mem_same _ (mem_evenGradingOf_zero x)]
  · rw [decompose_of_mem_ne _ (mem_evenGradingOf_zero x) (Ne.symm hi)]; exact zero_mem _

end Even

section Matrix

variable (k : Type u) [Field k] (n : Type) [Fintype n] [DecidableEq n]

/-- The trace form `ρ(x, y) = tr(xy)` on `Mat_n(k)`. -/
noncomputable def traceForm : LinearMap.BilinForm k (Matrix n n k) :=
  LinearMap.mk₂ k (fun x y => (x * y).trace)
    (fun x y z => by rw [Matrix.add_mul, trace_add])
    (fun c x y => by rw [Matrix.smul_mul, trace_smul])
    (fun x y z => by rw [Matrix.mul_add, trace_add])
    (fun c x y => by rw [Matrix.mul_smul, trace_smul])

variable {k n}

omit [DecidableEq n] in
@[simp] lemma traceForm_apply (x y : Matrix n n k) : traceForm k n x y = (x * y).trace := rfl

variable (k n) in
/-- `(Mat_n(k), tr(xy))`, all even, is a boundary algebra. -/
lemma isSymmetricFrobeniusSuperalgebra_traceForm :
    GradedAlgebra.IsSymmetricFrobeniusSuperalgebra (evenGradingOf k (Matrix n n k))
      (traceForm k n) where
  finite := inferInstance
  nondegenerate := ⟨fun x hx => Matrix.ext fun i j => by
      simpa [trace_mul_single] using hx (single j i 1),
    fun y hy => Matrix.ext fun i j => by simpa [trace_single_mul] using hy (single j i 1)⟩
  invariant a b c := by simp only [traceForm_apply, Matrix.mul_assoc]
  gradedSymm i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj
        simp only [traceForm_apply, ZMod.val_zero, mul_zero, pow_zero, one_mul]
        exact trace_mul_comm a b
      · simp [eq_zero_of_mem_evenGradingOf hb hj]
    · simp [eq_zero_of_mem_evenGradingOf ha hi]

/-- Cardy's right-hand side on `Mat_n(k)`: `tr(ψ ↦ ψ₁ψψ₂) = tr(ψ₁) tr(ψ₂)`. -/
lemma trace_mulRight_mulLeft (ψ₁ ψ₂ : Matrix n n k) :
    LinearMap.trace k (Matrix n n k) (LinearMap.mulRight k ψ₂ ∘ₗ LinearMap.mulLeft k ψ₁) =
      ψ₁.trace * ψ₂.trace := by
  rw [LinearMap.trace_eq_matrix_trace k (Matrix.stdBasis k n n), Matrix.trace,
    Fintype.sum_prod_type]
  simp [LinearMap.toMatrix_apply, Matrix.stdBasis, Matrix.trace, Matrix.mul_apply,
    Pi.single_apply, ite_apply, mul_ite, ite_mul, Finset.sum_mul_sum]

variable (k n) in
/-- `Mat_n(k)` with its trace form is a boundary extension of the bulk algebra `k`:
`e(φ) = φ · 1`, `f = tr`. -/
noncomputable def matrixExtension :
    BoundaryExtension (evenGrading k) 0 (LinearMap.mul k k) (evenGradingOf k (Matrix n n k))
      (traceForm k n) where
  bulk := isFrobeniusSuperalgebra_mul
  boundary := isSymmetricFrobeniusSuperalgebra_traceForm k n
  toAlgHom := Algebra.ofId k (Matrix n n k)
  map_mem i φ h := by
    by_cases hi : i = 0
    · subst hi; exact mem_evenGradingOf_zero _
    · rw [eq_zero_of_mem_evenGrading h hi, map_zero]; exact zero_mem _
  supercentral i j φ ψ hφ hψ := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj
        rw [ZMod.val_zero, mul_zero, pow_zero, one_smul]
        exact Algebra.commutes φ ψ
      · simp [eq_zero_of_mem_evenGradingOf hψ hj]
    · simp [eq_zero_of_mem_evenGrading hφ hi]
  adjoint := Matrix.traceLinearMap n k k
  adjoint_spec φ ψ := by
    simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  cardy ψ₁ ψ₂ := by
    rw [superParity_evenGradingOf, LinearMap.id_comp, trace_mulRight_mulLeft]
    rfl

lemma matrixExtension_toAlgHom (φ : k) :
    (matrixExtension k n).toAlgHom φ = ∑ a, single a a φ := by
  ext i j
  simp only [matrixExtension, Algebra.ofId_apply, Matrix.algebraMap_matrix_apply,
    Matrix.sum_apply, Matrix.single_apply]
  rcases eq_or_ne i j with rfl | h
  · simp
  · rw [if_neg h]
    exact (Finset.sum_eq_zero fun c _ => if_neg fun hc => h (hc.1.symm.trans hc.2)).symm

omit [Fintype n] in
lemma single_ne_zero' (a b : n) : single a b (1 : k) ≠ 0 := fun h => by
  simpa using congr_fun₂ h a b

variable (k n) in
/-- The reduction of `Mat_n(k)` by matrix units: `Λ = n`, `H_ab = k E_ab`. -/
noncomputable def matrixReduction : (matrixExtension k n).Reduction n where
  sub a b := k ∙ single a b 1
  isInternal := by
    have hb : (fun p : n × n => k ∙ single p.1 p.2 (1 : k)) =
        fun p => k ∙ Matrix.stdBasis k n n p :=
      funext fun p => by rw [← Matrix.stdBasis_eq_single]
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [hb]; exact (Matrix.stdBasis k n n).linearIndependent.iSupIndep_span_singleton
    · rw [hb, ← Submodule.span_range_eq_iSup]; exact (Matrix.stdBasis k n n).span_eq
  ne_bot a b := by
    rw [Ne, Submodule.span_singleton_eq_bot]; exact single_ne_zero' a b
  decompose_mem a b i ψ h := decompose_evenGradingOf_mem h i
  metric_eq_zero a b c d ψ₁ ψ₂ h₁ h₂ hne := by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 h₁
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h₂
    rw [traceForm_apply, smul_single, smul_single, trace_single_mul, single_apply]
    rw [if_neg fun h => hne (Prod.ext h.1 h.2)]
    simp
  mul_mem a b c ψ₁ ψ₂ h₁ h₂ := by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 h₁
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h₂
    refine Submodule.mem_span_singleton.2 ⟨s * t, ?_⟩
    simp only [smul_single, smul_eq_mul, mul_one, single_mul_single_same]
  mul_eq_zero a b c d ψ₁ ψ₂ h₁ h₂ hbc := by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 h₁
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h₂
    simp [smul_single, hbc]
  diagonal φ := by
    rw [matrixExtension_toAlgHom]
    refine Submodule.sum_mem_iSup fun a => Submodule.mem_span_singleton.2 ⟨φ, ?_⟩
    rw [smul_single, smul_eq_mul, mul_one]

/-- The matrix-unit reduction is nontrivial for `n = Fin 2`. -/
lemma matrixReduction_not_isTrivial : ¬ (matrixReduction k (Fin 2)).IsTrivial := by
  simp [Reduction.IsTrivial]

variable (k) in
/-- The field `k` as a topological D-brane of the bulk algebra `k` (`O = k`, `ρ = η`, `e = id`). -/
noncomputable def selfBrane :
    TopologicalDBrane.{u, u, u} (evenGrading k) 0 (LinearMap.mul k k) where
  carrier := k
  grading := evenGrading k
  metric := (1 : k) • LinearMap.mul k k
  toBoundaryExtension := selfExtension k 1 (one_pow 2)
  isIrreducible := selfExtension_isIrreducible

variable (k n) in
/-- `Mat_n(k)` is the boundary extension built from `n` copies of the D-brane `k`:
`H_aa = k E_aa ≅ k`, `x E_aa ↤ x`. -/
noncomputable def matrixDBraneReduction :
    (matrixExtension k n).DBraneReduction (fun _ : n => selfBrane k) where
  toReduction := matrixReduction k n
  diagEquiv a :=
    (LinearEquiv.toSpanNonzeroSingleton k (Matrix n n k) _ (single_ne_zero' a a)).symm
  map_mul a x y := by
    revert x y
    change ∀ x y : k, (x * y) • single a a (1 : k) = (x • single a a 1) * (y • single a a 1)
    intro x y
    simp only [smul_single, smul_eq_mul, mul_one, single_mul_single_same]
  mem_iff a i x := by
    revert x
    change ∀ x : k, x • single a a (1 : k) ∈ evenGradingOf k (Matrix n n k) i ↔
      x ∈ evenGrading k i
    intro x
    rw [smul_single, smul_eq_mul, mul_one]
    by_cases hi : i = 0
    · subst hi
      exact iff_of_true (mem_evenGradingOf_zero _) (by rw [evenGrading_zero]; trivial)
    · rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
      · exact (hi rfl).elim
      rw [evenGradingOf_one, evenGrading_one, Submodule.mem_bot, Submodule.mem_bot]
      exact ⟨fun h => by simpa using congr_fun₂ h a a, fun h => by rw [h, single_zero]⟩
  metric_eq a x y := by
    revert x y
    change ∀ x y : k, ((x • single a a (1 : k)) * (y • single a a (1 : k))).trace =
      ((1 : k) • LinearMap.mul k k) x y
    intro x y
    simp [smul_single]
  map_ext φ := by
    rw [matrixExtension_toAlgHom]
    refine Finset.sum_congr rfl fun a _ => ?_
    change single a a φ = φ • single a a (1 : k)
    rw [smul_single, smul_eq_mul, mul_one]

end Matrix

section Projection

variable (k : Type u) [Field k]

/-- The metric `η(x, y) = x₁y₁ + x₂y₂` on `k × k`. -/
noncomputable def prodMetric : LinearMap.BilinForm k (k × k) :=
  LinearMap.mk₂ k (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun x y z => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y z => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

variable {k}

@[simp] lemma prodMetric_apply (x y : k × k) : prodMetric k x y = x.1 * y.1 + x.2 * y.2 := rfl

variable (k) in
/-- `(k × k, x₁y₁ + x₂y₂)`, all even, is a bulk algebra with metric of degree `0`. -/
lemma isFrobeniusSuperalgebra_prodMetric :
    GradedAlgebra.IsFrobeniusSuperalgebra (evenGradingOf k (k × k)) 0 (prodMetric k) where
  finite := inferInstance
  nondegenerate := ⟨fun x hx => Prod.ext (by simpa using hx (1, 0)) (by simpa using hx (0, 1)),
    fun y hy => Prod.ext (by simpa using hy (1, 0)) (by simpa using hy (0, 1))⟩
  invariant a b c := by simp only [prodMetric_apply, Prod.fst_mul, Prod.snd_mul]; ring
  gradedSymm i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj
        simp only [prodMetric_apply, ZMod.val_zero, mul_zero, pow_zero, one_mul]
        ring
      · simp [eq_zero_of_mem_evenGradingOf hb hj]
    · simp [eq_zero_of_mem_evenGradingOf ha hi]
  supercomm i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj
        rw [ZMod.val_zero, mul_zero, pow_zero, one_mul, mul_comm]
      · simp [eq_zero_of_mem_evenGradingOf hb hj]
    · simp [eq_zero_of_mem_evenGradingOf ha hi]
  degree i j a b ha hb hij := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj; exact absurd (add_zero 0) hij
      · simp [eq_zero_of_mem_evenGradingOf hb hj]
    · simp [eq_zero_of_mem_evenGradingOf ha hi]

variable (k) in
/-- The boundary extension `k` of the bulk algebra `k × k` at the idempotent `(1, 0)`:
`ρ(x, y) = xy`, `e(φ) = φ₁`, `f(ψ) = (ψ, 0)`. -/
noncomputable def projectionExtension :
    BoundaryExtension (evenGradingOf k (k × k)) 0 (prodMetric k) (evenGrading k)
      (LinearMap.mul k k) where
  bulk := isFrobeniusSuperalgebra_prodMetric k
  boundary := isFrobeniusSuperalgebra_mul.toIsSymmetricFrobeniusSuperalgebra
  toAlgHom := AlgHom.fst k k k
  map_mem i φ h := by
    by_cases hi : i = 0
    · subst hi; rw [evenGrading_zero]; trivial
    · rw [eq_zero_of_mem_evenGradingOf h hi, map_zero]; exact zero_mem _
  supercentral i j φ ψ hφ hψ := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj
        rw [ZMod.val_zero, mul_zero, pow_zero, one_smul, mul_comm]
      · simp [eq_zero_of_mem_evenGrading hψ hj]
    · simp [eq_zero_of_mem_evenGradingOf hφ hi]
  adjoint := LinearMap.inl k k k
  adjoint_spec φ ψ := by simp
  cardy ψ₁ ψ₂ := by
    rw [trace_evenGrading]
    simp

/-- A boundary extension whose boundary algebra is the field `k` is irreducible: a reduction of a
line has one label. -/
theorem isIrreducible_of_evenGrading {H : Type*} [Ring H] [Algebra k H]
    {ℋ : ZMod 2 → Submodule k H} [GradedAlgebra ℋ] {n : ZMod 2} {η : LinearMap.BilinForm k H}
    {ρ : LinearMap.BilinForm k k} (E : BoundaryExtension ℋ n η (evenGrading k) ρ) :
    E.IsIrreducible := by
  rintro ⟨Λ, _, _, R, hR⟩
  have := Reduction.nonempty_of_nontrivial E R
  have h1 : 1 < Fintype.card Λ := by
    have := Fintype.card_pos (α := Λ)
    unfold Reduction.IsTrivial at hR
    omega
  obtain ⟨a, b, hab⟩ := (Fintype.one_lt_card_iff_nontrivial.1 h1).exists_pair_ne
  have hd := R.isInternal.submodule_iSupIndep.pairwiseDisjoint
    (show ((a, a) : Λ × Λ) ≠ (a, b) from fun h => hab (Prod.ext_iff.1 h).2)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (R.ne_bot a a)
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 (R.ne_bot a b)
  have hxb : x ∈ R.sub a b := by
    have := Submodule.smul_mem (R.sub a b) (x * y⁻¹) hy
    rwa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy0, mul_one] at this
  exact hx0 (Submodule.disjoint_def.1 hd x hx hxb)

variable (k) in
/-- The field `k` as a topological D-brane of the bulk algebra `k × k` at the idempotent
`(1, 0)`. -/
noncomputable def projectionBrane :
    TopologicalDBrane.{u, u, u} (evenGradingOf k (k × k)) 0 (prodMetric k) where
  carrier := k
  grading := evenGrading k
  metric := LinearMap.mul k k
  toBoundaryExtension := projectionExtension k
  isIrreducible := isIrreducible_of_evenGrading _

end Projection

section Complex

/-- Model: `Mat₂(ℂ)`, all even,
with the trace form, over the bulk algebra `ℂ` (metric `xy`, of degree `0`), `e(φ) = φ · 1`,
`f = tr` (Lazaroiu §5, Moore–Segal: the boundary algebra `End(ℂ²)` of the bulk algebra `ℂ`). -/
noncomputable def matrixTwoExtension :
    _root_.BoundaryExtension (evenGrading ℂ) 0 (LinearMap.mul ℂ ℂ)
      (evenGradingOf ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (traceForm ℂ (Fin 2)) :=
  matrixExtension ℂ (Fin 2)

/-- Model: the reduction of `Mat₂(ℂ)` by the matrix units, `Λ = Fin 2`, `H_ab = ℂ E_ab`
(nontrivial: two labels). -/
noncomputable def matrixTwoReduction : matrixTwoExtension.Reduction (Fin 2) :=
  matrixReduction ℂ (Fin 2)

/-- The matrix-unit reduction of `Mat₂(ℂ)` is nontrivial, so `Mat₂(ℂ)` is reducible. -/
theorem matrixTwoExtension_isReducible : matrixTwoExtension.IsReducible :=
  ⟨Fin 2, inferInstance, inferInstance, matrixTwoReduction, matrixReduction_not_isTrivial⟩

/-- Model: `ℂ` as a topological D-brane of the bulk algebra `ℂ` (`O = ℂ`, `ρ = η`, `e = id`),
the elementary boundary condition of Moore–Segal's semisimple case. -/
noncomputable def complexDBrane :
    TopologicalDBrane.{0, 0, 0} (evenGrading ℂ) 0 (LinearMap.mul ℂ ℂ) :=
  selfBrane ℂ

/-- Model: `ℂ` as a topological D-brane of the bulk algebra `ℂ × ℂ` (all even, metric
`x₁y₁ + x₂y₂`, degree `0`), with `ρ(x, y) = xy`, `e` the first projection and `f(ψ) = (ψ, 0)`:
Moore–Segal's elementary brane of the idempotent `(1, 0)` of a semisimple bulk algebra. -/
noncomputable def projectionDBrane :
    TopologicalDBrane.{0, 0, 0} (evenGradingOf ℂ (ℂ × ℂ)) 0 (prodMetric ℂ) :=
  projectionBrane ℂ

/-- The extension map of `projectionDBrane` is not the identity: it kills `(0, 1)`. -/
theorem projectionDBrane_toAlgHom : projectionDBrane.toBoundaryExtension.toAlgHom (0, 1) = 0 :=
  rfl

/-- Model: `Mat₂(ℂ)` as the boundary extension built from two copies of the D-brane `ℂ`,
`H_aa = ℂ E_aa ≅ ℂ`. -/
noncomputable def matrixTwoDBraneReduction :
    matrixTwoExtension.DBraneReduction (fun _ : Fin 2 => complexDBrane) :=
  matrixDBraneReduction ℂ (Fin 2)

end Complex

end QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.BoundaryExtension
