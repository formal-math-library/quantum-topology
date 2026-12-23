/-
Tests of the trace homomorphism of a representation on the skein algebra of a surface.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.AnnulusCore
import Canon.Lemmas.Skein.TraceHom
import Canon.Skein.TraceHom
import Canon.Surface.Torus

/-!
# Tests of the trace homomorphism

* The values on framed knots, and the uniqueness of a homomorphism with these values.
* The value on a framed link: the product of the numbers `-tr r(γ)` over its components.  The
  empty link goes to `1` and a stack of two links to the product of their values.
* Two representations with the same traces have the same trace homomorphism; in particular
  conjugate representations do.  For the trivial representation every framed knot goes to `-2`.
* The annulus `Circle × ℝ`: for the representation sending the class of the core to a matrix
  `A`, the core knot goes to `-tr A`; for the matrix with rows `(2, 1)` and `(1, 1)` this is
  `-3`, two copies of the core stacked go to `9`, and this is not the trace homomorphism of the
  trivial representation.
-/

namespace Skein.TraceHomSanity

open scoped Manifold ContDiff

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (hE : Module.finrank ℝ E = 2)
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
  [T2Space F] [ConnectedSpace F]
  (o : Manifold.Orientation J F) (x : F)
  (r : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ)

/-- The values on knots: the trace homomorphism sends the class of a framed knot to minus the
trace of the representation on any element represented by the projection of its core curve. -/
theorem traceHom_mk_knot {K : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {c : C(Circle, F × ℝ)}
    {γ : FundamentalGroup F x} (hK : K.HasCores fun _ : Fin 1 => c)
    (hγ : FundamentalGroup.RepresentsLoop γ (ContinuousMap.fst.comp c)) :
    SkeinAlgebra.traceHom hE o x r (SkeinModule.mk (thickenedOrientation o) ℂ (-1) K) =
      -Matrix.trace (r γ : Matrix (Fin 2) (Fin 2) ℂ) :=
  Classical.choose_spec (SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hE o x r).exists
    K c γ hK hγ

/-- Uniqueness: a homomorphism of algebras from the skein algebra at `A = -1` to `ℂ` with the
values `-tr r(γ)` on framed knots is the trace homomorphism. -/
theorem eq_traceHom_of_forall_knot (T : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] ℂ)
    (hT : ∀ (K : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : C(Circle, F × ℝ))
      (γ : FundamentalGroup F x), K.HasCores (fun _ : Fin 1 => c) →
      FundamentalGroup.RepresentsLoop γ (ContinuousMap.fst.comp c) →
      T (SkeinModule.mk (thickenedOrientation o) ℂ (-1) K) =
        -Matrix.trace (r γ : Matrix (Fin 2) (Fin 2) ℂ)) :
    T = SkeinAlgebra.traceHom hE o x r :=
  (SkeinAlgebra.existsUnique_algHom_knot_eq_neg_trace hE o x r).unique hT
    fun _ _ _ hK hγ => traceHom_mk_knot hE o x r hK hγ

/-- The value on a framed link with `k` components: the product over the components of the
numbers `-tr r(γ)`, that is `(-1) ^ k` times the product of the traces. -/
theorem traceHom_mk_link {k : ℕ} {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {c : Fin k → C(Circle, F × ℝ)} (hL : L.HasCores c) {γ : Fin k → FundamentalGroup F x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i))) :
    SkeinAlgebra.traceHom hE o x r (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) =
      (-1) ^ k * ∏ i, Matrix.trace (r (γ i) : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨T, hT⟩ := SkeinAlgebra.exists_algHom_link_eq_prod_neg_trace o x r
  have h : T = SkeinAlgebra.traceHom hE o x r :=
    eq_traceHom_of_forall_knot hE o x r T fun K c γ hK hγ => by
      rw [hT 1 K _ hK (fun _ => γ) fun _ => hγ, Fin.prod_univ_one]
  rw [← h, hT k L c hL γ hγ, Finset.prod_neg]
  simp

/-- The class of the empty link, the unit of the skein algebra, goes to `1`. -/
theorem traceHom_mk_empty :
    SkeinAlgebra.traceHom hE o x r (SkeinModule.mk (thickenedOrientation o) ℂ (-1) ∅) = 1 := by
  rw [← SkeinAlgebra.one_def, map_one]

/-- The trace homomorphism is multiplicative for the stacking product: the class of a framed
link stacked above another goes to the product of the values of the two. -/
theorem traceHom_mk_stack (L₁ L₂ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    SkeinAlgebra.traceHom hE o x r
        (SkeinModule.mk (thickenedOrientation o) ℂ (-1) (L₁.stack L₂)) =
      SkeinAlgebra.traceHom hE o x r (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₁) *
        SkeinAlgebra.traceHom hE o x r (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L₂) := by
  rw [← SkeinAlgebra.mk_mul_mk, map_mul]

/-- The trace homomorphism depends on the representation only through its traces: two
representations with the same trace on every element of the fundamental group, which is to say
with the same character, have the same trace homomorphism. -/
theorem traceHom_eq_of_forall_trace_eq
    (r' : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h : ∀ γ, Matrix.trace (r γ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (r' γ : Matrix (Fin 2) (Fin 2) ℂ)) :
    SkeinAlgebra.traceHom hE o x r = SkeinAlgebra.traceHom hE o x r' :=
  eq_traceHom_of_forall_knot hE o x r' _ fun _ _ γ hK hγ => by
    rw [traceHom_mk_knot hE o x r hK hγ, h γ]

/-- Conjugate representations have the same trace homomorphism. -/
theorem traceHom_conj (P : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    SkeinAlgebra.traceHom hE o x ((MulAut.conj P).toMonoidHom.comp r) =
      SkeinAlgebra.traceHom hE o x r :=
  traceHom_eq_of_forall_trace_eq hE o x _ r fun γ => by
    show Matrix.trace ((P * r γ * P⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]

/-- For the trivial representation every framed knot goes to `-2`. -/
theorem traceHom_one_mk_knot {K : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {c : C(Circle, F × ℝ)}
    (hK : K.HasCores fun _ : Fin 1 => c) :
    SkeinAlgebra.traceHom hE o x 1 (SkeinModule.mk (thickenedOrientation o) ℂ (-1) K) = -2 := by
  have : PathConnectedSpace F := ChartedSpace.pathConnectedSpace_of_modelWithCorners J F
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop x (ContinuousMap.fst.comp c)
  rw [traceHom_mk_knot hE o x 1 hK hγ]
  simp

/-- The direction of the knot does not matter: the value on a framed knot is also minus the
trace of the representation on the inverse of an element represented by its projection. -/
theorem traceHom_mk_knot_inv {K : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {c : C(Circle, F × ℝ)}
    {γ : FundamentalGroup F x} (hK : K.HasCores fun _ : Fin 1 => c)
    (hγ : FundamentalGroup.RepresentsLoop γ (ContinuousMap.fst.comp c)) :
    SkeinAlgebra.traceHom hE o x r (SkeinModule.mk (thickenedOrientation o) ℂ (-1) K) =
      -Matrix.trace (r γ⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [traceHom_mk_knot hE o x r hK hγ, map_inv, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.trace_adjugate_fin_two]

end Surface

section Annulus

attribute [local instance] connectedSpace_annulus

/-- The matrix with rows `(2, 1)` and `(1, 1)`, of determinant `1` and trace `3`. -/
def coreMatrix : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![2, 1; 1, 1], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- The upper triangular matrix with diagonal `(2i, -i/2)`, of determinant `1` and trace
`3i/2`, which is not real. -/
noncomputable def complexMatrix : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![2 * Complex.I, 1; 0, -Complex.I / 2], by
    rw [Matrix.det_fin_two_of]
    linear_combination (-1 : ℂ) * Complex.I_sq⟩

/-- On the annulus, the trace homomorphism of the representation which sends the class of the
core to `A` sends the core knot to `-tr A`. -/
theorem traceHom_annulusCore (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    SkeinAlgebra.traceHom finrank_annulusModel (thickenedOrientation Surface.circleOrientation)
        ((1 : Circle), (0 : ℝ)) (annulusRep A)
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) =
      -Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ) := by
  have : PathConnectedSpace (Circle × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop ((1 : Circle), (0 : ℝ))
    (ContinuousMap.fst.comp annulusCoreLoop)
  rw [traceHom_mk_knot _ _ _ _ hasCores_annulusCore hγ,
    annulusRep_apply_of_representsLoop A hγ]

/-- The example of the annulus: for the representation sending the class of the core to the
matrix with rows `(2, 1)` and `(1, 1)`, the core knot goes to `-3`. -/
theorem traceHom_annulusCore_coreMatrix :
    SkeinAlgebra.traceHom finrank_annulusModel (thickenedOrientation Surface.circleOrientation)
        ((1 : Circle), (0 : ℝ)) (annulusRep coreMatrix)
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) = -3 := by
  rw [traceHom_annulusCore, coreMatrix, Matrix.trace_fin_two_of]
  norm_num

/-- A value which is not real: for the representation sending the class of the core to the
upper triangular matrix with diagonal `(2i, -i/2)`, the core knot goes to `-3i/2`. -/
theorem traceHom_annulusCore_complexMatrix :
    SkeinAlgebra.traceHom finrank_annulusModel (thickenedOrientation Surface.circleOrientation)
        ((1 : Circle), (0 : ℝ)) (annulusRep complexMatrix)
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) = -(3 / 2) * Complex.I := by
  rw [traceHom_annulusCore, complexMatrix, Matrix.trace_fin_two_of]
  ring

/-- Two copies of the core of the annulus, one stacked above the other, go to `9`, the square
of the value of the core, and not to minus a trace of the matrix or of its square. -/
theorem traceHom_annulusCore_stack :
    SkeinAlgebra.traceHom finrank_annulusModel (thickenedOrientation Surface.circleOrientation)
        ((1 : Circle), (0 : ℝ)) (annulusRep coreMatrix)
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) (annulusCore.stack annulusCore)) = 9 := by
  rw [traceHom_mk_stack, traceHom_annulusCore_coreMatrix]
  norm_num

/-- The trace homomorphism depends on the representation: on the annulus, the trace
homomorphism of the representation sending the class of the core to the matrix with rows
`(2, 1)` and `(1, 1)` is not that of the trivial representation. -/
theorem traceHom_annulusRep_ne_one :
    SkeinAlgebra.traceHom finrank_annulusModel (thickenedOrientation Surface.circleOrientation)
        ((1 : Circle), (0 : ℝ)) (annulusRep coreMatrix) ≠
      SkeinAlgebra.traceHom finrank_annulusModel (thickenedOrientation Surface.circleOrientation)
        ((1 : Circle), (0 : ℝ)) 1 := by
  intro h
  have h1 := traceHom_annulusCore_coreMatrix
  rw [h, traceHom_one_mk_knot _ _ _ hasCores_annulusCore] at h1
  norm_num at h1

end Annulus

end Skein.TraceHomSanity
