/-
Tests for the pointwise norm of a differential form.
-/
import Canon.Published3.Manifold.FormNorm
import Canon.Lemmas.Checks.HodgeStar
import Canon.Manifold.HodgeStar.Sanity

/-!
# Tests for `Published3.Manifold.formNormSq`

The squared norm is the same for all orthonormal bases, vanishes only where the form does, and is
multiplied by `c²` when the form is multiplied by `c`.  For a real form on an oriented manifold
`η ∧ ⋆η = |η|² vol`, and the Hodge star preserves the norm.  The norm of a complex form is that of
its real and imaginary parts.  On a form of top degree it is the square of its value on an
orthonormal basis, and on the Euclidean plane `|dx + i dy|² = 2`.
-/

namespace Published3.Manifold.FormNormSanity

open Module _root_.Manifold
open scoped Manifold ContDiff Bundle RealInnerProductSpace

section Contraction

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- A contraction over all tuples of basis vectors, the first vector taken out. -/
theorem sum_inner_comp_succ (e : OrthonormalBasis ι ℝ W) {k : ℕ}
    (F G : MultilinearMap ℝ (fun _ : Fin (k + 1) => W) V) :
    ∑ f : Fin (k + 1) → ι, ⟪F (e ∘ f), G (e ∘ f)⟫ = ∑ i, ∑ f : Fin k → ι,
      ⟪F.curryLeft (e i) (e ∘ f), G.curryLeft (e i) (e ∘ f)⟫ := by
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => ?_
  have h : e ∘ Fin.consEquiv (fun _ => ι) (i, f) = Fin.cons (e i) (e ∘ f) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  rw [h]
  rfl

/-- The contraction of two multilinear maps by the inner product of their values does not depend on
the orthonormal basis. -/
theorem sum_inner_comp_eq (e : OrthonormalBasis ι ℝ W) (e' : OrthonormalBasis ι' ℝ W) :
    ∀ {k : ℕ} (F G : MultilinearMap ℝ (fun _ : Fin k => W) V),
      ∑ f : Fin k → ι, ⟪F (e ∘ f), G (e ∘ f)⟫ = ∑ f : Fin k → ι', ⟪F (e' ∘ f), G (e' ∘ f)⟫
  | 0, F, G => by
    simp [Subsingleton.elim (_ : Fin 0 → W) ![]]
  | k + 1, F, G => by
    rw [sum_inner_comp_succ, sum_inner_comp_succ, Finset.sum_congr rfl fun i _ =>
        sum_inner_comp_eq e e' (F.curryLeft (e i)) (G.curryLeft (e i)),
      Finset.sum_comm, Finset.sum_comm (γ := ι')]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact e.sum_bilin_self_eqB e' (LinearMap.mk₂ ℝ
      (fun u v => ⟪F.curryLeft u (e' ∘ f), G.curryLeft v (e' ∘ f)⟫)
      (fun u u' v => by simp [inner_add_left]) (fun c u v => by simp [inner_smul_left])
      (fun u v v' => by simp [inner_add_right]) (fun c u v => by simp [inner_smul_right]))

end Contraction

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)) {k l : ℕ}

/-- For a real form the squared norm is the inner product with itself. -/
theorem formNormSq_eq_formInner (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (x : M) :
    formNormSq g η x =
      letI : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
      Checks.HodgeStar.formInner (η x) (η x) := by
  simp only [formNormSq, Checks.HodgeStar.formInner, Real.norm_eq_abs, sq, abs_mul_abs_self]

/-- The squared norm may be computed in any orthonormal basis of the tangent space. -/
theorem formNormSq_eq_sum {ι : Type*} [Fintype ι] (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V)
    {x : M} (b : Basis ι ℝ (TangentSpace I x)) [DecidableEq ι]
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    formNormSq g η x = (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → ι, ‖η x (b ∘ f)‖ ^ 2 := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hon : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  have h := sum_inner_comp_eq (stdOrthonormalBasis ℝ (TangentSpace I x))
    (b.toOrthonormalBasis hon) (η x).toMultilinearMap (η x).toMultilinearMap
  simp only [real_inner_self_eq_norm_sq, Basis.coe_toOrthonormalBasis] at h
  exact congrArg _ h

/-- The norm vanishes at a point exactly when the form does. -/
theorem formNormSq_eq_zero_iff (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : M) :
    formNormSq g η x = 0 ↔ η x = 0 := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  refine ⟨fun h => ?_, fun h => by simp [formNormSq, h]⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => sq_nonneg _).1
    ((mul_eq_zero.1 h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 k.factorial_ne_zero)))
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((stdOrthonormalBasis ℝ (TangentSpace I x)).toBasis.ext_alternating fun v _ => ?_)
  simpa [Function.comp_def] using h0 v (Finset.mem_univ v)

/-- The squared norm of a multiple. -/
theorem formNormSq_smul (c : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : M) :
    formNormSq g (c • η) x = c ^ 2 * formNormSq g η x := by
  simp only [formNormSq, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, norm_smul, mul_pow,
    ← Finset.mul_sum, Real.norm_eq_abs, sq_abs]
  ring

/-- The squared norm of a function is the square of its modulus. -/
theorem formNormSq_zero_form (η : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] V) (x : M) :
    formNormSq g η x = ‖η x ![]‖ ^ 2 := by
  simp [formNormSq, Subsingleton.elim (_ : Fin 0 → TangentSpace I x) ![]]

/-- The squared norm of a form of top degree is the square of its value on an orthonormal basis. -/
theorem formNormSq_top (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) {x : M}
    (b : Basis (Fin k) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    formNormSq g η x = ‖η x b‖ ^ 2 := by
  rw [formNormSq_eq_sum g η b hb, ← Fintype.sum_of_injective
    (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)) DFunLike.coe_injective
    (fun _ => ‖η x b‖ ^ 2)]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]
  · intro f hf
    rw [show η x (b ∘ f) = 0 from (η x).toAlternatingMap.map_eq_zero_of_not_injective _ fun hc =>
      hf ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hc.of_comp), rfl⟩]
    simp
  · intro σ
    rw [show η x (b ∘ σ) = Equiv.Perm.sign σ • η x b from (η x).toAlternatingMap.map_perm b σ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The squared norm of a complex form is that of its real part and of its imaginary part. -/
theorem formNormSq_complex (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) (x : M) :
    formNormSq g η x = formNormSq g (fun x => Complex.reCLM.compContinuousAlternatingMap (η x)) x +
      formNormSq g (fun x => Complex.imCLM.compContinuousAlternatingMap (η x)) x := by
  simp only [formNormSq, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

variable (o : _root_.Manifold.Orientation I M)

/-- On an oriented manifold `η ∧ ⋆η = |η|² vol`: on a positively oriented orthonormal basis of a
tangent space, on which the volume form is one, the left side takes the value `|η|²`. -/
theorem wedgeForms_hodgeStar_self [Nontrivial E] (h : k + l = finrank ℝ E)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) {x : M}
    (b : Basis (Fin (k + l)) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ho : (b.reindex (finCongr h)).orientation = o.toFun x) :
    wedgeForms η (hodgeStar g o l η) x b = formNormSq g η x := by
  rw [formNormSq_eq_sum g η b hb]
  refine ((Checks.HodgeStar.eq_manifoldHodgeStar_iff g o h η _).1 rfl η x b hb ho).trans ?_
  simp only [Real.norm_eq_abs, sq, abs_mul_abs_self]

/-- The Hodge star preserves the norm. -/
theorem formNormSq_hodgeStar (h : k + l = finrank ℝ E)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (x : M) :
    formNormSq g (hodgeStar g o l η) x = formNormSq g η x := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  rw [formNormSq_eq_formInner, formNormSq_eq_formInner]
  exact Checks.HodgeStar.formInner_hodgeStar (o.toFun x) h (η x) (η x)

end General

/-- Example. On the plane `ℂ` with its flat metric the form `dz = dx + i dy` has the squared norm
two. -/
theorem formNormSq_dz (z : ℂ) :
    formNormSq (flatMetric ℂ) (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
      (ContinuousLinearMap.id ℝ ℂ)) z = 2 := by
  have hb (i j : Fin 2) : (flatMetric ℂ).inner z (Complex.basisOneI i) (Complex.basisOneI j) =
      if i = j then 1 else 0 := by
    rw [← Complex.toBasis_orthonormalBasisOneI]
    exact Complex.orthonormalBasisOneI.inner_eq_ite i j
  refine (formNormSq_eq_sum (flatMetric ℂ) _ Complex.basisOneI hb).trans ?_
  have h : ∑ f : Fin 1 → Fin 2, ‖Complex.basisOneI (f 0)‖ ^ 2 = 2 := by
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _
      (fun i => ‖Complex.basisOneI i‖ ^ 2) fun _ => rfl).trans ?_
    norm_num
  rw [Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  exact h

end Published3.Manifold.FormNormSanity
