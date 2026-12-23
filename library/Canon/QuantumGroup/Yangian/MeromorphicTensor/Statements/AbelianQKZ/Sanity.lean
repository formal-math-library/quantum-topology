import Canon.Lemmas.FurtherNotions.AbelianQKZ.GammaSolution
import Canon.Lemmas.FurtherNotions.AbelianQKZ.NotAdjacent
import Canon.Lemmas.FurtherNotions.AbelianQKZ.NotUnique
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Properties
import Canon.Lemmas.StatementNotions.MeromorphicTensor.WindowMonodromy
import Canon.QuantumGroup.QuantumAffine.CommutativeRMatrix.Sanity
import Canon.QuantumGroup.Yangian.CommutativeRMatrix.Sanity
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo.Sanity
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Statements.AbelianQKZ
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Statements.TensorFactors.Sanity

/-!
# Tests of the abelian qKZ equations

The equations for three modules are those of the source, and the equations are integrable.  A
solution solves them for every choice of the R-matrices, and a fundamental solution and any other
differ by a periodic function.  For two modules a solution of `f(z + 1) = R(z) f(z)` gives the
solution `f(s₁ - s₂)`, and no solution changes when `1` is added to both variables; for one module
the equation is `F(s + 1) = F(s)`, and periodic functions that are not meromorphic are no solutions.
For `ħ = 1` and two evaluation modules of `sl(2)` quotients of Gamma values solve the equations, and
`1` does not.

In the domain of a permutation the real parts of the variables decrease in its order.  The form of
weights is the invariant form, `(ν, α_k) = d_k ν_k`.  Canonical solutions are unique, up to a set of
measure zero and at every point far in the domain.  For finite-dimensional modules and `ħ` off the
real line each permutation has one, which does not depend on the inverse of the `T`-Cartan matrix and
is a product over the pairs of modules of solutions `f(s_i - s_j)`.  The factor that tends to `1` may
stand on either side of the powers; on the right it makes the solution commute with the Cartan
subalgebra, on the left it does not.  For one module the canonical solution is `1`.  For two modules
the quotient of the two canonical solutions is the limit of the products `R(z + N) ⋯ R(z - N)` for
`z = s₁ - s₂`.  For two evaluation modules the exponents are `ħmn / 2` for the weights `m` and `n`.
For three evaluation modules the exchange of two places that are not neighbours does not multiply the
canonical solution by one R-matrix.
-/

noncomputable section

open Filter Function MeasureTheory Module PiTensorProduct QuantumGroup TensorProduct Topology
open LoopEvalSlTwo QuantumGroup.YangianCommutativeRMatrixSanity YangianEvalPair YangianEvalSlTwo

namespace FurtherNotions.AbelianQKZSanity

section Coefficients

/-- **Values.** The coefficients for three modules. -/
theorem qkzCoeff_three {V : Fin 3 → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    (R : ∀ i j, ℂ → Module.End ℂ (V i ⊗[ℂ] V j)) (s : Fin 3 → ℂ)
    (h01 : (0 : Fin 3) ≠ 1) (h02 : (0 : Fin 3) ≠ 2) (h12 : (1 : Fin 3) ≠ 2) :
    qkzCoeff R 0 s = onFactors h02 (R 0 2 (s 0 - s 2)) * onFactors h01 (R 0 1 (s 0 - s 1)) ∧
      qkzCoeff R 1 s = Ring.inverse (onFactors h01 (R 0 1 (s 0 - s 1 - 1))) *
        onFactors h12 (R 1 2 (s 1 - s 2)) ∧
      qkzCoeff R 2 s = Ring.inverse (onFactors h12 (R 1 2 (s 1 - s 2 - 1))) *
        Ring.inverse (onFactors h02 (R 0 2 (s 0 - s 2 - 1))) := by
  have hr : (List.finRange 3).reverse = [2, 1, 0] := by decide
  refine ⟨?_, ?_, ?_⟩ <;> simp [qkzCoeff, hr]

/-- For two modules the coefficients are `R(s₁ - s₂)` and `R(s₁ - s₂ - 1)⁻¹`. -/
theorem qkzCoeff_two {V : Fin 2 → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    (R : ∀ i j, ℂ → Module.End ℂ (V i ⊗[ℂ] V j)) (s : Fin 2 → ℂ) :
    qkzCoeff R 0 s = onFactors zero_ne_one (R 0 1 (s 0 - s 1)) ∧
      qkzCoeff R 1 s = Ring.inverse (onFactors zero_ne_one (R 0 1 (s 0 - s 1 - 1))) :=
  ⟨AbelianQKZ.qkzCoeff_zero_two R s, AbelianQKZ.qkzCoeff_one_two R s⟩

end Coefficients

section Domain

variable {n : ℕ} {ħ : ℂ} {ε : Bool} {σ : Equiv.Perm (Fin n)}

/-- **The order of the variables.** In the domain the real parts of `s_{σ(1)}, …, s_{σ(n)}` decrease,
in steps greater than the bound. -/
theorem lt_re_sub {M : ℝ} {s : Fin n → ℂ} (hs : s ∈ qkzDomain ħ ε σ M) {i j : Fin n} (hij : i < j) :
    M < (s (σ i) - s (σ j)).re :=
  (hs _ _ (by simpa)).1

/-- The domains are not empty: they contain points of the lattice of periods. -/
theorem nonempty_qkzDomain (hħ : ħ.im ≠ 0) (ε : Bool) (σ : Equiv.Perm (Fin n)) (M : ℝ) :
    ∃ m : Fin n → ℕ, (fun i => (m i : ℂ)) ∈ qkzDomain ħ ε σ M :=
  have ⟨N, hN⟩ := ((AbelianQKZ.tendsto_qkzZone hħ ε σ 0).eventually
    (AbelianQKZ.eventually_qkzZone.2 ⟨M, fun _ h => h⟩)).exists
  ⟨fun i => N * (n - σ.symm i), by simpa only [zero_add] using hN⟩

/-- A family of points is in the domain of every bound in the end exactly if the real parts tend to
infinity. -/
theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → Fin n → ℂ} :
    (∀ M, ∀ᶠ a in l, f a ∈ qkzDomain ħ ε σ M) ↔ ∀ i j, σ.symm i < σ.symm j →
      Tendsto (fun a => (f a i - f a j).re) l atTop ∧
        ((if i < j then 1 else -1) * (if ε then 1 else -1) * ħ.re < 0 →
          Tendsto (fun a => ((f a i - f a j) / (-Complex.I * ħ.im * ħ)).re) l atTop) :=
  (tendsto_iInf.trans (forall_congr' fun _ => tendsto_principal)).symm.trans
    AbelianQKZ.tendsto_qkzZone_iff

end Domain

section Form

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {l : ℕ}
  {b : I → I → LaurentPolynomial ℤ}

/-- **The invariant form**: `(∑ x_i α_i, α_k) = d_k ⟨∑ x_i α_i, α_k^∨⟩`. -/
theorem rootForm_single (x : I → ℂ) (k : I) :
    rootForm C x (Pi.single k 1) = C.d k * ∑ i, C.cartan k i * x i := by
  rw [AbelianQKZ.rootForm_comm]
  simp [rootForm, CartanDatum.pairing, Pi.single_apply, Finset.mul_sum, mul_assoc]

/-- On integral weights it is the form of the exponents of the R-matrices. -/
theorem rootForm_eq_weightForm (hb : C.IsTCartanInverse l b) {x y : I → ℂ} {μ ν : I → ℤ}
    (hx : ∀ i, ∑ j, C.cartan i j * x j = μ i) (hy : ∀ i, ∑ j, C.cartan i j * y j = ν i) :
    rootForm C x y = QuantumAffine.weightForm C l b μ ν := by
  simp only [AbelianQKZ.rootForm_eq hb, hx, hy]
  rfl

end Form

section General

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ} {n : ℕ}
  {V : Fin n → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]

/-- What holds almost everywhere holds almost everywhere at the translates. -/
theorem ae_add {P : (Fin n → ℂ) → Prop} (h : ∀ᵐ s, P s) (t : Fin n → ℂ) : ∀ᵐ s, P (s + t) :=
  (measurePreserving_add_right volume t).quasiMeasurePreserving.ae h

/-- The coefficients depend on the R-matrices up to discrete sets only. -/
theorem ae_qkzCoeff_congr {R R' : ∀ i j, ℂ → Module.End ℂ (V i ⊗[ℂ] V j)}
    (h : ∀ i j, i < j → ∀ᶠ z in codiscrete ℂ, R i j z = R' i j z) (k : Fin n) :
    ∀ᵐ s, qkzCoeff R k s = qkzCoeff R' k s := by
  have h₁ : ∀ᵐ s : Fin n → ℂ, ∀ i j, i < j → R i j (s i - s j) = R' i j (s i - s j) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      AbelianQKZ.ae_sub_of_codiscrete (h i j hij) hij.ne
  have h₂ : ∀ᵐ s : Fin n → ℂ, ∀ i j, i < j → R i j (s i - s j - 1) = R' i j (s i - s j - 1) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      AbelianQKZ.ae_sub_sub_one_of_codiscrete (h i j hij) hij.ne
  filter_upwards [h₁, h₂] with s h₁ h₂
  simp only [qkzCoeff]
  congr 3 <;> funext j <;> split_ifs with hj <;> simp only [h₁, h₂, hj]

variable [∀ k, Module (Yangian C ħ) (V k)] [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)]
  {l l' : ℕ} {b b' : I → I → LaurentPolynomial ℤ} {ε : Bool} {σ : Equiv.Perm (Fin n)}
  {F G : (Fin n → ℂ) → Module.End ℂ (⨂[ℂ] k, V k)}

/-- **The R-matrices are no choice.** A solution solves the equations for every choice of the
R-matrices and every inverse of the `T`-Cartan matrix. -/
theorem ae_add_single (h : IsAbelianQKZSolution C ħ l b ε F)
    {R : ∀ i j, ℂ → Module.End ℂ (V i ⊗[ℂ] V j)}
    (hR : ∀ i j, i < j → Yangian.IsCommutativeRMatrix C ħ l' b' ε (R i j)) (k : Fin n) :
    ∀ᵐ s, F (s + Pi.single k 1) = qkzCoeff R k s * F s := by
  obtain ⟨R', hR', h⟩ := h.equation
  have e (i j) (hij : i < j) := isCommutativeRMatrix_unique (hR' i j hij) (hR i j hij)
  filter_upwards [h k, ae_qkzCoeff_congr e k] with s h h'
  rw [h, h']

/-- The equations do not depend on the inverse of the `T`-Cartan matrix. -/
theorem isAbelianQKZSolution_of_inverse (h : IsAbelianQKZSolution C ħ l b ε F) (hħ : ħ.im ≠ 0)
    (hb : C.IsTCartanInverse l' b') : IsAbelianQKZSolution C ħ l' b' ε F := by
  have := h.finiteDimensional
  choose R hR using fun i j => exists_isCommutativeRMatrix (V := V i) (W := V j) hħ hb ε
  exact ⟨h.1, h.2, R, fun i j _ => (hR i j).1, ae_add_single h fun i j _ => (hR i j).1⟩

/-- The canonical solutions do not depend on the inverse of the `T`-Cartan matrix. -/
theorem isCanonicalQKZSolution_of_inverse (h : IsCanonicalQKZSolution C ħ l b ε σ F)
    (hb : C.IsTCartanInverse l' b') : IsCanonicalQKZSolution C ħ l' b' ε σ F :=
  ⟨isAbelianQKZSolution_of_inverse h.1 h.im_ne_zero hb, h.2, h.3, h.4, h.5⟩

/-- **Uniqueness.** Every permutation has at most one canonical solution. -/
theorem ae_eq (hb : C.IsTCartanInverse l b) (hF : IsCanonicalQKZSolution C ħ l b ε σ F)
    (hG : IsCanonicalQKZSolution C ħ l b ε σ G) : F =ᵐ[volume] G :=
  AbelianQKZ.ae_eq_of_isCanonicalQKZSolution hb hF hG

omit [∀ k, Module (Yangian C ħ) (V k)] [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)] in
/-- Two functions that agree almost everywhere agree at a point where both are holomorphic. -/
theorem eq_of_ae_eq (h : F =ᵐ[volume] G) {s : Fin n → ℂ}
    (hF : ∀ (φ : Module.Dual ℂ (⨂[ℂ] k, V k)) t, AnalyticAt ℂ (fun s => φ (F s t)) s)
    (hG : ∀ (φ : Module.Dual ℂ (⨂[ℂ] k, V k)) t, AnalyticAt ℂ (fun s => φ (G s t)) s) :
    F s = G s := by
  refine LinearMap.ext fun t => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique_of_frequently_eq (hF φ t).continuousAt (hG φ t).continuousAt
    ((mem_closure_iff_frequently.1 (Measure.dense_of_ae h s)).mono fun s hs =>
      congrArg (fun T : Module.End ℂ (⨂[ℂ] k, V k) => φ (T t)) hs)

/-- Two canonical solutions agree at every point of the domain of some bound, not only almost
everywhere. -/
theorem exists_forall_eq (hb : C.IsTCartanInverse l b) (hF : IsCanonicalQKZSolution C ħ l b ε σ F)
    (hG : IsCanonicalQKZSolution C ħ l b ε σ G) : ∃ M, ∀ s ∈ qkzDomain ħ ε σ M, F s = G s := by
  refine AbelianQKZ.eventually_qkzZone.1 ?_
  filter_upwards [hF.eventually_analyticAt_isUnit, hG.eventually_analyticAt_isUnit] with s hFs hGs
  exact eq_of_ae_eq (ae_eq hb hF hG) hFs.2 hGs.2

/-- **Existence and uniqueness.** For finite-dimensional modules and `ħ` off the real line every
permutation has one canonical solution, which is invertible almost everywhere. -/
theorem exists_isCanonicalQKZSolution [∀ k, FiniteDimensional ℂ (V k)] (hħ : ħ.im ≠ 0)
    (hb : C.IsTCartanInverse l b) (ε : Bool) (σ : Equiv.Perm (Fin n)) :
    ∃ F : (Fin n → ℂ) → Module.End ℂ (⨂[ℂ] k, V k),
      IsCanonicalQKZSolution C ħ l b ε σ F ∧ (∀ᵐ s, IsUnit (F s)) ∧
        ∀ G, IsCanonicalQKZSolution C ħ l b ε σ G → G =ᵐ[volume] F :=
  have h := AbelianQKZ.isCanonicalQKZSolution_permSolution (V := V) hb hħ ε σ
  ⟨_, h, AbelianQKZ.ae_isUnit_permSolution (AbelianQKZ.stepShift_im_ne_zero hb.1 hħ ε),
    fun _ hG => ae_eq hb hG h⟩

/-- **Both sides.** The factor that tends to `1` may stand on the right of the powers too:
`F(s)⁻¹ P(s)` tends to `1`. -/
theorem tendsto_inverse (h : IsCanonicalQKZSolution C ħ l b ε σ F) (x : Fin n → I → ℂ)
    (v : ∀ k, V k)
    (hv : ∀ k, v k ∈ Yangian.weightSpace C ħ (V k) fun i => ∑ j, C.cartan i j * x k j)
    (φ : Module.Dual ℂ (⨂[ℂ] k, V k)) :
    Tendsto (fun s => (∏ i, ∏ j, if σ.symm i < σ.symm j then
        (s i - s j) ^ (ħ * rootForm C (x i) (x j)) else 1) * φ (Ring.inverse (F s) (tprod ℂ v)))
      (⨅ M, 𝓟 (qkzDomain ħ ε σ M)) (𝓝 (φ (tprod ℂ v))) :=
  AbelianQKZ.tendsto_inverse_of_isCanonicalQKZSolution h x v hv φ

/-- **The condition on the Cartan subalgebra.** It follows if the factor that tends to `1` stands on
the right of the powers. -/
theorem isCanonicalQKZSolution_of_tendsto_inverse (h : IsAbelianQKZSolution C ħ l b ε F)
    (hħ : ħ.im ≠ 0) (hb : C.IsTCartanInverse l b)
    (ha : ∃ M, ∀ s ∈ qkzDomain ħ ε σ M, IsUnit (F s) ∧
      ∀ (φ : Module.Dual ℂ (⨂[ℂ] k, V k)) (t : ⨂[ℂ] k, V k), AnalyticAt ℂ (fun s => φ (F s t)) s)
    (ht : ∀ (x : Fin n → I → ℂ) (v : ∀ k, V k),
      (∀ k, v k ∈ Yangian.weightSpace C ħ (V k) fun i => ∑ j, C.cartan i j * x k j) →
        ∀ φ : Module.Dual ℂ (⨂[ℂ] k, V k),
          Tendsto (fun s => (∏ i, ∏ j, if σ.symm i < σ.symm j then
              (s i - s j) ^ (ħ * rootForm C (x i) (x j)) else 1) *
            φ (Ring.inverse (F s) (tprod ℂ v)))
            (⨅ M, 𝓟 (qkzDomain ħ ε σ M)) (𝓝 (φ (tprod ℂ v)))) :
    IsCanonicalQKZSolution C ħ l b ε σ F := by
  have := h.finiteDimensional
  have hG := AbelianQKZ.isCanonicalQKZSolution_permSolution (V := V) hb hħ ε σ
  have ha' := AbelianQKZ.eventually_qkzZone.2 ha
  choose x hx using AbelianQKZ.exists_eq_sum_cartan_mul hb
  have e := AbelianQKZ.ae_eq_of_tendsto_inverse hħ h hG.1 (ha'.mono fun _ h => h.1)
    (hG.eventually_analyticAt_isUnit.mono fun _ h => h.1) _
    (fun μ v hv => ht (fun k => x fun i => μ k i) v fun k => by rw [hx]; exact hv k)
    fun μ v hv => tendsto_inverse hG (fun k => x fun i => μ k i) v fun k => by rw [hx]; exact hv k
  refine ⟨h, hħ, fun k i => ?_, ha, fun x v hv φ => (hG.tendsto x v hv φ).congr' ?_⟩
  · filter_upwards [e, hG.commute k i] with s hs hs'
    rwa [hs]
  · filter_upwards [ha', hG.eventually_analyticAt_isUnit] with s hs hs'
    rw [eq_of_ae_eq e hs.2 hs'.2]

/-- **Integrability.** `A_i(s + e_j) A_j(s) = A_j(s + e_i) A_i(s)`, and the equations have a
solution that is invertible almost everywhere. -/
theorem ae_qkzCoeff_integrable [∀ k, FiniteDimensional ℂ (V k)] (hħ : ħ.im ≠ 0)
    (hb : C.IsTCartanInverse l b) {R : ∀ i j, ℂ → Module.End ℂ (V i ⊗[ℂ] V j)}
    (hR : ∀ i j, i < j → Yangian.IsCommutativeRMatrix C ħ l b ε (R i j)) :
    (∀ i j, ∀ᵐ s, qkzCoeff R i (s + Pi.single j 1) * qkzCoeff R j s =
      qkzCoeff R j (s + Pi.single i 1) * qkzCoeff R i s) ∧
    ∃ F : (Fin n → ℂ) → Module.End ℂ (⨂[ℂ] k, V k),
      IsAbelianQKZSolution C ħ l b ε F ∧ ∀ᵐ s, IsUnit (F s) :=
  have ⟨F, hF, hu, _⟩ := exists_isCanonicalQKZSolution (V := V) hħ hb ε 1
  ⟨AbelianQKZ.ae_qkzCoeff_mul_comm hb hħ hR, F, hF.1, hu⟩

open scoped IsMulCommutative in
/-- **The product formula.** For each pair `i < j` the equation `f(z + 1) = R_{ij}(z) f(z)` has two
solutions, such that the canonical solution of every permutation is the product over the pairs of
the first or the second of them, at `s_i - s_j`, as `i` precedes `j` or not. -/
theorem exists_forall_ae_eq_prod [∀ k, FiniteDimensional ℂ (V k)] (hħ : ħ.im ≠ 0)
    (hb : C.IsTCartanInverse l b) {R : ∀ i j, ℂ → Module.End ℂ (V i ⊗[ℂ] V j)}
    (hR : ∀ i j, i < j → Yangian.IsCommutativeRMatrix C ħ l b ε (R i j)) :
    ∃ f : Bool → ∀ i j, ℂ → Module.End ℂ (V i ⊗[ℂ] V j),
      (∀ d i j, i < j → ∀ᶠ z in codiscrete ℂ, f d i j (z + 1) = R i j z * f d i j z) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (F : (Fin n → ℂ) → Module.End ℂ (⨂[ℂ] k, V k)),
        IsCanonicalQKZSolution C ħ l b ε σ F → ∀ᵐ s, F s =
          ((List.finRange n).map fun i => ((List.finRange n).map fun j =>
            if h : i < j then onFactors h.ne (f (σ.symm i < σ.symm j) i j (s i - s j))
            else 1).prod).prod := by
  have hω := AbelianQKZ.stepShift_im_ne_zero hb.1 hħ ε
  refine ⟨fun d i j => AbelianQKZ.pairSol C ħ (V i) (V j) l b ε d, fun d i j hij => ?_,
    fun σ F hF => ?_⟩
  · filter_upwards [AbelianQKZ.eventually_pairSol_add_one (V := V i) (W := V j) hb hω d,
      isCommutativeRMatrix_unique (hR i j hij)
        (GTL.isCommutativeRMatrix_rMatrixOp hb (GTL.ne_ofReal_of_im_ne_zero hω))] with z h h'
    rw [h, h']
  · have hp (g : Fin n → AbelianQKZ.slotAlgebra (AbelianQKZ.xiOps C ħ V)) :
        ((∏ j, g j : AbelianQKZ.slotAlgebra _) : Module.End ℂ (⨂[ℂ] k, V k)) =
          ((List.finRange n).map fun j => (g j : Module.End ℂ (⨂[ℂ] k, V k))).prod := by
      rw [Fin.prod_univ_def]
      exact (map_list_prod (AbelianQKZ.slotAlgebra _).val _).trans (by rw [List.map_map]; rfl)
    filter_upwards [ae_eq hb hF
      (AbelianQKZ.isCanonicalQKZSolution_permSolution hb hħ ε σ)] with s hs
    rw [hs, AbelianQKZ.permSolution, AbelianQKZ.productSolution, AbelianQKZ.pairs,
      Finset.prod_filter, Fintype.prod_prod_type, hp]
    congr 2
    funext i
    rw [hp]
    congr 2
    funext j
    split_ifs with hij
    · exact AbelianQKZ.coe_pairElt hij.ne (AbelianQKZ.pairHom_mem_pairAlgebra i j _)
    · rfl

/-- The canonical solutions are fundamental: they are invertible almost everywhere. -/
theorem ae_isUnit (h : IsCanonicalQKZSolution C ħ l b ε σ F) : ∀ᵐ s, IsUnit (F s) :=
  AbelianQKZ.ae_isUnit_of_isCanonicalQKZSolution h

/-- Solutions may be multiplied from the right by periodic meromorphic functions. -/
theorem isAbelianQKZSolution_mul (h : IsAbelianQKZSolution C ħ l b ε F)
    (hG : ∀ (φ : Module.Dual ℂ (⨂[ℂ] k, V k)) t,
      Manifold.IsMeromorphic (Fin n → ℂ) fun s => φ (G s t))
    (hp : ∀ s i, G (s + Pi.single i 1) = G s) :
    IsAbelianQKZSolution C ħ l b ε fun s => F s * G s := by
  have := h.finiteDimensional
  obtain ⟨R, hR, he⟩ := h.equation
  refine ⟨h.1, AbelianQKZ.coeff_mul_mem (AbelianQKZ.meromorphicFunctions _) h.2 hG, R, hR,
    fun i => ?_⟩
  filter_upwards [he i] with s hs
  rw [hs, hp, mul_assoc]

/-- **The monodromy is periodic**: a fundamental solution and any other differ by a periodic
function. -/
theorem ae_inverse_mul_add_single (hF : IsAbelianQKZSolution C ħ l b ε F)
    (hG : IsAbelianQKZSolution C ħ l b ε G) (hu : ∀ᵐ s, IsUnit (F s)) (hħ : ħ.im ≠ 0)
    (hb : C.IsTCartanInverse l b) (i : Fin n) : ∀ᵐ s,
      Ring.inverse (F (s + Pi.single i 1)) * G (s + Pi.single i 1) = Ring.inverse (F s) * G s := by
  have := hF.finiteDimensional
  obtain ⟨R, hR, hF⟩ := hF.equation
  filter_upwards [hF i, ae_add_single hG hR i, hu, AbelianQKZ.ae_isUnit_qkzCoeff hb
    (AbelianQKZ.stepShift_im_ne_zero hb.1 hħ ε) hR i] with s hF hG ⟨u, hu⟩ ⟨v, hv⟩
  rw [hF, hG, ← hu, ← hv, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

/-- **Uniqueness excludes multiples.** No other multiple of a canonical solution is one. -/
theorem not_isCanonicalQKZSolution_smul [Nontrivial (⨂[ℂ] k, V k)] (hb : C.IsTCartanInverse l b)
    (h : IsCanonicalQKZSolution C ħ l b ε σ F) {c : ℂ} (hc : c ≠ 1) :
    ¬ IsCanonicalQKZSolution C ħ l b ε σ fun s => c • F s := fun h' => by
  obtain ⟨s, h₁, hu⟩ := ((ae_eq hb h' h).and (ae_isUnit h)).exists
  exact hc (smul_left_injective ℂ hu.ne_zero (h₁.trans (one_smul ℂ (F s)).symm))

end General

section TwoModules

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ}
  {V : Fin 2 → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, Module (Yangian C ħ) (V k)] [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)]
  {l : ℕ} {b : I → I → LaurentPolynomial ℤ} {ε : Bool}

/-- An operator on the factors with meromorphic coefficients in the difference of two variables has
meromorphic coefficients. -/
theorem isMeromorphic_onFactors {f : ℂ → Module.End ℂ (V 0 ⊗[ℂ] V 1)}
    (hf : ∀ (φ : Module.Dual ℂ (V 0 ⊗[ℂ] V 1)) t z, MeromorphicAt (fun z => φ (f z t)) z)
    (φ : Module.Dual ℂ (⨂[ℂ] k, V k)) (t : ⨂[ℂ] k, V k) :
    Manifold.IsMeromorphic (Fin 2 → ℂ)
      fun s : Fin 2 → ℂ => φ (onFactors (V := V) zero_ne_one (f (s 0 - s 1)) t) := by
  change _ ∈ AbelianQKZ.meromorphicFunctions (Fin 2 → ℂ)
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, AbelianQKZ.onFactors_eq_pairSlot, AbelianQKZ.pairSlot_tprod]
    refine Subalgebra.smul_mem _ (AbelianQKZ.isMeromorphic_comp
      (hf (φ ∘ₗ replacePair zero_ne_one v) (v 0 ⊗ₜ v 1))
      (L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 -
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) fun h => ?_) c
    simpa using DFunLike.congr_fun h (Pi.single 0 1)
  | add x y hx hy =>
    simp only [map_add]
    exact add_mem hx hy

/-- A solution for two modules does not change when `1` is added to both variables. -/
theorem ae_add_one {F : (Fin 2 → ℂ) → Module.End ℂ (⨂[ℂ] k, V k)}
    (h : IsAbelianQKZSolution C ħ l b ε F) (hħ : ħ.im ≠ 0) (hb : C.IsTCartanInverse l b) :
    ∀ᵐ s, F (s + 1) = F s := by
  have := h.finiteDimensional
  obtain ⟨R, hR, h⟩ := h.equation
  filter_upwards [h 1, ae_add (h 0) (Pi.single 1 1), ae_add (AbelianQKZ.ae_isUnit_qkzCoeff hb
    (AbelianQKZ.stepShift_im_ne_zero hb.1 hħ ε) hR 0) (Pi.single 1 1)] with s h1 h0 hu
  have e : (s + Pi.single 1 1 : Fin 2 → ℂ) 0 - (s + Pi.single 1 1 : Fin 2 → ℂ) 1 =
      s 0 - s 1 - 1 := by
    simp
    ring
  have e' : s + 1 = s + Pi.single 1 1 + Pi.single 0 1 := by
    funext i
    fin_cases i <;> simp
  rw [(qkzCoeff_two _ _).1, e] at h0 hu
  rw [e', h0, h1, (qkzCoeff_two _ _).2, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

/-- **Two modules.** A meromorphic solution of `f(z + 1) = R(z) f(z)` gives the solution
`f(s₁ - s₂)` of the equations. -/
theorem isAbelianQKZSolution_two [∀ k, FiniteDimensional ℂ (V k)]
    {R f : ℂ → Module.End ℂ (V 0 ⊗[ℂ] V 1)} (hR : Yangian.IsCommutativeRMatrix C ħ l b ε R)
    (hu : ∀ᶠ z in codiscrete ℂ, IsUnit (R z))
    (hf : ∀ (φ : Module.Dual ℂ (V 0 ⊗[ℂ] V 1)) t z, MeromorphicAt (fun z => φ (f z t)) z)
    (h : ∀ᶠ z in codiscrete ℂ, f (z + 1) = R z * f z) :
    IsAbelianQKZSolution C ħ l b ε (V := V) fun s => onFactors zero_ne_one (f (s 0 - s 1)) where
  finiteDimensional _ := inferInstance
  meromorphic := isMeromorphic_onFactors hf
  equation := by
    have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
    let S (i j : Fin 2) : ℂ → Module.End ℂ (V i ⊗[ℂ] V j) :=
      if h : i = 0 ∧ j = 1 then h.1 ▸ h.2 ▸ R else 1
    have hS : S 0 1 = R := rfl
    refine ⟨S, fun i j hij => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact hR
    · filter_upwards [AbelianQKZ.ae_sub_of_codiscrete h h01] with s hs
      have e : (s + Pi.single 0 1 : Fin 2 → ℂ) 0 - (s + Pi.single 0 1 : Fin 2 → ℂ) 1 =
          s 0 - s 1 + 1 := by
        simp
        ring
      rw [(qkzCoeff_two _ _).1, e, hs]
      exact map_mul (AbelianQKZ.pairSlot h01) _ _
    · filter_upwards [AbelianQKZ.ae_sub_sub_one_of_codiscrete (h.and hu) h01] with s hs
      have e : (s + Pi.single 1 1 : Fin 2 → ℂ) 0 - (s + Pi.single 1 1 : Fin 2 → ℂ) 1 =
          s 0 - s 1 - 1 := by
        simp
        ring
      rw [sub_add_cancel] at hs
      rw [(qkzCoeff_two _ _).2, e, hs.1, hS]
      have hu := hs.2.map (AbelianQKZ.pairSlot (V := V) h01)
      rw [AbelianQKZ.onFactors_eq_pairSlot, AbelianQKZ.onFactors_eq_pairSlot,
        AbelianQKZ.onFactors_eq_pairSlot, map_mul, ← mul_assoc, Ring.inverse_mul_cancel _ hu,
        one_mul]

/-- **The monodromy on two modules.** The quotient of the canonical solutions is the limit of the
products `R(z + N) ⋯ R(z - N)`, `z = s₁ - s₂`. -/
theorem ae_tendsto_prod {F G : (Fin 2 → ℂ) → Module.End ℂ (⨂[ℂ] k, V k)}
    (hF : IsCanonicalQKZSolution C ħ l b ε 1 F)
    (hG : IsCanonicalQKZSolution C ħ l b ε (Equiv.swap 0 1) G)
    {R : ℂ → Module.End ℂ (V 0 ⊗[ℂ] V 1)} (hR : Yangian.IsCommutativeRMatrix C ħ l b ε R) :
    ∀ᵐ s, ∀ (φ : Module.Dual ℂ (⨂[ℂ] k, V k)) t, Tendsto (fun N : ℕ =>
      φ (onFactors (V := V) zero_ne_one
        ((List.range (2 * N + 1)).map fun k : ℕ => R (s 0 - s 1 + N - k)).prod t))
      atTop (𝓝 (φ ((Ring.inverse (F s) * G s) t))) := by
  have := hF.finiteDimensional
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  have hb := hR.isTCartanInverse
  have hħ := hF.im_ne_zero
  have hω := AbelianQKZ.stepShift_im_ne_zero hb.1 hħ ε
  have h1 := ae_eq hb hF (AbelianQKZ.isCanonicalQKZSolution_permSolution hb hħ ε 1)
  have h2 := ae_eq hb hG
    (AbelianQKZ.isCanonicalQKZSolution_permSolution hb hħ ε (Equiv.swap 0 1))
  have h3 := AbelianQKZ.ae_permSolution_mul_onFactors (C := C) (V := V) (c := b) (l := l) (ε := ε)
    (σ := 1) zero_lt_one rfl
    (AbelianQKZ.eventually_pairSol_mul_windowOp (GTL.ne_ofReal_of_im_ne_zero hω))
  have h4 := AbelianQKZ.ae_sub_of_codiscrete (GTL.eventually_tendsto_prod_rMatrixOp (C := C)
    (V := V 0) (W := V 1) (c := b) (σ := ε) hb hω) h01
  have h5 : ∀ᵐ s : Fin 2 → ℂ, ∀ m : ℤ, R (s 0 - s 1 + m) =
      GTL.rMatrixOp C ħ (V 0) (V 1) l b ε (s 0 - s 1 + m) := ae_all_iff.2 fun m => by
    have := isCommutativeRMatrix_unique hR
      (GTL.isCommutativeRMatrix_rMatrixOp hb (GTL.ne_ofReal_of_im_ne_zero hω))
    filter_upwards [ae_add (AbelianQKZ.ae_sub_of_codiscrete this h01) (Pi.single 0 (m : ℂ))]
      with s hs
    simpa [add_sub_right_comm] using hs
  filter_upwards [h1, h2, h3, h4, h5, AbelianQKZ.ae_isUnit_permSolution (C := C) (V := V) (c := b)
    (l := l) (ε := ε) (σ := 1) hω] with s h1 h2 h3 h4 h5 hu φ t
  have e : Ring.inverse (F s) * G s = AbelianQKZ.pairSlot h01
      (GTL.windowOp C ħ (V 0) (V 1) l b ε (s 0 - s 1)) := by
    rw [h1, h2, ← mul_one (Equiv.swap (0 : Fin 2) 1), ← h3, ← mul_assoc,
      Ring.inverse_mul_cancel _ hu, one_mul]
    rfl
  have e' (N k : ℕ) : R (s 0 - s 1 + N - k) =
      GTL.rMatrixOp C ħ (V 0) (V 1) l b ε (s 0 - s 1 + N - k) := by
    simpa [add_sub_assoc] using h5 (N - k)
  simp only [e, e', AbelianQKZ.onFactors_eq_pairSlot]
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, AbelianQKZ.pairSlot_tprod]
    exact (h4 (v 0 ⊗ₜ v 1) (φ ∘ₗ replacePair h01 v)).const_smul c
  | add x y hx hy => simpa only [map_add] using hx.add hy

end TwoModules

section ThreeModules

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ}
  {V : Fin 3 → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, Module (Yangian C ħ) (V k)] [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)]
  {l : ℕ} {b : I → I → LaurentPolynomial ℤ} {ε : Bool}
  {F : (Fin 3 → ℂ) → Module.End ℂ (⨂[ℂ] k, V k)}

/-- **Three modules.** The equations in full, for `i = 0`, `j = 1` and `k = 2`. -/
theorem ae_add_single_three (h : IsAbelianQKZSolution C ħ l b ε F)
    {R : ∀ i j, ℂ → Module.End ℂ (V i ⊗[ℂ] V j)}
    (hR : ∀ i j, i < j → Yangian.IsCommutativeRMatrix C ħ l b ε (R i j))
    {i j k : Fin 3} (hij : i < j) (hjk : j < k) (hik : i < k) : ∀ᵐ s,
      F (s + Pi.single i 1) =
        onFactors hik.ne (R i k (s i - s k)) * onFactors hij.ne (R i j (s i - s j)) * F s ∧
      F (s + Pi.single j 1) = Ring.inverse (onFactors hij.ne (R i j (s i - s j - 1))) *
        onFactors hjk.ne (R j k (s j - s k)) * F s ∧
      F (s + Pi.single k 1) = Ring.inverse (onFactors hjk.ne (R j k (s j - s k - 1))) *
        Ring.inverse (onFactors hik.ne (R i k (s i - s k - 1))) * F s := by
  obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 := by omega
  filter_upwards [ae_add_single h hR 0, ae_add_single h hR 1, ae_add_single h hR 2]
    with s h0 h1 h2
  obtain ⟨e0, e1, e2⟩ := qkzCoeff_three R s hij.ne hik.ne hjk.ne
  rw [h0, h1, h2, e0, e1, e2]
  exact ⟨rfl, rfl, rfl⟩

end ThreeModules

section OneModule

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ}
  {V : Fin 1 → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, Module (Yangian C ħ) (V k)] [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)]
  {l : ℕ} {b : I → I → LaurentPolynomial ℤ} {ε : Bool} {σ : Equiv.Perm (Fin 1)}

/-- **One module.** The equation is `F(s + 1) = F(s)`, which `exp(2πis)` solves. -/
theorem isAbelianQKZSolution_exp [∀ k, FiniteDimensional ℂ (V k)] :
    IsAbelianQKZSolution C ħ l b ε (V := V)
      fun s => Complex.exp (2 * Real.pi * Complex.I * s 0) • 1 where
  finiteDimensional _ := inferInstance
  meromorphic φ t := by
    refine AbelianQKZ.isMeromorphic_comp
      (f := fun z => φ ((Complex.exp (2 * Real.pi * Complex.I * z) •
        (1 : Module.End ℂ (⨂[ℂ] k, V k))) t)) (fun x => ?_)
      (L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) fun h => ?_
    · simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
      exact AnalyticAt.meromorphicAt (by fun_prop)
    · simpa using DFunLike.congr_fun h 1
  equation := by
    refine ⟨0, fun i j hij => absurd hij (by omega), fun i => Eventually.of_forall fun s => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hr : (List.finRange 1).reverse = [0] := by decide
    simp [qkzCoeff, hr, mul_add, Complex.exp_add]

/-- The canonical solution for one module is `1`. -/
theorem isCanonicalQKZSolution_fin_one_iff [∀ k, FiniteDimensional ℂ (V k)] (hħ : ħ.im ≠ 0)
    (hb : C.IsTCartanInverse l b) {F : (Fin 1 → ℂ) → Module.End ℂ (⨂[ℂ] k, V k)} :
    IsCanonicalQKZSolution C ħ l b ε σ F ↔ F = 1 := by
  have hσ (i j : Fin 1) : ¬ σ.symm i < σ.symm j := by omega
  have hr : (List.finRange 1).reverse = [0] := by decide
  constructor
  · intro h
    funext s
    have hs : pure s ≤ ⨅ M, 𝓟 (qkzDomain ħ ε σ M) :=
      le_iInf fun M => le_principal_iff.2 fun i j hij => absurd hij (hσ i j)
    have key := AbelianQKZ.iSup_weightTensors (V := V)
      (h := fun k i => Yangian.xiOp C ħ (V k) i 0) (fun (μ : I → ℤ) i => (C.d i : ℂ) * μ i)
      fun k => by
        rw [eq_top_iff, ← GTL.iSup_weightSpace_eq_top C ħ (V k)]
        exact iSup_mono fun μ v hv => Submodule.mem_iInf _ |>.2 fun i =>
          End.mem_eigenspace_iff.2 ((GTL.mem_weightSpace_iff C ħ).1 hv i)
    suffices h' : ∀ μ : Fin 1 → I → ℤ, AbelianQKZ.weightTensors
        (fun k i => Yangian.xiOp C ħ (V k) i 0) (fun k i => (C.d i : ℂ) * μ k i) ≤
          LinearMap.eqLocus (F s) 1 from
      LinearMap.ext fun x => (key ▸ iSup_le h') (Submodule.mem_top (x := x))
    refine fun μ => Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    refine sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
    choose x hx using AbelianQKZ.exists_eq_sum_cartan_mul hb
    have := (h.tendsto (fun k => x fun i => μ k i) v (fun k => by
      rw [hx]
      exact (GTL.mem_weightSpace_iff C ħ).2 (hv k)) φ).mono_left hs
    rw [map_sub, sub_eq_zero]
    simpa [hσ] using tendsto_nhds_unique (tendsto_pure_nhds _ s) this
  · rintro rfl
    refine ⟨⟨fun _ => inferInstance, fun φ t => ?_, 0, fun i j hij => absurd hij (by omega),
      fun i => Eventually.of_forall fun s => ?_⟩, hħ,
      fun _ _ => Eventually.of_forall fun _ => Commute.one_left _,
      ⟨0, fun s _ => ⟨isUnit_one, fun φ t => analyticAt_const (v := φ t)⟩⟩, fun x v _ φ => ?_⟩
    · exact Subalgebra.algebraMap_mem (AbelianQKZ.meromorphicFunctions (Fin 1 → ℂ)) (φ t)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [qkzCoeff, hr]
    · simpa [hσ] using tendsto_const_nhds

end OneModule

section Eval

/-- **Non-example.** The constant function `1` does not solve the equations of two evaluation
modules. -/
theorem not_isAbelianQKZSolution_one :
    ¬ IsAbelianQKZSolution CartanDatum.slTwo 1 2 (fun _ _ => 1) true
      (V := fun _ : Fin 2 => Eval 1 0) fun _ => 1 := fun h => by
  obtain ⟨R, hR, h⟩ := h.equation
  obtain ⟨e, -, he⟩ := TensorFactorsSanity.exists_onFactors_eq_conj (R := ℂ)
    (V := fun _ : Fin 2 => Eval 1 0) zero_ne_one
  have hR := eventually_eq_gammaRatio (hR 0 1 zero_lt_one)
  have h : ∀ᵐ s : Fin 2 → ℂ, gammaRatio true (0, 0) (s 0 - s 1) = 1 := by
    filter_upwards [h 0, AbelianQKZ.ae_sub_of_codiscrete hR zero_ne_one] with s h hs
    have h1 : R 0 1 (s 0 - s 1) = 1 := e.conj.injective <| by
      rw [← he, ← (qkzCoeff_two R s).1, ← mul_one (qkzCoeff R 0 s), ← h]
      exact (map_one (LinearEquiv.conjRingEquiv e)).symm
    rw [← hs, h1]
    simp
  obtain ⟨U, h0, hU, hm⟩ := mem_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (tendsto_gammaRatio_true.eventually_ne zero_ne_one))
  obtain ⟨z, hz, hz'⟩ := ((eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hm)).and
    (self_mem_nhdsWithin (s := {(-1 : ℂ)}ᶜ))).exists
  obtain ⟨s, hs, hs'⟩ := (Measure.dense_of_ae h).exists_mem_open
    ((hU.sdiff isClosed_singleton).preimage
      (f := fun s : Fin 2 → ℂ => s 0 - s 1) (by fun_prop)) ⟨![z, 0], by simpa using ⟨hz, hz'⟩⟩
  exact h0 hs'.1 hs'.2 hs

/-- **Non-example.** For one module `Im s` satisfies the equation `F(s + 1) = F(s)`, but it is not
meromorphic. -/
theorem not_isAbelianQKZSolution_im :
    ¬ IsAbelianQKZSolution CartanDatum.slTwo 1 2 (fun _ _ => 1) true
      (V := fun _ : Fin 1 => Eval 1 0) fun s => ((s 0).im : ℂ) • 1 := fun h => by
  let φ : Module.Dual ℂ (⨂[ℂ] _ : Fin 1, Eval 1 0) :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin 1) ℂ).compLinearMap
      fun _ => (evalBasis 1 0).coord 0)
  have hφ : φ (tprod ℂ fun _ => topVector 1 0) = 1 := by
    rw [PiTensorProduct.lift.tprod]
    simp [show (evalBasis 1 0).coord 0 (topVector 1 0) = 1 from rfl]
  obtain ⟨U, hU, h0, g, k, hg, hk, hd, he⟩ :=
    h.meromorphic φ (tprod ℂ fun _ => topVector 1 0) 0
  obtain ⟨x, hx, hx'⟩ := closure_nonempty_iff.1 ⟨0, hd h0⟩
  have hg := (hg.mdifferentiableAt (hU.mem_nhds hx)).differentiableAt
  have hk := (hk.mdifferentiableAt (hU.mem_nhds hx)).differentiableAt
  have hf : DifferentiableAt ℂ (fun s : Fin 1 → ℂ => ((s 0).im : ℂ)) x := by
    refine (hg.mul (hk.inv hx')).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx, hk.continuousAt.eventually_ne hx'] with s hs hs'
    simpa [hφ, div_eq_mul_inv] using he s hs hs'
  let L : (Fin 1 → ℂ) →L[ℝ] ℂ :=
    Complex.ofRealCLM ∘L Complex.imCLM ∘L ContinuousLinearMap.proj (φ := fun _ => ℂ) 0
  have hu := (hf.hasFDerivAt.restrictScalars ℝ).unique (L.hasFDerivAt (x := x))
  have h1 := DFunLike.congr_fun hu 1
  have h2 := DFunLike.congr_fun hu (Complex.I • 1)
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul] at h1 h2
  simp [h1, L] at h2

/-- **Example.** For `ħ = 1` quotients of Gamma values solve the equations of two evaluation
modules. -/
theorem isAbelianQKZSolution_gamma :
    IsAbelianQKZSolution CartanDatum.slTwo 1 2 (fun _ _ => 1) true (V := fun _ : Fin 2 => Eval 1 0)
      fun s => onFactors zero_ne_one
        (pairDiag fun j => AbelianQKZ.gammaSolution j (s 0 - s 1)) := by
  have (k : Fin 2) : FiniteDimensional ℂ (Eval 1 0) :=
    inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
  refine isAbelianQKZSolution_two (V := fun _ : Fin 2 => Eval 1 0)
    (f := fun z => pairDiag fun j => AbelianQKZ.gammaSolution j z) (isCommutativeRMatrix_eval true)
    ?_ (fun φ t z => ?_) ?_
  · filter_upwards [eventually_ne_intCast] with z hz
    exact (Pi.isUnit_iff.2 fun j => isUnit_iff_ne_zero.2 (AbelianQKZ.gammaRatio_ne_zero j hz)).map
      pairDiag
  · obtain ⟨L, hL⟩ := exists_linearMap_coefficient φ t
    have e (z : ℂ) := (hL fun j => AbelianQKZ.gammaSolution j z).trans
      (LinearMap.pi_apply_eq_sum_univ L _)
    simp only [e]
    exact MeromorphicAt.fun_sum fun j _ =>
      (AbelianQKZ.meromorphicAt_gammaSolution j z).smul (MeromorphicAt.const _ z)
  · filter_upwards [eventually_ne_intCast] with z hz
    rw [← map_mul]
    exact congrArg _ (funext fun j => AbelianQKZ.gammaSolution_add_one j hz)

variable {ħ : ℂ} {ε : Bool} {F : (Fin 2 → ℂ) → Module.End ℂ (⨂[ℂ] _ : Fin 2, Eval ħ 0)}

/-- **Values of the exponents.** On the tensor product of two vectors of weights `m` and `n` of an
evaluation module the canonical solution of the identity is asymptotic to `(s₁ - s₂)^(ħmn/2)`. -/
theorem tendsto_eval (h : IsCanonicalQKZSolution CartanDatum.slTwo ħ 2 (fun _ _ => 1) ε 1 F)
    (μ : Fin 2 → ℤ) (v : Fin 2 → Eval ħ 0)
    (hv : ∀ k, v k ∈ Yangian.weightSpace CartanDatum.slTwo ħ (Eval ħ 0) fun _ => (μ k : ℂ))
    (φ : Module.Dual ℂ (⨂[ℂ] _ : Fin 2, Eval ħ 0)) :
    Tendsto (fun s => (s 0 - s 1) ^ (-ħ * (μ 0 * μ 1 / 2)) * φ (F s (tprod ℂ v)))
      (⨅ M, 𝓟 (qkzDomain ħ ε 1 M)) (𝓝 (φ (tprod ℂ v))) := by
  have h01 : (1 : Equiv.Perm (Fin 2)).symm 0 < (1 : Equiv.Perm (Fin 2)).symm 1 := by decide
  have ha : CartanDatum.slTwo.cartan 0 0 = 2 := CartanDatum.slTwo.cartan_diag 0
  have e (k : Fin 2) : (fun i => ∑ j, CartanDatum.slTwo.cartan i j * ((μ k : ℂ) / 2)) =
      fun _ => (μ k : ℂ) := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [ha, mul_div_cancel₀]
  have e' : rootForm CartanDatum.slTwo (fun _ => (μ 0 : ℂ) / 2) (fun _ => (μ 1 : ℂ) / 2) =
      μ 0 * μ 1 / 2 := by
    simp [rootForm, CartanDatum.pairing, ha, show CartanDatum.slTwo.d 0 = 1 from rfl]
    ring
  simpa [Fin.prod_univ_two, h01, h01.not_gt, e'] using
    h.tendsto (fun k _ => μ k / 2) v (fun k => e k ▸ hv k) φ

/-- **The condition on the Cartan subalgebra.** If the real part of `ħ` is positive then there is a
constant operator `N ≠ 0`, with `1 + N` invertible, such that the solution `F (1 + N)` of the
equations of two evaluation modules is, as `F` is, a function that tends to `1` in the domain times
the powers `(s₁ - s₂)^(ħmn/2)`.  So the asymptotics determine the canonical solution only among the
solutions that commute with the Cartan subalgebra. -/
theorem exists_ne_zero_tendsto (hħ : 0 < ħ.re)
    (hF : IsCanonicalQKZSolution CartanDatum.slTwo ħ 2 (fun _ _ => 1) ε 1 F) :
    ∃ N : Module.End ℂ (⨂[ℂ] _ : Fin 2, Eval ħ 0), N ≠ 0 ∧ IsUnit (1 + N) ∧
      IsAbelianQKZSolution CartanDatum.slTwo ħ 2 (fun _ _ => 1) ε (fun s => F s * (1 + N)) ∧
      ∀ (μ : Fin 2 → ℤ) (v : Fin 2 → Eval ħ 0),
        (∀ k, v k ∈ Yangian.weightSpace CartanDatum.slTwo ħ (Eval ħ 0) fun _ => (μ k : ℂ)) →
        ∀ φ : Module.Dual ℂ (⨂[ℂ] _ : Fin 2, Eval ħ 0),
          Tendsto (fun s => (s 0 - s 1) ^ (-ħ * (μ 0 * μ 1 / 2)) * φ (F s ((1 + N) (tprod ℂ v))))
            (⨅ M, 𝓟 (qkzDomain ħ ε 1 M)) (𝓝 (φ (tprod ℂ v))) :=
  ⟨AbelianQKZ.lowering ħ, AbelianQKZ.lowering_ne_zero, AbelianQKZ.isUnit_one_add_lowering,
    isAbelianQKZSolution_mul hF.1 (fun φ t => Subalgebra.algebraMap_mem
      (AbelianQKZ.meromorphicFunctions (Fin 2 → ℂ)) (φ ((1 + AbelianQKZ.lowering ħ) t)))
      fun _ _ => rfl,
    AbelianQKZ.tendsto_mul_one_add_lowering hħ
      (AbelianQKZ.tendsto_qkzZone_iff.1 tendsto_id 0 1 zero_lt_one).1 (tendsto_eval hF)⟩

/-- **The domain.** For `ħ = -1 + i` and the sign `-` the points `(N (1 - 2i), 0)` are in the domains
of the identity for large `N`, but not for `+`, where the second condition fails.  So at these points
the canonical solution for `-` is asymptotic to `(s₁ - s₂)^(ħ/2)` on two vectors of highest
weight. -/
theorem mem_qkzDomain_values :
    ((∀ M, ∀ᶠ N : ℕ in atTop,
        ![(N : ℂ) * (1 - 2 * Complex.I), 0] ∈ qkzDomain (-1 + Complex.I) false 1 M) ∧
      ∀ N : ℕ, ![(N : ℂ) * (1 - 2 * Complex.I), 0] ∉ qkzDomain (-1 + Complex.I) true 1 0) ∧
    ∀ F : (Fin 2 → ℂ) → Module.End ℂ (⨂[ℂ] _ : Fin 2, Eval (-1 + Complex.I) 0),
      IsCanonicalQKZSolution CartanDatum.slTwo (-1 + Complex.I) 2 (fun _ _ => 1) false 1 F →
      ∀ φ : Module.Dual ℂ (⨂[ℂ] _ : Fin 2, Eval (-1 + Complex.I) 0),
        Tendsto (fun N : ℕ => ((N : ℂ) * (1 - 2 * Complex.I)) ^ ((1 - Complex.I) / 2) *
            φ (F ![(N : ℂ) * (1 - 2 * Complex.I), 0] (tprod ℂ fun _ => topVector _ 0)))
          atTop (𝓝 (φ (tprod ℂ fun _ => topVector _ 0))) := by
  have key : ∀ M, ∀ᶠ N : ℕ in atTop,
      ![(N : ℂ) * (1 - 2 * Complex.I), 0] ∈ qkzDomain (-1 + Complex.I) false 1 M :=
    tendsto_iff.2 fun i j hij => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
        revert i j
        decide
      simpa using tendsto_natCast_atTop_atTop
  refine ⟨⟨key, fun N h => ?_⟩, fun F hF φ => ?_⟩
  · have h := (h 0 1 zero_lt_one).2 (by simp)
    have e : (((N : ℂ) * (1 - 2 * Complex.I) - 0) /
        (-Complex.I * (-1 + Complex.I).im * (-1 + Complex.I))).re = -(N / 2) := by
      have h1 : -Complex.I * (-1 + Complex.I).im * (-1 + Complex.I) = 1 + Complex.I := by
        simp [mul_add]
        ring
      rw [h1, sub_zero, Complex.div_re]
      simp [Complex.normSq_apply]
      ring
    have := e.symm.trans_gt h
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  · have := (tendsto_eval hF (fun _ => 1) (fun _ => topVector _ 0)
      (fun _ => AbelianQKZ.mem_weightSpace_eval_iff.2 (by simp [topVector])) φ).comp
        (tendsto_iInf.2 fun M => tendsto_principal.2 (key M))
    simpa [Function.comp_def, div_eq_mul_inv, sub_eq_add_neg, add_comm] using this

/-- **Both variables.** `A₁(s + e₂) A₂(s) = 1`, here for `R(z) = z` on two lines, so that solutions
for two evaluation modules do not change when `1` is added to both variables. -/
theorem ae_add_one_eval :
    (∀ s : Fin 2 → ℂ, s 0 - s 1 ≠ 1 →
      qkzCoeff (V := fun _ : Fin 2 => ℂ) (fun _ _ z => algebraMap ℂ _ z) 0 (s + Pi.single 1 1) *
        qkzCoeff (V := fun _ : Fin 2 => ℂ) (fun _ _ z => algebraMap ℂ _ z) 1 s = 1) ∧
    ∀ F, IsAbelianQKZSolution CartanDatum.slTwo (1 + Complex.I) 2 (fun _ _ => 1) true
      (V := fun _ : Fin 2 => Eval (1 + Complex.I) 0) F → ∀ᵐ s, F (s + 1) = F s := by
  refine ⟨fun s hs => ?_, fun F hF => ae_add_one hF (by simp) isTCartanInverse_slTwo⟩
  have hp (z : ℂ) : onFactors (V := fun _ : Fin 2 => ℂ) zero_ne_one (algebraMap ℂ _ z) =
      algebraMap ℂ _ z := (AbelianQKZ.pairSlot zero_ne_one).commutes z
  have e : (s + Pi.single 1 1 : Fin 2 → ℂ) 0 - (s + Pi.single 1 1 : Fin 2 → ℂ) 1 =
      s 0 - s 1 - 1 := by
    simp
    ring
  rw [(qkzCoeff_two _ _).1, (qkzCoeff_two _ _).2, e, hp, Ring.mul_inverse_cancel _
    ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 hs)).map _)]

/-- **Example.** For `ħ = 1 + i` the canonical solution of the identity on two evaluation modules
exists, and on the tensor of two vectors of highest weight it is asymptotic to `(s₁ - s₂)^(ħ/2)`. -/
theorem exists_tendsto_eval :
    ∃ F, IsCanonicalQKZSolution CartanDatum.slTwo (1 + Complex.I) 2 (fun _ _ => 1) true 1
        (V := fun _ : Fin 2 => Eval (1 + Complex.I) 0) F ∧
      ∀ φ : Module.Dual ℂ (⨂[ℂ] _ : Fin 2, Eval (1 + Complex.I) 0),
        Tendsto (fun s => (s 0 - s 1) ^ (-(1 + Complex.I) / 2) *
            φ (F s (tprod ℂ fun _ => topVector (1 + Complex.I) 0)))
          (⨅ M, 𝓟 (qkzDomain (1 + Complex.I) true 1 M))
          (𝓝 (φ (tprod ℂ fun _ => topVector (1 + Complex.I) 0))) := by
  have : FiniteDimensional ℂ (Eval (1 + Complex.I) 0) :=
    inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
  have h := AbelianQKZ.isCanonicalQKZSolution_permSolution (ħ := 1 + Complex.I)
    (V := fun _ : Fin 2 => Eval (1 + Complex.I) 0) isTCartanInverse_slTwo (by simp) true 1
  refine ⟨_, h, fun φ => ?_⟩
  simpa [neg_div, div_eq_mul_inv] using tendsto_eval h (fun _ => 1) (fun _ => topVector _ 0)
    (fun _ => AbelianQKZ.mem_weightSpace_eval_iff.2 (by simp [topVector])) φ

/-- Two evaluation modules have exactly one canonical solution for `ħ = 1 + i`. -/
theorem existsUnique_isCanonicalQKZSolution_eval :
    ∃ F, IsCanonicalQKZSolution CartanDatum.slTwo (1 + Complex.I) 2 (fun _ _ => 1) true 1
        (V := fun _ : Fin 2 => Eval (1 + Complex.I) 0) F ∧
      ∀ G, IsCanonicalQKZSolution CartanDatum.slTwo (1 + Complex.I) 2 (fun _ _ => 1) true 1
        (V := fun _ : Fin 2 => Eval (1 + Complex.I) 0) G → G =ᵐ[volume] F := by
  have : FiniteDimensional ℂ (Eval (1 + Complex.I) 0) :=
    inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
  obtain ⟨F, h, -, hu⟩ := exists_isCanonicalQKZSolution (ħ := 1 + Complex.I)
    (V := fun _ : Fin 2 => Eval (1 + Complex.I) 0) (by simp) isTCartanInverse_slTwo true 1
  exact ⟨F, h, hu⟩

/-- Far in the domain its values are determined at every point. -/
theorem exists_forall_eq_eval :
    ∃ F, IsCanonicalQKZSolution CartanDatum.slTwo (1 + Complex.I) 2 (fun _ _ => 1) true 1
        (V := fun _ : Fin 2 => Eval (1 + Complex.I) 0) F ∧
      ∀ G, IsCanonicalQKZSolution CartanDatum.slTwo (1 + Complex.I) 2 (fun _ _ => 1) true 1
        (V := fun _ : Fin 2 => Eval (1 + Complex.I) 0) G →
          ∃ M, ∀ s ∈ qkzDomain (1 + Complex.I) true 1 M, G s = F s :=
  existsUnique_isCanonicalQKZSolution_eval.imp fun _ h =>
    ⟨h.1, fun _ hG => exists_forall_eq isTCartanInverse_slTwo hG h.1⟩

/-- **Places that are not neighbours.** In the order `0, 2, 1` the index `0` precedes `1`, but for
three evaluation modules the exchange of `0` and `1` does not multiply the canonical solution by the
R-matrix of the loop algebra on these two factors. -/
theorem not_ae_inverse_mul_eq_onFactors {ħ : ℂ} (him : ħ.im ≠ 0) (hħ : ∀ n : ℤ, ħ ≠ n)
    {F G : (Fin 3 → ℂ) → Module.End ℂ (⨂[ℂ] _ : Fin 3, Eval ħ 0)}
    {R : ℂ → Module.End ℂ (LoopEval hħ 0 ⊗[ℂ] LoopEval hħ 0)}
    (hF : IsCanonicalQKZSolution CartanDatum.slTwo ħ 2 (fun _ _ => 1) (decide (0 < ħ.im))
      (Equiv.swap 1 2) F)
    (hG : IsCanonicalQKZSolution CartanDatum.slTwo ħ 2 (fun _ _ => 1) (decide (0 < ħ.im))
      (Equiv.swap 0 1 * Equiv.swap 1 2) G)
    (hR : QuantumAffine.IsCommutativeRMatrix CartanDatum.slTwo (qOf ħ) ħ 2 (fun _ _ => 1) R) :
    ¬ ∀ᵐ s, Ring.inverse (F s) * G s =
      onFactors (V := fun _ => Eval ħ 0) (zero_ne_one : (0 : Fin 3) ≠ 1)
        ((TensorProduct.congr (evalEquiv hħ 0 0) (evalEquiv hħ 0 0)).symm.conj
          (R (Complex.exp (2 * Real.pi * Complex.I * (s 0 - s 1))))) :=
  AbelianQKZ.not_ae_inverse_mul_eq_onFactors hħ him
    (GTLActionTests.isGTLAction_eval hħ fun r e => him (by simp [e])) hF hG hR

end Eval

end FurtherNotions.AbelianQKZSanity

end
