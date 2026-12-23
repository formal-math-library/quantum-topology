/-
Tests for the potential of a model knot solution.
-/
import Canon.Gauge.NahmPole.Knot.Model.Sanity
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Unique
import Canon.Published3.NahmPole.KnotAnsatz.Sanity
import Canon.Published3.NahmPole.KnotPotential

/-!
# Tests for the potential of a model knot solution

* For a compact simple group the fields of the ansatz of a potential are the model solution
  `KapustinWitten.IsModelKnotSolution`, and every model solution has the fields of a potential.
* Each label has exactly one potential, whichever root vectors are chosen.
* For `SU(2)` the definition is that of the source: `-Δv + |ζ|²ʳ exp (2 v) = 0` with its conditions.
  The solution in closed form is an example; the exact solution `-r log |ζ| - log y`, singular on
  the axis, is none.
* The Nahm pole has the potential `log y t₀`.
* Only the values above the boundary matter.  The `eₐ` have to be root vectors in the complexified
  Lie algebra.
-/

namespace Published3.KnotPotentialSanity

open KapustinWitten Filter Set
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff

universe u

section Model

variable {ι n : Type u} [Fintype ι] [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {α : ι → Matrix n n ℂ →ₗ[ℝ] ℝ}
  {e : ι → Matrix n n ℂ} {m : ι → ℕ} {Q : Coord → Matrix n n ℂ}

omit [Fintype n] [DecidableEq n] in
/-- The field of the roots in both notations. -/
theorem rootField_eq : rootField e α m Q = knotRootField α e m Q := by
  funext z
  simp only [rootField, knotRootField, Complex.mk_eq_add_mul_I]

/-- The Higgs field in both notations. -/
theorem higgs_eq :
    KapustinWitten.knotHiggs e α m Q = knotHiggs (knotRootField α e m Q) Q := by
  funext z
  simp only [KapustinWitten.knotHiggs, knotHiggs, ← rootField_eq, skewPart_apply, crossPart_apply]

omit [DecidableEq n] in
/-- The bracket of the two components across the knot. -/
theorem bracket_higgs (φ : Coord → Matrix n n ℂ) (z : Coord) :
    knotHiggs φ Q z 1 * knotHiggs φ Q z 2 - knotHiggs φ Q z 2 * knotHiggs φ Q z 1 =
      (Complex.I / 2) • (φ z * (φ z)ᴴ - (φ z)ᴴ * φ z) := by
  simp only [knotHiggs, Matrix.cons_val]
  simp only [smul_mul_smul_comm, mul_add, sub_mul, add_mul, mul_sub, smul_sub, smul_add]
  module

omit [Fintype ι] [DecidableEq n] in
/-- The potential does not change along the knot. -/
theorem fderiv_zero (hQ : ContDiffOn ℝ ∞ Q {z | 0 < z 3})
    (hinv : ∀ z w : Coord, 0 < z 3 → w 3 = z 3 → w 1 ^ 2 + w 2 ^ 2 = z 1 ^ 2 + z 2 ^ 2 → Q w = Q z)
    {z : Coord} (hz : 0 < z 3) : fderiv ℝ Q z (Pi.single 0 1) = 0 :=
  fderiv_eq_of_hasDerivAt_coordLine
    ((hQ.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt (by simp))
    ((hasDerivAt_const (0 : ℝ) (Q z)).congr_of_eventuallyEq (Eventually.of_forall fun s =>
      hinv z _ hz (by simp) (by simp)))

omit [Fintype ι] in
/-- The derivatives of a potential with values in the Cartan subalgebra lie there. -/
theorem fderiv_mem (hQ : ContDiffOn ℝ ∞ Q {z | 0 < z 3})
    (hmem : ∀ z : Coord, 0 < z 3 → Q z ∈ knotTorus G t) {z : Coord} (hz : 0 < z 3) (μ : Fin 4) :
    fderiv ℝ Q z (Pi.single μ 1) ∈ knotTorus G t := by
  have hc : Continuous fun s : ℝ => z + s • (Pi.single μ 1 : Coord) := by fun_prop
  refine (knotTorus G t).closed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_comp_coordLine
    ((hQ.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt (by simp)) μ).tendsto_slope_zero ?_
  have h1 : ∀ᶠ s : ℝ in 𝓝[≠] 0, z + s • (Pi.single μ 1 : Coord) ∈ {w : Coord | 0 < w 3} :=
    (hc.tendsto' 0 z (by simp)).eventually_mem (isOpen_upper.mem_nhds hz)
      |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [h1] with s hs
  simp only [zero_add, zero_smul, add_zero]
  exact Submodule.smul_mem _ _ (sub_mem (hmem _ hs) (hmem _ hz))

/-- **The fields of a potential are the model solution.** -/
theorem isModelKnotSolution (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)
    (P : IsKnotPotential G t H α e m Q) :
    IsModelKnotSolution G t H (knotConnection Q) (knotHiggs (knotRootField α e m Q) Q) := by
  have hroot : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X * t 0 = t 0 * X →
      X * e a - e a * X = ((α a X : ℂ) * Complex.I) • e a := fun a X hX hX' => by
    rw [P.root a X hX hX', mul_comm]
  have hV : ∀ z : Coord, 0 < z 3 → Q z ∈ knotTorus G t := fun z hz => mem_knotTorus.2 (P.mem z hz)
  have hd := fun z hz μ => fderiv_mem P.contDiffOn hV (z := z) hz μ
  have hW : ∀ z, rootField e α m Q z ∈ Submodule.span ℂ (Gauge.lieAlgebra G) := fun z =>
    sum_mem fun a _ => Submodule.smul_mem _ _ (P.root_mem a)
  obtain ⟨hA, hΦ⟩ := contDiffOn_knotFields (e := e) (Λ := α) (m := m) isOpen_upper P.contDiffOn
  rw [← higgs_eq]
  refine ⟨⟨ht, hH⟩, hA, hΦ, fun z hz => ⟨fun μ => ⟨?_, ?_⟩, ?_⟩, Q, P.contDiffOn, fun z hz =>
    ⟨(P.mem z hz).1, (P.mem z hz).2, fun w => P.invariant z w hz, P.scale z hz⟩, fun z hz hr => ?_,
    fun z hz => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun hr => ?_⟩⟩
  · fin_cases μ <;> simp [knotConnection]
    exacts [(mem_knotTorus.1 (hd z hz 2)).1, (mem_knotTorus.1 (hd z hz 1)).1]
  · fin_cases μ <;> simp [KapustinWitten.knotHiggs]
    exacts [(mem_knotTorus.1 (hd z hz 3)).1, (parts_mem hG (hW z)).1, (parts_mem hG (hW z)).2]
  · refine (jetEquations_knotFields hG ht hroot isOpen_upper P.contDiffOn P.mem
      (fun w hw => fderiv_zero P.contDiffOn P.invariant hw) hz).2 ?_
    rw [higgs_eq, bracket_higgs, ← neg_smul, ← P.laplace z hz]
    simp [add_assoc]
  · simpa only [Complex.norm_def, Complex.normSq_mk, ← sq] using P.tendsto z hz hr
  · rw [rootField_eq_conj hroot P.sum_root hH.1 hH.2.1 P.label (P.mem z hz).1 (P.mem z hz).2 hr]
    exact skewPart_sub_crossPart _

/-- **The model solution has the fields of a potential**, for any choice of the root vectors. -/
theorem exists_isKnotPotential (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)
    (hmem : ∀ a, e a ∈ Submodule.span ℂ (Gauge.lieAlgebra G))
    (hroot : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X * t 0 = t 0 * X →
      X * e a - e a * X = (Complex.I * α a X) • e a)
    (hsum : ∑ a, e a = t 1 - Complex.I • t 2) (hlabel : ∀ a, α a H = m a)
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (h : IsModelKnotSolution G t H A Φ) :
    ∃ Q : Coord → Matrix n n ℂ, IsKnotPotential G t H α e m Q ∧ ∀ z : Coord, 0 < z 3 →
      A z = knotConnection Q z ∧ Φ z = knotHiggs (knotRootField α e m Q) Q z := by
  obtain ⟨-, -, hΦs, heq, Q, hQ, hprop, hbd, hform⟩ := h
  have hskew : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), Xᴴ = -X := fun X hX =>
    Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX)
  have hroot' : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X * t 0 = t 0 * X →
      X * e a - e a * X = ((α a X : ℂ) * Complex.I) • e a := fun a X hX hX' => by
    rw [hroot a X hX hX', mul_comm]
  have hinv : ∀ z w : Coord, 0 < z 3 → w 3 = z 3 → w 1 ^ 2 + w 2 ^ 2 = z 1 ^ 2 + z 2 ^ 2 →
      Q w = Q z := fun z w hz => (hprop z hz).2.2.1 w
  have hfields : ∀ z : Coord, 0 < z 3 →
      A z = knotConnection Q z ∧ Φ z = KapustinWitten.knotHiggs e α m Q z := by
    intro z hz
    obtain ⟨⟨a0, a3, p3, a1, a2, p0⟩, -⟩ := hform z hz
    refine ⟨funext fun μ => by fin_cases μ <;> simp [knotConnection, a0, a1, a2, a3],
      eqOn_upper_of_eqOn_offPlane hΦs.continuousOn
        (contDiffOn_knotFields isOpen_upper hQ).2.continuousOn (fun w hw hr => ?_) z hz⟩
    obtain ⟨⟨-, -, q3, -, -, q0⟩, hW⟩ := hform w hw
    have hW' : Φ w 1 - Complex.I • Φ w 2 = rootField e α m Q w := (hW hr).trans
      (rootField_eq_conj hroot' hsum hH.1 hH.2.1 hlabel (hprop w hw).1 (hprop w hw).2.1 hr)
    obtain ⟨h1, h2⟩ := parts_sub (n := n) (hskew _ ((heq w hw).1 1).2) (hskew _ ((heq w hw).1 2).2)
    rw [hW'] at h1 h2
    funext μ
    fin_cases μ <;> simp [KapustinWitten.knotHiggs, q0, q3, h1, h2]
  have hjet : ∀ {f g : Coord → Fin 4 → Matrix n n ℂ}, (∀ w : Coord, 0 < w 3 → f w = g w) →
      ∀ z : Coord, 0 < z 3 → jet f z = jet g z := fun {f g} hfg z hz => by
    refine Prod.ext (hfg z hz) (funext₂ fun μ ν => ?_)
    have he : (fun w => f w ν) =ᶠ[𝓝 z] fun w => g w ν :=
      eventually_of_mem (isOpen_upper.mem_nhds hz) fun w hw => congrFun (hfg w hw) ν
    exact DFunLike.congr_fun he.fderiv_eq _
  refine ⟨Q, ⟨hmem, hroot, hsum, hlabel, hQ, fun z hz => ⟨(hprop z hz).1, (hprop z hz).2.1⟩, hinv,
    fun z hz => (hprop z hz).2.2.2, fun z hz hr => ?_, fun z hz => ?_⟩,
    fun z hz => by rw [← higgs_eq]; exact hfields z hz⟩
  · simpa only [Complex.norm_def, Complex.normSq_mk, ← sq] using hbd z hz hr
  · have hkw := (heq z hz).2
    rw [hjet (fun w hw => (hfields w hw).1) z hz, hjet (fun w hw => (hfields w hw).2) z hz] at hkw
    have := (jetEquations_knotFields hG ht hroot' isOpen_upper hQ
      (fun w hw => ⟨(hprop w hw).1, (hprop w hw).2.1⟩)
      (fun w hw => fderiv_zero hQ hinv hw) hz).1 hkw
    rw [higgs_eq, bracket_higgs, ← neg_smul] at this
    simpa [add_assoc] using this

/-- **Uniqueness.**  Two potentials for a label agree above the boundary, also if the root vectors
are chosen differently. -/
theorem unique {ι' : Type u} [Fintype ι'] {α' : ι' → Matrix n n ℂ →ₗ[ℝ] ℝ} {e' : ι' → Matrix n n ℂ}
    {m' : ι' → ℕ} {Q' : Coord → Matrix n n ℂ} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)
    (P : IsKnotPotential G t H α e m Q) (P' : IsKnotPotential G t H α' e' m' Q') {z : Coord}
    (hz : 0 < z 3) : Q' z = Q z := by
  have hd := fun {w : Coord} (hw : 0 < w 3) =>
    (P.contDiffOn.contDiffAt (isOpen_upper.mem_nhds hw)).differentiableAt (by simp)
  have hd' := fun {w : Coord} (hw : 0 < w 3) =>
    (P'.contDiffOn.contDiffAt (isOpen_upper.mem_nhds hw)).differentiableAt (by simp)
  have h0 : ∀ w : Coord, 0 < w 3 → fderiv ℝ (Q' - Q) w = 0 := fun w hw => by
    obtain ⟨hA, hΦ⟩ := eq_of_isModelKnotSolution hG ht hH (isModelKnotSolution hG ht hH P)
      (isModelKnotSolution hG ht hH P') hw
    have hμ : ∀ μ, fderiv ℝ Q' w (Pi.single μ 1) = fderiv ℝ Q w (Pi.single μ 1) := fun μ => by
      fin_cases μ
      exacts [(fderiv_zero P'.contDiffOn P'.invariant hw).trans
          (fderiv_zero P.contDiffOn P.invariant hw).symm,
        neg_injective (congrFun hA 2), congrFun hA 1, congrFun hΦ 0]
    refine ((hd' hw).hasFDerivAt.sub (hd hw).hasFDerivAt).fderiv.trans (sub_eq_zero.2 ?_)
    exact ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun μ => LinearMap.ext_ring (hμ μ))
  have hconv : Convex ℝ {w : Coord | 0 < w 3} :=
    convex_halfSpace_gt (LinearMap.proj (3 : Fin 4)).isLinear 0
  have hc : ∀ w : Coord, 0 < w 3 → Q' w - Q w = Q' z - Q z := fun w hw =>
    isOpen_upper.is_const_of_fderiv_eq_zero hconv.isPreconnected
      (fun x hx => ((hd' hx).sub (hd hx)).differentiableWithinAt) h0 hw hz
  let b : Coord := ![0, 1, 0, 0]
  have hlim := (P'.tendsto b rfl (by simp [b])).sub (P.tendsto b rfl (by simp [b]))
  have hne : (𝓝[{w : Coord | 0 < w 3}] b).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto
      (f := fun s : ℝ => ![0, 1, 0, s]) (b := 𝓝[>] 0)
      ((Continuous.tendsto' (continuous_pi fun μ => ?_) 0 b rfl).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun s hs => hs))
    fin_cases μ
    exacts [continuous_const, continuous_const, continuous_const, continuous_id]
  rw [sub_zero] at hlim
  refine sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [← hc w hw]
  abel

/-- A function that agrees with a potential above the boundary is a potential. -/
theorem congr {Q' : Coord → Matrix n n ℂ} (P : IsKnotPotential G t H α e m Q)
    (h : ∀ z : Coord, 0 < z 3 → Q' z = Q z) : IsKnotPotential G t H α e m Q' := by
  have he : ∀ z : Coord, 0 < z 3 → Q' =ᶠ[𝓝 z] Q := fun z hz =>
    eventually_of_mem (isOpen_upper.mem_nhds hz) h
  refine ⟨P.root_mem, P.root, P.sum_root, P.label, P.contDiffOn.congr h, fun z hz => ?_,
    fun z w hz h1 h2 => ?_, fun z hz c hc => ?_, fun z hz hr => ?_, fun z hz => ?_⟩
  · rw [h z hz]
    exact P.mem z hz
  · rw [h z hz, h w (h1 ▸ hz), P.invariant z w hz h1 h2]
  · rw [h z hz, h _ (mul_pos hc hz), P.scale z hz c hc]
  · refine (P.tendsto z hz hr).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [h w hw]
  · have h1 : ∀ μ : Fin 4, (fun w => fderiv ℝ Q' w (Pi.single μ 1)) =ᶠ[𝓝 z]
        fun w => fderiv ℝ Q w (Pi.single μ 1) := fun μ =>
      eventually_of_mem (isOpen_upper.mem_nhds hz) fun w hw =>
        DFunLike.congr_fun (he w hw).fderiv_eq _
    have h2 : knotRootField α e m Q' z = knotRootField α e m Q z := by
      simp only [knotRootField, h z hz]
    simp only [(h1 _).fderiv_eq, h2, P.laplace z hz]

/-- **Existence.**  Each label has a potential. -/
theorem exists_potential (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) :
    ∃ (ι : Type u) (_ : Fintype ι) (α : ι → Matrix n n ℂ →ₗ[ℝ] ℝ) (e : ι → Matrix n n ℂ) (m : ι → ℕ)
      (Q : Coord → Matrix n n ℂ), IsKnotPotential G t H α e m Q := by
  obtain ⟨ι, _, e, α, m, h, D⟩ := exists_rootData hG ht hH
  obtain ⟨A, Φ, hM, -⟩ := exists_unique_modelKnotSolution hG ht hH
  obtain ⟨Q, hQ, -⟩ := exists_isKnotPotential hG ht hH D.mem
    (fun a X hX hX' => by rw [D.eigen a X hX hX', mul_comm]) D.sum D.weight hM
  exact ⟨ι, inferInstance, α, e, m, Q, hQ⟩

end Model
section SU2

open SU2Knot KnotAnsatzSanity

/-- The coordinate on the potentials of `SU(2)`. -/
noncomputable def coordinate : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (-root)

theorem potential_eq (v : Coord → ℝ) (z : Coord) : potential v z = -v z • diagonalTriple 0 := by
  rw [potential, diagonalTriple_eq.1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem coordinate_smul (a : ℝ) : coordinate (a • diagonalTriple 0) = -a := by
  have h : coordinate (a • diagonalTriple 0) = -root (a • diagonalTriple 0) := rfl
  rw [h, diagonalTriple_eq.1]
  simp [root]
  ring

theorem smul_injective {a b : ℝ} (h : a • diagonalTriple 0 = b • diagonalTriple 0) : a = b := by
  have := congrArg coordinate h
  rwa [coordinate_smul, coordinate_smul, neg_inj] at this

/-- The equation of the potential for `SU(2)`. -/
theorem laplace_su2_iff (r : ℕ) {v : Coord → ℝ} {z : Coord} (hv : ContDiffAt ℝ 2 v z) :
    ∑ μ ∈ {1, 2, 3},
        fderiv ℝ (fun w => fderiv ℝ (potential v) w (Pi.single μ 1)) z (Pi.single μ 1) =
        -(Complex.I / 2) • (field r v z * (field r v z)ᴴ - (field r v z)ᴴ * field r v z) ↔
      -∑ μ ∈ {1, 2, 3}, fderiv ℝ (fun w => fderiv ℝ v w (Pi.single μ 1)) z (Pi.single μ 1) +
        ‖(⟨z 1, z 2⟩ : ℂ)‖ ^ (2 * r) * Real.exp (2 * v z) = 0 := by
  set T : Matrix (Fin 2) (Fin 2) ℂ := !![-(Complex.I / 2), 0; 0, Complex.I / 2] with hT
  have hd : ∀ᶠ w in nhds z, ∀ u : Coord, fderiv ℝ (potential v) w u = fderiv ℝ v w u • T :=
    (hv.eventually (by simp)).mono fun w hw => fderiv_potential (hw.differentiableAt (by simp))
  have hdd : ∀ u : Coord, fderiv ℝ (fun w => fderiv ℝ (potential v) w u) z u =
      fderiv ℝ (fun w => fderiv ℝ v w u) z u • T := fun u => by
    have h1 : (fun w => fderiv ℝ (potential v) w u) =ᶠ[nhds z] fun w => fderiv ℝ v w u • T :=
      hd.mono fun w hw => hw u
    rw [h1.fderiv_eq]
    exact congrArg (fun M : Coord →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => M u)
      (((fderiv_fderiv hv u u).1.hasFDerivAt.smul_const T).fderiv)
  simp only [hdd, ← Finset.sum_smul]
  set L := ∑ μ ∈ {1, 2, 3}, fderiv ℝ (fun w => fderiv ℝ v w (Pi.single μ 1)) z (Pi.single μ 1)
  have hE : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [field_su2]
  set c := (⟨z 1, z 2⟩ : ℂ) ^ r * Real.exp (v z)
  have hc : c * star c = ((‖(⟨z 1, z 2⟩ : ℂ)‖ ^ (2 * r) * Real.exp (2 * v z) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_pow, ← pow_mul, mul_comm r 2,
      ← Real.exp_nat_mul]
    norm_cast
  set k := ‖(⟨z 1, z 2⟩ : ℂ)‖ ^ (2 * r) * Real.exp (2 * v z)
  have hR : -(Complex.I / 2) • (c • !![0, 1; 0, 0] * (c • !![0, 1; 0, 0])ᴴ -
      (c • !![0, 1; 0, 0])ᴴ * c • !![0, 1; 0, 0]) = k • T := by
    rw [Matrix.conjTranspose_smul, hE, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (star c),
      hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hT, -smul_eq_mul] <;> simp <;> ring
  rw [hR, neg_add_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).im) h
  simpa [hT] using this

/-- **The case of the source.**  For `SU(2)` with `t₀ = i / 2 · diag (1, -1)` and the label `r t₀`
the function `-i v / 2 · diag (1, -1)` is the potential exactly if `v` is smooth for `y > 0`,
invariant under rotations and translations along the knot, changes by `-(r + 1) log c` under
scaling, approaches `-r log |ζ| - log y` at the boundary off the knot and solves
`-Δv + |ζ|²ʳ exp (2 v) = 0`. -/
theorem isKnotPotential_su2_iff (r : ℕ) (v : Coord → ℝ) :
    IsKnotPotential (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
        ((r : ℝ) • diagonalTriple 0) (fun _ : Unit => root) (fun _ => !![0, 1; 0, 0]) (fun _ => r)
        (potential v) ↔
      ContDiffOn ℝ ∞ v {z | 0 < z 3} ∧
      (∀ z w : Coord, 0 < z 3 → w 3 = z 3 → w 1 ^ 2 + w 2 ^ 2 = z 1 ^ 2 + z 2 ^ 2 → v w = v z) ∧
      (∀ z : Coord, 0 < z 3 → ∀ c : ℝ, 0 < c → v (c • z) = v z - (r + 1) * Real.log c) ∧
      (∀ z : Coord, z 3 = 0 → z 1 ^ 2 + z 2 ^ 2 ≠ 0 →
        Tendsto (fun w => v w - (-r * Real.log ‖(⟨w 1, w 2⟩ : ℂ)‖ - Real.log (w 3)))
          (𝓝[{w | 0 < w 3}] z) (𝓝 0)) ∧
      ∀ z : Coord, 0 < z 3 →
        -∑ μ ∈ {1, 2, 3}, fderiv ℝ (fun w => fderiv ℝ v w (Pi.single μ 1)) z (Pi.single μ 1) +
          ‖(⟨z 1, z 2⟩ : ℂ)‖ ^ (2 * r) * Real.exp (2 * v z) = 0 := by
  have hv : ∀ w, coordinate (potential v w) = v w := fun w => by
    rw [potential_eq, coordinate_smul, neg_neg]
  have hlim : ∀ w : Coord, potential v w - Real.log (w 3) • diagonalTriple 0 -
      Real.log ‖(⟨w 1, w 2⟩ : ℂ)‖ • (r : ℝ) • diagonalTriple 0 =
        -(v w - (-r * Real.log ‖(⟨w 1, w 2⟩ : ℂ)‖ - Real.log (w 3))) • diagonalTriple 0 := by
    intro w
    rw [potential_eq]
    module
  constructor
  · intro P
    have hs : ContDiffOn ℝ ∞ v {z | 0 < z 3} :=
      (coordinate.contDiff.comp_contDiffOn P.contDiffOn).congr fun w _ => (hv w).symm
    refine ⟨hs, fun z w hz h1 h2 => ?_, fun z hz c hc => ?_, fun z hz hr => ?_, fun z hz => ?_⟩
    · rw [← hv w, P.invariant z w hz h1 h2, hv]
    · have h := P.scale z hz c hc
      rw [potential_eq, potential_eq] at h
      have := smul_injective (a := -v (c • z)) (b := -v z + Real.log c * (1 + r))
        (h.trans (by module))
      linarith
    · have h := (coordinate.continuous.tendsto _).comp (P.tendsto z hz hr)
      rw [map_zero] at h
      refine h.congr fun w => ?_
      simp only [Function.comp_apply, hlim, coordinate_smul, neg_neg]
    · exact (laplace_su2_iff r ((hs.contDiffAt (isOpen_upper.mem_nhds hz)).of_le
        (WithTop.coe_le_coe.2 le_top))).1 (P.laplace z hz)
  · rintro ⟨hs, hinv, hscale, htend, hlap⟩
    have hroot : ∀ q : ℝ, root (q • diagonalTriple 0) = q := fun q => by
      have h : coordinate (q • diagonalTriple 0) = -root (q • diagonalTriple 0) := rfl
      rw [coordinate_smul, neg_inj] at h
      exact h.symm
    refine ⟨fun _ => ?_, fun _ X hX hX' => ?_, ?_, fun _ => hroot r, hs.smul contDiffOn_const,
      fun z hz => ⟨?_, ?_⟩, fun z w hz h1 h2 => ?_, fun z hz c hc => ?_, fun z hz hr => ?_,
      fun z hz => ?_⟩
    · rw [← diagonalTriple_eq.2]
      have h := fun a => Submodule.span_le_restrictScalars ℝ ℂ _ (diagonalTriple_mem a)
      exact sub_mem (h 1) (Submodule.smul_mem _ _ (h 2))
    · obtain ⟨q, rfl⟩ := KapustinWitten.Sanity.exists_smul_of_commute hX hX'
      rw [hroot, diagonalTriple_eq.1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      ring
    · simp [diagonalTriple_eq.2]
    · rw [potential_eq]
      exact Submodule.smul_mem _ _ (diagonalTriple_mem 0)
    · rw [potential_eq, smul_mul_assoc, mul_smul_comm]
    · rw [potential_eq, potential_eq, hinv z w hz h1 h2]
    · rw [potential_eq, potential_eq, hscale z hz c hc]
      module
    · have h := ((htend z hz hr).neg.smul_const (diagonalTriple 0))
      rw [neg_zero, zero_smul] at h
      exact h.congr fun w => (hlim w).symm
    · exact (laplace_su2_iff r ((hs.contDiffAt (isOpen_upper.mem_nhds hz)).of_le
        (WithTop.coe_le_coe.2 le_top))).2 (hlap z hz)

/-- Example: the Nahm pole, for the label zero. -/
theorem isKnotPotential_pole :
    IsKnotPotential (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple 0
      (fun _ : Unit => (2 : ℝ) • Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ 0 0)
      (fun _ => !![0, 1; 0, 0]) (fun _ => 0) fun z => Real.log (z 3) • diagonalTriple 0 := by
  have hlog : ContDiffOn ℝ ∞ (fun z : Coord => -Real.log (z 3)) {z | 0 < z 3} :=
    ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.log fun z hz => (ne_of_gt hz)).neg
  have hp : ∀ z : Coord, HasFDerivAt (fun w : Coord => w 3)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) z := hasFDerivAt_apply 3
  have h := (isKnotPotential_su2_iff 0 fun z => -Real.log (z 3)).2 ⟨hlog,
    fun z w _ h _ => by simp [h], fun z hz c hc => ?_,
    fun z _ _ => by simpa using tendsto_const_nhds, fun z hz => ?_⟩
  · have e : potential (fun z => -Real.log (z 3)) = fun z => Real.log (z 3) • diagonalTriple 0 := by
      funext z
      rw [potential_eq, neg_neg]
    rw [e, Nat.cast_zero, zero_smul] at h
    exact h
  · simp only [Pi.smul_apply, smul_eq_mul, Real.log_mul hc.ne' hz.ne', Nat.cast_zero]
    ring
  · have h1 : ∀ (w : Coord) (u : Coord), 0 < w 3 →
        fderiv ℝ (fun z : Coord => -Real.log (z 3)) w u = -((w 3)⁻¹ * u 3) := fun w u hw => by
      refine (congrArg (fun M : Coord →L[ℝ] ℝ => M u) ((hp w).log hw.ne').neg.fderiv).trans ?_
      simp
    have h2 : ∀ u : Coord, fderiv ℝ (fun w => fderiv ℝ (fun z : Coord => -Real.log (z 3)) w u) z u =
        (z 3 ^ 2)⁻¹ * u 3 ^ 2 := fun u => by
      have h3 : (fun w => fderiv ℝ (fun z : Coord => -Real.log (z 3)) w u) =ᶠ[𝓝 z]
          fun w => -((w 3)⁻¹ * u 3) :=
        eventually_of_mem (isOpen_upper.mem_nhds hz) fun w hw => h1 w u hw
      rw [h3.fderiv_eq]
      refine (congrArg (fun M : Coord →L[ℝ] ℝ => M u)
        (((hasDerivAt_inv hz.ne').comp_hasFDerivAt z (hp z)).mul_const (u 3)).neg.fderiv).trans ?_
      simp
      ring
    have h4 : Real.exp (2 * -Real.log (z 3)) = (z 3 ^ 2)⁻¹ := by
      rw [mul_neg, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hz, sq]
    simp only [h2, h4]
    simp

/-- Example: **the solution of the source** for the label `m t₀`.  With `R² = (x¹)² + (x²)² + y²`
the potential is `log P t₀` for `P = ((R + y)ᵐ⁺¹ - (R - y)ᵐ⁺¹) / (2 (m + 1))`. -/
theorem isKnotPotential_log_knotP (m : ℕ) :
    IsKnotPotential (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
      ((m : ℝ) • diagonalTriple 0) (fun _ : Unit => root) (fun _ => !![0, 1; 0, 0]) (fun _ => m)
      fun z => Real.log (knotP 1 m z) • diagonalTriple 0 := by
  have hP : ∀ {z : Coord}, 0 < z 3 → 0 < knotP 1 m z := fun hz => knotP_pos 1 le_rfl m hz
  have e : potential (fun z => -Real.log (knotP 1 m z)) =
      fun z => Real.log (knotP 1 m z) • diagonalTriple 0 := by
    funext z
    rw [potential_eq, neg_neg]
  rw [← e, isKnotPotential_su2_iff]
  refine ⟨((contDiffOn_knotP 1 m).log fun z hz => (hP hz).ne').neg, fun z w _ h3 h => ?_,
    fun z hz c hc => ?_, fun z hz hr => ?_, fun z hz => ?_⟩
  · simp only [knotP, knotR, h, h3]
  · rw [knotP_smul 1 m z hc, Real.log_mul (pow_pos hc _).ne' (hP hz).ne', Real.log_pow]
    push_cast
    ring
  · have h := (coordinate.continuous.tendsto _).comp (tendsto_knotP m hz hr)
    rw [map_zero] at h
    refine h.congr fun w => ?_
    rw [Function.comp_apply, smul_smul, ← sub_smul, ← sub_smul, coordinate_smul, Complex.norm_def,
      Complex.normSq_mk, ← sq, ← sq]
    ring
  · have h1 : ∀ (w : Coord) (μ : Fin 4), 0 < w 3 →
        fderiv ℝ (fun z => -Real.log (knotP 1 m z)) w (Pi.single μ 1) = -dq 1 m w μ := by
      intro w μ hw
      have h := ((hasFDerivAt_knotP 1 le_rfl m hw).log (hP hw).ne').neg.fderiv
      refine (DFunLike.congr_fun h _).trans ?_
      simp [covector_apply, dq, div_eq_inv_mul]
    have h2 : ∀ μ : Fin 4, fderiv ℝ (fun w => fderiv ℝ (fun z => -Real.log (knotP 1 m z)) w
        (Pi.single μ 1)) z (Pi.single μ 1) = -ddq 1 m z μ μ := fun μ => by
      have h3 : (fun w => fderiv ℝ (fun z => -Real.log (knotP 1 m z)) w (Pi.single μ 1)) =ᶠ[𝓝 z]
          fun w => -dq 1 m w μ :=
        eventually_of_mem (isOpen_upper.mem_nhds hz) fun w hw => h1 w μ hw
      rw [h3.fderiv_eq]
      refine (DFunLike.congr_fun (hasFDerivAt_dq 1 le_rfl m hz μ).neg.fderiv _).trans ?_
      simp [covector_apply]
    have h4 := knotP_laplace 1 le_rfl m hz
    have h5 : Real.exp (2 * -Real.log (knotP 1 m z)) = (knotP 1 m z ^ 2)⁻¹ := by
      rw [mul_neg, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (hP hz), sq]
    have h6 : ‖(⟨z 1, z 2⟩ : ℂ)‖ ^ (2 * m) = (z 1 ^ 2 + z 2 ^ 2) ^ m := by
      rw [pow_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk, ← sq, ← sq]
    have h7 := (hP hz).ne'
    simp only [h2, h5, h6]
    simp [ddq]
    field_simp
    linear_combination h4

/-- Example: only the values above the boundary matter, here for the Nahm pole. -/
theorem isKnotPotential_pole_congr (Q : Coord → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ z : Coord, 0 < z 3 → Q z = Real.log (z 3) • diagonalTriple 0) :
    IsKnotPotential (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple 0
      (fun _ : Unit => (2 : ℝ) • Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ 0 0)
      (fun _ => !![0, 1; 0, 0]) (fun _ => 0) Q :=
  congr isKnotPotential_pole h

/-- Non-example: a decomposition of `t₁ - i t₂` with summands outside of the complexified Lie
algebra. -/
theorem not_isKnotPotential_centre :
    ¬ IsKnotPotential (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple 0
      ![(2 : ℝ) • Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ 0 0, 0, 0]
      ![!![0, 1; 0, 0], 1, -1] (fun _ => 0) fun z => Real.log (z 3) • diagonalTriple 0 := by
  intro h
  have h1 : Submodule.span ℂ (Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) ≤
      LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ) := Submodule.span_le.2 fun X hX => by
    have hs : Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) = SU2Rep.su2 :=
      Gauge.lieAlgebra_specialUnitaryGroup_two
    rw [hs] at hX
    exact (SU2Rep.mem_su2_iff.1 hX).2
  simpa using h1 (h.root_mem 1)

/-- Non-example: a decomposition of `t₁ - i t₂` whose summands are no root vectors. -/
theorem not_isKnotPotential_sum :
    ¬ IsKnotPotential (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple 0
      (fun _ => (2 : ℝ) • Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ 0 0)
      ![!![0, 1; 1, 0], !![0, 0; -1, 0]] (fun _ => 0)
      fun z => Real.log (z 3) • diagonalTriple 0 := by
  intro h
  have h1 := congrFun (congrFun (h.root 0 _ (diagonalTriple_mem 0) rfl) 1) 0
  rw [diagonalTriple_eq.1] at h1
  simp [Complex.ext_iff] at h1
  norm_num at h1

/-- Non-example: the exact solution `v = -r log |ζ| - log y` of the equation of the source is
singular on the axis and gives no potential. -/
theorem not_isKnotPotential_exact {r : ℕ} (hr : r ≠ 0) :
    ¬ IsKnotPotential (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
      ((r : ℝ) • diagonalTriple 0) (fun _ : Unit => root) (fun _ => !![0, 1; 0, 0]) (fun _ => r)
      (potential fun z => -r * Real.log ‖(⟨z 1, z 2⟩ : ℂ)‖ - Real.log (z 3)) := by
  intro h
  have h1 := ((isKnotPotential_su2_iff r _).1 h).2.2.1 ![0, 0, 0, 1] (by simp) (Real.exp 1)
    (Real.exp_pos 1)
  have h0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
  simp [h0, hr] at h1

end SU2

end Published3.KnotPotentialSanity
