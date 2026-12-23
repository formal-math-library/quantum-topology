/-
Tests for local solutions with a Nahm pole.
-/
import Canon.Gauge.NahmPole.Chart.Sanity
import Canon.Gauge.NahmPole.Sanity
import Canon.Lemmas.Gauge.NahmPole.Components
import Canon.Lemmas.Gauge.NahmPole.Covariance.Coordinates
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.FurtherNotions.NahmPole.Quasiregular
import Canon.Lemmas.FurtherNotions.NahmPole.SpinHalfSolution
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.BlockEquation
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.GaugeChange
import Canon.Published3.Gauge.LocalNahmPole
import Canon.Published3.Gauge.NahmPoleField.Sanity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Tests for `Published3.KapustinWitten.IsLocalNahmPole`

* Values of the metric of a coframe.
* For a constant oriented coframe the connection zero and the Nahm pole are a local solution, for
  instance for the standard triples of `SU(2)` and of the unit quaternions.  The fields zero are one
  for the triple zero alone.
* At the boundary `y A` tends to zero and `y Φ` to `∑ tₐ eᵃ`.
* For a triple in a compact group that commutes with nothing but zero, such as a principal one, the
  boundary condition says no more than that the fields differ from the Nahm pole by terms less
  singular than `1 / y`.
* For `ϱ = 0` the tangential components of the connection and the normal component of the other form
  vanish at the boundary; the other components need not.  So `Φ = dy` is excluded.
* Where spin `1/2` occurs, a solution that differs from the Nahm pole by terms of size `y^(-1/2)` is
  excluded.
* On a compact four-manifold the solutions with a Nahm pole, in the sense of
  `KapustinWitten.IsNahmPole`, are those that are such local solutions near each boundary point.
* Fields that are not smooth, that do not solve the equations or that have no values in the Lie
  algebra are no such solutions; the triple must lie in the Lie algebra and satisfy the commutation
  relations, and the coframe must be smooth and oriented.
-/

namespace Published3.KapustinWitten
namespace LocalNahmPoleSanity

open _root_.KapustinWitten Asymptotics Filter
open scoped Bundle ContDiff Manifold Matrix Quaternion Topology

/-- Value: the metric of the coframe `dx¹, dx², dx³` is that of Euclidean space. -/
theorem productGram_one (z : Coord) : productGram (fun _ => 1) z = 1 := by
  simp [productGram, Matrix.fromBlocks_one]

/-- Value: the metric of the coframe `dx¹, dx² + x¹ dx³, dx³`. -/
theorem productGram_value (z : Coord) :
    productGram (fun x => !![1, 0, 0; 0, 1, x 0; 0, 0, 1]) z =
      !![1, 0, 0, 0; 0, 1, z 0, 0; 0, z 0, z 0 ^ 2 + 1, 0; 0, 0, 0, 1] := by
  have h0 : (finSumFinEquiv (m := 3) (n := 1)).symm 0 = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv (m := 3) (n := 1)).symm 1 = Sum.inl 1 := rfl
  have h2 : (finSumFinEquiv (m := 3) (n := 1)).symm 2 = Sum.inl 2 := rfl
  have h3 : (finSumFinEquiv (m := 3) (n := 1)).symm 3 = Sum.inr 0 := rfl
  have hz : (Fin.init z : Fin 3 → ℝ) 0 = z 0 := rfl
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [productGram, h0, h1, h2, h3, hz, Matrix.mul_apply, Fin.sum_univ_three, sq]

/-- Points with `y > 0` approach every boundary point. -/
theorem neBot_nhdsWithin {z₀ : Coord} (hz₀ : z₀ 3 = 0) : (𝓝[{z : Coord | 0 < z 3}] z₀).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto
    (f := fun s : ℝ => z₀ + Pi.single 3 s) (b := 𝓝[>] 0) ?_ ?_)
  · have h : Continuous fun s : ℝ => z₀ + (Pi.single 3 s : Coord) :=
      continuous_const.add (continuous_single (A := fun _ => ℝ) 3)
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [hz₀] using hs

section General

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}

/-- Property: for a constant coframe the equations have constant coefficients. -/
theorem divCoeff_productGram_const (E : Matrix (Fin 3) (Fin 3) ℝ) (s : Set Coord) (z : Coord) :
    divCoeff (productGram fun _ => E) s z = 0 := by
  funext ν
  simp [divCoeff, productGram]

/-- The equations with constant coefficients are the same in other linear coordinates. -/
theorem jetEquations_pull {J g g' : Matrix (Fin 4) (Fin 4) ℝ} (hJ : 0 < J.det)
    (hg : g = J * g' * Jᵀ) {A Φ : OneJet 𝔸} (h : jetEquations g' 0 A Φ = 0) :
    jetEquations g 0 (pullJet J 0 A) (pullJet J 0 Φ) = 0 := by
  have hhalf : ∀ p : Fin 4 → 𝔸, (2⁻¹ : ℝ) • pullOne J p = pullOne J ((2⁻¹ : ℝ) • p) := fun p =>
    funext fun μ => by simp [pullOne, Finset.smul_sum, smul_comm (2⁻¹ : ℝ)]
  have h1 := linearization_pull (c := 0) (c' := 0) (H := 0) hJ hg (by simp) (by simp)
    ((2⁻¹ : ℝ) • A.1) ((2⁻¹ : ℝ) • Φ.1) (A, Φ)
  rw [StatementNotions.jetEquations_eq_linearization_half] at h ⊢
  rw [show (pullJet J 0 A).1 = pullOne J A.1 from rfl,
    show (pullJet J 0 Φ).1 = pullOne J Φ.1 from rfl, hhalf, hhalf, h1]
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
  refine Prod.ext (funext₂ fun μ ν => ?_) h3
  simp only [Prod.fst_zero] at h2
  simp [pullTarget, h2, pullTwo]

/-- The coframe `e¹, e², e³, dy` of a constant coframe of the boundary, transposed. -/
def jacobian (E : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.reindex (finSumFinEquiv (m := 3) (n := 1)) (finSumFinEquiv (m := 3) (n := 1))
    (Matrix.fromBlocks E 0 0 1))ᵀ

/-- The Nahm pole of a constant coframe solves the equations. -/
theorem jetEquations_nahmPole_const (h : ∀ a, t a * t (a + 1) - t (a + 1) * t a = t (a + 2))
    {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : 0 < E.det) {z : Coord} (hz : 0 < z 3) :
    jetEquations (productGram (fun _ => E) z) 0 (jet (0 : Coord → Fin 4 → 𝔸) z)
      (jet (nahmPole t fun _ => E) z) = 0 := by
  have hdet : 0 < (jacobian E).det := by
    rwa [jacobian, Matrix.det_transpose, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
  have hg : productGram (fun _ => E) z = jacobian E * 1 * (jacobian E)ᵀ := by
    simp [productGram, jacobian, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.submatrix_mul_equiv]
  have e0 : (finSumFinEquiv (m := 3) (n := 1)).symm 0 = Sum.inl 0 := rfl
  have e1 : (finSumFinEquiv (m := 3) (n := 1)).symm 1 = Sum.inl 1 := rfl
  have e2 : (finSumFinEquiv (m := 3) (n := 1)).symm 2 = Sum.inl 2 := rfl
  have e3 : (finSumFinEquiv (m := 3) (n := 1)).symm 3 = Sum.inr 0 := rfl
  have hJ : ∀ μ, jacobian E μ 3 = (Pi.single 3 1 : Fin 4 → ℝ) μ := fun μ => by
    fin_cases μ <;> simp [jacobian, e0, e1, e2, e3]
  have hV : (Fin.snoc (fun b => ∑ a, E a b • t a) 0 : Fin 4 → 𝔸) =
      pullOne (jacobian E) (Fin.snoc t 0 : Fin 4 → 𝔸) := funext fun μ => by
    fin_cases μ <;> simp [pullOne, jacobian, Fin.sum_univ_four, Fin.sum_univ_three, Fin.snoc,
      Fin.castLT, Fin.castPred, e0, e1, e2, e3]
  have hjet : ∀ V : Fin 4 → 𝔸, jet (fun z : Coord => (z 3)⁻¹ • V) z =
      ((z 3)⁻¹ • V, Pi.single 3 (-(z 3 ^ 2)⁻¹ • V)) := fun V => by
    simpa using FurtherNotions.NahmPole.jet_smul_add_smul (v := V) (w := 0) (hasDerivAt_inv hz.ne')
      (hasDerivAt_const (z 3) (0 : ℝ))
  have h0 : jet (0 : Coord → Fin 4 → 𝔸) z = pullJet (jacobian E) 0 (jet 0 z) := by
    refine Prod.ext (funext fun μ => ?_) (funext₂ fun μ ν => ?_)
    · simp [jet, pullJet, pullOne]
    · simp [jet, pullJet, pullTwo]
  have hone : ∀ (c : ℝ) (V : Fin 4 → 𝔸),
      pullOne (jacobian E) (c • V) = c • pullOne (jacobian E) V := fun c V =>
    funext fun μ => by simp [pullOne, Finset.smul_sum, smul_comm c]
  have h1 : jet (nahmPole t fun _ => E) z =
      pullJet (jacobian E) 0 (jet (nahmPole t fun _ => 1) z) := by
    have hV1 : (Fin.snoc (fun b => ∑ a, (1 : Matrix (Fin 3) (Fin 3) ℝ) a b • t a) 0 : Fin 4 → 𝔸) =
        Fin.snoc t 0 := by simp [Matrix.one_apply]
    refine (hjet _).trans ((congrArg (pullJet (jacobian E) 0) (hjet _)).trans ?_).symm
    rw [hV, hV1]
    refine Prod.ext (hone _ _) (funext₂ fun μ ν => ?_)
    have h5 : ∀ V : Fin 4 → 𝔸, pullTwo (jacobian E) (Pi.single 3 V) μ ν =
        jacobian E μ 3 • pullOne (jacobian E) V ν := fun V => by
      rw [pullTwo, Finset.sum_eq_single 3 (fun κ _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
      simp [pullOne, Finset.smul_sum, smul_smul]
    show ∑ l, (0 : ℝ) • _ + pullTwo (jacobian E) (Pi.single 3 _) μ ν = _
    rw [h5, hJ, hone]
    rcases eq_or_ne μ 3 with rfl | hμ
    · simp
    · simp [hμ]
  rw [h0, h1]
  exact jetEquations_pull hdet hg (NahmPoleFieldSanity.jetEquations_nahmPole (h 0) (h 1) (h 2) hz)

/-- Property: the Nahm pole has no normal component. -/
theorem nahmPole_three (t : Fin 3 → 𝔸) (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (z : Coord) :
    nahmPole t e z 3 = 0 :=
  (congrArg _ (Fin.snoc_last (α := fun _ => 𝔸) _ _)).trans (smul_zero _)

/-- Property: the Nahm pole of a triple in the Lie algebra has values in the Lie algebra. -/
theorem nahmPole_mem (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (z : Coord) (μ : Fin 4) :
    nahmPole t e z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  induction μ using Fin.lastCases with
  | last => exact nahmPole_three t e z ▸ Submodule.zero_mem _
  | cast b =>
    refine Submodule.smul_mem _ _ ?_
    simpa using Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (ht a)

/-- Example: for a constant oriented coframe the connection zero and the Nahm pole are a local
solution with a Nahm pole. -/
theorem isLocalNahmPole_nahmPole (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (h : ∀ a, t a * t (a + 1) - t (a + 1) * t a = t (a + 2)) {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : 0 < E.det) (U : TopologicalSpace.Opens Coord) :
    IsLocalNahmPole G t (fun _ => E) U 0 (nahmPole t fun _ => E) where
  triple_mem := ht
  triple_bracket := h
  contDiffOn_coframe _ _ := contDiffOn_const
  det_coframe_pos _ _ _ := hE
  mem_lieAlgebra z _ _ μ := ⟨Submodule.zero_mem _, nahmPole_mem ht _ z μ⟩
  contDiffOn := ⟨contDiffOn_const, ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv
    fun z hz => (ne_of_gt hz.2)).smul contDiffOn_const⟩
  equations z _ hz := by
    rw [divCoeff_productGram_const]
    exact jetEquations_nahmPole_const h hE hz
  isBigO := ⟨1, one_pos, fun _ => by norm_num, fun K _ _ =>
    ⟨isBigO_zero _ _, by rw [sub_self]; exact isBigO_zero _ _⟩⟩
  tendsto_zero ℓ _ z₀ _ _ := by
    simp [nahmPole_three, tendsto_const_nhds]

/-- Property: at a boundary point `y A` tends to zero and `y Φ` to `∑ tₐ eᵃ`. -/
theorem tendsto_smul {e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {U : TopologicalSpace.Opens Coord}
    {A Φ : Coord → Fin 4 → 𝔸} (h : IsLocalNahmPole G t e U A Φ) {x : Fin 3 → ℝ}
    (hx : (Fin.snoc x 0 : Coord) ∈ U) :
    Tendsto (fun y : ℝ => y • A (Fin.snoc x y : Coord)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun y : ℝ => y • Φ (Fin.snoc x y : Coord)) (𝓝[>] 0)
        (𝓝 (Fin.snoc (fun b => ∑ a, e x a b • t a) 0 : Fin 4 → 𝔸)) := by
  obtain ⟨ε, hε, -, hK⟩ := h.isBigO
  let c : ℝ → Coord := fun y => Fin.snoc x y
  have hc : Continuous c := continuous_const.finSnoc continuous_id
  have h3 : ∀ y, c y 3 = y := fun y => Fin.snoc_last (α := fun _ => ℝ) y x
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hc.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hx))
  have hlim : ∀ f : Coord → Fin 4 → 𝔸,
      f =O[𝓟 (c '' Metric.closedBall 0 δ ∩ {z | 0 < z 3})] (fun z => z 3 ^ (ε - 1)) →
        Tendsto (fun y : ℝ => y • f (c y)) (𝓝[>] 0) (𝓝 0) := by
    intro f hf
    obtain ⟨C, hC⟩ := isBigO_principal.1 hf
    have h1 : ContinuousAt (fun y : ℝ => C * y ^ ε) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 ε (Or.inr hε.le))
    refine squeeze_zero_norm' ?_ (by
      simpa [Real.zero_rpow hε.ne'] using h1.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 0 hδ)]
      with y hy hyδ
    have hy0 : (0 : ℝ) < y := hy
    have h2 := hC (c y) ⟨⟨y, hyδ, rfl⟩, (h3 y).symm ▸ hy0⟩
    rw [h3, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] at h2
    calc ‖y • f (c y)‖ = y * ‖f (c y)‖ := by rw [norm_smul, Real.norm_of_nonneg hy0.le]
      _ ≤ y * (C * y ^ (ε - 1)) := mul_le_mul_of_nonneg_left h2 hy0.le
      _ = C * y ^ ε := by
          rw [mul_left_comm, ← Real.rpow_one_add' hy0.le (by linarith [hε.ne']), add_sub_cancel]
  obtain ⟨hA, hΦ⟩ := hK (c '' Metric.closedBall 0 δ) (Set.image_subset_iff.2 hδU)
    ((isCompact_closedBall 0 δ).image hc)
  refine ⟨hlim A hA, ?_⟩
  have h2 := (hlim _ hΦ).add_const (Fin.snoc (fun b => ∑ a, e x a b • t a) 0 : Fin 4 → 𝔸)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hinit : (Fin.init (c y) : Fin 3 → ℝ) = x := Fin.init_snoc (α := fun _ => ℝ) y x
  simp only [Pi.sub_apply, smul_sub, nahmPole, h3, hinit, smul_inv_smul₀ hy0, sub_add_cancel]
  rfl

/-- Property: on the flat half-space the fields zero are a local solution with a Nahm pole for the
triple zero alone. -/
theorem isLocalNahmPole_zero_iff : IsLocalNahmPole G t (fun _ => 1) ⊤ 0 0 ↔ t = 0 := by
  constructor
  · intro h
    have h0 : Tendsto (fun y : ℝ => y • (0 : Fin 4 → 𝔸)) (𝓝[>] 0) (𝓝 0) := by
      simp
    have h1 := tendsto_nhds_unique (tendsto_smul h (x := 0) trivial).2 h0
    funext b
    simpa [Matrix.one_apply] using (congrFun h1 b.castSucc)
  · rintro rfl
    have h0 : (Fin.snoc (fun _ => 0) 0 : Fin 4 → 𝔸) = 0 := funext <| Fin.lastCases
      (Fin.snoc_last (α := fun _ => 𝔸) _ _) fun b => Fin.snoc_castSucc (α := fun _ => 𝔸) _ _ b
    have h1 : nahmPole (0 : Fin 3 → 𝔸) (fun _ => 1) = 0 := by
      funext z
      simp [nahmPole, h0]
    simpa [h1] using isLocalNahmPole_nahmPole (G := G) (t := (0 : Fin 3 → 𝔸)) (E := 1)
      (fun _ => Submodule.zero_mem _) (by simp) (by simp) ⊤

end General

/-! ### The regular case -/

section Regular

open FurtherTheorems.NahmPole
open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-- Characterisation: in a compact group, for a triple that commutes with nothing but zero, such as
a principal one, a local solution with a Nahm pole is one that differs from the Nahm pole by terms
less singular than `1 / y`. -/
theorem isLocalNahmPole_iff_of_isQuasiregularTriple (hG : IsCompactUnitaryGroup G)
    (ht : IsQuasiregularTriple G t) {e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {U : TopologicalSpace.Opens Coord} {A Φ : Coord → Fin 4 → Matrix n n ℂ} :
    IsLocalNahmPole G t e U A Φ ↔
      ((∀ a b, ContDiffOn ℝ ∞ (fun z : Coord => e (Fin.init z) a b) (U ∩ {z | 0 ≤ z 3})) ∧
        ∀ z ∈ U, 0 ≤ z 3 → 0 < (e (Fin.init z)).det) ∧
      (∀ z ∈ U, 0 < z 3 → ∀ μ, A z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
        Φ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      (ContDiffOn ℝ ∞ A (U ∩ {z | 0 < z 3}) ∧ ContDiffOn ℝ ∞ Φ (U ∩ {z | 0 < z 3})) ∧
      (∀ z ∈ U, 0 < z 3 →
        jetEquations (productGram e z) (divCoeff (productGram e) U z) (jet A z) (jet Φ z) = 0) ∧
      ∃ ε > (0 : ℝ), ∀ K ⊆ (U : Set Coord), IsCompact K →
        A =O[𝓟 (K ∩ {z | 0 < z 3})] (fun z => z 3 ^ (ε - 1)) ∧
          (Φ - nahmPole t e) =O[𝓟 (K ∩ {z | 0 < z 3})] fun z => z 3 ^ (ε - 1) := by
  constructor
  · rintro ⟨-, -, h1, h2, h3, h4, h5, ⟨ε, hε, -, h6⟩, -⟩
    exact ⟨⟨h1, h2⟩, h3, h4, h5, ε, hε, h6⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5, ε, hε, h6⟩
    refine ⟨fun a => Submodule.subset_span (ht.1 a), fun a => ?_, h1, h2, h3, h4, h5,
      ⟨ε, hε, fun ⟨X, hX, hX0, hs⟩ =>
        (hX0 (FurtherNotions.NahmPole.eq_zero_of_spinHalf hG ht hX hs)).elim, h6⟩,
      fun ℓ hℓ z₀ hz₀ hz₀' => ?_⟩
    · fin_cases a
      exacts [ht.2.1.1, ht.2.1.2.1, ht.2.1.2.2]
    · have hzero : ∀ᶠ z in 𝓝[{z : Coord | 0 < z 3}] z₀, ∀ μ, ℓ (A z μ) = 0 ∧ ℓ (Φ z μ) = 0 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (U.isOpen.mem_nhds hz₀)]
          with z hz hzU μ
        exact ⟨FurtherNotions.NahmPole.apply_eq_zero hG ht ℓ hℓ (h3 z hzU hz μ).1,
          FurtherNotions.NahmPole.apply_eq_zero hG ht ℓ hℓ (h3 z hzU hz μ).2⟩
      exact ⟨fun a => tendsto_const_nhds.congr' (hzero.mono fun z hz => (hz _).1.symm),
        tendsto_const_nhds.congr' (hzero.mono fun z hz => (hz _).2.symm)⟩

/-- Example: the Nahm pole of the principal triple of `SU(2)`. -/
theorem isLocalNahmPole_standardTriple :
    IsLocalNahmPole (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      Gauge.PrincipalTripleSanity.standardTriple (fun _ => 1) ⊤ 0
      (nahmPole Gauge.PrincipalTripleSanity.standardTriple fun _ => 1) := by
  obtain ⟨hmem, ⟨h0, h1, h2⟩, -⟩ := Gauge.PrincipalTripleSanity.isPrincipalTriple_standardTriple
  refine isLocalNahmPole_nahmPole (fun a => Submodule.subset_span (hmem a)) (fun a => ?_)
    (by simp) ⊤
  fin_cases a
  exacts [h0, h1, h2]

end Regular

/-- Example: the Nahm pole of the triple `i / 2, j / 2, k / 2` in the unit quaternions. -/
theorem isLocalNahmPole_quaternion :
    IsLocalNahmPole (Submonoid.unitSphere ℍ[ℝ])
      ![⟨0, 1 / 2, 0, 0⟩, ⟨0, 0, 1 / 2, 0⟩, ⟨0, 0, 0, 1 / 2⟩] (fun _ => 1) ⊤ 0
      (nahmPole ![⟨0, 1 / 2, 0, 0⟩, ⟨0, 0, 1 / 2, 0⟩, ⟨0, 0, 0, 1 / 2⟩] fun _ => 1) := by
  have h0 : (⟨0, 1 / 2, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1 / 2, 0⟩ - ⟨0, 0, 1 / 2, 0⟩ * ⟨0, 1 / 2, 0, 0⟩ =
      ⟨0, 0, 0, 1 / 2⟩ := by ext <;> norm_num
  have h1 : (⟨0, 0, 1 / 2, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 0, 1 / 2⟩ - ⟨0, 0, 0, 1 / 2⟩ * ⟨0, 0, 1 / 2, 0⟩ =
      ⟨0, 1 / 2, 0, 0⟩ := by ext <;> norm_num
  have h2 : (⟨0, 0, 0, 1 / 2⟩ : ℍ[ℝ]) * ⟨0, 1 / 2, 0, 0⟩ - ⟨0, 1 / 2, 0, 0⟩ * ⟨0, 0, 0, 1 / 2⟩ =
      ⟨0, 0, 1 / 2, 0⟩ := by ext <;> norm_num
  have hmem : ∀ q : ℍ[ℝ], q.re = 0 → q ∈ Gauge.lieAlgebra (Submonoid.unitSphere ℍ[ℝ]) :=
    fun q hq r => by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [Quaternion.norm_exp]
      simp [hq]
  refine isLocalNahmPole_nahmPole (fun a => Submodule.subset_span (hmem _ ?_)) (fun a => ?_)
    (by simp) ⊤
  · fin_cases a <;> rfl
  · fin_cases a
    exacts [h0, h1, h2]

/-! ### Abelian fields -/

section Abelian

/-- Every real number lies in the Lie algebra of the group of all real numbers. -/
theorem mem_span_top (x : ℝ) : x ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid ℝ)) :=
  Submodule.subset_span fun _ => trivial

/-- Spin `1/2` does not occur under `ϱ = 0`. -/
theorem not_spinHalf_zero : ¬ ∃ X ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid ℝ)), X ≠ 0 ∧
    ∑ a, ((0 : Fin 3 → ℝ) a * ((0 : Fin 3 → ℝ) a * X - X * (0 : Fin 3 → ℝ) a) -
      ((0 : Fin 3 → ℝ) a * X - X * (0 : Fin 3 → ℝ) a) * (0 : Fin 3 → ℝ) a) = -(3 / 4 : ℝ) • X := by
  rintro ⟨X, -, hX, h⟩
  simp at h
  exact hX h

/-- The Nahm pole of `ϱ = 0` is zero. -/
theorem nahmPole_zero (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    nahmPole (0 : Fin 3 → ℝ) e = 0 := by
  funext z μ
  induction μ using Fin.lastCases with
  | last => exact nahmPole_three _ e z
  | cast b => simp [nahmPole]

/-- Example: for `ϱ = 0` the tangential components of `Φ` need not vanish at the boundary. -/
theorem isLocalNahmPole_tangential :
    IsLocalNahmPole ⊤ (0 : Fin 3 → ℝ) (fun _ => 1) ⊤ 0 fun _ => Pi.single 0 1 where
  triple_mem _ := mem_span_top _
  triple_bracket _ := by simp
  contDiffOn_coframe _ _ := contDiffOn_const
  det_coframe_pos _ _ _ := by simp
  mem_lieAlgebra _ _ _ _ := ⟨mem_span_top _, mem_span_top _⟩
  contDiffOn := ⟨contDiffOn_const, contDiffOn_const⟩
  equations z _ hz := by
    rw [productGram_one, divCoeff_productGram_const]
    refine Prod.ext (funext₂ fun μ ν => ?_) ?_ <;>
      simp [jetEquations, jet, starTwo, divergence, mul_comm]
  isBigO := ⟨1, one_pos, fun h => (not_spinHalf_zero h).elim, fun K _ _ =>
    ⟨isBigO_zero _ _, by
      simpa [nahmPole_zero] using isBigO_const_const (Pi.single 0 1 : Fin 4 → ℝ)
        (one_ne_zero (α := ℝ)) _⟩⟩
  tendsto_zero ℓ _ z₀ _ _ := by simp [tendsto_const_nhds]

/-- Non-example: for `ϱ = 0` the one-form `Φ = dy` is less singular than `1 / y` and solves the
equations, but its normal component does not vanish at the boundary. -/
theorem not_isLocalNahmPole_normal :
    ¬ IsLocalNahmPole ⊤ (0 : Fin 3 → ℝ) (fun _ => 1) ⊤ 0 fun _ => Pi.single 3 1 := fun h => by
  have := neBot_nhdsWithin (z₀ := 0) rfl
  simpa using (h.tendsto_zero (.id ℝ ℝ) (by simp) 0 trivial rfl).2

/-- Non-example: for `ϱ = 0` the tangential components of the connection vanish at the boundary. -/
theorem not_isLocalNahmPole_connection :
    ¬ IsLocalNahmPole ⊤ (0 : Fin 3 → ℝ) (fun _ => 1) ⊤ (fun _ => Pi.single 0 1) 0 := fun h => by
  have := neBot_nhdsWithin (z₀ := 0) rfl
  simpa using (h.tendsto_zero (.id ℝ ℝ) (by simp) 0 trivial rfl).1 0

/-- Example: for `ϱ = 0` the normal component of the connection may be singular, as in the flat
connection `y^(-1/2) dy`. -/
theorem isLocalNahmPole_sqrt :
    IsLocalNahmPole ⊤ (0 : Fin 3 → ℝ) (fun _ => 1) ⊤ (fun z => Pi.single 3 (Real.sqrt (z 3))⁻¹)
      0 := by
  have hA : (fun z : Coord => (Pi.single 3 (Real.sqrt (z 3))⁻¹ : Coord)) =
      fun z => (Real.sqrt (z 3))⁻¹ • Pi.single 3 1 := funext fun z => by simp [← Pi.single_smul]
  rw [hA]
  refine
    { triple_mem := fun _ => mem_span_top _
      triple_bracket := by simp
      contDiffOn_coframe := fun _ _ => contDiffOn_const
      det_coframe_pos := by simp
      mem_lieAlgebra := fun _ _ _ _ => ⟨mem_span_top _, mem_span_top _⟩
      contDiffOn := ⟨?_, contDiffOn_const⟩
      equations := fun z _ hz => ?_
      isBigO := ⟨1 / 2, one_half_pos, fun h => (not_spinHalf_zero h).elim, fun K _ _ => ⟨?_, ?_⟩⟩
      tendsto_zero := fun ℓ _ z₀ _ _ => ?_ }
  · exact ((((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn).sqrt fun z hz => ne_of_gt hz.2).inv
      fun z hz => (Real.sqrt_pos.2 hz.2).ne').smul contDiffOn_const
  · rw [productGram_one, divCoeff_productGram_const]
    have h1 := FurtherNotions.NahmPole.jet_smul_add_smul (v := (Pi.single 3 1 : Coord)) (w := 0)
      (FurtherNotions.NahmPole.hasDerivAt_inv_sqrt hz) (hasDerivAt_const (z 3) (0 : ℝ))
    simp only [smul_zero, add_zero] at h1
    rw [h1]
    refine Prod.ext (funext₂ fun μ ν => ?_) ?_
    · fin_cases μ <;> fin_cases ν <;> simp [jetEquations, jet, starTwo]
    · simp [jetEquations, jet, divergence]
  · refine isBigO_principal.2 ⟨1, fun z hz => ?_⟩
    have h3 : (0 : ℝ) < z 3 := hz.2
    rw [norm_smul, Pi.norm_single, norm_one, mul_one, one_mul, Real.sqrt_eq_rpow,
      ← Real.rpow_neg h3.le]
    norm_num
  · rw [nahmPole_zero, sub_zero]
    exact isBigO_zero _ _
  · refine ⟨fun a => ?_, by simp [tendsto_const_nhds]⟩
    have h1 : (Pi.single 3 1 : Coord) a.castSucc = 0 :=
      Pi.single_eq_of_ne (Fin.castSucc_ne_last a) _
    simp [h1, tendsto_const_nhds]

/-- Non-example: the flat connection `dy / y` is too singular at the boundary. -/
theorem not_isLocalNahmPole_inv :
    ¬ IsLocalNahmPole ⊤ (0 : Fin 3 → ℝ) (fun _ => 1) ⊤ (fun z => Pi.single 3 (z 3)⁻¹) 0 := by
  intro h
  have h1 := ((continuous_apply (3 : Fin 4)).tendsto _).comp (tendsto_smul h (x := 0) trivial).1
  refine zero_ne_one (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h3 : (Fin.snoc (0 : Fin 3 → ℝ) y : Coord) 3 = y := Fin.snoc_last (α := fun _ => ℝ) y _
  simp [h3, ne_of_gt (Set.mem_Ioi.1 hy)]

/-- Non-example: the one-form `x¹ dx¹` has no pole, but it does not solve the equations. -/
theorem not_isLocalNahmPole_linear :
    ¬ IsLocalNahmPole ⊤ (0 : Fin 3 → ℝ) (fun _ => 1) ⊤ 0 fun z => Pi.single 0 (z 0) := by
  intro h
  have h1 := congrArg Prod.snd (h.equations (fun _ => 1) trivial one_pos)
  rw [productGram_one, divCoeff_productGram_const] at h1
  have h2 : fderiv ℝ (fun v : Coord => v 0) (fun _ => 1) = ContinuousLinearMap.proj 0 :=
    (ContinuousLinearMap.proj 0 : Coord →L[ℝ] ℝ).fderiv
  simp [jetEquations, divergence, jet, Matrix.one_apply, Fin.sum_univ_four, h2] at h1

end Abelian

/-! ### Away from the boundary -/

section Interior

/-- Non-example: the connection `|x¹| dx¹` is not smooth. -/
theorem not_isLocalNahmPole_abs :
    ¬ IsLocalNahmPole ⊤ (0 : Fin 3 → ℝ) (fun _ => 1)
      ⟨{z | 1 < z 3}, isOpen_lt continuous_const (continuous_apply 3)⟩
      (fun z => Pi.single 0 |z 0|) 0 := by
  intro h
  let c : ℝ → Coord := fun x => ![x, 0, 0, 2]
  have hc : Differentiable ℝ c := differentiable_pi.2 fun i => by
    fin_cases i <;> simp [c]
  have hO : IsOpen ({z : Coord | 1 < z 3} ∩ {z : Coord | 0 < z 3}) :=
    (isOpen_lt continuous_const (continuous_apply 3)).inter
      (isOpen_lt continuous_const (continuous_apply 3))
  have h1 := (h.contDiffOn.1.contDiffAt (hO.mem_nhds (x := c 0)
    ⟨one_lt_two (α := ℝ), two_pos (α := ℝ)⟩)).differentiableAt (by simp)
  have h2 := differentiableAt_pi.1 (h1.comp 0 (hc 0)) 0
  exact not_differentiableAt_abs_zero (h2.congr_of_eventuallyEq
    (Eventually.of_forall fun x => by simp [c]))

/-- Non-example: the one-form `dx¹` has no values in the Lie algebra of the trivial group. -/
theorem not_isLocalNahmPole_bot :
    ¬ IsLocalNahmPole ⊥ (0 : Fin 3 → ℝ) (fun _ => 1)
      ⟨{z | 1 < z 3}, isOpen_lt continuous_const (continuous_apply 3)⟩ 0
      fun _ => Pi.single 0 1 := fun h => by
  have h1 := (h.mem_lieAlgebra (fun _ => 2) (one_lt_two (α := ℝ)) two_pos 0).2
  rw [Gauge.lieAlgebra_bot_eq_singleton_zero, Submodule.span_zero_singleton] at h1
  simp at h1

open scoped Matrix.Norms.Frobenius in
/-- Non-example: away from the boundary too the triple must lie in the Lie algebra. -/
theorem not_isLocalNahmPole_corner :
    ¬ IsLocalNahmPole ⊥ FurtherNotions.NahmPole.cornerTriple (fun _ => 1)
      ⟨{z | 1 < z 3}, isOpen_lt continuous_const (continuous_apply 3)⟩ 0 0 := fun h => by
  have h1 := h.triple_mem 1
  rw [Gauge.lieAlgebra_bot_eq_singleton_zero, Submodule.span_zero_singleton] at h1
  have h2 : FurtherNotions.NahmPole.cornerTriple 1 = 0 := (Submodule.mem_bot ℝ).1 h1
  simpa [FurtherNotions.NahmPole.cornerTriple] using congrFun₂ h2 1 0

/-- Non-example: away from the boundary too the triple must satisfy the commutation relations. -/
theorem not_isLocalNahmPole_triple :
    ¬ IsLocalNahmPole ⊤ (![1, 0, 0] : Fin 3 → ℝ) (fun _ => 1)
      ⟨{z | 1 < z 3}, isOpen_lt continuous_const (continuous_apply 3)⟩ 0 0 := fun h => by
  simpa using h.triple_bracket 1

/-- Non-example: the coframe `-dx¹, -dx², -dx³` has the wrong orientation. -/
theorem not_isLocalNahmPole_neg :
    ¬ IsLocalNahmPole ⊤ (0 : Fin 3 → ℝ) (fun _ => -1)
      ⟨{z | 1 < z 3}, isOpen_lt continuous_const (continuous_apply 3)⟩ 0 0 := fun h => by
  have h1 := h.det_coframe_pos (fun _ => 2) (one_lt_two (α := ℝ)) zero_le_two
  norm_num [Matrix.det_neg] at h1

/-- Non-example: the coframe `(1 + |x¹|) dxᵃ` is not smooth. -/
theorem not_isLocalNahmPole_coframe :
    ¬ IsLocalNahmPole ⊤ (0 : Fin 3 → ℝ) (fun x => (1 + |x 0|) • 1)
      ⟨{z | 1 < z 3}, isOpen_lt continuous_const (continuous_apply 3)⟩ 0 0 := fun h => by
  let c : ℝ → Coord := fun x => ![x, 0, 0, 2]
  have hc : Differentiable ℝ c := differentiable_pi.2 fun i => by
    fin_cases i <;> simp [c]
  have hO : IsOpen ({z : Coord | 1 < z 3}) := isOpen_lt continuous_const (continuous_apply 3)
  have h0 : {z : Coord | 1 < z 3} ⊆ {z | 1 < z 3} ∩ {z | 0 ≤ z 3} :=
    fun z hz => ⟨hz, (zero_le_one (α := ℝ)).trans (le_of_lt hz)⟩
  have h1 := (((h.contDiffOn_coframe 0 0).mono h0).contDiffAt (hO.mem_nhds (x := c 0)
    (one_lt_two (α := ℝ)))).differentiableAt (by simp)
  have hinit : ∀ x, (Fin.init (c x) : Fin 3 → ℝ) 0 = x := fun _ => rfl
  refine not_differentiableAt_abs_zero (((h1.comp 0 (hc 0)).sub_const 1).congr_of_eventuallyEq
    (Eventually.of_forall fun x => ?_))
  simp [hinit]

end Interior

/-! ### Spin one half -/

section SpinHalf

open FurtherNotions.NahmPole
open scoped Matrix.Norms.Frobenius

/-- Non-example: where spin `1/2` occurs, as in the three by three matrices under the triple in the
corner, a solution that differs from the Nahm pole by terms of size `y^(-1/2)` is excluded. -/
theorem not_isLocalNahmPole_spinHalf :
    ¬ IsLocalNahmPole ⊤ cornerTriple (fun _ => 1) ⊤ (spinHalfConnection cornerTriple cornerVector)
      (spinHalfHiggs cornerTriple cornerVector) := by
  intro h
  obtain ⟨ε, hε, hs, hK⟩ := h.isBigO
  have hε' : 1 / 2 < ε := by
    refine hs ⟨cornerVector, Submodule.subset_span fun _ => trivial, fun h0 => ?_, ?_⟩
    · simpa [cornerVector] using congrFun₂ h0 0 2
    · rw [← cornerVector_spin]
      simp [Fin.sum_univ_three, cornerVector_mul, mul_assoc]
  obtain ⟨C, hC⟩ := isBigO_principal.1 (hK (Metric.closedBall 0 1) (Set.subset_univ _)
    (isCompact_closedBall 0 1)).1
  have h1 : Tendsto (fun y : ℝ => C * y ^ (ε - 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ((Real.continuousAt_rpow_const 0 (ε - 1 / 2)
      (Or.inr (by linarith))).tendsto.const_mul C).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.zero_rpow (by linarith), mul_zero] at h2
  have h3 : ‖(2 / 3 : ℝ) • (cornerTriple 0 * cornerVector)‖ ≤ 0 := by
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 0 one_pos)]
      with y hy hy1
    have hy0 : (0 : ℝ) < y := hy
    have h4 := (norm_le_pi_norm _ 0).trans (hC (Pi.single 3 y)
      ⟨by simpa [Pi.norm_single] using hy1, by simpa using hy⟩)
    simp only [spinHalfConnection, Pi.single_eq_same, Pi.smul_apply, Matrix.cons_val_zero,
      norm_smul (Real.sqrt y)⁻¹, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg y),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] at h4
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hy0), Real.sqrt_eq_rpow] at h4
    refine h4.trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hy0]
    ring_nf
  have h5 : (2 / 3 : ℝ) • (cornerTriple 0 * cornerVector) = 0 := norm_le_zero_iff.1 h3
  simpa [cornerTriple, cornerVector] using congrFun₂ h5 1 2

end SpinHalf

/-! ### Four-manifolds with boundary -/

section Manifold

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P}

/-- Spin `1/2` occurs in the Lie algebra under the triple. -/
def HasSpinHalf (G : Submonoid 𝔸) (t : Fin 3 → 𝔸) : Prop :=
  ∃ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ≠ 0 ∧
    ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = -(3 / 4 : ℝ) • X

/-- The logarithmic derivative of a gauge transformation with values in a closed group is in the
Lie algebra. -/
theorem mul_fderiv_mem [CompleteSpace 𝔸] (hG : IsClosed (G : Set 𝔸)) {O : Set Coord}
    (hO : IsOpen O) {u : Coord → 𝔸} {b : 𝔸} {z : Coord} (hz : z ∈ O) (hu : DifferentiableAt ℝ u z)
    (huG : ∀ w ∈ O, u w ∈ G) (hbG : b ∈ G) (hb : b * u z = 1) (w : Coord) :
    b * fderiv ℝ u z w ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  have hl : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hc : ContinuousAt (fun s : ℝ => z + s • w) 0 := hl.continuousAt
  have h1 : HasDerivAt (fun s : ℝ => u (z + s • w)) (fderiv ℝ u z w) 0 :=
    (show HasFDerivAt u (fderiv ℝ u z) (z + (0 : ℝ) • w) by
      simpa using hu.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hl
  refine Submodule.subset_span (FurtherNotions.NahmPole.mem_lieAlgebra_of_hasDerivAt hG
    (h1.const_mul b) (by simpa using hb) ?_)
  filter_upwards [hc.preimage_mem_nhds (by simpa using hO.mem_nhds hz)] with s hs
  exact mul_mem hbG (huG _ hs)

/-- Near the point `x` the fields are, in an oriented chart with a product metric and in a gauge
that is smooth up to the boundary, a local solution with a Nahm pole. -/
def IsLocalNahmPoleAt (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (t : Fin 3 → 𝔸) (F : Fields P) (x : W) : Prop :=
  ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (u v : Coord → 𝔸)
    (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (U : TopologicalSpace.Opens Coord),
    (x ∈ φ.source ∧ IsOrientedChart o φ ∧ φ.source ⊆ P.baseSet i) ∧
      (domain φ = (U : Set Coord) ∩ {z | 0 ≤ z 3} ∧
        Set.EqOn (gram g φ) (productGram e) (domain φ)) ∧
      (ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ) ∧
        ∀ z ∈ domain φ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1) ∧
      IsLocalNahmPole G t e U
        (fun z μ => v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1))
        fun z μ => v z * F.higgsIn φ i z μ * u z

/-- Property: near each boundary point of a four-manifold a solution with a Nahm pole is, in an
oriented chart with a product metric and in a gauge that is smooth up to the boundary, a local
solution with a Nahm pole. -/
theorem exists_isLocalNahmPole [CompleteSpace 𝔸] (hG : IsClosed (G : Set 𝔸))
    (hF : IsSolution g o F) (h : IsNahmPole g o t F) {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) :
    IsLocalNahmPoleAt g o t F x := by
  obtain ⟨⟨htG, h01, h12, h20⟩, ε, hε, hspin, H⟩ := h
  obtain ⟨φ, i, u, v, e, C, ⟨hxφ, hφ, hprod, hi⟩, ⟨hu, hv, huv⟩, ⟨he, hge⟩, hb, hlim⟩ := H x hx
  obtain ⟨U, hU, hUφ⟩ := exists_isOpen_domain_eq φ
  have hpos : ∀ z ∈ U, 0 < z 3 → z ∈ domain φ := fun z hz hz' =>
    hUφ ▸ ⟨hz, show 0 ≤ z 3 from hz'.le⟩
  have hO : IsOpen (U ∩ {z | 0 < z 3}) :=
    hU.inter (isOpen_lt continuous_const (continuous_apply 3))
  have hsub : U ∩ {z | 0 < z 3} ⊆ domain φ := fun z hz => hpos z hz.1 hz.2
  have hgram : Set.EqOn (gram g φ) (productGram e) (domain φ) := fun z hz => by
    obtain ⟨h33, hz3⟩ := hprod.2.1 z hz
    have hsymm : ∀ a b, gram g φ z a b = gram g φ z b a := fun a b => by simp [gram, g.symm]
    have h3 : finSumFinEquiv.symm (3 : Fin (3 + 1)) = (Sum.inr 0 : Fin 3 ⊕ Fin 1) := rfl
    have hc : ∀ a : Fin 3, finSumFinEquiv.symm a.castSucc = (Sum.inl a : Fin 3 ⊕ Fin 1) :=
      fun a => finSumFinEquiv_symm_apply_castAdd a
    ext a b
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
    · simpa [productGram, h3] using h33
    · simpa [productGram, h3, hc] using (hsymm _ _).trans (hz3 b)
    · simpa [productGram, h3, hc] using hz3 a
    · simp [productGram, hc, (hge z hz).2]
  have hA : ∀ μ, ContDiffOn ℝ ∞ (fun z => F.connectionIn φ i z μ) (U ∩ {z | 0 < z 3}) ∧
      ContDiffOn ℝ ∞ (fun z => F.higgsIn φ i z μ) (U ∩ {z | 0 < z 3}) := fun μ =>
    ⟨fun z hz => (contDiffAt_connectionIn_higgsIn F hφ.1 hi (hsub hz) hz.2 μ).1.contDiffWithinAt,
      fun z hz => (contDiffAt_connectionIn_higgsIn F hφ.1 hi (hsub hz) hz.2 μ).2.contDiffWithinAt⟩
  refine ⟨φ, i, u, v, e, ⟨U, hU⟩, ⟨hxφ, hφ, hi⟩, ⟨hUφ, hgram⟩, ⟨hu, hv, huv⟩,
    { triple_mem := htG
      triple_bracket := fun a => ?_
      contDiffOn_coframe := fun a b => ?_
      det_coframe_pos := fun z hz hz' => (hge z (hUφ ▸ ⟨hz, hz'⟩)).1
      mem_lieAlgebra := fun z hz hz' μ => ?_
      contDiffOn := ⟨contDiffOn_pi.2 fun μ => ?_, contDiffOn_pi.2 fun μ => ?_⟩
      equations := fun z hz hz' => ?_
      isBigO := ⟨ε, hε, hspin, fun K hK _ => ⟨?_, ?_⟩⟩
      tendsto_zero := fun ℓ hℓ z₀ hz₀ hz₀' => ?_ }⟩
  · fin_cases a
    exacts [h01, h12, h20]
  · have hinit : ContDiff ℝ ∞ (Fin.init : Coord → Fin 3 → ℝ) :=
      contDiff_pi.2 fun b => contDiff_apply ℝ ℝ b.castSucc
    exact (he a b).comp hinit.contDiffOn fun z hz => ⟨z, hUφ ▸ hz, rfl⟩
  · obtain ⟨huG, hvG, huv', hvu⟩ := huv z (hpos z hz hz')
    have hc : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        v z * X * u z ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X hX =>
      Gauge.units_conj_mem_span_lieAlgebra ⟨v z, u z, hvu, huv'⟩ hvG huG hX
    exact ⟨add_mem (hc _ (connectionIn_higgsIn_mem F φ i z μ).1)
      (mul_fderiv_mem hG hO ⟨hz, hz'⟩ (((hu.mono hsub).contDiffAt
        (hO.mem_nhds ⟨hz, hz'⟩)).differentiableAt (by simp)) (fun w hw => (huv w (hsub hw)).1) hvG
          hvu _), hc _ (connectionIn_higgsIn_mem F φ i z μ).2⟩
  · exact ((hv.mono hsub).mul (hA μ).1 |>.mul (hu.mono hsub)).add ((hv.mono hsub).mul
      (((hu.mono hsub).fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const))
  · exact ((hv.mono hsub).mul (hA μ).2).mul (hu.mono hsub)
  · have hzφ := hpos z hz hz'
    have hev : gram g φ =ᶠ[𝓝 z] productGram e :=
      mem_of_superset (hO.mem_nhds ⟨hz, hz'⟩) fun w hw => hgram (hsub hw)
    have hdiv : divCoeff (productGram e) U z = divCoeff (gram g φ) (domain φ) z := by
      funext ν
      simp only [divCoeff, hev.eq_of_nhds]
      refine congrArg _ (Finset.sum_congr rfl fun μ _ => ?_)
      rw [fderivWithin_of_mem_nhds (hU.mem_nhds hz),
        fderivWithin_of_mem_nhds (mem_of_superset (hO.mem_nhds ⟨hz, hz'⟩) hsub),
        EventuallyEq.fderiv_eq (f₁ := fun w => Real.sqrt (productGram e w).det *
          (productGram e w)⁻¹ μ ν) (f := fun w => Real.sqrt (gram g φ w).det *
          (gram g φ w)⁻¹ μ ν) (hev.mono fun w hw => by simp only [hw])]
    show jetEquations _ (divCoeff (productGram e) U z) _ _ = 0
    rw [← hev.eq_of_nhds, hdiv]
    exact StatementNotions.jetEquations_gauge hO (hu.mono hsub) (hv.mono hsub)
      (fun w hw => (huv w (hsub hw)).2.2.1) (fun w hw => (huv w (hsub hw)).2.2.2)
      (fun μ => (hA μ).1) (fun μ => (hA μ).2) (fun _ _ _ => rfl) (fun _ _ _ => rfl) ⟨hz, hz'⟩
      (hF φ hφ i z hzφ hz' (hi (param_mem_source hzφ)))
  · refine isBigO_principal.2 ⟨C, fun z hz => ?_⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hz.2) _), pi_norm_le_iff_of_nonempty]
    exact fun μ => (hb z (hpos z (hK hz.1) hz.2) hz.2 μ).1
  · refine isBigO_principal.2 ⟨C, fun z hz => ?_⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hz.2) _), pi_norm_le_iff_of_nonempty]
    exact fun μ => (hb z (hpos z (hK hz.1) hz.2) hz.2 μ).2
  · have hnhds : 𝓝[domain φ ∩ {z | 0 < z 3}] z₀ = 𝓝[{z | 0 < z 3}] z₀ := by
      refine le_antisymm (nhdsWithin_mono _ Set.inter_subset_right) (nhdsWithin_le_iff.2 ?_)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hz₀)] with z hz hzU
      exact ⟨hpos z hzU hz, hz⟩
    rw [← hnhds]
    exact hlim ℓ hℓ z₀ (hUφ ▸ ⟨hz₀, hz₀'.ge⟩) hz₀'

/-- The boundary condition near the point `x` with the exponent `ε`. -/
def IsNahmPoleAt (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (t : Fin 3 → 𝔸) (F : Fields P) (ε : ℝ) (x : W) : Prop :=
  ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (u v : Coord → 𝔸)
    (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (C : ℝ),
    (x ∈ φ.source ∧ IsOrientedChart o φ ∧ IsProductChart g φ ∧ φ.source ⊆ P.baseSet i) ∧
    (ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ) ∧
      ∀ z ∈ domain φ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1) ∧
    ((∀ a b, ContDiffOn ℝ ∞ (fun x => e x a b) (Fin.init '' domain φ)) ∧
      ∀ z ∈ domain φ, 0 < (e (Fin.init z)).det ∧ (e (Fin.init z))ᵀ * e (Fin.init z) =
        (gram g φ z).submatrix Fin.castSucc Fin.castSucc) ∧
    (∀ z ∈ domain φ, 0 < z 3 → ∀ μ : Fin 4,
      ‖v z * F.connectionIn φ i z μ * u z +
          v z * fderiv ℝ u z (Pi.single μ 1)‖ ≤ C * z 3 ^ (ε - 1) ∧
      ‖v z * F.higgsIn φ i z μ * u z -
          (z 3)⁻¹ • (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • t a) 0 : Fin 4 → 𝔸) μ‖ ≤
        C * z 3 ^ (ε - 1)) ∧
    ∀ ℓ : 𝔸 →L[ℝ] ℝ,
      (∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0) →
      ∀ z₀ ∈ domain φ, z₀ 3 = 0 →
        (∀ a : Fin 3, Tendsto (fun z => ℓ (v z * F.connectionIn φ i z a.castSucc * u z +
            v z * fderiv ℝ u z (Pi.single a.castSucc 1)))
          (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)) ∧
        Tendsto (fun z => ℓ (v z * F.higgsIn φ i z 3 * u z))
          (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)

/-- The boundary condition is that near each boundary point, with a common exponent. -/
theorem isNahmPole_iff_isNahmPoleAt : IsNahmPole g o t F ↔
    ((∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧ t 2 * t 0 - t 0 * t 2 = t 1) ∧
    ∃ ε : ℝ, 0 < ε ∧
      (HasSpinHalf G t → 1 / 2 < ε) ∧
      ∀ x ∈ (𝓡∂ 4).boundary W, IsNahmPoleAt g o t F ε x :=
  Iff.rfl

/-- The entries of the metric: it is a product. -/
theorem productGram_apply (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (z : Coord) :
    (productGram e z 3 3 = 1 ∧ ∀ a : Fin 3, productGram e z a.castSucc 3 = 0) ∧
      (e (Fin.init z))ᵀ * e (Fin.init z) =
        (productGram e z).submatrix Fin.castSucc Fin.castSucc := by
  have h3 : finSumFinEquiv.symm (3 : Fin (3 + 1)) = (Sum.inr 0 : Fin 3 ⊕ Fin 1) := rfl
  have hc : ∀ a : Fin 3, finSumFinEquiv.symm a.castSucc = (Sum.inl a : Fin 3 ⊕ Fin 1) :=
    fun a => finSumFinEquiv_symm_apply_castAdd a
  refine ⟨⟨by simp [productGram, h3], fun a => by simp [productGram, h3, hc]⟩, ?_⟩
  ext a b
  simp [productGram, hc]

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- The coordinates of the restriction of a chart to an open set. -/
theorem domain_restr (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) {s : Set W}
    (hs : IsOpen s) : domain (φ.restr s) = domain φ ∩ param φ ⁻¹' s := by
  ext w
  simp [domain, param, OpenPartialHomeomorph.extend, hs.interior_eq, and_assoc]

/-- A local solution satisfies the boundary condition at all near points, with all exponents that
are not too large. -/
theorem IsLocalNahmPoleAt.exists_isNahmPoleAt {x : W} (hx : x ∈ (𝓡∂ 4).boundary W)
    (h : IsLocalNahmPoleAt g o t F x) :
    ∃ ε : ℝ, 0 < ε ∧
      (HasSpinHalf G t → 1 / 2 < ε) ∧
      ∃ s ∈ 𝓝 x, ∀ x' ∈ s, ∀ ε' ≤ ε, IsNahmPoleAt g o t F ε' x' := by
  obtain ⟨φ, i, u, v, e, U, ⟨hxφ, hφ, hi⟩, ⟨hUφ, hgram⟩, ⟨hu, hv, huv⟩, hloc⟩ := h
  obtain ⟨ε, hε, hspin, hK⟩ := hloc.isBigO
  have hz₀ : coords φ x ∈ domain φ := coords_mem_domain hxφ
  have hz₀3 : coords φ x 3 = 0 := by
    refine le_antisymm (not_lt.1 fun h0 => ?_) (nonneg_of_mem_domain hz₀)
    have h1 := (param_mem_interior_iff hφ.1 hz₀).2 h0
    rw [param_coords hxφ] at h1
    exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4) (M := W)).le_bot ⟨h1, hx⟩
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (U.isOpen.mem_nhds (x := coords φ x) (hUφ ▸ hz₀).1)
  let s : Set W := φ.source ∩ coords φ ⁻¹' Metric.ball (coords φ x) (min r 1)
  have hs : IsOpen s :=
    (contMDiffOn_coords hφ.1).continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hxs : x ∈ s := ⟨hxφ, Metric.mem_ball_self (lt_min hr one_pos)⟩
  have hdom : ∀ z ∈ domain (φ.restr s), z ∈ domain φ ∧
      z ∈ Metric.closedBall (coords φ x) (min r 1) := fun z hz => by
    rw [domain_restr φ hs] at hz
    exact ⟨hz.1, Metric.ball_subset_closedBall (coords_param hz.1 ▸ hz.2.2)⟩
  have hframe : ∀ z ∈ domain (φ.restr s), ∀ μ, frame (φ.restr s) z μ = frame φ z μ :=
    fun z hz => (Sanity.frame_restr hφ.1 hs hz).2
  have hcomp : ∀ η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸,
      ∀ z ∈ domain (φ.restr s), ∀ μ, component (φ.restr s) η z μ = component φ η z μ :=
    fun η z hz μ => by
      have h1 := hframe z hz μ
      unfold component
      rw [h1]
      rfl
  have hg : ∀ z ∈ domain (φ.restr s), gram g (φ.restr s) z = productGram e z := fun z hz => by
    rw [← hgram (hdom z hz).1]
    ext μ ν
    unfold gram
    rw [hframe z hz μ, hframe z hz ν]
    rfl
  have hsub : domain (φ.restr s) ⊆ domain φ := fun z hz => (hdom z hz).1
  have hy1 : ∀ z ∈ domain (φ.restr s), z 3 ≤ 1 := fun z hz => by
    have h1 := (dist_le_pi_dist z (coords φ x) 3).trans (Metric.mem_closedBall.1 (hdom z hz).2)
    rw [hz₀3, Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans (h1.trans (min_le_right _ _))
  obtain ⟨hA, hΦ⟩ := hK (Metric.closedBall (coords φ x) (min r 1))
    ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hrU) (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := isBigO_principal.1 hA
  obtain ⟨C', hC'⟩ := isBigO_principal.1 hΦ
  have hψ : IsOrientedChart o (φ.restr s) := Sanity.isOrientedChart_restr hφ hs
  have hsrc : ∀ x', x' ∈ (φ.restr s).source ↔ x' ∈ φ.source ∧ x' ∈ s := fun x' => by
    simp [hs.interior_eq]
  refine ⟨ε, hε, hspin, s, hs.mem_nhds hxs, fun x' hx' ε' hε' => ⟨φ.restr s, i, u, v, e,
    max |C| |C'|, ⟨(hsrc x').2 ⟨hx'.1, hx'⟩, hψ, ⟨hψ.1, fun z hz => ?_, fun z hz z' hz' h => ?_⟩,
      fun x' hx' => hi ((hsrc x').1 hx').1⟩,
    ⟨hu.mono hsub, hv.mono hsub, fun z hz => huv z (hsub hz)⟩, ⟨fun a b => ?_, fun z hz => ?_⟩,
    fun z hz hz3 μ => ?_, fun ℓ hℓ z₀ hz₀ hz₀3 => ?_⟩⟩
  · rw [hg z hz]
    exact (productGram_apply e z).1
  · rw [hg z hz, hg z' hz', productGram, productGram, h]
  · rintro _ ⟨z, hz, rfl⟩
    have hz' := hsub hz
    rw [hUφ] at hz'
    let c : (Fin 3 → ℝ) → Coord := fun x => Fin.snoc x (z 3)
    have hc3 : ∀ x, c x 3 = z 3 := fun x => Fin.snoc_last (α := fun _ => ℝ) (z 3) x
    have hc : ContDiff ℝ ∞ c := contDiff_pi.2 <| Fin.lastCases
      ((funext hc3 : (fun x => c x 3) = fun _ => z 3) ▸ contDiff_const) fun a => by
        simpa [c] using contDiff_apply ℝ ℝ a
    have hcz : c (Fin.init z) = z := Fin.snoc_init_self z
    have h1 : ContDiffWithinAt ℝ ∞ (fun z : Coord => e (Fin.init z) a b) (U ∩ {z | 0 ≤ z 3})
        (c (Fin.init z)) := hcz.symm ▸ hloc.contDiffOn_coframe a b z hz'
    have h2 := h1.comp (Fin.init z) hc.contDiffAt.contDiffWithinAt (Set.mapsTo_preimage c _)
    have h3 : c ⁻¹' (U ∩ {z | 0 ≤ z 3}) ∈ 𝓝 (Fin.init z : Fin 3 → ℝ) := by
      filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
        (U.isOpen.mem_nhds (hcz.symm ▸ hz'.1))] with x hx
      exact ⟨hx, hz'.2.trans_eq (hc3 x).symm⟩
    refine ((h2.contDiffAt h3).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)).contDiffWithinAt
    simp [c]
  · rw [hg z hz]
    have hz' := hsub hz
    rw [hUφ] at hz'
    exact ⟨hloc.det_coframe_pos z hz'.1 hz'.2, (productGram_apply e z).2⟩
  · have h1 : F.connectionIn (φ.restr s) i z μ = F.connectionIn φ i z μ := hcomp _ z hz μ
    have h2 : F.higgsIn (φ.restr s) i z μ = F.higgsIn φ i z μ := hcomp _ z hz μ
    have h3 : z 3 ^ (ε - 1) ≤ z 3 ^ (ε' - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hz3 (hy1 z hz) (by linarith)
    have h4 : 0 ≤ z 3 ^ (ε - 1) := Real.rpow_nonneg hz3.le _
    have h5 := hC z ⟨(hdom z hz).2, hz3⟩
    have h6 := hC' z ⟨(hdom z hz).2, hz3⟩
    rw [Real.norm_of_nonneg h4] at h5 h6
    rw [h1, h2]
    exact ⟨((norm_le_pi_norm _ μ).trans h5).trans (mul_le_mul ((le_abs_self C).trans
      (le_max_left _ _)) h3 h4 ((abs_nonneg C).trans (le_max_left _ _))),
      ((norm_le_pi_norm _ μ).trans h6).trans (mul_le_mul ((le_abs_self C').trans
      (le_max_right _ _)) h3 h4 ((abs_nonneg C).trans (le_max_left _ _)))⟩
  · have hz₀' := hsub hz₀
    rw [hUφ] at hz₀'
    obtain ⟨h1, h2⟩ := hloc.tendsto_zero ℓ hℓ z₀ hz₀'.1 hz₀3
    have h3 : 𝓝[domain (φ.restr s) ∩ {z | 0 < z 3}] z₀ ≤ 𝓝[{z | 0 < z 3}] z₀ :=
      nhdsWithin_mono _ Set.inter_subset_right
    have h4 : ∀ᶠ z in 𝓝[domain (φ.restr s) ∩ {z | 0 < z 3}] z₀, z ∈ domain (φ.restr s) :=
      eventually_mem_nhdsWithin.mono fun z hz => hz.1
    refine ⟨fun a => ((h1 a).mono_left h3).congr' (h4.mono fun z hz => ?_),
      (h2.mono_left h3).congr' (h4.mono fun z hz => ?_)⟩
    · have h5 : F.connectionIn (φ.restr s) i z a.castSucc = F.connectionIn φ i z a.castSucc :=
        hcomp _ z hz _
      simp only [h5]
    · have h5 : F.higgsIn (φ.restr s) i z 3 = F.higgsIn φ i z 3 := hcomp _ z hz _
      simp only [h5]

/-- Characterisation: on a compact four-manifold the solutions with a Nahm pole are those that are
local solutions with a Nahm pole near each boundary point. -/
theorem isNahmPole_iff [CompactSpace W] [CompleteSpace 𝔸] (hG : IsClosed (G : Set 𝔸))
    (hF : IsSolution g o F) : IsNahmPole g o t F ↔
      ((∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
        ∀ a, t a * t (a + 1) - t (a + 1) * t a = t (a + 2)) ∧
      ∀ x ∈ (𝓡∂ 4).boundary W, IsLocalNahmPoleAt g o t F x := by
  refine ⟨fun h => ⟨⟨h.1.1, fun a => ?_⟩, fun x hx => exists_isLocalNahmPole hG hF h hx⟩,
    fun ⟨⟨ht, hb⟩, h⟩ => ?_⟩
  · fin_cases a
    exacts [h.1.2.1, h.1.2.2.1, h.1.2.2.2]
  · have hc : IsCompact ((𝓡∂ 4).boundary W) :=
      (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isCompact
    obtain ⟨ε, hε, hs, h'⟩ := hc.induction_on (p := fun S => ∃ ε : ℝ, 0 < ε ∧
        (HasSpinHalf G t → 1 / 2 < ε) ∧ ∀ x ∈ S, ∀ ε' ≤ ε, IsNahmPoleAt g o t F ε' x)
      ⟨1, one_pos, fun _ => by norm_num, fun x hx => hx.elim⟩
      (fun S T hST ⟨ε, hε, hs, h⟩ => ⟨ε, hε, hs, fun x hx => h x (hST hx)⟩)
      (fun S T ⟨ε, hε, hs, h⟩ ⟨δ, hδ, hs', h'⟩ => ⟨min ε δ, lt_min hε hδ,
        fun h0 => lt_min (hs h0) (hs' h0), fun x hx ε' hε' => hx.elim
          (fun hx => h x hx ε' (hε'.trans (min_le_left _ _)))
          fun hx => h' x hx ε' (hε'.trans (min_le_right _ _))⟩)
      fun x hx => by
        obtain ⟨ε, hε, hs, s, hs', hx'⟩ := (h x hx).exists_isNahmPoleAt hx
        exact ⟨s, mem_nhdsWithin_of_mem_nhds hs', ε, hε, hs, hx'⟩
    exact isNahmPole_iff_isNahmPoleAt.2
      ⟨⟨ht, hb 0, hb 1, hb 2⟩, ε, hε, hs, fun x hx => h' x hx ε le_rfl⟩

end Manifold

end LocalNahmPoleSanity
end Published3.KapustinWitten
