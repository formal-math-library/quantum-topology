/-
The equation with the commutative R-matrices needs two meromorphic tensor structures.
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopRMatrix
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TensorStructure
import Canon.Lemmas.QuantumGroup.Yangian.EvalPairSlTwoScale
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Statements

/-!
# One tensor structure cannot intertwine the commutative R-matrices

For `𝔰𝔩₂`, `Im ħ < 0` (so `|q| > 1` and `ε = -`) and two copies of the evaluation module at `0`,
suppose `P R^Y(s) J(s) = J₂₁(-s) P R^U(exp(2πis))` with one family `J`, generically invertible.  With the determinant `D` of
`R^Y`, multiplying the determinants at `s` and `-s` cancels `J` and leaves `D(s) D(-s)` equal to
a function of period `1`.  But `D` is a product of quotients of Gamma values that is continuous
with value `0` at `0` and is not `0` at `±1`.

## Main results

* `QuantumGroup.Yangian.not_exists_isUnit_single_rMatrix`
* `QuantumGroup.Yangian.not_exists_single_tensorStructure_rMatrix`
-/

noncomputable section

open CategoryTheory Filter Topology TensorProduct
open scoped ModuleCat

namespace QuantumGroup.Yangian

open GTL YangianEvalSlTwo YangianEvalPair

-- keeps the instances of the statements, whose imports have no C⋆-algebras
attribute [local instance 2000] NormedField.toNormedCommRing

/-- `(2, 1)` inverts the `T`-Cartan matrix of `𝔰𝔩₂`. -/
theorem isTCartanInverse_slTwo :
    CartanDatum.slTwo.IsTCartanInverse 2 (fun _ _ => (1 : LaurentPolynomial ℤ)) := by
  refine ⟨two_pos, fun i k => ?_⟩
  fin_cases i
  fin_cases k
  simp [CartanDatum.pairing, show CartanDatum.slTwo.d 0 = 1 from rfl,
    show CartanDatum.slTwo.cartan 0 0 = 2 from rfl]

/-- The determinant of `R^{0,-}` on two evaluation modules at `0`, in the variable `u = s / ħ`. -/
private def detRatio (u : ℂ) : ℂ :=
  ∏ j, YangianEvalPair.gammaRatio false j u

/-- The determinant is continuous off the poles of its Gamma values, and is `0` at `0`. -/
private theorem detRatio_facts :
    (ContinuousAt detRatio 0 ∧ detRatio 0 = 0) ∧
      ∀ u : ℂ, u.im ≠ 0 → ContinuousAt detRatio u ∧ detRatio u ≠ 0 := by
  have hg : Continuous fun z : ℂ => (Complex.Gamma z)⁻¹ := by
    simpa [one_div] using Complex.differentiable_one_div_Gamma.continuous
  have hG : ∀ {c : ℂ}, (∀ m : ℕ, c ≠ -m) → ContinuousAt Complex.Gamma c := fun hc =>
    (Complex.differentiableAt_Gamma _ hc).continuousAt
  have hcont : ∀ {u : ℂ}, (∀ j : Fin 2 × Fin 2, ∀ m : ℕ, (1 - u) / 2 ≠ -m ∧
      (1 - u + weightSign j.1 - weightSign j.2) / 2 ≠ -m) → ContinuousAt detRatio u := by
    intro u hu
    refine tendsto_finsetProd _ fun j _ => ?_
    change ContinuousAt (YangianEvalPair.gammaRatio false j) u
    have e : YangianEvalPair.gammaRatio false j = fun s => Complex.Gamma ((1 - s) / 2) *
        Complex.Gamma ((1 - s + weightSign j.1 - weightSign j.2) / 2) *
        ((Complex.Gamma ((1 - s - weightSign j.2) / 2))⁻¹ *
          (Complex.Gamma ((1 - s + weightSign j.1) / 2))⁻¹) := funext fun s => by
      simp only [YangianEvalPair.gammaRatio, Bool.false_eq_true, ↓reduceIte, div_eq_mul_inv,
        mul_inv]
    rw [e]
    have hl : ∀ b : ℂ, Continuous fun s : ℂ => (1 - s + b) / 2 := fun b => by fun_prop
    exact ((ContinuousAt.comp (g := Complex.Gamma) (f := fun s => (1 - s) / 2) (x := u)
        (hG fun m => (hu j m).1)
        (by simpa using (hl 0).continuousAt)).mul
      (ContinuousAt.comp (g := Complex.Gamma) (x := u)
        (f := fun s => (1 - s + weightSign j.1 - weightSign j.2) / 2) (hG fun m => (hu j m).2)
        (by simpa [add_sub_assoc] using (hl (weightSign j.1 - weightSign j.2)).continuousAt))).mul
      ((hg.comp (by simpa [sub_eq_add_neg] using hl (-weightSign j.2))).mul
        (hg.comp (hl (weightSign j.1)))).continuousAt
  refine ⟨⟨hcont fun j m => ?_, ?_⟩, fun u hu => ?_⟩
  · obtain ⟨m₁, e₁⟩ := weightSign_eq j.1
    obtain ⟨m₂, e₂⟩ := weightSign_eq j.2
    constructor
    · intro e
      have h : ((1 : ℤ) : ℂ) = ((-2 * (m : ℤ) : ℤ) : ℂ) := by push_cast; linear_combination 2 * e
      have := Int.cast_injective h
      omega
    · intro e
      obtain ⟨a, b⟩ := j
      fin_cases a <;> fin_cases b <;> simp [weightSign] at e <;>
        · have h := congrArg (fun z : ℂ => 2 * z.re) e
          norm_num at h
          first
            | linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
            | (have h' : ((2 * m : ℕ) : ℤ) = 1 := by
                exact_mod_cast (by push_cast; linarith : ((2 * m : ℕ) : ℝ) = 1)
               omega)
  · refine Finset.prod_eq_zero (Finset.mem_univ (0, 0)) ?_
    simp [YangianEvalPair.gammaRatio, weightSign, Complex.Gamma_zero]
  · have hne : ∀ (a : ℝ) (c : ℂ), c = ((1 - u) + a) / 2 → ∀ m : ℕ, c ≠ -m := by
      rintro a c rfl m e
      have := congrArg Complex.im e
      simp at this
      exact hu (by linarith)
    have hw : ∀ i, ∃ a : ℝ, weightSign i = a := fun i => by
      obtain ⟨m, e⟩ := weightSign_eq i
      exact ⟨m, by simp [e]⟩
    choose a ha using hw
    refine ⟨hcont fun j m => ⟨hne 0 _ (by simp) m,
      hne (a j.1 - a j.2) _ (by rw [ha, ha]; push_cast; ring) m⟩, ?_⟩
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    simp only [YangianEvalPair.gammaRatio, Bool.false_eq_true, ↓reduceIte]
    refine div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_) <;> refine Complex.Gamma_ne_zero ?_
    exacts [hne 0 _ (by simp), hne (a j.1 - a j.2) _ (by rw [ha, ha]; push_cast; ring),
      hne (-a j.2) _ (by rw [ha]; push_cast; ring), hne (a j.1) _ (by rw [ha])]

/-- For `Im ħ ≠ 0` the product of the determinants at `s` and `-s` has not the period `1`: it is
`0` at `0` and not at `1`. -/
private theorem not_eventually_periodic_detRatio {ħ : ℂ} (hħ : ħ.im ≠ 0) :
    ¬ ∀ᶠ s in codiscrete ℂ,
      detRatio ((s + 1) / ħ) * detRatio (-(s + 1) / ħ) =
        detRatio (s / ħ) * detRatio (-s / ħ) := by
  intro h
  obtain ⟨⟨hc, h0⟩, hne⟩ := detRatio_facts
  have hħ0 : ħ ≠ 0 := fun e => hħ (by rw [e]; rfl)
  have him : ((1 : ℂ) / ħ).im ≠ 0 ∧ (-1 / ħ : ℂ).im ≠ 0 := by
    simp [Complex.div_im, hħ, hħ0]
  obtain ⟨hc₁, hn₁⟩ := hne _ him.1
  obtain ⟨hc₂, hn₂⟩ := hne _ him.2
  have hR : ContinuousAt (fun s : ℂ => detRatio (s / ħ) * detRatio (-s / ħ)) 0 :=
    (ContinuousAt.comp (g := detRatio) (by simpa using hc) (by fun_prop)).mul
      (ContinuousAt.comp (g := detRatio) (by simpa using hc) (by fun_prop))
  have hL : ContinuousAt
      (fun s : ℂ => detRatio ((s + 1) / ħ) * detRatio (-(s + 1) / ħ)) 0 :=
    (ContinuousAt.comp (g := detRatio) (by simpa using hc₁) (by fun_prop)).mul
      (ContinuousAt.comp (g := detRatio) (by simpa using hc₂) (by fun_prop))
  have := tendsto_nhds_unique_of_eventuallyEq
    (hL.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    (hR.tendsto.mono_left nhdsWithin_le_nhds) (eventually_nhdsNE h 0)
  simp only [zero_add, neg_zero, zero_div, h0, mul_zero] at this
  exact mul_ne_zero hn₁ hn₂ this

/-- **No generically invertible family intertwines the commutative R-matrices with itself.**  For
`𝔰𝔩₂`, every `ħ` with `Im ħ < 0` and the inverse `(2, 1)` of the `T`-Cartan matrix there is no
family `J` of operators on the tensor squares, generically invertible in `s`, with
`P R^Y(s) J_{12}(s) = J_{21}(-s) P R^U(exp(2πis))`; meromorphy, naturality, the intertwining of the
two actions and the hexagon identity play no part.

Route: on two copies of the evaluation module at `0`, whose image under the functor and R-matrices
exist (`GTL.exists_isGTLAction`, `GTL.isCommutativeRMatrix_rMatrixOp`,
`GTL.exists_isCommutativeRMatrix_loop`), the determinants at `s` and `-s` cancel `J`; the product
that is left has period `1` for `R^U` but not for `R^Y`
(`YangianEvalPair.eventually_det_isCommutativeRMatrix`). -/
theorem not_exists_isUnit_single_rMatrix (ħ : ℂ) (hneg : ħ.im < 0) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (c : Bool → Fin 1 → ℂ)
    (hc : ∀ i, c true i * c false i =
      CartanDatum.slTwo.d i * Complex.Gamma (ħ * CartanDatum.slTwo.d i) ^ 2) :
    let C := CartanDatum.slTwo
    let cT : Fin 1 → Fin 1 → LaurentPolynomial ℤ := fun _ _ => 1
    let NC : ObjectProperty (ModuleCat.{0} (Yangian C ħ)) := fun V =>
      FiniteDimensional ℂ V ∧ Complex.IsNonCongruent (⋃ i, xiPoles C ħ V i)
    let ζ : ℂ → ℂˣ := fun s =>
      Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)
    ¬ ∃ J : ∀ V W : ModuleCat.{0} (Yangian C ħ), ℂ → Module.End ℂ (V ⊗[ℂ] W),
      (∀ V W, NC V → NC W → ∀ᶠ s in codiscrete ℂ, IsUnit (J V W s)) ∧
      ∀ V W, NC V → NC W →
        ∀ (GV GW : ModuleCat.{0} (QuantumAffine C q)) (gV : V ≃ₗ[ℂ] GV) (gW : W ≃ₗ[ℂ] GW),
          IsGTLAction (q := q) C ħ c gV → IsGTLAction (q := q) C ħ c gW →
          ∀ (RY : ℂ → Module.End ℂ (V ⊗[ℂ] W)) (RU : ℂ → Module.End ℂ (GV ⊗[ℂ] GW)),
            IsCommutativeRMatrix C ħ 2 cT (decide (0 < ħ.im)) RY →
            QuantumAffine.IsCommutativeRMatrix C q ħ 2 cT RU →
            ∀ᶠ s in codiscrete ℂ, ∀ x : V ⊗[ℂ] W,
              TensorProduct.comm ℂ V W (RY s (J V W s x)) =
                J W V (-s) (TensorProduct.comm ℂ V W ((TensorProduct.congr gV gW).symm
                  (RU (ζ s) (TensorProduct.congr gV gW x)))) := by
  intro C cT NC ζ
  rintro ⟨J, hJ, hEq⟩
  have hħ : ħ.im ≠ 0 := hneg.ne
  have hħr : ∀ r : ℚ, ħ ≠ r := fun r e => hħ (by rw [e]; exact Complex.ratCast_im r)
  have hħ0 : ħ ≠ 0 := ne_zero_of_irrational hħr
  have hσ : decide (0 < ħ.im) = false := decide_eq_false hneg.not_gt
  have hω := fun t (_ : t ≤ (0 : ℝ)) => stepShift_ne_of_im (l := 2) two_pos hħ false t
  have hpos : 0 < (stepShift ħ 2 false).im := by
    simpa [stepShift, sgn] using (show 2 * ħ.im < 0 by linarith)
  -- the evaluation module at `0`
  let V : ModuleCat.{0} (Yangian C ħ) := yangianTwist C ħ (evalHom ħ 0)
  let e₀ : Eval 1 0 ≃ₗ[ℂ] V :=
    (LinearEquiv.refl ℂ (Fin 2 → ℂ) : Eval 1 0 ≃ₗ[ℂ] Eval ħ 0).trans
      (yangianTwistEquiv (evalHom ħ 0))
  have hfin : FiniteDimensional ℂ V := Module.Finite.of_basis ((evalBasis 1 0).map e₀)
  have hξ : ∀ r : ℕ,
      xiOp C ħ V 0 r = (0 : ℂ) ^ r • e₀.conjAlgEquiv ℂ (evalDiag 1 0 weightSign) := by
    intro r
    have h0 : xiOp C ħ V 0 r = (0 : ℂ) ^ r •
        e₀.conjAlgEquiv ℂ (evalEnd 1 0 !![1, 0; 0, -1]) := LinearMap.ext fun v => by
      rw [← map_smul, ← map_smul]
      refine (LinearMap.congr_fun (xiOp_eval (h := ħ) (a := 0) r) v).trans ?_
      rw [← map_smul]
      rfl
    rw [h0]
    congr 2
    change _ = evalEnd 1 0 (Matrix.diagonal weightSign)
    congr 1
    ext a b; fin_cases a <;> fin_cases b <;> simp [weightSign]
  have hpole : ∀ i, xiPoles C ħ V i = {0} := fun i => by
    rw [Subsingleton.elim i 0]
    rw [xiPoles, RationalSeries.poles_const_smul hħ0]
    rw [show xiOp C ħ V 0 = _ from funext hξ]
    refine RationalSeries.poles_pow_smul 0 ((map_ne_zero_iff _ (e₀.conjAlgEquiv ℂ).injective).2 ?_)
    exact (map_ne_zero_iff (evalEnd 1 0) (evalEnd 1 0).injective).2 fun e => one_ne_zero (α := ℂ)
      (by simpa [weightSign] using congrFun₂ e 0 0)
  have hN : NC V := ⟨hfin, fun a ha b hb n hn => by
    simp only [hpole, Set.mem_iUnion, Set.mem_singleton_iff, exists_const] at ha hb
    rw [ha, hb, sub_self] at hn
    exact_mod_cast hn.symm⟩
  have hP : ∀ i, Complex.IsNonCongruent (xiPoles C ħ V i) :=
    fun i => isNonCongruent_mono hN.2 (Set.subset_iUnion _ i)
  obtain ⟨G, g, hg⟩ := exists_isGTLAction hq hħr hc V hP
  have hR := isCommutativeRMatrix_rMatrixOp (C := C) (V := V) (W := V) (c := cT)
      isTCartanInverse_slTwo hω
  set RY := rMatrixOp C ħ V V 2 cT false
  obtain ⟨PV, PW, K, hbV, hbW, hPV, hPW⟩ := exists_isPoleBound_pair hħ0 V V
  obtain ⟨RU, hU⟩ := exists_isCommutativeRMatrix_loop (σ := false)
    (P := fun b i => if b then PV i else PW i) hħr hbV hbW (fun b i => by
      cases b
      exacts [isNonCongruent_mono (hP i) (hPW i), isNonCongruent_mono (hP i) (hPV i)])
    hg hg isTCartanInverse_slTwo hpos
  have hstar := hEq V V hN hN G G g g hg hg RY RU (by rw [hσ]; exact hR) hU
  -- determinants
  have hdetY : ∀ᶠ s in codiscrete ℂ, LinearMap.det (RY s) = detRatio (s / ħ) :=
    eventually_det_isCommutativeRMatrix e₀ hξ hħ0 hR
  set G₁ : ℂ → ℂ := fun s => LinearMap.det (RU (ζ s))
  have hstep : ∀ᶠ s in codiscrete ℂ, LinearMap.det (RY s) * LinearMap.det (J V V s) =
      LinearMap.det (J V V (-s)) * G₁ s := by
    filter_upwards [hstar] with s hs
    have e : (TensorProduct.comm ℂ V V).toLinearMap ∘ₗ (RY s ∘ₗ J V V s) =
        J V V (-s) ∘ₗ (TensorProduct.comm ℂ V V).toLinearMap ∘ₗ
          ((TensorProduct.congr g g).symm.toLinearMap ∘ₗ RU (ζ s) ∘ₗ
            (TensorProduct.congr g g).symm.symm.toLinearMap) :=
      LinearMap.ext hs
    have := congrArg LinearMap.det e
    simp only [LinearMap.det_comp] at this
    rw [LinearMap.det_conj] at this
    refine mul_left_cancel₀ (LinearEquiv.isUnit_det' (TensorProduct.comm ℂ V V)).ne_zero ?_
    rw [this]
    ring
  have hper : ∀ᶠ s in codiscrete ℂ,
      detRatio (s / ħ) * detRatio (-s / ħ) = G₁ s * G₁ (-s) := by
    filter_upwards [hdetY, tendsto_neg_codiscrete.eventually hdetY, hstep,
      tendsto_neg_codiscrete.eventually hstep, hJ V V hN hN,
      tendsto_neg_codiscrete.eventually (hJ V V hN hN)] with s h₁ h₂ h₃ h₄ h₅ h₆
    rw [neg_neg] at h₄
    rw [← h₁, ← h₂]
    refine mul_left_cancel₀
      (mul_ne_zero (h₅.map LinearMap.det).ne_zero (h₆.map LinearMap.det).ne_zero) ?_
    linear_combination (LinearMap.det (RY (-s)) * LinearMap.det (J V V (-s))) * h₃ +
      (LinearMap.det (J V V (-s)) * G₁ s) * h₄
  have hζ : ∀ s : ℂ, (ζ (s + 1) : ℂ) = ζ s ∧ (ζ (-(s + 1)) : ℂ) = ζ (-s) := fun s =>
    ⟨Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; ring⟩,
      Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩⟩
  refine not_eventually_periodic_detRatio hħ ?_
  filter_upwards [hper, (tendsto_add_codiscrete 1).eventually hper] with s h₁ h₂
  simp only [G₁, (hζ s).1, (hζ s).2] at h₁ h₂
  exact h₂.trans h₁.symm

/-- **With one tensor structure the equation of the commutative R-matrices fails.**  For `𝔰𝔩₂`,
`ħ = -i` and the inverse `(2, 1)` of the `T`-Cartan matrix there is no meromorphic tensor structure
`J` with `P R^Y(s) J_{12}(s) = J_{21}(-s) P R^U(exp(2πis))`, so `exists_tensorStructures_rMatrix`
needs its two structures.

Route: the case `ħ = -i` of `not_exists_isUnit_single_rMatrix`. -/
theorem not_exists_single_tensorStructure_rMatrix (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * -Complex.I)) (c : Bool → Fin 1 → ℂ)
    (hc : ∀ i, c true i * c false i =
      CartanDatum.slTwo.d i * Complex.Gamma (-Complex.I * CartanDatum.slTwo.d i) ^ 2) :
    let C := CartanDatum.slTwo
    let ħ := -Complex.I
    let cT : Fin 1 → Fin 1 → LaurentPolynomial ℤ := fun _ _ => 1
    let NC : ObjectProperty (ModuleCat.{0} (Yangian C ħ)) := fun V =>
      FiniteDimensional ℂ V ∧ Complex.IsNonCongruent (⋃ i, xiPoles C ħ V i)
    let ζ : ℂ → ℂˣ := fun s =>
      Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)
    C.IsTCartanInverse 2 cT ∧
    ¬ ∃ J, IsMeromorphicTensorStructureOn C ħ q c NC J ∧
      ∀ V W, NC V → NC W →
        ∀ (GV GW : ModuleCat.{0} (QuantumAffine C q)) (gV : V ≃ₗ[ℂ] GV) (gW : W ≃ₗ[ℂ] GW),
          IsGTLAction (q := q) C ħ c gV → IsGTLAction (q := q) C ħ c gW →
          ∀ (RY : ℂ → Module.End ℂ (V ⊗[ℂ] W)) (RU : ℂ → Module.End ℂ (GV ⊗[ℂ] GW)),
            IsCommutativeRMatrix C ħ 2 cT (decide (0 < ħ.im)) RY →
            QuantumAffine.IsCommutativeRMatrix C q ħ 2 cT RU →
            ∀ᶠ s in codiscrete ℂ, ∀ x : V ⊗[ℂ] W,
              TensorProduct.comm ℂ V W (RY s (J V W s x)) =
                J W V (-s) (TensorProduct.comm ℂ V W ((TensorProduct.congr gV gW).symm
                  (RU (ζ s) (TensorProduct.congr gV gW x)))) := by
  intro C ħ cT NC ζ
  exact ⟨isTCartanInverse_slTwo, fun ⟨J, hJ, hEq⟩ =>
    not_exists_isUnit_single_rMatrix ħ (by simp [ħ]) q hq c hc ⟨J, hJ.isUnit, hEq⟩⟩

end QuantumGroup.Yangian

end
