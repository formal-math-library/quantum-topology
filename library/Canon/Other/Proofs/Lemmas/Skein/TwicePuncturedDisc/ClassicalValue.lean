import Canon.Other.Proofs.Lemmas.Skein.Coefficients.Change
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.AlgebraMap
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDiscTrace
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisEndLoops
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The classical values of links in the twice-punctured disc

An affine map carries the twice-punctured disc into the plane without the points `0` and `1`,
whose fundamental group is free on the two lassos; it carries the three standard loops to loops
that represent the two lassos and their product. Write the class of a link as a polynomial in the
three standard loops. At parameter `-1` its value at minus the traces of `W`, `V` and `W * V` is
the product over the components of minus the traces of their words in `W` and `V`; as every
triple of numbers is such a triple of traces, this determines the polynomial.

## Main definitions

* `Canon.Skein.TwicePuncturedDisc.toAxisPlane`: the affine map.

## Main results

* `Canon.Skein.TwicePuncturedDisc.eval₂_symm_mk`: the value of a link.
* `Canon.Skein.TwicePuncturedDisc.map_symm_mk_eq`: the value determines the polynomial.
-/

noncomputable section

open Set Function MvPolynomial
open scoped Manifold ContDiff MatrixGroups

namespace Canon.Skein.TwicePuncturedDisc

open AxisPunctures (complement base lasso span circleLoop)

/-- The affine map to the plane without `0` and `1`, the left puncture going to `0` and the right
one to `1`. -/
def toAxisPlane : C(twicePuncturedDisc, complement 2) :=
  ⟨fun p => ⟨⟨(p.1.1 + 2) / 4, p.1.2 / 4⟩, fun k hk => by
    obtain ⟨-, h1, h2⟩ := mem_twicePuncturedDisc.1 p.2
    rw [Complex.ext_iff, Complex.natCast_re, Complex.natCast_im] at hk
    fin_cases k
    · exact h2 (Prod.ext (by simp at hk; linarith [hk.1]) (by simp at hk; linarith [hk.2]))
    · exact h1 (Prod.ext (by simp at hk; linarith [hk.1]) (by simp at hk; linarith [hk.2]))⟩,
    Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      ((((continuous_fst.comp continuous_subtype_val).add continuous_const).div_const 4).prodMk
        ((continuous_snd.comp continuous_subtype_val).div_const 4))) _⟩

private lemma toAxisPlane_circlePoint {γ : ℝ → twicePuncturedDisc} {c r : ℝ}
    (hγ : ∀ t, (γ t).1 = circlePoint c r t) (t : ℝ) :
    (toAxisPlane (γ t)).1 = AxisPunctures.circlePoint (((c + 2) / 4 : ℝ) : ℂ) (r / 4) t := by
  rw [show (toAxisPlane (γ t)).1 = ⟨((γ t).1.1 + 2) / 4, (γ t).1.2 / 4⟩ from rfl, hγ]
  apply Complex.ext <;>
    simp only [AxisPunctures.circlePoint, circlePoint, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
    ring

/-- A circle with centre midway between the gaps `j` and `i` and encircling the punctures between
them represents their span. -/
private lemma loopRepresents_circle {i j : ℕ} (hij : j ≤ i) {c r : ℝ}
    (hc : c = ((i : ℝ) + j - 1) / 2) (hr : 0 ≤ r) (hsep : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : Fin 2,
      |((k : ℕ) : ℝ) - c| ≠ (1 - s) * (((i : ℝ) - j) / 2) + s * r)
    {γ : ℝ → complement 2} (hγ : ∀ t, (γ t).1 = AxisPunctures.circlePoint (c : ℂ) r t) :
    LoopRepresents γ (span 2 i j) := by
  let rad : ℝ → ℝ := fun s =>
    (1 - (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)) * (((i : ℝ) - j) / 2) +
      (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) * r
  have hρ : (0 : ℝ) ≤ ((i : ℝ) - j) / 2 := by
    have : (j : ℝ) ≤ i := by exact_mod_cast hij
    linarith
  have hmem : ∀ s t : ℝ, AxisPunctures.circlePoint (c : ℂ) (rad s) t ∈ complement 2 := by
    intro s t
    obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one s).2
    refine AxisPunctures.circlePoint_mem_complement
      (add_nonneg (mul_nonneg (by linarith) hρ) (mul_nonneg h0 hr)) (fun k => ?_) t
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hsep _ ⟨h0, h1⟩ k
  let H : C(ℝ × ℝ, complement 2) := ⟨fun p => ⟨_, hmem p.1 p.2⟩, by
    refine Continuous.subtype_mk ?_ _
    simp only [rad, AxisPunctures.circlePoint]
    fun_prop⟩
  have h : ∀ t, AxisPunctures.circlePoint (c : ℂ) (((i : ℝ) - j) / 2) t ∈ complement 2 := by
    intro t
    simpa [rad] using hmem 0 t
  obtain ⟨w, hw⟩ := AxisPunctures.exists_tie_circleLoop_eq_span (n := 2) hij
    (c := (c : ℂ)) (by rw [hc]) rfl h
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective w
  have h₀ : LoopRepresents (fun t => (⟨_, h t⟩ : complement 2)) (span 2 i j) := by
    refine ⟨circleLoop h, p, fun t => rfl, ?_⟩
    rw [← hw, AxisPunctures.tie]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have e₀ : (fun t => H (0, t)) = fun t => (⟨_, h t⟩ : complement 2) :=
    funext fun t => Subtype.ext (by simp [H, rad])
  have e₁ : (fun t => H (1, t)) = γ := funext fun t => Subtype.ext (by simp [H, rad, hγ])
  rw [← e₁]
  exact LoopRepresents.of_homotopy (H := H)
    (fun s t => Subtype.ext (AxisPunctures.circlePoint_periodic _ _ t)) (by rwa [e₀])

/-- The left loop goes to the lasso round `0`. -/
lemma loopRepresents_toAxisPlane_loopLeft :
    LoopRepresents (fun t => toAxisPlane (loopLeft t)) (lasso 2 0) :=
  loopRepresents_circle (i := 1) (j := 0) zero_le_one (c := 0) (r := 1 / 4) (by norm_num)
    (by norm_num) (fun s hs k => by
      fin_cases k <;> norm_num <;> intro h <;> linarith [hs.1, hs.2])
    fun t => (toAxisPlane_circlePoint (c := -2) (r := 1) (fun _ => rfl) t).trans (by norm_num)

/-- The right loop goes to the lasso round `1`. -/
lemma loopRepresents_toAxisPlane_loopRight :
    LoopRepresents (fun t => toAxisPlane (loopRight t)) (lasso 2 1) :=
  loopRepresents_circle (i := 2) (j := 1) one_le_two (c := 1) (r := 1 / 4) (by norm_num)
    (by norm_num) (fun s hs k => by
      fin_cases k <;> norm_num <;> intro h <;> linarith [hs.1, hs.2])
    fun t => (toAxisPlane_circlePoint (c := 2) (r := 1) (fun _ => rfl) t).trans (by norm_num)

/-- The outer loop goes to the product of the lassos. -/
lemma loopRepresents_toAxisPlane_loopOuter :
    LoopRepresents (fun t => toAxisPlane (loopOuter t)) (lasso 2 0 * lasso 2 1) := by
  have h := AxisPunctures.prod_lasso 2
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h
  rw [show lasso 2 0 * lasso 2 1 = span 2 2 0 from h]
  exact loopRepresents_circle (i := 2) (j := 0) zero_le_two (c := 1 / 2) (r := 7 / 8)
    (by norm_num) (by norm_num)
    (fun s hs k => by fin_cases k <;> norm_num <;> intro h <;> linarith [hs.1, hs.2])
    fun t => (toAxisPlane_circlePoint (c := 0) (r := 7 / 2) (fun _ => rfl) t).trans (by norm_num)

/-- Every triple of numbers is the triple of traces of two matrices and of their product. -/
lemma exists_slTrace_eq (v : Fin 3 → ℂ) :
    ∃ W V : SL(2, ℂ), ![slTrace W, slTrace V, slTrace (W * V)] = v := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (v 2 ^ 2 - 4) (n := 2) two_pos
  set u := (v 2 + s) / 2 with hu
  have h : u * (v 2 - u) = 1 := by rw [hu]; linear_combination (-1 / 4 : ℂ) * hs
  refine ⟨⟨!![v 0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩,
    ⟨!![0, u; -(v 2 - u), v 1], by rw [Matrix.det_fin_two]; simp; linear_combination h⟩, ?_⟩
  funext k
  fin_cases k
  · simp [slTrace, Matrix.trace_fin_two]
  · simp [slTrace, Matrix.trace_fin_two]
  · show Matrix.trace (!![v 0, -1; 1, 0] * !![0, u; -(v 2 - u), v 1]) = v 2
    simp [Matrix.trace_fin_two]

/-- A polynomial is determined by its values at minus the traces. -/
lemma eq_of_eval_slTrace {P Q : MvPolynomial (Fin 3) ℂ}
    (h : ∀ W V : SL(2, ℂ), eval ![-slTrace W, -slTrace V, -slTrace (W * V)] P =
      eval ![-slTrace W, -slTrace V, -slTrace (W * V)] Q) : P = Q := by
  refine MvPolynomial.funext fun v => ?_
  obtain ⟨W, V, hv⟩ := exists_slTrace_eq fun k => -v k
  have e : ![-slTrace W, -slTrace V, -slTrace (W * V)] = v := by
    funext k
    have hk := congrFun hv k
    fin_cases k <;> simp at hk ⊢ <;> rw [hk, neg_neg]
  exact e ▸ h W V

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The value of a link at parameter `-1`: its polynomial in the three standard loops takes at
minus the traces of `W`, `V` and `W * V` the product of minus the traces of the words of its
components in `W` and `V`. -/
theorem eval₂_symm_mk (φ : R →+* ℂ) (hφ : φ A = -1)
    (e : MvPolynomial (Fin 3) R ≃ₐ[R] SkeinAlgebra orientation R A)
    (he₀ : e (X 0) = SkeinAlgebra.mk orientation R A loopLeft.flatLift)
    (he₁ : e (X 1) = SkeinAlgebra.mk orientation R A loopRight.flatLift)
    (he₂ : e (X 2) = SkeinAlgebra.mk orientation R A loopOuter.flatLift)
    (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (twicePuncturedDisc × openUnitInterval))
    (g : Fin L.numComponents → FreeGroup (Fin 2))
    (hg : ∀ i, LoopRepresents (fun t => toAxisPlane (L.curve i t).1)
      (FreeGroup.lift (lasso 2) (g i))) (W V : SL(2, ℂ)) :
    eval₂ φ ![-slTrace W, -slTrace V, -slTrace (W * V)]
        (e.symm (SkeinAlgebra.mk orientation R A L)) =
      ∏ i, -slTrace (FreeGroup.lift ![W, V] (g i)) := by
  have := pathConnectedSpace_twicePuncturedDisc
  obtain ⟨-, q, -, -⟩ := loopRepresents_toAxisPlane_loopLeft
  let pf := MulEquiv.ofBijective (FreeGroup.lift (lasso 2)) (AxisPunctures.bijective_lift_lasso 2)
  let θ : FundamentalGroup (complement 2) (base 2) →* SL(2, ℂ) :=
    (FreeGroup.lift ![W, V]).comp pf.symm.toMonoidHom
  have hθ : ∀ w, θ (FreeGroup.lift (lasso 2) w) = FreeGroup.lift ![W, V] w := fun w => by
    show FreeGroup.lift ![W, V] (pf.symm (pf w)) = _
    rw [pf.symm_apply_apply]
  let ρ : FundamentalGroup twicePuncturedDisc (loopLeft 0) →* SL(2, ℂ) :=
    θ.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath q.symm).toMonoidHom.comp
      (FundamentalGroup.mapOfEq toAxisPlane rfl))
  -- the trace at a curve is the trace of the word of its image
  have hρ : ∀ (γ : ℝ → twicePuncturedDisc)
      (k : FundamentalGroup twicePuncturedDisc (loopLeft 0))
      (w : FreeGroup (Fin 2)), LoopRepresents γ k →
      LoopRepresents (fun t => toAxisPlane (γ t)) (FreeGroup.lift (lasso 2) w) →
        slTrace (ρ k) = slTrace (FreeGroup.lift ![W, V] w) := fun γ k w hk hw => by
    obtain ⟨c, hc⟩ :=
      isConj_iff.1 (hw.isConj ((hk.mapOfEq toAxisPlane rfl).mulEquivOfPath q.symm))
    show slTrace (θ _) = _
    rw [← hθ w]
    erw [← hc]
    rw [map_mul, map_mul, map_inv, slTrace_mul_comm, inv_mul_cancel_left]
  let f : MvPolynomial (Fin 3) R →+* ℂ :=
    (((traceHom ρ orientation : SkeinAlgebra orientation ℂ (-1) →ₐ[ℂ] ℂ) :
      SkeinAlgebra orientation ℂ (-1) →+* ℂ).comp
        (SkeinAlgebra.coeffRingHom φ (Units.ext hφ))).comp (e : MvPolynomial (Fin 3) R →+* _)
  have hmk : ∀
      (K : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (twicePuncturedDisc × openUnitInterval))
      (w : Fin K.numComponents → FreeGroup (Fin 2)),
      (∀ i, LoopRepresents (fun t => toAxisPlane (K.curve i t).1)
        (FreeGroup.lift (lasso 2) (w i))) →
      f (e.symm (SkeinAlgebra.mk orientation R A K)) =
        ∏ i, -slTrace (FreeGroup.lift ![W, V] (w i)) := fun K w hw => by
    choose k hk using fun i => exists_loopRepresents
      ((thickeningProjection twicePuncturedDisc).comp (curveMap K i))
      ((isCircuit_curveMap K i).periodic.comp Prod.fst) (loopLeft 0)
    show traceHom ρ orientation (SkeinAlgebra.coeffMap φ _ (e (e.symm _))) = _
    rw [e.apply_symm_apply, SkeinAlgebra.coeffMap_mk, traceHom_mk ρ orientation K k hk]
    exact Finset.prod_congr rfl fun i _ => congrArg Neg.neg (hρ _ _ _ (hk i) (hw i))
  have hloop : ∀ (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc)
      (w : FreeGroup (Fin 2)),
      LoopRepresents (fun t => toAxisPlane (γ t)) (FreeGroup.lift (lasso 2) w) →
      f (e.symm (SkeinAlgebra.mk orientation R A γ.flatLift)) =
        -slTrace (FreeGroup.lift ![W, V] w) := fun γ w hw =>
    (hmk γ.flatLift (fun _ => w) fun _ => hw).trans (Fin.prod_univ_one _)
  rw [← hmk L g hg]
  refine congrFun (congrArg DFunLike.coe
    (MvPolynomial.ringHom_ext (f := eval₂Hom φ _) (g := f) (fun r => ?_) fun k => ?_)) _
  · show eval₂Hom φ _ (C r) = traceHom ρ orientation (SkeinAlgebra.coeffMap φ _ (e (C r)))
    rw [eval₂Hom_C, ← MvPolynomial.algebraMap_eq, e.commutes, Algebra.algebraMap_eq_smul_one,
      map_smulₛₗ, SkeinAlgebra.coeffMap_one, map_smul, map_one, smul_eq_mul, mul_one]
  · fin_cases k
    · simpa [← he₀, FreeGroup.lift_apply_of] using (hloop loopLeft (.of 0)
        (by simpa using loopRepresents_toAxisPlane_loopLeft)).symm
    · simpa [← he₁, FreeGroup.lift_apply_of] using (hloop loopRight (.of 1)
        (by simpa using loopRepresents_toAxisPlane_loopRight)).symm
    · simpa [← he₂, FreeGroup.lift_apply_of] using (hloop loopOuter (.of 0 * .of 1)
        (by simpa using loopRepresents_toAxisPlane_loopOuter)).symm

/-- At parameter `-1` the words of the components determine the polynomial of a link: it is any
polynomial with the same values at minus the traces. -/
theorem map_symm_mk_eq (φ : R →+* ℂ) (hφ : φ A = -1)
    (e : MvPolynomial (Fin 3) R ≃ₐ[R] SkeinAlgebra orientation R A)
    (he₀ : e (X 0) = SkeinAlgebra.mk orientation R A loopLeft.flatLift)
    (he₁ : e (X 1) = SkeinAlgebra.mk orientation R A loopRight.flatLift)
    (he₂ : e (X 2) = SkeinAlgebra.mk orientation R A loopOuter.flatLift)
    (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (twicePuncturedDisc × openUnitInterval))
    (g : Fin L.numComponents → FreeGroup (Fin 2))
    (hg : ∀ i, LoopRepresents (fun t => toAxisPlane (L.curve i t).1)
      (FreeGroup.lift (lasso 2) (g i)))
    {P : MvPolynomial (Fin 3) ℂ}
    (hP : ∀ W V : SL(2, ℂ), eval ![-slTrace W, -slTrace V, -slTrace (W * V)] P =
      ∏ i, -slTrace (FreeGroup.lift ![W, V] (g i))) :
    map φ (e.symm (SkeinAlgebra.mk orientation R A L)) = P := by
  refine eq_of_eval_slTrace fun W V => ?_
  rw [eval_map, eval₂_symm_mk φ hφ e he₀ he₁ he₂ L g hg W V, hP]

end Canon.Skein.TwicePuncturedDisc

end
