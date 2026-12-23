import Canon.Lemmas.Hennings.CounitValue
import Canon.Lemmas.Hopf.AdjointCoinvariants
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Links3.Hopf.UniversalLinkInvariant
import Canon.Published3.Hopf.UniversalLinkInvariant

/-!
# Tests for the universal invariant of links

* The universal invariant of the closure of a bottom tangle is the image of the universal invariant
  of the bottom tangle under the universal quantum trace in every factor.
* It does not depend on the points from which the components are read, and that of a circle without
  crossings not on the direction of the circle either.
* Values: `tr_q 1` for the circle, `tr_q v⁻¹` and `tr_q v` for the circle with a positive and with a
  negative curl, and the clasp element for the Hopf link.
* The ad-invariant linear forms on `A` are those that factor through the universal quantum trace,
  and the value of such a form on the universal invariant of a link is read off from the bottom
  tangle.  The counit gives `1` for all links, and the quantum character of a representation gives
  its quantum dimension for a circle.
-/

namespace Published3.UniversalLinkInvariantSanity

open TensorProduct Diagram Diagram.Sliced Diagram.Elementary HopfAlgebra BottomWord
  Links.BeadDecoration Links.StrandProducts

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### The closure of a bottom tangle -/

/-- The universal invariant of the closure of a bottom tangle is the image of the universal
invariant of the bottom tangle under the universal quantum trace in every factor. -/
theorem universalLinkInvariant_closure {R : A ⊗[k] A} {v : A}
    (hκ : IsUnit (Hopf.balancingElement k R v)) {w : List (List Diagram.Elementary)} {n : ℕ}
    (hw : IsBottomTangle w n) :
    universalLinkInvariant k R v (closure w n)
        (fun i : Fin n => (w.length - 1, false, 2 * i.val + 1)) =
      PiTensorProduct.map (fun _ => universalQuantumTrace k A)
        (Hopf.universalInvariant k R v w n) := by
  have h1 : LinearMap.mulLeft k (Ring.inverse (Hopf.balancingElement k R v)) ∘ₗ
      LinearMap.mulLeft k (Hopf.balancingElement k R v) = LinearMap.id := by
    ext x
    simp [← mul_assoc, Ring.inverse_mul_cancel _ hκ]
  rw [universalLinkInvariant_eq, strandProducts_closure R v hw, ← LinearMap.comp_apply,
    ← PiTensorProduct.map_comp]
  simp only [LinearMap.comp_assoc, h1, LinearMap.comp_id]

/-- In a ribbon Hopf algebra the universal invariant of a circle with a positive curl is
`tr_q v⁻¹`, and that of a circle with a negative curl is `tr_q v`. -/
theorem universalLinkInvariant_curl {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v) :
    universalLinkInvariant k R v [[max, max], [id, crossPos, id], [id, id, min], [min]]
        (fun i : Fin 1 => (2, false, 2 * i.val + 1)) =
        PiTensorProduct.tprod k (fun _ => universalQuantumTrace k A (Ring.inverse v)) ∧
      universalLinkInvariant k R v [[max, max], [id, crossNeg, id], [id, id, min], [min]]
        (fun i : Fin 1 => (2, false, 2 * i.val + 1)) =
        PiTensorProduct.tprod k (fun _ => universalQuantumTrace k A v) := by
  have hκ := hv.isPivotalElem_balancingElement.isUnit
  have h1 := universalLinkInvariant_closure hκ (w := kink) (n := 1) (by decide)
  have h2 := universalLinkInvariant_closure hκ (w := kinkNeg) (n := 1) (by decide)
  rw [Hopf.universalInvariant_kink hv, PiTensorProduct.map_tprod] at h1
  rw [Hopf.universalInvariant_kinkNeg hv, PiTensorProduct.map_tprod] at h2
  exact ⟨h1, h2⟩

/-- The universal invariant of the Hopf link is the class of the clasp element. -/
theorem universalLinkInvariant_hopfLink {R : A ⊗[k] A} {v : A}
    (hκ : IsUnit (Hopf.balancingElement k R v)) :
    universalLinkInvariant k R v
        [[max, max], [id, crossPos, id], [id, crossPos, id], [min, min]]
        (fun i : Fin 2 => (2, false, 2 * i.val + 1)) =
      PiTensorProduct.map (fun _ => universalQuantumTrace k A)
        (Hopf.pairTensor k A (Hopf.claspElement k R)) := by
  have h := universalLinkInvariant_closure hκ (w := clasp) (n := 2) (by decide)
  rwa [Hopf.universalInvariant_clasp] at h

/-! ### Starting points and directions -/

private theorem trace_mul_comm {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v) (x y : A) :
    universalQuantumTrace k A (Ring.inverse (Hopf.balancingElement k R v) * (x * y)) =
      universalQuantumTrace k A (Ring.inverse (Hopf.balancingElement k R v) * (y * x)) := by
  have hg := hv.isPivotalElem_balancingElement
  have h : ∀ a b : A, universalQuantumTrace k A (a * b) =
      universalQuantumTrace k A (b * antipode k (antipode k a)) := by
    refine (Hopf.map_adjoint_eq_counit_smul_iff _).1 fun a b => ?_
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨(a, b), rfl⟩)
  have e1 : y * antipode k (antipode k (antipode k (Hopf.balancingElement k R v) * x)) =
      y * x * antipode k (Hopf.balancingElement k R v) := by
    rw [hg.antipode_antipode, ← mul_assoc (Hopf.balancingElement k R v), hg.mul_antipode_cancel,
      one_mul, mul_assoc]
  have e2 : y * x * antipode k (antipode k (antipode k (Hopf.balancingElement k R v))) =
      y * x * antipode k (Hopf.balancingElement k R v) := by
    rw [hg.antipode_antipode, hg.mul_antipode_cancel, one_mul]
  rw [hv.ringInverse_balancingElement, ← mul_assoc, h, e1, h _ (y * x), e2]

/-- The universal invariant of a link does not depend on the points from which the components are
read. -/
theorem universalLinkInvariant_congr {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v)
    {w : List (List Diagram.Elementary)} {n : ℕ} {g g' : Fin n → ℕ × Bool × ℕ}
    (hg : Hennings.closureBracket.IsBasePoints w (List.ofFn g)) (hg' : ∀ i, g' i ∈ orbit w (g i)) :
    universalLinkInvariant k R v w g' = universalLinkInvariant k R v w g := by
  rw [universalLinkInvariant_eq, universalLinkInvariant_eq]
  exact Links.StrandProducts.map_eq_map_of_mem_orbit R v hg hg' _ (trace_mul_comm hv)

private theorem universalLinkInvariant_circle_eq (R : A ⊗[k] A) (v : A) (b : Bool) :
    universalLinkInvariant k R v [[max], [min]] (fun _ : Fin 1 => (0, false, if b then 0 else 1)) =
      PiTensorProduct.tprod k fun _ => universalQuantumTrace k A
        (Ring.inverse (Hopf.balancingElement k R v) *
          if b then Ring.inverse (Hopf.balancingElement k R v)
          else Hopf.balancingElement k R v) := by
  have hslots : Hopf.beadSlots (List.ofFn fun _ : Fin 1 =>
      ((orbit [[max], [min]] (0, false, if b then 0 else 1)).flatMap
        (Hopf.tangleBeadAt [[max], [min]])).reverse) = [(0, Sum.inr b)] := by
    cases b <;> decide
  have h : strandProducts k R v [[max], [min]]
      (fun _ : Fin 1 => (0, false, if b then 0 else 1)) = PiTensorProduct.tprod k fun _ =>
        if b then Ring.inverse (Hopf.balancingElement k R v) else Hopf.balancingElement k R v := by
    refine (strandProducts_eq_of_slots R v hslots (by cases b <;> decide)).trans ?_
    cases b <;>
    · simp [Hopf.slotElement, List.ofFn_succ, Hopf.beadMul, Hopf.slotMap,
        MultilinearMap.mkPiAlgebraFin_apply]
      congr 1
      funext i
      fin_cases i
      simp
  rw [universalLinkInvariant_eq, h, PiTensorProduct.map_tprod]
  rfl

/-- The universal invariant of a circle without crossings is `tr_q 1`, in both directions: run
through clockwise it carries `κ⁻¹` at its maximum, run through counterclockwise `κ` at its
minimum. -/
theorem universalLinkInvariant_circle {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v)
    (clockwise : Bool) :
    universalLinkInvariant k R v [[max], [min]]
        (fun _ : Fin 1 => (0, false, if clockwise then 0 else 1)) =
      PiTensorProduct.tprod k fun _ => universalQuantumTrace k A 1 := by
  have hg := hv.isPivotalElem_balancingElement
  have h1 : Ring.inverse (Hopf.balancingElement k R v) * Hopf.balancingElement k R v = 1 := by
    rw [hv.ringInverse_balancingElement, hg.antipode_mul_cancel]
  rw [universalLinkInvariant_circle_eq]
  refine congrArg _ (funext fun _ => ?_)
  cases clockwise
  · simp [h1]
  · rw [if_pos rfl, ← h1]
    -- the values at `κ = ∑ S(β) α v⁻¹` and at `κ⁻¹ = ∑ α S(β) v⁻¹` agree
    have key : ∀ T : A ⊗[k] A, universalQuantumTrace k A
        (Ring.inverse (Hopf.balancingElement k R v) * (Hopf.mulAntipode k T * Ring.inverse v)) =
        universalQuantumTrace k A
          (Ring.inverse (Hopf.balancingElement k R v) *
            (Hopf.drinfeldMap k T * Ring.inverse v)) := by
      intro T
      induction T using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        have hc := Hopf.ringInverse_central hv.isUnit_ribbon hv.central
        rw [Hopf.mulAntipode_tmul, Hopf.drinfeldMap_tmul, mul_assoc a, ← hc, ← mul_assoc a,
          trace_mul_comm hv, ← mul_assoc (antipode k b)]
      | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
    have h2 : Ring.inverse (Hopf.balancingElement k R v) =
        Hopf.mulAntipode k R * Ring.inverse v := by
      rw [hv.ringInverse_balancingElement, Hopf.balancingElement, antipode_mul_antidistrib,
        hv.toIsUniversalRMatrix.antipode_drinfeldElement,
        Hopf.antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq]
      exact Hopf.ringInverse_central hv.isUnit_ribbon hv.central _
    have h3 := key R
    rw [← h2] at h3
    exact h3

/-! ### Values under ad-invariant linear forms -/

/-- An ad-invariant linear form on `A` factors in exactly one way through the universal quantum
trace. -/
theorem existsUnique_form {f : A →ₗ[k] k} (hf : Hopf.IsAdInvariant k f) :
    ∃! t : (A ⧸ adjointRelations k A) →ₗ[k] k, t ∘ₗ universalQuantumTrace k A = f := by
  have h : adjointRelations k A ≤ LinearMap.ker f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    simp [hf x y]
  exact ⟨(adjointRelations k A).liftQ f h, Submodule.liftQ_mkQ _ f h, fun t ht =>
    Submodule.linearMap_qext _ (ht.trans (Submodule.liftQ_mkQ _ f h).symm)⟩

/-- The value of an ad-invariant form, in every factor, on the universal invariant of the closure of
a bottom tangle is its value on the universal invariant of the bottom tangle. -/
theorem piTensorForm_universalLinkInvariant {R : A ⊗[k] A} {v : A}
    (hκ : IsUnit (Hopf.balancingElement k R v)) {f : A →ₗ[k] k}
    {t : (A ⧸ adjointRelations k A) →ₗ[k] k} (ht : t ∘ₗ universalQuantumTrace k A = f)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hw : IsBottomTangle w n) :
    Hopf.piTensorForm k (fun _ => t) (universalLinkInvariant k R v (closure w n)
        fun i : Fin n => (w.length - 1, false, 2 * i.val + 1)) =
      Hopf.piTensorForm k (fun _ => f) (Hopf.universalInvariant k R v w n) := by
  have h : Hopf.piTensorForm k (fun _ : Fin n => t) ∘ₗ
      PiTensorProduct.map (fun _ => universalQuantumTrace k A) =
      Hopf.piTensorForm k (fun _ : Fin n => f) := by
    ext x
    simp [Hopf.piTensorForm_tprod, ← ht]
  rw [universalLinkInvariant_closure hκ hw, ← LinearMap.comp_apply, h]

/-- In a ribbon Hopf algebra the counit gives the value `1` for every link that is drawn as the
closure of a bottom tangle. -/
theorem universalLinkInvariant_counit {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v)
    {t : (A ⧸ adjointRelations k A) →ₗ[k] k}
    (ht : t ∘ₗ universalQuantumTrace k A = Coalgebra.counit) {w : List (List Diagram.Elementary)}
    {n : ℕ} (hw : IsBottomTangle w n) :
    Hopf.piTensorForm k (fun _ => t) (universalLinkInvariant k R v (closure w n)
      fun i : Fin n => (w.length - 1, false, 2 * i.val + 1)) = 1 := by
  rw [piTensorForm_universalLinkInvariant hv.isPivotalElem_balancingElement.isUnit ht hw]
  exact Hopf.piTensorForm_counit_universalInvariant hv hw

/-- The quantum character of a representation gives its quantum dimension for a circle, and the
quantum trace of `v⁻¹` for a circle with a positive curl. -/
theorem universalLinkInvariant_quantumCharacter {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] {R : A ⊗[k] A} {v : A} (hv : Hopf.IsRibbonElement k R v)
    (ρ : A →ₐ[k] Module.End k V) {t : (A ⧸ adjointRelations k A) →ₗ[k] k}
    (ht : t ∘ₗ universalQuantumTrace k A =
      Hopf.quantumCharacter ρ (Hopf.balancingElement k R v)) :
    Hopf.piTensorForm k (fun _ => t)
        (universalLinkInvariant k R v [[max], [min]] fun _ : Fin 1 => (0, false, 1)) =
        Hopf.quantumDim ρ (Hopf.balancingElement k R v) ∧
      Hopf.piTensorForm k (fun _ => t)
        (universalLinkInvariant k R v [[max, max], [id, crossPos, id], [id, id, min], [min]]
          fun i : Fin 1 => (2, false, 2 * i.val + 1)) =
        Hopf.quantumTraceB ρ (Hopf.balancingElement k R v) (ρ (Ring.inverse v)) := by
  have h : ∀ x, t (universalQuantumTrace k A x) =
      Hopf.quantumCharacter ρ (Hopf.balancingElement k R v) x := fun x => LinearMap.congr_fun ht x
  constructor
  · refine (congrArg (Hopf.piTensorForm k fun _ => t)
      (universalLinkInvariant_circle hv false)).trans ?_
    rw [Hopf.piTensorForm_tprod, Fin.prod_univ_one, h, Hopf.quantumCharacter_one]
  · rw [(universalLinkInvariant_curl hv).1, Hopf.piTensorForm_tprod, Fin.prod_univ_one, h,
      Hopf.quantumCharacter_apply]

end Published3.UniversalLinkInvariantSanity
