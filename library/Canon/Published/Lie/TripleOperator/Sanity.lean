import Canon.Algebra.Lie.BelavinDrinfeld.Constant.Sanity
import Canon.Published.Lie.TensorOperator.Sanity
import Canon.Published.Lie.TripleOperator

/-!
# Tests for the operators of a Belavin–Drinfeld triple

An operator `f` of a triple satisfies `f + f* = 1` and the Yang–Baxter equation
`[f x, f y] = f ([f x, y] + [x, f y] - [x, y])`. The example is `sl₃` over the rationals with the
trace form and the triple `α₀ ↦ α₁`: an operator of the triple is computed on a basis, two of its
values are the same for every operator of the triple, and it is no operator of the empty triple.
-/

namespace Published.Lie

namespace TripleOperatorSanity

open LieModule Module TensorProduct LieAlgebra LieAlgebra.BelavinDrinfeld TensorOperatorSanity
open LieAlgebra.BelavinDrinfeld.ConstantSanity LieAlgebra.SpecialLinear
open Sl3Chevalley (basis cartan traceForm traceForm_apply)

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {K g : Type} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra] [IsTriangularizable K H g]
  {B : LinearMap.BilinForm K g} {c : K} {b : (IsKilling.rootSystem H).Base}
  {T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)} {f : Module.End K g}

/-- An operator of a triple satisfies the Yang–Baxter equation for operators and `f + f* = 1`. -/
theorem lie_map_and_form_map (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y)
    (hf : IsTripleOperator b T f) (x y : g) :
    ⁅f x, f y⁆ = f (⁅f x, y⁆ + ⁅x, f y⁆ - ⁅x, y⁆) ∧ B (f x) y + B x (f y) = B x y := by
  obtain ⟨e, r₀, he, hr₀, rfl⟩ := hf
  obtain ⟨hnd, hsymm, hinv⟩ := nondegenerate_of_eq_mul hc hB
  have h := (isClassicalYangBaxter_and_iff hnd hsymm hinv _).1
    (constantRMatrix_solution hc hB he hr₀)
  exact ⟨h.lie_map x y, h.form_map x y⟩

/-- The values of an operator of a triple `T` at root vectors `e` that are adapted to `T`. The
difference of the vectors of a root `β` and of `T β` goes to the vector of `β`, and the elements of
the Cartan subalgebra that belong to simple roots `γ` and `T γ` behave in the same way. The operator
is the identity at the positive roots outside the domain of `T` and zero at the negative roots
outside its range. -/
theorem exists_rootVectors (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y)
    (hf : IsTripleOperator b T f) : ∃ e : Dual K H → g, IsAdapted b T e ∧
      (∀ (β : H.root) (φ : Dual K H), T.Maps ((IsKilling.rootSystem H).root β) φ →
        f (e ((IsKilling.rootSystem H).root β) - e φ) = e ((IsKilling.rootSystem H).root β)) ∧
      (∀ γ : T.source, f ((IsKilling.cartanEquivDual H).symm (simpleRoot b γ) -
        (IsKilling.cartanEquivDual H).symm (simpleRoot b (T.map γ))) =
          (IsKilling.cartanEquivDual H).symm (simpleRoot b γ)) ∧
      (∀ β : H.root, b.IsPos β → (∀ φ, ¬T.Maps ((IsKilling.rootSystem H).root β) φ) →
        f (e ((IsKilling.rootSystem H).root β)) = e ((IsKilling.rootSystem H).root β)) ∧
      ∀ β : H.root, ¬b.IsPos β → (∀ φ, ¬T.Maps φ ((IsKilling.rootSystem H).root β)) →
        f (e ((IsKilling.rootSystem H).root β)) = 0 := by
  obtain ⟨e, r₀, he, hr₀, rfl⟩ := hf
  obtain ⟨hn, θ, hadapt⟩ := he
  have hiso : T.IsIsometric := fun i j => by
    have h := T.form_map i j
    rw [dualForm_eq_mul hc hB, dualForm_eq_mul hc hB] at h
    exact mul_left_cancel₀ (inv_ne_zero hc) h
  have h := isTripleOperator_constantRMatrix hc hB hn
    (isTransport_of_adapted hiso hc hB hn hadapt) hr₀
  have hpair {u v : g} (hp : IsPair (tensorOperator B (constantRMatrix b T e r₀)) u v) :
      tensorOperator B (constantRMatrix b T e r₀) (u - v) = u := by
    obtain ⟨y, rfl, rfl⟩ := hp
    rw [sub_sub_cancel]
  refine ⟨e, ⟨hn, θ, hadapt⟩, fun β φ hφ => hpair (h.pair_maps β φ hφ),
    fun γ => hpair (h.pair_cartan γ), fun β hβ hφ => ?_, fun β hβ hφ => ?_⟩
  · simpa using hpair (h.pair_source β hβ hφ)
  · simpa using hpair (h.pair_target β hβ hφ)

/-- For a triple with one label `γ` and its image `δ` this fixes the value at the difference of the
elements of `γ` and `δ`. -/
theorem apply_sub_of_singleton (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y)
    (hf : IsTripleOperator b T f) {γ δ : b.support} (hs : T.source = {γ}) (ht : T.target = {δ}) :
    f ((IsKilling.cartanEquivDual H).symm (simpleRoot b γ) -
      (IsKilling.cartanEquivDual H).symm (simpleRoot b δ)) =
        (IsKilling.cartanEquivDual H).symm (simpleRoot b γ) := by
  obtain ⟨-, -, -, h, -⟩ := exists_rootVectors hc hB hf
  have hm : γ ∈ T.source := hs ▸ Finset.mem_singleton_self γ
  have h1 := h ⟨γ, hm⟩
  rwa [label_of_target T ht] at h1

/-- An operator of a triple without labels fixes a vector in the root space of each simple root. -/
theorem exists_apply_eq_of_source_empty (hc : c ≠ 0) (hB : ∀ x y, B x y = c * killingForm K g x y)
    (hf : IsTripleOperator b T f) (hs : T.source = ∅) (γ : b.support) :
    ∃ z ∈ rootSpace H (simpleRoot b γ), z ≠ 0 ∧ f z = z := by
  obtain ⟨e, ⟨he, -⟩, -, -, hpos, -⟩ := exists_rootVectors hc hB hf
  refine ⟨_, (he γ.1).1, fun h0 => ?_, hpos γ.1 (RootPairing.Base.isPos_of_mem_support γ.2)
    fun φ ⟨_, h0, _⟩ => (IsKilling.rootSystem H).ne_zero γ.1 (h0.trans
      (Finset.sum_eq_zero fun δ _ =>
        absurd (hs ▸ δ.2 : (δ : b.support) ∈ (∅ : Finset b.support)) (Finset.notMem_empty _)))⟩
  have h := (he γ.1).2
  rw [h0, map_zero, LinearMap.zero_apply] at h
  exact zero_ne_one h

end General

/-- An operator of the r-matrix of the triple `α₀ ↦ α₁` of `sl₃`. -/
noncomputable def operator : Module.End ℚ g₃ :=
  tensorOperator traceForm (constantRMatrix basis.base triple rootVector
    ((2⁻¹ : ℚ) • omega₀ + (6⁻¹ : ℚ) • skew₀))

/-- It is an operator of the triple. -/
theorem isTripleOperator_operator : IsTripleOperator basis.base triple operator :=
  ⟨rootVector, _, rootVector_adapted, (compatible_value _).2 rfl, rfl⟩

/-- The trace form with an elementary matrix reads off an entry. -/
theorem flip_traceForm_E (i j : Fin 3) (hij : i ≠ j) (x : g₃) :
    traceForm.flip x (E i j hij) = x.1 j i :=
  (traceForm_apply _ x).trans (by rw [val_single, Matrix.trace_single_mul, one_smul])

/-- The operator in coordinates. -/
theorem operator_apply (x : g₃) :
    operator x = TensorProduct.lid ℚ g₃ ((traceForm.flip x).rTensor g₃
        (TensorProduct.map (cartan.incl : cartan →ₗ[ℚ] g₃) (cartan.incl : cartan →ₗ[ℚ] g₃)
          ((2⁻¹ : ℚ) • omega₀ + (6⁻¹ : ℚ) • skew₀))) +
      (x.1 0 1 • E 0 1 (by decide) + x.1 1 2 • E 1 2 (by decide) + x.1 0 2 • E 0 2 (by decide)) +
      (x.1 0 1 • E 1 2 (by decide) - x.1 2 1 • E 1 0 (by decide)) := by
  rw [operator, constantRMatrix_value, tensorOperator_apply]
  simp only [standardPart, map_add, map_sub, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    flip_traceForm_E]

/-- The values of the operator at the root vectors. -/
theorem operator_rootVectors :
    operator (E 0 1 (by decide)) = E 0 1 (by decide) + E 1 2 (by decide) ∧
      operator (E 1 2 (by decide)) = E 1 2 (by decide) ∧
      operator (E 0 2 (by decide)) = E 0 2 (by decide) ∧ operator (E 1 0 (by decide)) = 0 ∧
      operator (E 2 1 (by decide)) = -E 1 0 (by decide) ∧ operator (E 2 0 (by decide)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [operator_apply] <;>
    simp [omega₀, skew₀, traceForm_apply, Sl3Chevalley.h'_apply, val_single,
      Matrix.trace_mul_single]

/-- The values of the operator at the coroots. The difference `h₀ - h₁` goes to `h₀`. -/
theorem operator_h' :
    operator (basis.h' 0 : g₃) = (2 / 3 : ℚ) • (basis.h' 0 : g₃) + (1 / 3 : ℚ) • (basis.h' 1 : g₃) ∧
      operator (basis.h' 1 : g₃) =
        -(1 / 3 : ℚ) • (basis.h' 0 : g₃) + (1 / 3 : ℚ) • (basis.h' 1 : g₃) := by
  have h (i j : Fin 2) : traceForm.flip (basis.h' i : g₃) (basis.h' j : g₃) =
      if j = i then 2 else -1 := by
    refine (Sl3Chevalley.traceForm_h' j i).trans ?_
    fin_cases i <;> fin_cases j <;> norm_num [basis]
  constructor <;> rw [operator_apply] <;>
    simp [omega₀, skew₀, h, Sl3Chevalley.h'_apply] <;> module

/-- The Killing form of `sl₃` is six times the trace form. -/
theorem traceForm_eq_mul (x y : g₃) : traceForm x y = 6⁻¹ * killingForm ℚ g₃ x y := by
  rw [SlTrace.killingForm_sl, traceForm_apply]
  push_cast
  ring

/-- The identity is no operator of a triple, as `1 + 1* = 2`. -/
theorem not_isTripleOperator_one
    (T : BelavinDrinfeldTriple (cartan.dualForm traceForm) (simpleRoot basis.base)) :
    ¬IsTripleOperator basis.base T 1 := by
  intro h
  have h1 := (lie_map_and_form_map (by norm_num) traceForm_eq_mul h (E 0 1 (by decide))
    (E 1 0 (by decide))).2
  norm_num [traceForm_apply, val_single] at h1

/-- The elements of the Cartan subalgebra that belong to the simple roots, for the Killing form. -/
theorem cartanEquivDual_symm_simpleRoot (k : Fin 2) :
    (IsKilling.cartanEquivDual cartan).symm (simpleRoot basis.base (basis.baseSupportEquiv k)) =
      (6⁻¹ : ℚ) • basis.h' k := by
  have h (j : Fin 2) : α (lab k) (basis.h' j) =
      IsKilling.cartanEquivDual cartan ((6⁻¹ : ℚ) • basis.h' k) (basis.h' j) := by
    rw [simpleRoot_lab, basis.baseSupp_apply_h', map_smul]
    exact (Sl3Chevalley.traceForm_h' k j).symm.trans (traceForm_eq_mul _ _)
  exact (LinearEquiv.symm_apply_eq _).2 (Sl3Chevalley.dual_ext (h 0) (h 1))

/-- Every operator of a triple that sends `α₀` to `α₁` sends the difference `h₀ - h₁` of the coroots
to `h₀`. -/
theorem apply_h'_of_isTripleOperator :
    ∀ (T : BelavinDrinfeldTriple (cartan.dualForm traceForm) (simpleRoot basis.base))
      (f : Module.End ℚ (sl (Fin 3) ℚ)), T.source = {basis.baseSupportEquiv 0} →
      T.target = {basis.baseSupportEquiv 1} → IsTripleOperator basis.base T f →
      f (basis.h' 0 - basis.h' 1 : sl (Fin 3) ℚ) = (basis.h' 0 : sl (Fin 3) ℚ) := by
  intro T f hs ht hf
  have h := apply_sub_of_singleton (by norm_num) traceForm_eq_mul hf hs ht
  rw [cartanEquivDual_symm_simpleRoot, cartanEquivDual_symm_simpleRoot, SetLike.val_smul,
    SetLike.val_smul, ← smul_sub, map_smul] at h
  exact smul_right_injective _ (by norm_num : (6⁻¹ : ℚ) ≠ 0) h

/-- The operator of the triple `α₀ ↦ α₁` is no operator of the empty triple: an operator of the
empty triple is the identity at the positive roots, and this one sends `E₀₁` to `E₀₁ + E₁₂`. -/
theorem not_isTripleOperator_emptyTriple : ¬IsTripleOperator basis.base emptyTriple operator := by
  intro hf
  obtain ⟨z, hz, hz0, h1⟩ :=
    exists_apply_eq_of_source_empty (by norm_num) traceForm_eq_mul hf rfl γ₀
  obtain ⟨c, rfl⟩ : ∃ c : ℚ, z = c • E 0 1 (by decide) := (mem_rootSpace_iff 0 _).1.1 hz
  rw [map_smul, operator_rootVectors.1] at h1
  refine hz0 (smul_eq_zero_of_left ?_ _)
  simpa [val_single] using congrArg (fun x : g₃ => x.1 1 2) h1

end TripleOperatorSanity

end Published.Lie
