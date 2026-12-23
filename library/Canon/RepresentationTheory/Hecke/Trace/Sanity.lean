import Canon.RepresentationTheory.Hecke.Trace

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem.HeckeTraceSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem ext_single {x y : cs.heckeAlgebra}
    (h : ∀ w : W, (x : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single w 1) =
      (y : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single w 1)) : x = y :=
  Subtype.ext <| Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring (h w)

theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

theorem heckeOperator_symm (i : B) (x y : W) :
    cs.heckeOperator i (Finsupp.single y 1) x = cs.heckeOperator i (Finsupp.single x 1) y := by
  classical
  by_cases hxy : x = y
  · rw [hxy]
  · have hs : cs.simple i * y = x ↔ cs.simple i * x = y :=
      ⟨fun h ↦ by rw [← h, simple_mul_simple_cancel_left],
        fun h ↦ by rw [← h, simple_mul_simple_cancel_left]⟩
    simp only [heckeOperator, Finsupp.linearCombination_single, one_smul]
    split_ifs <;> simp [Finsupp.single_apply, hxy, Ne.symm hxy, hs]

theorem heckeTrace_one : cs.heckeTrace 1 = 1 := by
  change (Finsupp.single (1 : W) (1 : ℤ[T;T⁻¹])) 1 = 1
  simp

theorem heckeTrace_algebraMap (a : ℤ[T;T⁻¹]) : cs.heckeTrace (algebraMap ℤ[T;T⁻¹] _ a) = a := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, heckeTrace_one, smul_eq_mul, mul_one]

theorem heckeTrace_heckeGenerator (i : B) : cs.heckeTrace (cs.heckeGenerator i) = 0 := by
  classical
  change cs.heckeOperator i (Finsupp.single 1 1) 1 = 0
  simp only [heckeOperator, Finsupp.linearCombination_single, one_smul,
    cs.not_isLeftDescent_one i, ↓reduceIte, mul_one]
  rw [Finsupp.single_apply, if_neg (simple_ne_one cs i)]

theorem heckeTrace_klGenerator (i : B) : cs.heckeTrace (cs.klGenerator i) = T 1 := by
  rw [klGenerator, map_add, heckeTrace_heckeGenerator, heckeTrace_algebraMap, zero_add]

/-- `ε(h_s²) = 1`: `h_s δ_e = δ_s` and `h_s δ_s = δ_e + (v⁻¹ − v) δ_s`. -/
theorem heckeTrace_heckeGenerator_mul_self (i : B) :
    cs.heckeTrace (cs.heckeGenerator i * cs.heckeGenerator i) = 1 := by
  classical
  have hs : cs.IsLeftDescent (cs.simple i) i := by
    have := (cs.isLeftDescent_iff_not_isLeftDescent_mul (w := cs.simple i) (i := i)).mpr
    rw [simple_mul_simple_self] at this
    exact this (cs.not_isLeftDescent_one i)
  change cs.heckeOperator i (cs.heckeOperator i (Finsupp.single 1 1)) 1 = 1
  simp only [heckeOperator, Finsupp.linearCombination_single, one_smul,
    cs.not_isLeftDescent_one i, ↓reduceIte, mul_one, hs, simple_mul_simple_self,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same]
  rw [Finsupp.single_apply, if_neg (simple_ne_one cs i), smul_zero, add_zero]

/-- Soergel's bilinear pairing `⟨F, G⟩ = ε(i(F) G)`: a test pairing (`σ = id`). -/
def indexInversionPairing :
    cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  LinearMap.mk₂ ℤ[T;T⁻¹] (fun F G ↦ cs.heckeTrace ((cs.heckeIndexInversion F).unop * G))
    (fun _ _ _ ↦ by simp only [map_add, MulOpposite.unop_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, MulOpposite.unop_smul, smul_mul_assoc])
    (fun _ _ _ ↦ by simp only [mul_add, map_add])
    (fun _ _ _ ↦ by simp only [mul_smul_comm, map_smul])

/-- The rank-one pairing `(x, y) = ε(x h_s) ε(y)`: a test pairing, not symmetric. -/
def rankOnePairing (i : B) :
    cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  LinearMap.mk₂ ℤ[T;T⁻¹]
    (fun x y ↦ cs.heckeTrace (x * cs.heckeGenerator i) * cs.heckeTrace y)
    (fun _ _ _ ↦ by simp only [add_mul, map_add])
    (fun _ _ _ ↦ by simp only [smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by simp only [map_add, mul_add])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_left_comm])

/-- `i` is the transpose in the basis `δ_w`: the `δ_x`-coefficient of `i(h) δ_y` is the
`δ_y`-coefficient of `h δ_x`. Catches an `i` that differs from the transpose, e.g. one twisted by an
inner automorphism, or the identity.
Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
theorem coeff_heckeIndexInversion (h : cs.heckeAlgebra) (x y : W) :
    ((cs.heckeIndexInversion h).unop : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
      (Finsupp.single y 1) x =
      (h : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single x 1) y := by
  exact Exists.choose_spec (p := fun g : cs.heckeAlgebra ↦ ∀ x y,
    (g : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single y 1) x =
      (h : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single x 1) y) _ x y

/-- `i(h_s) = h_s` (so `i(T̃_s) = T̃_{s⁻¹}`). Catches an `i` fixing the generators only up to
conjugation, or one that inverts them (`h_s ↦ h_s⁻¹`, the behaviour of `ω`).
Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
theorem heckeIndexInversion_heckeGenerator (i : B) :
    (cs.heckeIndexInversion (cs.heckeGenerator i)).unop = cs.heckeGenerator i :=
  ext_single cs fun w ↦ Finsupp.ext fun x ↦
    (coeff_heckeIndexInversion cs _ x w).trans (heckeOperator_symm cs i w x)

/-- `i(h_s h_t) = h_t h_s`, i.e. `i(T̃_{st}) = T̃_{(st)⁻¹} = T̃_{ts}`. Catches an automorphism in
place of an antiautomorphism.
Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
theorem heckeIndexInversion_heckeGenerator_mul (i j : B) :
    (cs.heckeIndexInversion (cs.heckeGenerator i * cs.heckeGenerator j)).unop =
      cs.heckeGenerator j * cs.heckeGenerator i := by
  rw [map_mul, MulOpposite.unop_mul, heckeIndexInversion_heckeGenerator,
    heckeIndexInversion_heckeGenerator]

/-- `ε(i(h)) = ε(h)`: `i` preserves the `h_e`-coefficient, since `x⁻¹ = e` iff `x = e`. Catches an
`i` that moves `h_e`-coefficients, e.g. `h_s ↦ h_s⁻¹ = h_s + (v − v⁻¹)`.
Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
theorem heckeTrace_heckeIndexInversion (h : cs.heckeAlgebra) :
    cs.heckeTrace (cs.heckeIndexInversion h).unop = cs.heckeTrace h :=
  coeff_heckeIndexInversion cs h 1 1

section Tau

variable (ω : cs.heckeAlgebra →+* cs.heckeAlgebraᵐᵒᵖ)
  (hb : ∀ i, ω (cs.klGenerator i) = MulOpposite.op (cs.klGenerator i))
  (hv : ∀ a, ω (algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra a) =
    MulOpposite.op (algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (invert a)))

/-- `τ(a · 1) = ā`, e.g. `τ(v) = v⁻¹`. Catches `τ = ε` (no `ω`) and a `v`-linear `ω`.
Catalogue: rt-def-trace-map-tau-hecke-algebra. -/
theorem heckeTraceTau_algebraMap (a : ℤ[T;T⁻¹]) :
    cs.heckeTraceTau ω hb hv (algebraMap ℤ[T;T⁻¹] _ a) = invert a := by
  change cs.heckeTrace (ω (algebraMap ℤ[T;T⁻¹] _ a)).unop = _
  rw [hv, MulOpposite.unop_op, heckeTrace_algebraMap]

/-- `τ(b_s) = v`: `ω` fixes `b_s` and `ε(b_s) = v`. Catches an `ω` fixing `h_s` in place of `b_s`.
Catalogue: rt-def-trace-map-tau-hecke-algebra. -/
theorem heckeTraceTau_klGenerator (i : B) : cs.heckeTraceTau ω hb hv (cs.klGenerator i) = T 1 := by
  change cs.heckeTrace (ω (cs.klGenerator i)).unop = _
  rw [hb, MulOpposite.unop_op, heckeTrace_klGenerator]

/-- `τ(h_s) = v − v⁻¹ = ε(h_s⁻¹)`, whereas `ε(h_s) = 0`. Catches `τ = ε` and `τ = ε ∘ i`.
Catalogue: rt-def-trace-map-tau-hecke-algebra. -/
theorem heckeTraceTau_heckeGenerator (i : B) :
    cs.heckeTraceTau ω hb hv (cs.heckeGenerator i) = T 1 - T (-1) := by
  have e : cs.heckeTraceTau ω hb hv (cs.heckeGenerator i) +
      cs.heckeTraceTau ω hb hv (algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T 1)) = T 1 := by
    rw [← map_add]
    exact heckeTraceTau_klGenerator cs ω hb hv i
  rw [heckeTraceTau_algebraMap, invert_T] at e
  exact eq_sub_of_add_eq e

/-- `τ(a h) = ā τ(h)`: `τ` is `v`-antilinear. Catches `τ = ε` (`v`-linear).
Catalogue: rt-def-trace-map-tau-hecke-algebra. -/
theorem heckeTraceTau_smul (a : ℤ[T;T⁻¹]) (h : cs.heckeAlgebra) :
    cs.heckeTraceTau ω hb hv (a • h) = invert a * cs.heckeTraceTau ω hb hv h := by
  change cs.heckeTrace (ω (a • h)).unop = invert a * cs.heckeTrace (ω h).unop
  rw [Algebra.smul_def, map_mul, MulOpposite.unop_mul, hv, MulOpposite.unop_op,
    ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]

end Tau

/-- For Soergel's pairing `⟨F, G⟩ = ε(i(F) G)` the trace is the standard trace `ε` (the analogue
of Elias–Williamson's `ε_D = ε`). Catches a trace read off the wrong basis element (`P(h, h_s)`).
Catalogue: rt-def-trace-d. -/
theorem heckePairingTrace_indexInversionPairing :
    cs.heckePairingTrace (indexInversionPairing cs) = cs.heckeTrace := by
  refine LinearMap.ext fun h ↦ ?_
  change cs.heckeTrace ((cs.heckeIndexInversion h).unop * 1) = _
  rw [mul_one, heckeTrace_heckeIndexInversion]

/-- For the rank-one pairing `(x, y) = ε(x h_s) ε(y)`, `ε_P(h_s) = ε(h_s²) ε(1) = 1`, whereas
`ε(h_s) = 0` and `(1, h_s) = 0`. Catches `ε_P = ε` (ignoring the pairing) and the slots swapped.
Catalogue: rt-def-trace-d. -/
theorem heckePairingTrace_rankOnePairing (i : B) :
    cs.heckePairingTrace (rankOnePairing cs i) (cs.heckeGenerator i) = 1 := by
  change cs.heckeTrace (cs.heckeGenerator i * cs.heckeGenerator i) * cs.heckeTrace 1 = 1
  rw [heckeTrace_heckeGenerator_mul_self, heckeTrace_one, mul_one]

end CoxeterSystem.HeckeTraceSanity

