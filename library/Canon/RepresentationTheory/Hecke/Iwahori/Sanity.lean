import Canon.RepresentationTheory.Hecke.Iwahori
import Mathlib.Tactic.LinearCombination

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem.IwahoriSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R : Type*} [CommRing R] (p : M.HeckeParameters R)

theorem operator_of_isLeftDescent {w : W} {i : B} (h : cs.IsLeftDescent w i) :
    cs.iwahoriHeckeOperator p i (Finsupp.single w 1) =
      p.a i • Finsupp.single w 1 + p.b i • Finsupp.single (cs.simple i * w) 1 := by
  simp only [iwahoriHeckeOperator, Finsupp.linearCombination_single, one_smul, h, ↓reduceIte]

theorem operator_of_not_isLeftDescent {w : W} {i : B} (h : ¬cs.IsLeftDescent w i) :
    cs.iwahoriHeckeOperator p i (Finsupp.single w 1) = Finsupp.single (cs.simple i * w) 1 := by
  simp only [iwahoriHeckeOperator, Finsupp.linearCombination_single, one_smul, h, ↓reduceIte]

theorem ext_single {x y : cs.iwahoriHeckeAlgebra p}
    (h : ∀ w : W, (x : Module.End R (W →₀ R)) (Finsupp.single w 1) =
      (y : Module.End R (W →₀ R)) (Finsupp.single w 1)) : x = y :=
  Subtype.ext <| Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring (h w)

theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

theorem trace_one : cs.iwahoriHeckeTrace p 1 = 1 := by
  change (Finsupp.single (1 : W) (1 : R)) 1 = 1
  simp

theorem trace_generator (i : B) : cs.iwahoriHeckeTrace p (cs.iwahoriHeckeGenerator p i) = 0 := by
  classical
  change cs.iwahoriHeckeOperator p i (Finsupp.single 1 1) 1 = 0
  rw [operator_of_not_isLeftDescent cs p (cs.not_isLeftDescent_one i), mul_one,
    Finsupp.single_apply, if_neg (simple_ne_one cs i)]

/-- The parameters of the generic algebra at `q = 1`: `a_s = 0`, `b_s = 1`. -/
def groupRingParameters : M.HeckeParameters ℤ := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- The source's parameters for type `A₂` (`W = S₃`): `a_s = q − 1`, `b_s = q` over
`ℤ[q^{1/2}, q^{-1/2}]` (`q^{1/2} = T 1`), i.e. `(T_s − q)(T_s + 1) = 0` (de Cataldo–Migliorini,
§4.4, p. 67). -/
def genericA2 : (CoxeterMatrix.A 2).HeckeParameters ℤ[T;T⁻¹] :=
  ⟨fun _ ↦ T 2 - 1, fun _ ↦ T 2, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- The quadratic relation `T_s² = a_s T_s + b_s`.
Catalogue: rt-def-hecke-algebra. -/
theorem generator_mul_self (i : B) :
    cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeGenerator p i =
      p.a i • cs.iwahoriHeckeGenerator p i + algebraMap R _ (p.b i) := by
  refine ext_single cs p fun w ↦ ?_
  have hw := cs.isLeftDescent_iff_not_isLeftDescent_mul (w := w) (i := i)
  by_cases h : cs.IsLeftDescent w i
  · have h' := hw.mp h
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul,
      Subalgebra.coe_algebraMap, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.algebraMap_end_apply, iwahoriHeckeGenerator, operator_of_isLeftDescent cs p h,
      map_add, map_smul, operator_of_not_isLeftDescent cs p h', simple_mul_simple_cancel_left]
  · have h' : cs.IsLeftDescent (cs.simple i * w) i := by_contra fun h'' ↦ h (hw.mpr h'')
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul,
      Subalgebra.coe_algebraMap, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.algebraMap_end_apply, iwahoriHeckeGenerator, operator_of_not_isLeftDescent cs p h,
      operator_of_isLeftDescent cs p h', simple_mul_simple_cancel_left]

/-- Test (order-2 case): for the generic parameters `T_s² = (q − 1) T_s + q`, `q = (q^{1/2})²`.
Catalogue: rt-def-hecke-algebra. -/
theorem generic_generator_mul_self (i : B) :
    cs.iwahoriHeckeGenerator (.generic M) i * cs.iwahoriHeckeGenerator (.generic M) i =
      (T 2 - 1 : ℤ[T;T⁻¹]) • cs.iwahoriHeckeGenerator (.generic M) i +
        algebraMap ℤ[T;T⁻¹] _ (T 2) :=
  generator_mul_self cs _ i

/-- Test (`q ↦ 1`): at `a_s = 0`, `b_s = 1` the operator `T_s` is left translation by `s` on
`ℤ[W]`, so `H` specialises to (the regular representation of) the group ring.
Catalogue: rt-def-hecke-algebra. -/
theorem operator_groupRingParameters (i : B) :
    cs.iwahoriHeckeOperator groupRingParameters i = Finsupp.lmapDomain ℤ ℤ (cs.simple i * ·) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases h : cs.IsLeftDescent w i
  · rw [operator_of_isLeftDescent cs _ h]
    simp [groupRingParameters]
  · rw [operator_of_not_isLeftDescent cs _ h]
    simp

/-- Test (`S = ∅`): the Hecke algebra is the base ring, `H = R · 1`.
Catalogue: rt-def-hecke-algebra. -/
theorem algebra_of_isEmpty [IsEmpty B] : cs.iwahoriHeckeAlgebra p = ⊥ := by
  simp [iwahoriHeckeAlgebra, Set.range_eq_empty]

/-- The printed rule: at `a = q − 1`, `b = q` (`q = T 2`), `T_s δ_w = (q − 1) δ_w + q δ_{sw}` if
`ℓ(sw) < ℓ(w)`, and `T_s δ_w = δ_{sw}` otherwise.
Catalogue: rt-def-hecke-algebra. -/
theorem genericOperator_single (i : B) (w : W) :
    cs.genericIwahoriHeckeOperator i (Finsupp.single w 1) =
      if cs.length (cs.simple i * w) < cs.length w then
        (T 2 - 1 : ℤ[T;T⁻¹]) • Finsupp.single w 1 +
          (T 2 : ℤ[T;T⁻¹]) • Finsupp.single (cs.simple i * w) 1
      else Finsupp.single (cs.simple i * w) 1 := by
  by_cases h : cs.length (cs.simple i * w) < cs.length w
  · rw [if_pos h, genericIwahoriHeckeOperator, operator_of_isLeftDescent cs _ h]
    simp only [CoxeterMatrix.HeckeParameters.generic]
  · rw [if_neg h, genericIwahoriHeckeOperator, operator_of_not_isLeftDescent cs _ h]

/-- The printed rule for the generator: `T_s T_w = (q − 1) T_w + q T_{sw}` if `ℓ(sw) < ℓ(w)`, and
`T_s T_w = T_{sw}` otherwise, read on `δ_w = T_w δ_1`.
Catalogue: rt-def-hecke-algebra. -/
theorem genericGenerator_apply_single (i : B) (w : W) :
    (cs.genericIwahoriHeckeGenerator i : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
        (Finsupp.single w 1) =
      if cs.length (cs.simple i * w) < cs.length w then
        (T 2 - 1 : ℤ[T;T⁻¹]) • Finsupp.single w 1 +
          (T 2 : ℤ[T;T⁻¹]) • Finsupp.single (cs.simple i * w) 1
      else Finsupp.single (cs.simple i * w) 1 := by
  change cs.iwahoriHeckeOperator (.generic M) i (Finsupp.single w 1) = _
  by_cases h : cs.length (cs.simple i * w) < cs.length w
  · rw [if_pos h, operator_of_isLeftDescent cs _ h]
    simp only [CoxeterMatrix.HeckeParameters.generic]
  · rw [if_neg h, operator_of_not_isLeftDescent cs _ h]

/-- In type `A₁`: `T_s δ_s = (q − 1) δ_s + q δ_1`, with coefficient `q − 1 = T 2 − 1 ≠ 0` on `δ_s`
and `q = T 2` on `δ_1`. A free pair `(a, b)` such as `(0, 1)` gives `T_s δ_s = δ_1` instead.
Catalogue: rt-def-hecke-algebra. -/
theorem genericOperator_A1_single_simple :
    (CoxeterMatrix.A 1).toCoxeterSystem.genericIwahoriHeckeOperator 0
        (Finsupp.single ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) 1) =
      (T 2 - 1 : ℤ[T;T⁻¹]) • Finsupp.single ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) 1 +
        (T 2 : ℤ[T;T⁻¹]) • Finsupp.single 1 1 := by
  have h : (CoxeterMatrix.A 1).toCoxeterSystem.IsLeftDescent
      ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) 0 :=
    (CoxeterMatrix.A 1).toCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.mpr
      (by rw [simple_mul_simple_self]; exact not_isLeftDescent_one _ 0)
  rw [genericIwahoriHeckeOperator, operator_of_isLeftDescent _ _ h, simple_mul_simple_self]
  simp only [CoxeterMatrix.HeckeParameters.generic]

/-- In type `A₁`: the generator `T_s` sends `δ_s` to `(q − 1) δ_s + q δ_1`.
Catalogue: rt-def-hecke-algebra. -/
theorem genericGenerator_A1_single_simple :
    ((CoxeterMatrix.A 1).toCoxeterSystem.genericIwahoriHeckeGenerator 0 :
        Module.End ℤ[T;T⁻¹] ((CoxeterMatrix.A 1).Group →₀ ℤ[T;T⁻¹]))
        (Finsupp.single ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) 1) =
      (T 2 - 1 : ℤ[T;T⁻¹]) • Finsupp.single ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) 1 +
        (T 2 : ℤ[T;T⁻¹]) • Finsupp.single 1 1 := by
  have h : (CoxeterMatrix.A 1).toCoxeterSystem.IsLeftDescent
      ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) 0 :=
    (CoxeterMatrix.A 1).toCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.mpr
      (by rw [simple_mul_simple_self]; exact not_isLeftDescent_one _ 0)
  change (CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeOperator (.generic _) 0
    (Finsupp.single ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) 1) = _
  rw [operator_of_isLeftDescent _ _ h, simple_mul_simple_self]
  simp only [CoxeterMatrix.HeckeParameters.generic]

/-- For a reduced expression `ω`, `T_ω δ_1 = δ_{s_1 ⋯ s_m}` (the factors act in order).
Catalogue: rt-not-expressions-element-h-w. -/
theorem word_apply_single_one {ω : List B} (hω : cs.IsReduced ω) :
    (cs.iwahoriHeckeWord p ω : Module.End R (W →₀ R)) (Finsupp.single 1 1) =
      Finsupp.single (cs.wordProd ω) 1 := by
  induction ω with
  | nil => simp [iwahoriHeckeWord]
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    have hd : ¬cs.IsLeftDescent (cs.wordProd ω) i := by
      unfold IsLeftDescent
      rw [← cs.wordProd_cons, hω.eq, hω'.eq]
      simp
    have hcons : cs.iwahoriHeckeWord p (i :: ω) =
        cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeWord p ω := by
      simp [iwahoriHeckeWord]
    rw [hcons, Subalgebra.coe_mul, Module.End.mul_apply, ih hω']
    change cs.iwahoriHeckeOperator p i _ = _
    rw [operator_of_not_isLeftDescent cs p hd, cs.wordProd_cons]

/-- The element of an expression depends on the expression: for the generic parameters
`T_{(s,s)} = T_s² ≠ 1 = T_∅` although `ss = 1` in `W`.
Catalogue: rt-not-expressions-element-h-w. -/
theorem word_ne_of_not_reduced (i : B) :
    cs.iwahoriHeckeWord (.generic M) [i, i] ≠ cs.iwahoriHeckeWord (.generic M) [] := by
  intro h
  have h2 := congrArg (cs.iwahoriHeckeTrace (.generic M)) h
  have hw : cs.iwahoriHeckeWord (.generic M) [i, i] =
      cs.iwahoriHeckeGenerator (.generic M) i * cs.iwahoriHeckeGenerator (.generic M) i := by
    simp [iwahoriHeckeWord]
  rw [hw, generic_generator_mul_self, map_add, map_smul, trace_generator,
    Algebra.algebraMap_eq_smul_one, map_smul, iwahoriHeckeWord, List.map_nil, List.prod_nil,
    trace_one] at h2
  have hT : (T 2 : ℤ[T;T⁻¹]) = 1 := by simpa using h2
  have h3 : (T 2 : ℤ[T;T⁻¹]).coeff 2 = (T 0 : ℤ[T;T⁻¹]).coeff 2 := by rw [hT, T_zero]
  rw [T_apply, T_apply] at h3
  simp at h3

/-- `T_1 = 1`: the only reduced expression of `1` is empty.
Catalogue: rt-con-standard-basis-iwahori-hecke-algebra. -/
theorem standard_one : cs.iwahoriHeckeStandard p 1 = 1 := by
  have h := Classical.choose_spec (cs.exists_isReduced (1 : W))
  have h0 : Classical.choose (cs.exists_isReduced (1 : W)) = [] := by
    rw [← List.length_eq_zero_iff, ← h.1.eq, ← h.2, cs.length_one]
  rw [iwahoriHeckeStandard, h0]
  rfl

/-- `T_w δ_1 = δ_w`: the standard basis element acts on `δ_1` as the basis vector of `w` (so the
`T_w` are linearly independent and `T_w` is the word of a reduced expression of `w` itself).
Catalogue: rt-con-standard-basis-iwahori-hecke-algebra. -/
theorem standard_apply_single_one (w : W) :
    (cs.iwahoriHeckeStandard p w : Module.End R (W →₀ R)) (Finsupp.single 1 1) =
      Finsupp.single w 1 := by
  have h := Classical.choose_spec (cs.exists_isReduced w)
  rw [iwahoriHeckeStandard, word_apply_single_one cs p h.1, ← h.2]

open Classical in
/-- `τ(T_w) = δ_{w,1}`, so `τ(1) = τ(T_1) = 1` and `τ(T_w) = 0` for `w ≠ 1`.
Catalogue: rt-def-standard-trace-iwahori-hecke-algebra. -/
theorem trace_standard (w : W) :
    cs.iwahoriHeckeTrace p (cs.iwahoriHeckeStandard p w) = if w = 1 then 1 else 0 := by
  change (cs.iwahoriHeckeStandard p w : Module.End R (W →₀ R)) (Finsupp.single 1 1) 1 = _
  rw [standard_apply_single_one, Finsupp.single_apply]

/-- `τ(T_s²) = b_s` (`= q` for the generic parameters): `τ(T_x T_y) = b_x δ_{xy,1}` in its
easiest instance.
Catalogue: rt-def-standard-trace-iwahori-hecke-algebra. -/
theorem trace_generator_mul_self (i : B) :
    cs.iwahoriHeckeTrace p (cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeGenerator p i) =
      p.b i := by
  rw [generator_mul_self, map_add, map_smul, trace_generator, Algebra.algebraMap_eq_smul_one,
    map_smul, trace_one, smul_zero, zero_add, smul_eq_mul, mul_one]

theorem T_one_mul_T_neg_one : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by
  rw [← T_add]; simp

/-- `T_α δ_1 = q δ_1 + δ_{s_α}`.
Catalogue: rt-con-operator-t-h. -/
theorem rightOperator_single_one (i : B) :
    cs.heckeRightOperator i (Finsupp.single 1 1) =
      (T 1 : ℤ[T;T⁻¹]) • Finsupp.single 1 1 + Finsupp.single (cs.simple i) 1 := by
  simp [heckeRightOperator, cs.not_isRightDescent_one]

/-- `T_α δ_{s_β} = q δ_{s_β} + δ_{s_β s_α}` for `s_β ≠ s_α`: `T_α` multiplies on the right.
Catalogue: rt-con-operator-t-h. -/
theorem rightOperator_single_simple {i j : B} (hij : cs.simple j ≠ cs.simple i) :
    cs.heckeRightOperator i (Finsupp.single (cs.simple j) 1) =
      (T 1 : ℤ[T;T⁻¹]) • Finsupp.single (cs.simple j) 1 +
        Finsupp.single (cs.simple j * cs.simple i) 1 := by
  have hd : ¬cs.IsRightDescent (cs.simple j) i := by
    intro h
    unfold IsRightDescent at h
    rw [cs.length_simple, Nat.lt_one_iff, cs.length_eq_zero_iff, mul_eq_one_iff_eq_inv,
      inv_simple] at h
    exact hij h
  simp [heckeRightOperator, hd]

/-- `T_α² = (q + q⁻¹) T_α`.
Catalogue: rt-con-operator-t-h. -/
theorem rightOperator_mul_self (i : B) :
    cs.heckeRightOperator i * cs.heckeRightOperator i =
      (T 1 + T (-1) : ℤ[T;T⁻¹]) • cs.heckeRightOperator i := by
  have hv := T_one_mul_T_neg_one
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  have hw := cs.isRightDescent_iff_not_isRightDescent_mul (w := w) (i := i)
  by_cases h : cs.IsRightDescent w i
  · have h' := hw.mp h
    simp only [heckeRightOperator, LinearMap.comp_apply, Finsupp.lsingle_apply,
      Module.End.mul_apply, LinearMap.smul_apply, Finsupp.linearCombination_single, one_smul, h,
      h', ↓reduceIte, map_add, map_smul, simple_mul_simple_cancel_right]
    match_scalars <;> first | ring1 | linear_combination hv | linear_combination -hv
  · have h' : cs.IsRightDescent (w * cs.simple i) i := by_contra fun h'' ↦ h (hw.mpr h'')
    simp only [heckeRightOperator, LinearMap.comp_apply, Finsupp.lsingle_apply,
      Module.End.mul_apply, LinearMap.smul_apply, Finsupp.linearCombination_single, one_smul, h,
      h', ↓reduceIte, map_add, map_smul, simple_mul_simple_cancel_right]
    match_scalars <;> first | ring1 | linear_combination hv | linear_combination -hv

/-- In type `A₂` the simple reflections `s₀ ≠ s₁` (their images `(0 1) ≠ (1 2)` in `S₃`). -/
theorem A2_simple_one_ne_simple_zero :
    (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 ≠
      (CoxeterMatrix.A 2).toCoxeterSystem.simple 0 := by
  intro h
  let f : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2]
  have hf : (CoxeterMatrix.A 2).IsLiftable f := by
    unfold CoxeterMatrix.IsLiftable; decide
  have := congrArg ((CoxeterMatrix.A 2).toCoxeterSystem.lift ⟨f, hf⟩) h
  simp only [lift_apply_simple] at this
  revert this; decide

/-- Test in type `A₁` with the generic parameters: `τ(T_s²) = q` (`q = (q^{1/2})² = T 2`).
Catches `a_s` and `b_s` swapped on a descent (which gives `τ(T_s²) = q − 1`) and `q^{1/2}` taken for `q`
in the generic parameters (which gives `τ(T_s²) = q^{1/2}`).
Catalogue: rt-def-hecke-algebra. -/
theorem trace_generic_A1_generator_mul_self :
    (CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeTrace (.generic (CoxeterMatrix.A 1))
        ((CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeGenerator
            (.generic (CoxeterMatrix.A 1)) 0 *
          (CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeGenerator
            (.generic (CoxeterMatrix.A 1)) 0) =
      T 2 := by
  exact trace_generator_mul_self _ _ 0

/-- Test in type `A₁` with the generic parameters: `τ(T_s) = 0` (`τ(T_w) = δ_{w,1}`). Catches a
trace that sums all coefficients of `h δ_1` (which gives `τ(T_s) = 1`).
Catalogue: rt-def-standard-trace-iwahori-hecke-algebra. -/
theorem trace_generic_A1_generator :
    (CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeTrace (.generic (CoxeterMatrix.A 1))
        ((CoxeterMatrix.A 1).toCoxeterSystem.iwahoriHeckeGenerator
          (.generic (CoxeterMatrix.A 1)) 0) =
      0 :=
  trace_generator _ _ 0

/-- In type `A₂` at `q = 1` (`a_s = 0`, `b_s = 1`): `T_{(s₀, s₁)} δ_1 = δ_{s₀ s₁}`, the factors of
an expression act in order. Catches the product taken right to left (which gives `δ_{s₁ s₀}`).
Catalogue: rt-not-expressions-element-h-w. -/
theorem word_groupRing_A2_apply_single_one :
    ((CoxeterMatrix.A 2).toCoxeterSystem.iwahoriHeckeWord
        (⟨fun _ ↦ 0, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩ : (CoxeterMatrix.A 2).HeckeParameters ℤ)
        [0, 1] : Module.End ℤ ((CoxeterMatrix.A 2).Group →₀ ℤ)) (Finsupp.single 1 1) =
      Finsupp.single ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 1) 1 := by
  have h0 := operator_groupRingParameters (CoxeterMatrix.A 2).toCoxeterSystem 0
  have h1 := operator_groupRingParameters (CoxeterMatrix.A 2).toCoxeterSystem 1
  simp only [groupRingParameters] at h0 h1
  simp [iwahoriHeckeWord, iwahoriHeckeGenerator, h0, h1]

/-- In type `A₂` at `q = 1`: `T_{s₀ s₁} δ_1 = δ_{s₀ s₁}`. Catches `T_w` built from the reduced
expression read right to left, i.e. `T_{w⁻¹}` (which gives `δ_{s₁ s₀}`).
Catalogue: rt-con-standard-basis-iwahori-hecke-algebra. -/
theorem standard_groupRing_A2_apply_single_one :
    ((CoxeterMatrix.A 2).toCoxeterSystem.iwahoriHeckeStandard
        (⟨fun _ ↦ 0, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩ : (CoxeterMatrix.A 2).HeckeParameters ℤ)
        ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
          (CoxeterMatrix.A 2).toCoxeterSystem.simple 1) :
          Module.End ℤ ((CoxeterMatrix.A 2).Group →₀ ℤ)) (Finsupp.single 1 1) =
      Finsupp.single ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 1) 1 :=
  standard_apply_single_one _ _ _

/-- In type `A₁`: `T_α δ_1 = q δ_1 + δ_{s_α}`. Catches `q` and `q⁻¹` exchanged
(`q⁻¹ δ_1 + δ_{s_α}`).
Catalogue: rt-con-operator-t-h. -/
theorem rightOperator_A1_single_one :
    (CoxeterMatrix.A 1).toCoxeterSystem.heckeRightOperator 0 (Finsupp.single 1 1) =
      (T 1 : ℤ[T;T⁻¹]) • Finsupp.single 1 1 +
        Finsupp.single ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) 1 :=
  rightOperator_single_one _ 0

/-- In type `A₂`: `T_{α₀} δ_{s₁} = q δ_{s₁} + δ_{s₁ s₀}`, multiplication on the right. Catches left
multiplication (`δ_{s₀ s₁}` in place of `δ_{s₁ s₀}`).
Catalogue: rt-con-operator-t-h. -/
theorem rightOperator_A2_single_simple :
    (CoxeterMatrix.A 2).toCoxeterSystem.heckeRightOperator 0
        (Finsupp.single ((CoxeterMatrix.A 2).toCoxeterSystem.simple 1) 1) =
      (T 1 : ℤ[T;T⁻¹]) • Finsupp.single ((CoxeterMatrix.A 2).toCoxeterSystem.simple 1) 1 +
        Finsupp.single ((CoxeterMatrix.A 2).toCoxeterSystem.simple 1 *
          (CoxeterMatrix.A 2).toCoxeterSystem.simple 0) 1 :=
  rightOperator_single_simple _ A2_simple_one_ne_simple_zero

end CoxeterSystem.IwahoriSanity
