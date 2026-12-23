/-
Tests for constant field extensions.
-/
import Canon.Lemmas.Links3.FunctionField.ConstantExtension
import Canon.Published3.FunctionField.ConstantExtension
import Canon.Published3.FunctionField.TranscendenceDegree
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for constant field extensions

* For algebraic extensions `k'` of the field of constants they are the composites `F k'`.
* The three properties of Stichtenoth's Proposition 3.6.1, for a perfect field of constants: `k'` is
  the field of constants of `F k'`, linearly independent functions remain so, and the degree over a
  field of rational functions does not change.
* The degree of a finite constant field extension; the field of fractions of `F ⊗ k'`.
* Fields of rational functions.
-/

namespace Published3.FunctionField.ConstantExtensionSanity

open IntermediateField Module
open scoped TensorProduct

universe u

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F'] [Algebra k k'] [Algebra k F]
  [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- **The source's notion**: the constant field extensions of `F` by an algebraic extension `k'` of
its field of constants are the composites of `F` and `k'`. -/
theorem isConstantExtension_iff_adjoin_eq_top [IsFunctionField k F] [IsIntegrallyClosedIn k F]
    [Algebra.IsAlgebraic k k'] :
    IsConstantExtension k k' F F' ↔ adjoin k' (Set.range (algebraMap F F')) = ⊤ :=
  isConstantExtension_iff_adjoin

/-- Functions that are linearly independent over the old constants are so over the new ones. -/
theorem linearIndependent [PerfectField k] (h : IsConstantExtension k k' F F') {ι : Type*}
    {f : ι → F} (hf : LinearIndependent k f) :
    LinearIndependent k' fun i => algebraMap F F' (f i) :=
  h.linearIndependent hf

/-- New constants that are linearly independent over `k` are so over the function field `F`. -/
theorem linearIndependent_constants [PerfectField k] (h : IsConstantExtension k k' F F') {ι : Type*}
    {c : ι → k'} (hc : LinearIndependent k c) :
    LinearIndependent F fun i => algebraMap k' F' (c i) :=
  (h.linearDisjoint.linearIndependent_right' hc).map_of_injective_injective
    (fun x => (⟨algebraMap F F' x, x, rfl⟩ : (IsScalarTower.toAlgHom k F F').fieldRange))
    (AddMonoidHom.id F') (fun x hx => by simpa using congrArg Subtype.val hx) (by simp)
    fun r m => by simp only [Algebra.smul_def]; rfl

/-- A function that is transcendental over `k` is transcendental over the new constants. -/
theorem transcendental (h : IsConstantExtension k k' F F') {f : F} (hf : Transcendental k f) :
    Transcendental k' (algebraMap F F' f) := by
  have := h.isFunctionField
  have := h.isFunctionField'
  have := IsFunctionField.finiteDimensional_adjoin hf
  exact transcendental_of_adjoin_range (k := k) h.adjoin_range

/-- The constants may be enlarged further by elements of `F'` that are algebraic over `k'`. -/
theorem of_isAlgebraic (h : IsConstantExtension k k' F F') (L : Type*) [Field L] [Algebra k L]
    [Algebra k' L] [Algebra L F'] [IsScalarTower k L F'] [IsScalarTower k' L F']
    [Algebra.IsAlgebraic k' L] : IsConstantExtension k L F F' := by
  have hT : adjoin L (Set.range (algebraMap F F')) = ⊤ := by
    refine top_le_iff.1 fun y _ => ?_
    have h1 : adjoin k' (Set.range (algebraMap F F')) ≤
        (adjoin L (Set.range (algebraMap F F'))).restrictScalars k' :=
      adjoin_le_iff.2 (subset_adjoin _ _)
    exact h1 (h.adjoin_range ▸ mem_top)
  obtain ⟨t, ht, _⟩ := h.isFunctionField.exists_transcendental
  exact ⟨h.isFunctionField, h.isIntegrallyClosedIn,
    isFunctionField_of_transcendental (k := k) hT (t := t) fun h' =>
      transcendental h ht (h'.restrictScalars k'), hT⟩

/-- **The new constants**: the elements of `F'` that are algebraic over `k'` lie in `k'`. -/
theorem isIntegrallyClosedIn [PerfectField k] (h : IsConstantExtension k k' F F') :
    IsIntegrallyClosedIn k' F' := by
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap k' F').injective, fun {x} hx => ?_⟩
  have : IsScalarTower k k'⟮x⟯ F' := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic k' k'⟮x⟯ := isAlgebraic_adjoin_simple hx
  let b := Basis.ofVectorSpace k F
  have hli := (of_isAlgebraic h k'⟮x⟯).linearIndependent b.linearIndependent
  have key (y : F') (hy : y ∈ CurveField.Descent.scalarSpan F k' F') :
      ∃ c : Basis.ofVectorSpaceIndex k F →₀ k',
        c.sum (fun i a => a • algebraMap F F' (b i)) = y := by
    refine (Finsupp.mem_span_range_iff_exists_finsupp).1 (Submodule.span_le.2 ?_ hy)
    rintro _ ⟨f, rfl⟩
    rw [← b.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine sum_mem fun i _ => ?_
    have h1 : algebraMap F F' (b.repr f i • b i) =
        algebraMap k k' (b.repr f i) • algebraMap F F' (b i) := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨r, s, hr, hs, hrs⟩ := CurveField.Descent.IsConstantExtension.exists_div
    (k₀ := k) (K₀ := F) ⟨fun _ hu => h.linearIndependent hu, h.adjoin_range⟩ x
  obtain ⟨r, rfl⟩ := key r hr
  obtain ⟨s, rfl⟩ := key s hs
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [map_zero, hx0]⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hx0 (by simpa using hrs)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hs0
  have h1 := Finsupp.ext_iff.1 (hli
    (a₁ := s.mapRange (fun c => c • AdjoinSimple.gen k' x) (by simp))
    (a₂ := r.mapRange (algebraMap k' k'⟮x⟯) (by simp)) ?_) i
  · refine ⟨r i / s i, ?_⟩
    have h2 : algebraMap k' F' (s i) * x = algebraMap k' F' (r i) := by
      simpa [Algebra.smul_def] using congrArg (algebraMap k'⟮x⟯ F') h1
    have h3 : algebraMap k' F' (s i) ≠ 0 := by simpa using hi
    rw [map_div₀, ← h2, mul_div_cancel_left₀ _ h3]
  · have hs1 : s.sum (fun i a => a • algebraMap F F' (b i)) ≠ 0 := by
      intro h2
      rw [h2, div_zero] at hrs
      exact hx0 hrs
    rw [eq_div_iff hs1] at hrs
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp)]
    simp only [algebraMap_smul]
    rw [← hrs, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def, map_mul]
    rw [← IsScalarTower.algebraMap_apply k' k'⟮x⟯ F', AdjoinSimple.algebraMap_gen]
    ring

/-- **The degree over rational functions** stays the same: `[F : k(f)] = [F' : k'(f)]` for every
function `f` that is transcendental over `k`. -/
theorem finrank_adjoin_eq [PerfectField k] (h : IsConstantExtension k k' F F') {f : F}
    (hf : Transcendental k f) : finrank k⟮f⟯ F = finrank k'⟮algebraMap F F' f⟯ F' := by
  have := h.isFunctionField
  have := IsFunctionField.finiteDimensional_adjoin hf
  obtain ⟨b, -⟩ := CurveField.Descent.IsConstantExtension.exists_basis_adjoin (k₀ := k)
    ⟨fun _ hu => h.linearIndependent hu, h.adjoin_range⟩ hf (finBasis k⟮f⟯ F)
  rw [finrank_eq_card_basis b, Fintype.card_fin]

/-- Without new constants there are no new functions. -/
theorem algebraMap_surjective (h : IsConstantExtension k k F F') :
    Function.Surjective (algebraMap F F') := by
  have h1 : (IsScalarTower.toAlgHom k F F').fieldRange = ⊤ := by
    rw [← top_le_iff, ← h.adjoin_range, adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  intro x
  have h2 : x ∈ (IsScalarTower.toAlgHom k F F').fieldRange := by rw [h1]; trivial
  exact h2

/-- The degree of a finite constant field extension is that of the constants. -/
theorem finrank_eq [PerfectField k] [FiniteDimensional k k'] (h : IsConstantExtension k k' F F') :
    finrank F F' = finrank k k' := by
  have h1 := h.linearDisjoint.lift_rank_right_mul_lift_adjoin_rank_eq_of_isAlgebraic_right
  have h2 : ((IsScalarTower.toAlgHom k F F').fieldRange : Set F') = Set.range (algebraMap F F') :=
    rfl
  rw [h2, h.adjoin_range, IntermediateField.rank_top, Cardinal.lift_one, mul_one] at h1
  have h3 := congrArg Cardinal.toNat h1
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift] at h3
  exact (Algebra.finrank_eq_of_equiv_equiv
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F F')).toRingEquiv (RingEquiv.refl F')
    rfl).trans h3.symm

/-! ### The field of fractions of the tensor product -/

variable (k k' F F') in
/-- The multiplication map `F ⊗ k' → F'`. -/
noncomputable abbrev mulMap : F ⊗[k] k' →ₐ[k] F' :=
  Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k F F') (IsScalarTower.toAlgHom k k' F')

theorem linearDisjoint_iff_injective :
    (IsScalarTower.toAlgHom k F F').fieldRange.LinearDisjoint k' ↔
      Function.Injective (mulMap k k' F F') := by
  let e := Algebra.TensorProduct.congr (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F F'))
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k k' F'))
  have h : mulMap k k' F F' = ((IsScalarTower.toAlgHom k F F').range.mulMap
      (IsScalarTower.toAlgHom k k' F').range).comp e.toAlgHom := by
    ext x <;> simp [e, Subalgebra.mulMap] <;> rfl
  rw [IntermediateField.linearDisjoint_iff, AlgHom.fieldRange_toSubalgebra,
    Subalgebra.linearDisjoint_iff_injective, h]
  exact (EquivLike.injective_comp e _).symm

theorem mem_range_mulMap (x : F') : (∃ y, mulMap k k' F F' y = x) ↔
    x ∈ Algebra.adjoin k' (Set.range (algebraMap F F')) := by
  constructor
  · rintro ⟨y, rfl⟩
    induction y with
    | zero => simp
    | tmul f c =>
      have h : mulMap k k' F F' (f ⊗ₜ c) = c • algebraMap F F' f := by
        simp [Algebra.smul_def, mul_comm]
      exact h ▸ Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self f)) c
    | add a b ha hb =>
      rw [map_add]
      exact add_mem ha hb
  · intro hx
    change x ∈ (mulMap k k' F F').range
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact ⟨f ⊗ₜ 1, by simp⟩
    | algebraMap c => exact ⟨1 ⊗ₜ c, by simp⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb

/-- Over a perfect field of constants `k`, the constant field extensions are the fields of fractions
of the tensor products `F ⊗ k'`. -/
theorem iff_isFractionRing [PerfectField k] [IsFunctionField k F] [IsIntegrallyClosedIn k F] :
    letI := (mulMap k k' F F').toAlgebra
    IsConstantExtension k k' F F' ↔ IsFractionRing (F ⊗[k] k') F' := by
  let := (mulMap k k' F F').toAlgebra
  have key : ∀ z : F', z ∈ adjoin k' (Set.range (algebraMap F F')) ↔
      ∃ x y : F ⊗[k] k', z = algebraMap _ F' x / algebraMap _ F' y := by
    intro z
    simp only [mem_adjoin_iff_div, ← mem_range_mulMap (k := k)]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, h⟩
      exact ⟨x, y, h⟩
    · rintro ⟨x, y, h⟩
      exact ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, h⟩
  constructor
  · intro h
    have : FaithfulSMul (F ⊗[k] k') F' := (faithfulSMul_iff_algebraMap_injective _ _).2
      (linearDisjoint_iff_injective.1 h.linearDisjoint)
    refine IsFractionRing.of_field _ _ fun z => (key z).1 ?_
    rw [h.adjoin_range]
    trivial
  · intro h
    have hd := linearDisjoint_iff_injective.2 (IsFractionRing.injective (F ⊗[k] k') F')
    let e := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F F')
    refine isConstantExtension_iff_linearIndependent.2 ⟨fun u hu => hd.linearIndependent_left
      (a := e ∘ u) (hu.map' e.toLinearMap (LinearMap.ker_eq_bot.2 e.injective)), ?_⟩
    refine top_le_iff.1 fun z _ => (key z).2 ?_
    obtain ⟨x, y, -, h⟩ := IsFractionRing.div_surjective (A := F ⊗[k] k') z
    exact ⟨x, y, h.symm⟩

/-! ### Rational function fields -/

/-- A field that one transcendental element generates is a function field. -/
theorem isFunctionField_of_adjoin_eq_top {k K : Type*} [Field k] [Field K] [Algebra k K] {t : K}
    (ht : Transcendental k t) (h : k⟮t⟯ = ⊤) : IsFunctionField k K := by
  refine ⟨t, ht, finite_of_finrank_pos ?_⟩
  rw [h, IntermediateField.finrank_top]
  exact one_pos

variable (k k' : Type*) [Field k] [Field k'] [Algebra k k']

/-- The field `k(X)` of rational functions is a function field, and its constants are the elements
of `k`. -/
theorem isFunctionField_adjoin_X : IsFunctionField k k⟮(RatFunc.X : RatFunc k')⟯ ∧
    IsIntegrallyClosedIn k k⟮(RatFunc.X : RatFunc k')⟯ := by
  have hX : Transcendental k (RatFunc.X : RatFunc k') := fun h =>
    RatFunc.transcendental_X (K := k') (h.tower_top k')
  let e := RatFunc.algEquivOfTranscendental (RatFunc.X : RatFunc k') hX
  constructor
  · refine isFunctionField_of_adjoin_eq_top (t := e RatFunc.X) (fun h =>
      RatFunc.transcendental_X (K := k) ((isAlgebraic_algHom_iff e.toAlgHom e.injective).1 h)) ?_
    have h : k⟮e RatFunc.X⟯ = (k⟮(RatFunc.X : RatFunc k)⟯).map e.toAlgHom := by
      rw [adjoin_map, Set.image_singleton]
      rfl
    rw [h, RatFunc.adjoin_X, ← AlgHom.fieldRange_eq_map]
    exact AlgHom.fieldRange_eq_top.2 e.surjective
  · refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap k _).injective, fun {x} hx => ?_⟩
    have h1 : IsAlgebraic k (e.symm x) := (hx.map e.symm).isAlgebraic
    by_contra h2
    refine RatFunc.transcendental_of_ne_C (f := e.symm x) (fun ⟨c, hc⟩ => h2 ⟨c, ?_⟩) h1
    rw [← e.commutes, RatFunc.algebraMap_eq_C, ← hc, e.apply_symm_apply]

/-- **An example**: `k'(X)` is a constant field extension of `k(X)`. -/
theorem isConstantExtension_ratFunc :
    IsConstantExtension k k' k⟮(RatFunc.X : RatFunc k')⟯ (RatFunc k') := by
  refine ⟨(isFunctionField_adjoin_X k k').1, (isFunctionField_adjoin_X k k').2,
    isFunctionField_of_adjoin_eq_top RatFunc.transcendental_X RatFunc.adjoin_X, ?_⟩
  refine top_le_iff.1 (RatFunc.adjoin_X.symm.trans_le (adjoin_simple_le_iff.2 ?_))
  exact subset_adjoin _ _ ⟨⟨RatFunc.X, mem_adjoin_simple_self k _⟩, rfl⟩

/-- `ℂ(X)` is the constant field extension of `ℝ(X)` by the complex numbers. -/
theorem isConstantExtension_complex :
    IsConstantExtension ℝ ℂ ℝ⟮(RatFunc.X : RatFunc ℂ)⟯ (RatFunc ℂ) :=
  isConstantExtension_ratFunc ℝ ℂ

/-- New constants may be transcendental: `ℝ(Y)(X)` is the constant field extension of `ℝ(X)` by the
field `ℝ(Y)`. -/
theorem isConstantExtension_transcendental :
    IsConstantExtension ℝ (RatFunc ℝ) ℝ⟮(RatFunc.X : RatFunc (RatFunc ℝ))⟯ (RatFunc (RatFunc ℝ)) :=
  isConstantExtension_ratFunc ℝ (RatFunc ℝ)

/-- But functions of `ℝ(X)` do not become constants: although `ℝ(X)` is generated by itself, it is
not a constant field extension with the field of constants `ℝ(X)`. -/
theorem not_isConstantExtension_self :
    ¬ IsConstantExtension ℝ (RatFunc ℝ) (RatFunc ℝ) (RatFunc ℝ) := fun h => by
  obtain ⟨t, ht, -⟩ := h.isFunctionField'.exists_transcendental
  exact ht (isAlgebraic_algebraMap t)

/-- A field `K` of functions in two variables, which is a function field over an intermediate
function field `L`, is not a constant field extension of itself. -/
theorem not_isConstantExtension_of_isFunctionField {k L K : Type u} [Field k] [Field L] [Field K]
    [Algebra k L] [Algebra k K] [Algebra L K] [IsScalarTower k L K] (h : IsFunctionField k L) :
    ¬ IsConstantExtension k L K K := fun h' => by
  have h1 := trdeg_add_eq k L (A := K)
  rw [(isFunctionField_iff_trdeg.1 h).2, (isFunctionField_iff_trdeg.1 h'.isFunctionField).2,
    (isFunctionField_iff_trdeg.1 h'.isFunctionField').2] at h1
  exact absurd h1 (by norm_num)

/-- So the field `ℂ(Y)(X)` over `ℂ(Y)` is not a constant field extension of `ℂ(Y)(X)` over `ℂ`. -/
theorem not_isConstantExtension_two :
    ¬ IsConstantExtension ℂ (RatFunc ℂ) (RatFunc (RatFunc ℂ)) (RatFunc (RatFunc ℂ)) :=
  not_isConstantExtension_of_isFunctionField
    (isFunctionField_of_adjoin_eq_top RatFunc.transcendental_X RatFunc.adjoin_X)

/-- `ℂ(X)` over `ℂ` is not a constant field extension of `ℂ(X)` over `ℝ`: these constants are
there already. -/
theorem not_isConstantExtension_real :
    ¬ IsConstantExtension ℝ ℂ (RatFunc ℂ) (RatFunc ℂ) := fun h => by
  have h1 := finrank_eq h
  rw [Module.finrank_self, Complex.finrank_real_complex] at h1
  omega

/-- `ℝ(X)` is not a constant field extension of `ℝ(X²)`: it has new functions, but no new
constants. -/
theorem not_isConstantExtension_sq :
    ¬ IsConstantExtension ℝ ℝ ℝ⟮(RatFunc.X ^ 2 : RatFunc ℝ)⟯ (RatFunc ℝ) := fun h => by
  have h1 := finrank_eq h
  have h2 : (RatFunc.X ^ 2 : RatFunc ℝ) = algebraMap (Polynomial ℝ) _ (Polynomial.X ^ 2) := by
    simp
  rw [Module.finrank_self, RatFunc.finrank_eq_max_natDegree, h2, RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap] at h1
  simp at h1

end Published3.FunctionField.ConstantExtensionSanity
