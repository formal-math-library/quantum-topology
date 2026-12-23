import Canon.Lemmas.ComplementaryLemmas.Soergel.AntisphericalOperator
import Canon.RepresentationTheory.Soergel.Antispherical
import Canon.RepresentationTheory.Soergel.FreeMonodromic.Sanity
import Canon.RepresentationTheory.Soergel.IntersectionForm.Sanity

/-!
# Tests for the canonical basis of the antispherical module

The map `h ↦ 1 ⊗ h` is a map of right modules, its kernel is spanned by the elements `(H_s + v) h`
with `s` in `W_f`, and it commutes with the bar involutions. The `ℓ`-canonical basis is computed for
the groups with one and with two elements.
-/

namespace ComplementaryLemmas.Antispherical

open CoxeterSystem LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {J : Set B}

variable (cs) in
/-- The Hecke algebra, with `H_s² = 1 + (v⁻¹ − v) H_s`. -/
noncomputable abbrev Hecke := cs.iwahoriHeckeAlgebra
  (CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ -1) fun _ _ _ ↦ rfl)

/-- `1 ⊗ H_{uy} = (−v)^{ℓ(u)} N_y` for `u` in `W_f` and a shortest representative `y`. -/
theorem ofStandard_eq {u x : W} (hu : u ∈ cs.parabolicSubgroup J) {y : cs.minRightCosetReps J}
    (h : u * y = x) :
    ofStandard cs J x = ((-T 1) ^ cs.length u : ℤ[T;T⁻¹]) • Finsupp.single y 1 :=
  foldl_operator (cs.exists_isReduced x).choose_spec.1
    hu ((cs.exists_isReduced x).choose_spec.2.symm.trans h.symm)

/-- Every reduced word of `x` gives the same `1 ⊗ H_x`. -/
theorem ofStandard_wordProd {ω : List B} (hω : cs.IsReduced ω) :
    ofStandard cs J (cs.wordProd ω) = ω.foldl (fun m i ↦ cs.antisphericalOperator J i m)
      (Finsupp.single (cs.antisphericalOne J) 1) := by
  obtain ⟨u, hu, y, h⟩ := exists_eq_mul cs J (cs.wordProd ω)
  rw [ofStandard_eq hu h, foldl_operator hω hu h.symm]

/-- `1 ⊗ H_{xs} = (1 ⊗ H_x) h_s` if `xs` is longer than `x`. -/
theorem ofStandard_mul_simple {x : W} {i : B} (h : cs.length (x * cs.simple i) = cs.length x + 1) :
    ofStandard cs J (x * cs.simple i) = cs.antisphericalOperator J i (ofStandard cs J x) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced x
  have hωi : cs.IsReduced (ω ++ [i]) := by
    rw [CoxeterSystem.IsReduced, wordProd_append, wordProd_singleton, h, hω.eq, List.length_append,
      List.length_singleton]
  rw [← wordProd_singleton, ← wordProd_append, ofStandard_wordProd hωi, ofStandard_wordProd hω,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `(1 ⊗ H_x) h_s = 1 ⊗ H_{xs} + (v⁻¹ − v) (1 ⊗ H_x)` if `xs` is shorter than `x`. -/
theorem operator_ofStandard {x : W} {i : B} (h : cs.length (x * cs.simple i) + 1 = cs.length x) :
    cs.antisphericalOperator J i (ofStandard cs J x) =
      ofStandard cs J (x * cs.simple i) + (T (-1) - T 1 : ℤ[T;T⁻¹]) • ofStandard cs J x := by
  have hx : x * cs.simple i * cs.simple i = x := cs.simple_mul_simple_cancel_right i
  have := ofStandard_mul_simple (J := J) (x := x * cs.simple i) (i := i) (by rw [hx, h])
  rw [hx] at this
  rw [this, operator_operator]

/-- `H_x ↦ 1 ⊗ H_x`. -/
theorem ofHecke_standard (x : W) : ofHecke cs J (cs.iwahoriHeckeStandard _ x) =
    ofStandard cs J x := by
  rw [← standardBasis_apply, ofHecke, Module.Basis.constr_basis]

/-- The map in coordinates. -/
theorem ofHecke_eq (h : Hecke cs) :
    ofHecke cs J h = Finsupp.linearCombination ℤ[T;T⁻¹] (ofStandard cs J) (cs.evalOne _ h) :=
  Module.Basis.constr_apply _ _ _ _

/-- `1 ↦ N_1`. -/
theorem ofHecke_one : ofHecke cs J 1 = Finsupp.single (cs.antisphericalOne J) 1 := by
  have h1 : cs.evalOne (CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ -1)
      fun _ _ _ ↦ rfl) 1 = Finsupp.single 1 1 := rfl
  rw [ofHecke_eq, h1, Finsupp.linearCombination_single, one_smul,
    ofStandard_eq (u := 1) (y := cs.antisphericalOne J) (one_mem _) (one_mul (1 : W)),
    cs.length_one, pow_zero, one_smul]

/-- Right multiplication by `H_s` in coordinates. -/
theorem evalOne_mul_generator {R : Type*} [CommRing R] (p : M.HeckeParameters R)
    (h : cs.iwahoriHeckeAlgebra p) (i : B) :
    cs.evalOne p (h * cs.iwahoriHeckeGenerator p i) = cs.rightOperator p i (cs.evalOne p h) := by
  have h1 : cs.iwahoriHeckeOperator p i (Finsupp.single 1 1) =
      cs.rightOperator p i (Finsupp.single 1 1) := by
    rw [cs.iwahoriHeckeOperator_single_of_length p (by simp), cs.rightOperator_single_of_length p
      (by simp), one_mul, mul_one]
  have h2 := LinearMap.congr_fun (cs.commute_rightOperator p h i).eq (Finsupp.single 1 1)
  refine Eq.trans ?_ h2
  exact congrArg (h : Module.End R (W →₀ R)) h1

/-- The map `h ↦ 1 ⊗ h` respects the right action: `1 ⊗ (h H_s) = (1 ⊗ h) H_s`. -/
theorem ofHecke_mul_generator (h : Hecke cs) (i : B) :
    ofHecke cs J (h * cs.iwahoriHeckeGenerator _ i) =
      cs.antisphericalOperator J i (ofHecke cs J h) := by
  rw [ofHecke_eq, ofHecke_eq, evalOne_mul_generator]
  induction cs.evalOne _ h using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x a =>
    rw [← Finsupp.smul_single_one x a]
    simp only [map_smul]
    congr 1
    rw [Finsupp.linearCombination_single, one_smul]
    rcases cs.length_mul_simple x i with hl | hl
    · rw [cs.rightOperator_single_of_length _ hl, Finsupp.linearCombination_single, one_smul,
        ofStandard_mul_simple hl]
    · rw [cs.rightOperator_single_of_length_add _ hl, map_add, map_smul, map_smul,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
        operator_ofStandard hl, add_comm]
      simp only [CoxeterMatrix.HeckeParameters.lusztig, one_smul, neg_neg]

/-- `h_s`, `s ∈ W_f`, acts from the left by `sgn`: `1 ⊗ H_s h = −v (1 ⊗ h)`. -/
theorem ofHecke_generator_mul {i : B} (hi : i ∈ J) (h : Hecke cs) :
    ofHecke cs J (cs.iwahoriHeckeGenerator _ i * h) = (-T 1 : ℤ[T;T⁻¹]) • ofHecke cs J h := by
  have hiJ : cs.simple i ∈ cs.parabolicSubgroup J := Subgroup.subset_closure ⟨i, hi, rfl⟩
  have hT : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; rfl
  have h1 : cs.evalOne _ (cs.iwahoriHeckeGenerator _ i * h) =
    cs.iwahoriHeckeOperator (CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ -1)
      fun _ _ _ ↦ rfl) i (cs.evalOne _ h) := rfl
  rw [ofHecke_eq, ofHecke_eq, h1]
  induction cs.evalOne _ h using Finsupp.induction_linear with
  | zero => simp only [map_zero, smul_zero]
  | add f g hf hg => simp only [map_add, hf, hg, smul_add]
  | single x a =>
    rw [← Finsupp.smul_single_one x a]
    simp only [map_smul]
    rw [smul_comm]
    congr 1
    rw [Finsupp.linearCombination_single, one_smul]
    obtain ⟨u, hu, y, rfl⟩ := exists_eq_mul cs J x
    have hsu : ofStandard cs J (cs.simple i * (u * y)) =
        ((-T 1) ^ cs.length (cs.simple i * u) : ℤ[T;T⁻¹]) • Finsupp.single y 1 :=
      ofStandard_eq (mul_mem hiJ hu) (mul_assoc _ _ _)
    have hl1 := length_mul hu y.2
    have hl2 := length_mul (mul_mem hiJ hu) y.2
    rw [mul_assoc] at hl2
    rcases cs.length_simple_mul (u * y) i with hl | hl
    · rw [cs.iwahoriHeckeOperator_single_of_length _ hl, Finsupp.linearCombination_single, one_smul,
        hsu, ofStandard_eq hu rfl, smul_smul, ← pow_succ']
      congr 2
      omega
    · have hu' : cs.length u = cs.length (cs.simple i * u) + 1 := by omega
      rw [cs.iwahoriHeckeOperator_single_of_length_add _ hl, map_add, map_smul, map_smul,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
        hsu, ofStandard_eq hu rfl, hu', pow_succ]
      simp only [CoxeterMatrix.HeckeParameters.lusztig, one_smul, neg_neg]
      linear_combination (norm := module) (-(-T 1 : ℤ[T;T⁻¹]) ^ cs.length (cs.simple i * u) * hT) •
        Finsupp.single y (1 : ℤ[T;T⁻¹])

/-- `1 ⊗ H_y = N_y` for a shortest representative `y`. -/
theorem ofHecke_standard_of_mem (y : cs.minRightCosetReps J) :
    ofHecke cs J (cs.iwahoriHeckeStandard _ (y : W)) = Finsupp.single y 1 := by
  rw [ofHecke_standard, ofStandard_eq (one_mem _) (one_mul _), cs.length_one, pow_zero, one_smul]

variable (cs J) in
/-- The span of the elements `(H_s + v) h` with `s` in `W_f`. -/
noncomputable def signRelations : Submodule ℤ[T;T⁻¹] (Hecke cs) := Submodule.span ℤ[T;T⁻¹]
  {x | ∃ i ∈ J, ∃ h : Hecke cs, x = (cs.iwahoriHeckeGenerator _ i + (T 1 : ℤ[T;T⁻¹]) • 1) * h}

/-- `H_{uy}` and `(−v)^{ℓ(u)} H_y` differ by such elements for `u` in `W_f`. -/
theorem standard_sub_mem {ω : List B} (hω : ∀ i ∈ ω, i ∈ J) (hr : cs.IsReduced ω)
    (y : cs.minRightCosetReps J) :
    cs.iwahoriHeckeStandard _ (cs.wordProd ω * y) -
      ((-T 1) ^ ω.length : ℤ[T;T⁻¹]) • cs.iwahoriHeckeStandard _ (y : W) ∈ signRelations cs J := by
  induction ω with
  | nil =>
    rw [wordProd_nil, one_mul, List.length_nil, pow_zero, one_smul, sub_self]
    exact zero_mem _
  | cons i ω ih =>
    have hr' : cs.IsReduced ω := hr.drop 1
    have hiω : cs.wordProd (i :: ω) ∈ cs.parabolicSubgroup J :=
      Published3.Coxeter.wordProd_mem_parabolicSubgroup cs hω
    have hω' : cs.wordProd ω ∈ cs.parabolicSubgroup J :=
      Published3.Coxeter.wordProd_mem_parabolicSubgroup cs fun j hj ↦
        hω j (List.mem_cons_of_mem _ hj)
    have h1 := length_mul hiω y.2
    have h2 := length_mul hω' y.2
    rw [hr.eq, List.length_cons] at h1
    rw [hr'.eq] at h2
    have h3 := cs.iwahoriHeckeStandard_mul_of_length (CoxeterMatrix.HeckeParameters.lusztig (M := M)
      (fun _ ↦ -1) fun _ _ _ ↦ rfl) (cs.simple i) (cs.wordProd ω * y) (by
        rw [← mul_assoc, ← wordProd_cons, cs.length_simple]; omega)
    rw [← mul_assoc, ← wordProd_cons, iwahoriHeckeStandard_simple] at h3
    have h4 := add_mem (Submodule.subset_span (s := {x | ∃ i ∈ J, ∃ h : Hecke cs,
      x = (cs.iwahoriHeckeGenerator _ i + (T 1 : ℤ[T;T⁻¹]) • 1) * h})
        ⟨i, hω i List.mem_cons_self, cs.iwahoriHeckeStandard _ (cs.wordProd ω * y), rfl⟩)
      (Submodule.smul_mem _ (-T 1 : ℤ[T;T⁻¹])
        (ih (fun j hj ↦ hω j (List.mem_cons_of_mem _ hj)) hr'))
    rw [signRelations]
    convert h4 using 1
    rw [← h3, add_mul, smul_mul_assoc, one_mul, List.length_cons, pow_succ']
    module

/-- The antispherical module is `sgn ⊗_{H_f} H`: the kernel of `h ↦ 1 ⊗ h` is spanned by the
elements `(H_s + v) h` with `s` in `W_f`. -/
theorem ker_ofHecke : LinearMap.ker (ofHecke cs J) = signRelations cs J := by
  refine le_antisymm (fun h hh ↦ ?_) (Submodule.span_le.2 ?_)
  · let L : (cs.minRightCosetReps J →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] Hecke cs :=
      Finsupp.linearCombination _ fun y ↦ cs.iwahoriHeckeStandard _ (y : W)
    have key : (⊤ : Submodule ℤ[T;T⁻¹] (Hecke cs)) ≤
        (signRelations cs J).comap (LinearMap.id - L ∘ₗ ofHecke cs J) := by
      rw [← (cs.standardBasis _).span_eq, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      obtain ⟨u, hu, y, rfl⟩ := exists_eq_mul cs J x
      obtain ⟨ω, hω, hr, rfl⟩ := Published3.Coxeter.exists_isReduced_of_mem_parabolicSubgroup cs hu
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, standardBasis_apply, ofHecke_standard, ofStandard_eq hu rfl, map_smul,
        Finsupp.linearCombination_single, one_smul, hr.eq]
      exact standard_sub_mem hω hr y
    have := key (Submodule.mem_top (x := h))
    rwa [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hh, map_zero, sub_zero] at this
  · rintro _ ⟨i, hi, h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, add_mul, map_add, ofHecke_generator_mul hi,
      smul_mul_assoc, one_mul, map_smul, neg_smul, neg_add_cancel]

/-- The bar involution of `H` induces that of the antispherical module. -/
theorem bar_ofHecke (β : cs.AntisphericalBarInvolution J) (h : Hecke cs) :
    β.toAddMonoidHom (ofHecke cs J h) = ofHecke cs J (cs.heckeBar _ h) := by
  have key (ω : List B) : β.toAddMonoidHom (ω.foldl (fun m i ↦ cs.antisphericalOperator J i m)
      (Finsupp.single (cs.antisphericalOne J) 1)) = ofHecke cs J (ω.map fun i ↦
        Ring.inverse ((CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ -1)
          fun _ _ _ ↦ rfl).b i) • (cs.iwahoriHeckeGenerator _ i -
            (CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ -1)
              fun _ _ _ ↦ rfl).a i • 1)).prod := by
    induction ω using List.reverseRecOn with
    | nil => rw [List.foldl_nil, β.map_one', List.map_nil, List.prod_nil, ofHecke_one]
    | append_singleton ω i ih =>
      have hb : Ring.inverse ((CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ -1)
          fun _ _ _ ↦ rfl).b i) = 1 := Ring.inverse_one _
      have ha : (CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ -1)
          fun _ _ _ ↦ rfl).a i = T (-1) - T 1 := rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, β.map_operator', ih, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton, hb, ha, one_smul, mul_sub,
        map_sub, ofHecke_mul_generator, mul_smul_comm, mul_one, map_smul]
      module
  have hsum (F : W → Hecke cs) (g : W →₀ ℤ[T;T⁻¹]) : Finsupp.linearCombination ℤ[T;T⁻¹] F
      (Finsupp.mapRange (invert (R := ℤ)) (map_zero _) g) = g.sum fun x a ↦ invert a • F x := by
    rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_mapRange_index (h := fun x a ↦ a • F x) fun _ ↦ zero_smul _ _
  rw [ofHecke_eq, heckeBar, hsum, Finsupp.linearCombination_apply]
  change β.toAddMonoidHom ((cs.evalOne _ h).sum _) = ofHecke cs J ((cs.evalOne _ h).sum _)
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [β.map_smul', map_smul, ofStandard, key]

/-! ### Type `A₂` -/

section A2

open FreeMonodromicSanity

/-- The canonical basis element of a simple reflection in `W_f` is sent to zero. -/
theorem ofHecke_a2_s :
    ofHecke csA2 {0} (csA2.iwahoriHeckeGenerator _ 0 + (T 1 : ℤ[T;T⁻¹]) • 1) = 0 := by
  have h := ofHecke_generator_mul (cs := csA2) (J := {0}) (i := 0) rfl 1
  rw [mul_one] at h
  rw [map_add, map_smul, h, neg_smul, neg_add_cancel]

/-- `1 ⊗ (H_t + v) = N_t + v N_1`. -/
theorem ofHecke_a2_t : ofHecke csA2 {0} (csA2.iwahoriHeckeGenerator _ 1 + (T 1 : ℤ[T;T⁻¹]) • 1) =
    Finsupp.single et 1 + (T 1 : ℤ[T;T⁻¹]) • Finsupp.single e1 1 := by
  have h := ofHecke_mul_generator (cs := csA2) (J := {0}) 1 1
  rw [one_mul, ofHecke_one, op_t_e1] at h
  rw [map_add, map_smul, h, ofHecke_one]

/-- `1 ⊗ (H_t + v) (H_s + v) = N_ts + v N_t`. -/
theorem ofHecke_a2_ts : ofHecke csA2 {0} ((csA2.iwahoriHeckeGenerator _ 1 + (T 1 : ℤ[T;T⁻¹]) • 1) *
      (csA2.iwahoriHeckeGenerator _ 0 + (T 1 : ℤ[T;T⁻¹]) • 1)) =
    Finsupp.single ets 1 + (T 1 : ℤ[T;T⁻¹]) • Finsupp.single et 1 := by
  rw [mul_add, map_add, ofHecke_mul_generator, mul_smul_comm, mul_one, map_smul, ofHecke_a2_t,
    map_add, map_smul, op_s_et, op_s_e1]
  module

end A2

/-! ### The canonical basis -/

section Canonical

open CoxeterMatrix.Realization.DiagrammaticHeckeModel

universe u

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [Field k] [AddCommGroup h] [Module k h]
  [Module.Finite k h] {W : Type*} [Group W] {cs : CoxeterSystem M W} {J : Set B}
  {P : M.Realization k h} {hb : P.IsBalanced} {hd : P.IsDemazureSurjective}

/-- The basis is unique if the `ℓ`-canonical basis of `H` is. -/
theorem toStandard_eq_of_unique
    (hu : ∀ w b b', IsPCanonicalBasisElement P cs hb hd w b →
      IsPCanonicalBasisElement P cs hb hd w b' → b = b')
    (N N' : cs.AntisphericalCanonicalBasis J P hb hd) : N.toStandard = N'.toStandard := by
  funext w
  obtain ⟨b, h, e⟩ := N.exists_ofHecke_eq w
  obtain ⟨b', h', e'⟩ := N'.exists_ofHecke_eq w
  rw [← e, ← e', hu w b b' h h']

/-- If the `ℓ`-canonical basis of `H` is fixed by the bar involution, then so is that of the
antispherical module. -/
theorem bar_toStandard (β : cs.AntisphericalBarInvolution J)
    (hbar : ∀ w b, IsPCanonicalBasisElement P cs hb hd w b → cs.heckeBar _ b = b)
    (N : cs.AntisphericalCanonicalBasis J P hb hd) (w : cs.minRightCosetReps J) :
    β.toAddMonoidHom (N.toStandard w) = N.toStandard w := by
  obtain ⟨b, h, e⟩ := N.exists_ofHecke_eq w
  rw [← e, bar_ofHecke, hbar w b h]

variable [Subsingleton B]

/-- `ℓN_1 = N_1` for the groups with one and with two elements. -/
theorem toStandard_one (N : cs.AntisphericalCanonicalBasis J P hb hd) :
    N.toStandard (cs.antisphericalOne J) = Finsupp.single (cs.antisphericalOne J) 1 := by
  obtain ⟨b, h, e⟩ := N.exists_ofHecke_eq (cs.antisphericalOne J)
  rw [← e, (IntersectionFormSanity.isPCanonicalBasisElement_one
    (IntersectionFormSanity.box_surjective_of_subsingleton hd) b).1 h, ofHecke_one]

/-- `ℓN_s = N_s + v N_1` for the group with two elements and trivial `W_f`, in every
characteristic. -/
theorem toStandard_simple (N : cs.AntisphericalCanonicalBasis J P hb hd) (s : B)
    (hs : cs.simple s ∈ cs.minRightCosetReps J) : N.toStandard ⟨cs.simple s, hs⟩ =
      Finsupp.single ⟨cs.simple s, hs⟩ 1 +
        (T 1 : ℤ[T;T⁻¹]) • Finsupp.single (cs.antisphericalOne J) 1 := by
  obtain ⟨b, h, e⟩ := N.exists_ofHecke_eq ⟨cs.simple s, hs⟩
  rw [← e, (IntersectionFormSanity.isPCanonicalBasisElement_simple s b).1 h, map_add, map_smul,
    ofHecke_one, ofHecke_standard_of_mem ⟨cs.simple s, hs⟩]

/-- `ℓn_{1,s} = v`. -/
theorem klPolynomial_one_simple (N : cs.AntisphericalCanonicalBasis J P hb hd) (s : B)
    (hs : cs.simple s ∈ cs.minRightCosetReps J) :
    N.klPolynomial (cs.antisphericalOne J) ⟨cs.simple s, hs⟩ = T 1 := by
  have hne : (⟨cs.simple s, hs⟩ : cs.minRightCosetReps J) ≠ cs.antisphericalOne J := fun h ↦ by
    have := congrArg (fun w : cs.minRightCosetReps J ↦ cs.length (w : W)) h
    change cs.length (cs.simple s) = cs.length 1 at this
    rw [cs.length_simple, cs.length_one] at this
    omega
  rw [AntisphericalCanonicalBasis.klPolynomial, toStandard_simple, Finsupp.add_apply,
    Finsupp.single_eq_of_ne' hne, Finsupp.smul_apply, Finsupp.single_eq_same, zero_add,
    smul_eq_mul, mul_one]

/-- The groups with one and with two elements have an `ℓ`-canonical basis. -/
theorem nonempty_antisphericalCanonicalBasis :
    Nonempty (cs.AntisphericalCanonicalBasis J P hb hd) := by
  have key (w : W) : ∃ b, IsPCanonicalBasisElement P cs hb hd w b := by
    obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced w
    match ω with
    | [] => exact ⟨1, (IntersectionFormSanity.isPCanonicalBasisElement_one
        (IntersectionFormSanity.box_surjective_of_subsingleton hd) _).2 rfl⟩
    | s :: _ =>
      rcases ComplementaryLemmas.SoergelCalculus.eq_one_or_eq_simple cs s (cs.wordProd (s :: _)) with h | h
      · rw [h]
        exact ⟨1, (IntersectionFormSanity.isPCanonicalBasisElement_one
          (IntersectionFormSanity.box_surjective_of_subsingleton hd) _).2 rfl⟩
      · rw [h]
        exact ⟨_, (IntersectionFormSanity.isPCanonicalBasisElement_simple s _).2 rfl⟩
  choose b h using key
  exact ⟨⟨fun w ↦ ofHecke cs J (b w), fun w ↦ ⟨b w, h w, rfl⟩⟩⟩

end Canonical

end ComplementaryLemmas.Antispherical
