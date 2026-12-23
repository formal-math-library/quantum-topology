import Canon.RepresentationTheory.Hecke.ExtendedAffine
import Canon.Lemmas.Hecke.IwahoriLength
import Canon.Lemmas.Hecke.LaurentStandardBasis
import Canon.Lemmas.Hecke.PglTwoIwahoriWeyl
import Canon.Lemmas.Hecke.SlTwoIwahoriWeyl
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Tests for the extended affine Hecke algebra

* the length function: the identity has length `0`, the reflections in the simple roots have
  length `1`, the translation by a coweight `v` has length `Σ_{α > 0} |⟨α, v⟩|`; for `SL₂` the
  extended affine Weyl group consists of all `v ↦ ±v + k`, the translation by `k` has length
  `|2k|` and the reflection `v ↦ k - v` has length `|2k - 1|`;
* the simple affine reflections: the reflections in the simple roots belong to them, the identity
  does not, they are involutions; for `SL₂` they are `v ↦ -v` and `v ↦ 1 - v`;
* in an extended affine Hecke algebra `T_1 = 1`, `T_s² = (q - 1) T_s + q`, `T_s` is invertible,
  `T_s² ≠ T_{s²}`, `T_s T_w = (q - 1) T_w + q T_{sw}` when `ℓ(sw) < ℓ(w)`, and the basis elements
  of the translations by dominant coweights multiply as the translations do;
* the group is the extended one: for a torus the algebra is the group algebra of the coweight
  lattice; for `PGL₂` the translations by all the coweights belong to it, `ω : v ↦ 1 - v` has
  length `0`, no Coxeter system has this length function, the translation by the fundamental
  coweight has length one and is no simple affine reflection, `T_ω² = 1`, `T_ω T_w = T_{ωw}`,
  and `T_ω` conjugates `T_{s₁}` to `T_{s₀}`;
* the two rules fix the product when the extended affine Weyl group is a Coxeter group on the
  simple affine reflections, as for `SL₂`;
* the group algebra of the extended affine Weyl group is an extended affine Hecke algebra exactly
  when there is no simple affine reflection, as for a torus;
* the Iwahori–Hecke algebra over `ℤ[q, q⁻¹]` of a Coxeter system on the extended affine Weyl
  group, with the same length function, is an extended affine Hecke algebra; so is that of `SL₂`,
  where `T_{s₁} T_{s₀}` is `T` of the translation by the coroot;
* for `SL₂` the Iwahori–Hecke algebra with the quadratic relation `T² = 1` at the second simple
  affine reflection is not an extended affine Hecke algebra, and changing the signs of basis
  elements of the extended affine Hecke algebra breaks one of the two rules.
-/

namespace ExtendedAffineSanity

open LaurentPolynomial RootPairing RootPairing.Base
open RootPairing.Base.IsExtendedAffineHeckeAlgebra (length simpleReflections)

/-- `q ≠ 1` in `ℤ[q, q⁻¹]`. -/
theorem T_one_ne_one : (T 1 : ℤ[T;T⁻¹]) ≠ 1 :=
  T_zero (R := ℤ) ▸ T_ne_T_of_ne one_ne_zero

section General

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Fintype ι]
  (b : P.Base)

/-- The identity of the extended affine Weyl group has length zero. -/
theorem length_one : length b 1 = 0 :=
  P.iwahoriLength_coe_one b

/-- The reflection of the coweights in a simple root has length one, in a reduced root datum. -/
theorem length_coreflection [P.IsReduced] {i : ι} (hi : i ∈ b.support) :
    length b ⟨(P.coreflection i).toAffineEquiv, Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)⟩ = 1 :=
  P.iwahoriLength_coreflection_of_mem_support b hi

/-- The reflection of the coweights in a simple root is a simple affine reflection, in a reduced
root datum. -/
theorem coreflection_mem_simpleReflections [P.IsReduced] {i : ι} (hi : i ∈ b.support) :
    (⟨(P.coreflection i).toAffineEquiv, Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)⟩ :
      P.iwahoriWeylGroup) ∈ simpleReflections b :=
  ⟨length_coreflection b hi, i, 0, (P.flip_affineReflection_zero i).symm⟩

/-- The identity is not a simple affine reflection. -/
theorem one_notMem_simpleReflections : (1 : P.iwahoriWeylGroup) ∉ simpleReflections b :=
  fun h => by
    have h1 := h.1
    rw [length_one] at h1
    exact absurd h1 (by decide)

/-- The simple affine reflections are involutions. -/
theorem mul_self_of_mem_simpleReflections {s : P.iwahoriWeylGroup}
    (hs : s ∈ simpleReflections b) : s * s = 1 := by
  obtain ⟨-, i, n, h⟩ := hs
  apply Subtype.ext
  rw [Subgroup.coe_mul, h, P.flip_affineReflection_mul_self, Subgroup.coe_one]

/-- Without roots there is no simple affine reflection. -/
theorem simpleReflections_eq_empty_of_isEmpty [IsEmpty ι] : simpleReflections b = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => by
    obtain ⟨-, i, -⟩ := h
    exact isEmptyElim i

open Classical in
/-- The translation by any coweight `v` belongs to the extended affine Weyl group, and its length
is `Σ_{α > 0} |⟨α, v⟩|`. -/
theorem length_translation (v : N) :
    length b ⟨AffineEquiv.constVAdd ℤ N v, Subgroup.subset_closure (Or.inl ⟨v, rfl⟩)⟩ =
      ∑ i ∈ Finset.univ.filter b.IsPos, (P.root' i v).natAbs :=
  P.iwahoriLength_iwahoriTranslation b v

/-- Without roots every element of the extended affine Weyl group has length zero. -/
theorem length_eq_zero_of_isEmpty [IsEmpty ι] (w : P.iwahoriWeylGroup) : length b w = 0 :=
  P.iwahoriLength_eq_zero_of_isEmpty b w

variable {b} [Module.Finite ℤ M] [P.IsReduced] {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  {t : Module.Basis P.iwahoriWeylGroup ℤ[T;T⁻¹] H}

/-- In an extended affine Hecke algebra `T_1` is the unit. -/
theorem basis_one (h : b.IsExtendedAffineHeckeAlgebra t) : t 1 = 1 := by
  have h1 : LinearMap.mulLeft ℤ[T;T⁻¹] (t 1) = LinearMap.id := by
    refine t.ext fun w => ?_
    have h2 := h.1 1 w (by rw [one_mul, length_one, zero_add])
    rwa [one_mul] at h2
  have h3 := LinearMap.congr_fun h1 1
  rwa [LinearMap.mulLeft_apply, mul_one, LinearMap.id_apply] at h3

/-- In an extended affine Hecke algebra `T_s² = (q - 1) T_s + q` for a simple affine reflection
`s`. -/
theorem basis_mul_self (h : b.IsExtendedAffineHeckeAlgebra t) {s : P.iwahoriWeylGroup}
    (hs : s ∈ simpleReflections b) :
    t s * t s = (T 1 - 1 : ℤ[T;T⁻¹]) • t s + (T 1 : ℤ[T;T⁻¹]) • (1 : H) := by
  have h2 := h.2 s hs
  rw [sub_mul, mul_add, mul_add, mul_one, mul_one, ← Algebra.smul_def,
    Algebra.algebraMap_eq_smul_one] at h2
  rw [eq_sub_of_add_eq (sub_eq_zero.1 h2), sub_smul, one_smul]
  abel

/-- In an extended affine Hecke algebra `T_s` is invertible for a simple affine reflection `s`,
with inverse `q⁻¹ (T_s - (q - 1))`. -/
theorem basis_mul_inverse (h : b.IsExtendedAffineHeckeAlgebra t) {s : P.iwahoriWeylGroup}
    (hs : s ∈ simpleReflections b) :
    t s * ((T (-1) : ℤ[T;T⁻¹]) • (t s - (T 1 - 1 : ℤ[T;T⁻¹]) • (1 : H))) = 1 := by
  rw [mul_smul_comm, mul_sub, mul_smul_comm, mul_one, basis_mul_self h hs, add_sub_cancel_left,
    smul_smul, ← T_add]
  simp

/-- In an extended affine Hecke algebra `T_s T_s ≠ T_{s s}` for a simple affine reflection `s`:
the first rule needs its condition on the lengths. -/
theorem basis_mul_self_ne (h : b.IsExtendedAffineHeckeAlgebra t) {s : P.iwahoriWeylGroup}
    (hs : s ∈ simpleReflections b) : t s * t s ≠ t (s * s) := by
  have hs1 : s ≠ 1 := fun h1 => one_notMem_simpleReflections b (h1 ▸ hs)
  rw [mul_self_of_mem_simpleReflections b hs, basis_mul_self h hs, ← basis_one h]
  intro h2
  have h3 := congrArg (fun x => t.repr x s) h2
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hs1, smul_eq_mul, mul_one, mul_zero,
    add_zero] at h3
  exact T_one_ne_one (sub_eq_zero.1 h3)

/-- In an extended affine Hecke algebra `T_s T_w = (q - 1) T_w + q T_{sw}` for a simple affine
reflection `s` with `ℓ(sw) < ℓ(w)`. -/
theorem basis_mul_of_length_lt (h : b.IsExtendedAffineHeckeAlgebra t) {s w : P.iwahoriWeylGroup}
    (hs : s ∈ simpleReflections b) (hw : length b (s * w) + 1 = length b w) :
    t s * t w = (T 1 - 1 : ℤ[T;T⁻¹]) • t w + (T 1 : ℤ[T;T⁻¹]) • t (s * w) := by
  have hsw : s * (s * w) = w := by
    rw [← mul_assoc, mul_self_of_mem_simpleReflections b hs, one_mul]
  have h1 : t s * t (s * w) = t w := by
    have h2 := h.1 s (s * w) (by rw [hsw, ← hw, hs.1, add_comm])
    rwa [hsw] at h2
  rw [← h1, ← mul_assoc, basis_mul_self h hs, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

/-- In an extended affine Hecke algebra the basis elements of the translations `t_v` by the
dominant coweights `v` (`⟨α, v⟩ ≥ 0` for the positive roots `α`; here
`P.iwahoriTranslation v` is the element `t_v` of the extended affine Weyl group) multiply as the
translations do: `T_{t_v} T_{t_w} = T_{t_{v + w}}`. -/
theorem basis_translation_mul (h : b.IsExtendedAffineHeckeAlgebra t) {v w : N}
    (hv : ∀ i, b.IsPos i → 0 ≤ P.root' i v) (hw : ∀ i, b.IsPos i → 0 ≤ P.root' i w) :
    t (P.iwahoriTranslation v) * t (P.iwahoriTranslation w) = t (P.iwahoriTranslation (v + w)) := by
  classical
  rw [h.1 _ _ ?_, P.iwahoriTranslation_mul]
  rw [P.iwahoriTranslation_mul]
  change P.iwahoriLength b _ = P.iwahoriLength b _ + P.iwahoriLength b _
  rw [P.iwahoriLength_iwahoriTranslation, P.iwahoriLength_iwahoriTranslation,
    P.iwahoriLength_iwahoriTranslation, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 := hv i (Finset.mem_filter.1 hi).2
  have h2 := hw i (Finset.mem_filter.1 hi).2
  rw [map_add]
  omega

/-- The basis `((-1)^ℓ(w) T_w)` of an extended affine Hecke algebra with a simple affine
reflection does not satisfy the second rule: the roots `q` and `-1` of the quadratic relation
cannot be exchanged. -/
theorem not_isExtendedAffineHeckeAlgebra_unitsSMul (h : b.IsExtendedAffineHeckeAlgebra t)
    {s : P.iwahoriWeylGroup} (hs : s ∈ simpleReflections b) :
    ¬ b.IsExtendedAffineHeckeAlgebra (t.unitsSMul fun w => (-1) ^ length b w) :=
  fun h' => by
    have h1 := basis_mul_self h' hs
    rw [Module.Basis.unitsSMul_apply, hs.1, pow_one, Units.neg_smul, one_smul, neg_mul_neg,
      basis_mul_self h hs, smul_neg, ← sub_eq_zero, ← basis_one h] at h1
    have h2 := congrArg (fun x => t.repr x s) h1
    have hs1 : s ≠ 1 := fun h1 => one_notMem_simpleReflections b (h1 ▸ hs)
    simp only [map_add, map_sub, map_neg, map_smul, map_zero, Module.Basis.repr_self,
      Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hs1, Finsupp.zero_apply, smul_eq_mul,
      mul_one, mul_zero, add_zero] at h2
    refine C_mul_T_ne_of_ne (a := 2) two_ne_zero (one_ne_zero (α := ℤ)) ?_
    rw [T_zero, map_ofNat C 2]
    linear_combination h2

end General

section Unique

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Fintype ι]
  [Module.Finite ℤ M] [P.IsReduced]
  {b : P.Base} {H H' : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H] [Ring H'] [Algebra ℤ[T;T⁻¹] H']
  {t : Module.Basis P.iwahoriWeylGroup ℤ[T;T⁻¹] H}
  {t' : Module.Basis P.iwahoriWeylGroup ℤ[T;T⁻¹] H'}

/-- The two rules fix the product when the extended affine Weyl group is a Coxeter group on
simple affine reflections with the length function of `b`: the linear bijection between two
extended affine Hecke algebras that matches their bases respects the products. -/
theorem basis_equiv_mul {B : Type*} {C : CoxeterMatrix B} (cs : CoxeterSystem C P.iwahoriWeylGroup)
    (hl : ∀ w : P.iwahoriWeylGroup, cs.length w = length b w)
    (hS : ∀ i, cs.simple i ∈ simpleReflections b)
    (h : b.IsExtendedAffineHeckeAlgebra t) (h' : b.IsExtendedAffineHeckeAlgebra t') (x y : H) :
    t.equiv t' (Equiv.refl _) (x * y) =
      t.equiv t' (Equiv.refl _) x * t.equiv t' (Equiv.refl _) y := by
  set φ := t.equiv t' (Equiv.refl _) with hφ
  have hφt : ∀ w, φ (t w) = t' w := fun w => by rw [hφ, Module.Basis.equiv_apply, Equiv.refl_apply]
  have hup : ∀ (i : B) (u : P.iwahoriWeylGroup), cs.length (cs.simple i * u) = cs.length u + 1 →
      length b (cs.simple i * u) = length b (cs.simple i) + length b u := fun i u hu => by
    rw [← hl, ← hl, ← hl, hu, cs.length_simple, add_comm]
  have hdown : ∀ (i : B) (u : P.iwahoriWeylGroup), cs.length (cs.simple i * u) + 1 = cs.length u →
      length b (cs.simple i * u) + 1 = length b u := fun i u hu => by rw [← hl, ← hl, hu]
  -- left multiplication by `T_s`, `s` a simple reflection
  have hA : ∀ (i : B) (x : H), φ (t (cs.simple i) * x) = t' (cs.simple i) * φ x := fun i x => by
    have h1 : (φ : H →ₗ[ℤ[T;T⁻¹]] H') ∘ₗ LinearMap.mulLeft ℤ[T;T⁻¹] (t (cs.simple i)) =
        LinearMap.mulLeft ℤ[T;T⁻¹] (t' (cs.simple i)) ∘ₗ (φ : H →ₗ[ℤ[T;T⁻¹]] H') := by
      refine t.ext fun w => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearEquiv.coe_coe, hφt]
      rcases cs.length_simple_mul w i with hw | hw
      · rw [h.1 _ _ (hup i w hw), h'.1 _ _ (hup i w hw), hφt]
      · rw [basis_mul_of_length_lt h (hS i) (hdown i w hw),
          basis_mul_of_length_lt h' (hS i) (hdown i w hw), map_add, map_smul, map_smul, hφt, hφt]
    exact LinearMap.congr_fun h1 x
  -- left multiplication by `T_w`, by induction on the length of `w`
  have hC : ∀ (n : ℕ) (w : P.iwahoriWeylGroup), cs.length w = n →
      ∀ x : H, φ (t w * x) = t' w * φ x := by
    intro n
    induction n with
    | zero =>
      intro w hw x
      rw [cs.length_eq_zero_iff.1 hw, basis_one h, basis_one h', one_mul, one_mul]
    | succ n ih =>
      intro w hw x
      have hw1 : w ≠ 1 := fun h1 => by rw [h1, cs.length_one] at hw; omega
      obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw1
      have hi' : cs.length (cs.simple i * w) + 1 = cs.length w := by
        rcases cs.length_simple_mul w i with h1 | h1
        · exact absurd hi (by rw [CoxeterSystem.IsLeftDescent, h1]; omega)
        · exact h1
      have hw' : cs.length (cs.simple i * (cs.simple i * w)) = cs.length (cs.simple i * w) + 1 := by
        rw [cs.simple_mul_simple_cancel_left, hi']
      have h2 := h.1 _ _ (hup i _ hw')
      have h2' := h'.1 _ _ (hup i _ hw')
      rw [cs.simple_mul_simple_cancel_left] at h2 h2'
      rw [← h2, ← h2', mul_assoc, mul_assoc, hA, ih (cs.simple i * w) (by omega)]
  have hD : (φ : H →ₗ[ℤ[T;T⁻¹]] H') ∘ₗ LinearMap.mulRight ℤ[T;T⁻¹] y =
      LinearMap.mulRight ℤ[T;T⁻¹] (φ y) ∘ₗ (φ : H →ₗ[ℤ[T;T⁻¹]] H') := by
    refine t.ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearEquiv.coe_coe, hφt]
    exact hC _ w rfl y
  exact LinearMap.congr_fun hD x

end Unique

section GroupAlgebra

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Fintype ι]
  [Module.Finite ℤ M] [P.IsReduced] (b : P.Base)

/-- The group algebra of the extended affine Weyl group over `ℤ[q, q⁻¹]`, with the basis of the
group elements, satisfies the first rule; it is an extended affine Hecke algebra exactly when
there is no simple affine reflection. -/
theorem isExtendedAffineHeckeAlgebra_groupAlgebra_iff :
    b.IsExtendedAffineHeckeAlgebra (MonoidAlgebra.basis P.iwahoriWeylGroup ℤ[T;T⁻¹]) ↔
      simpleReflections b = ∅ := by
  have hmul : ∀ w w' : P.iwahoriWeylGroup,
      MonoidAlgebra.basis P.iwahoriWeylGroup ℤ[T;T⁻¹] w *
        MonoidAlgebra.basis P.iwahoriWeylGroup ℤ[T;T⁻¹] w' =
          MonoidAlgebra.basis P.iwahoriWeylGroup ℤ[T;T⁻¹] (w * w') := fun w w' => by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply,
      MonoidAlgebra.single_mul_single, mul_one]
  constructor
  · intro h
    refine Set.eq_empty_of_forall_notMem fun s hs => ?_
    exact basis_mul_self_ne h hs (hmul s s)
  · intro h
    exact ⟨fun w w' _ => hmul w w', fun s hs => absurd hs (h ▸ Set.notMem_empty s)⟩

/-- For a torus (no roots) the group algebra of the extended affine Weyl group, the group of
translations by the coweights, is the extended affine Hecke algebra. -/
theorem isExtendedAffineHeckeAlgebra_groupAlgebra_of_isEmpty [IsEmpty ι] :
    b.IsExtendedAffineHeckeAlgebra (MonoidAlgebra.basis P.iwahoriWeylGroup ℤ[T;T⁻¹]) :=
  (isExtendedAffineHeckeAlgebra_groupAlgebra_iff b).2 (simpleReflections_eq_empty_of_isEmpty b)

/-- In a reduced root datum with a simple root the group algebra of the extended affine Weyl
group is not the extended affine Hecke algebra. -/
theorem not_isExtendedAffineHeckeAlgebra_groupAlgebra {i : ι} (hi : i ∈ b.support) :
    ¬ b.IsExtendedAffineHeckeAlgebra (MonoidAlgebra.basis P.iwahoriWeylGroup ℤ[T;T⁻¹]) :=
  fun h => Set.notMem_empty _
    ((isExtendedAffineHeckeAlgebra_groupAlgebra_iff b).1 h ▸
      coreflection_mem_simpleReflections b hi)

variable {b} {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  {t : Module.Basis P.iwahoriWeylGroup ℤ[T;T⁻¹] H}

/-- For a torus (no roots) the extended affine Weyl group is the group of the translations `t_v`
by the coweights `v` (`P.iwahoriTranslation v`), all of length zero, and a ring with a basis
`(T_w)` is the extended affine Hecke algebra exactly when `T_{t_v} T_{t_w} = T_{t_{v + w}}` for
all coweights `v`, `w`: it is the group algebra of the lattice of coweights. -/
theorem isExtendedAffineHeckeAlgebra_iff_of_isEmpty [IsEmpty ι] :
    b.IsExtendedAffineHeckeAlgebra t ↔ ∀ v w : N,
      t (P.iwahoriTranslation v) * t (P.iwahoriTranslation w) = t (P.iwahoriTranslation (v + w)) := by
  constructor
  · intro h v w
    exact basis_translation_mul h (fun i => isEmptyElim i) (fun i => isEmptyElim i)
  · intro h
    refine ⟨fun x y _ => ?_, fun s hs => ?_⟩
    · obtain ⟨v, rfl⟩ := P.exists_eq_iwahoriTranslation_of_isEmpty x
      obtain ⟨w, rfl⟩ := P.exists_eq_iwahoriTranslation_of_isEmpty y
      rw [h, P.iwahoriTranslation_mul]
    · rw [simpleReflections_eq_empty_of_isEmpty] at hs
      exact absurd hs (Set.notMem_empty s)

end GroupAlgebra

section Coxeter

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} [Fintype ι]
  [Module.Finite ℤ M] [P.IsReduced] (b : P.Base)

/-- The Iwahori–Hecke algebra over `ℤ[q, q⁻¹]` of a Coxeter system on the extended affine Weyl
group whose length function is that of the base `b`, with its standard basis, is an extended
affine Hecke algebra. -/
theorem isExtendedAffineHeckeAlgebra_standardBasis {B : Type*} {C : CoxeterMatrix B}
    (cs : CoxeterSystem C P.iwahoriWeylGroup)
    (hl : ∀ w : P.iwahoriWeylGroup, cs.length w = length b w) :
    b.IsExtendedAffineHeckeAlgebra (cs.standardBasis (.laurent C)) := by
  refine ⟨fun w w' h => cs.standardBasis_mul_of_length _ w w' (by rw [hl, hl, hl]; exact h),
    fun s hs => ?_⟩
  obtain ⟨i, rfl⟩ := cs.length_eq_one_iff.1 ((hl s).trans hs.1)
  exact cs.standardBasis_simple_quadratic _ i rfl rfl

end Coxeter

section SlTwo

open RootDatumSl2

/-- For `SL₂` every affine automorphism `v ↦ ±v + k` of the coweights `ℤ` belongs to the
extended affine Weyl group. -/
theorem sl2_iwahoriWeylGroup : sl2.iwahoriWeylGroup = ⊤ :=
  eq_top_iff.2 fun x _ => mem_iwahoriWeylGroup x

/-- For `SL₂` the translation by `k` has length `|2k|`. -/
theorem sl2_length_translation (k : ℤ) : length sl2Base (translation k) = (2 * k).natAbs :=
  iwahoriLength_translation k

/-- For `SL₂` the reflection `v ↦ k - v` has length `|2k - 1|`. -/
theorem sl2_length_reflection (k : ℤ) : length sl2Base (reflection k) = (2 * k - 1).natAbs :=
  iwahoriLength_reflection k

/-- For `SL₂` the simple affine reflections are `v ↦ -v` and `v ↦ 1 - v`. -/
theorem sl2_simpleReflections :
    simpleReflections sl2Base = {simpleAffine 0, simpleAffine 1} :=
  Set.ext iwahoriLength_eq_one_and_reflection_iff

/-- The Iwahori–Hecke algebra over `ℤ[q, q⁻¹]` of the infinite dihedral Coxeter system on the
extended affine Weyl group of `SL₂` is its extended affine Hecke algebra. -/
theorem isExtendedAffineHeckeAlgebra_sl2 :
    sl2Base.IsExtendedAffineHeckeAlgebra (coxeterSystem.standardBasis (.laurent _)) :=
  isExtendedAffineHeckeAlgebra_standardBasis sl2Base coxeterSystem coxeterSystem_length

/-- The group algebra of the extended affine Weyl group of `SL₂` is not its extended affine
Hecke algebra. -/
theorem not_isExtendedAffineHeckeAlgebra_sl2_groupAlgebra :
    ¬ sl2Base.IsExtendedAffineHeckeAlgebra (MonoidAlgebra.basis sl2.iwahoriWeylGroup ℤ[T;T⁻¹]) :=
  fun h => Set.notMem_empty (simpleAffine 0)
    ((isExtendedAffineHeckeAlgebra_groupAlgebra_iff sl2Base).1 h ▸
      (sl2_simpleReflections ▸ Set.mem_insert _ _))

/-- The Iwahori–Hecke algebra of the infinite dihedral Coxeter system on the extended affine
Weyl group of `SL₂` with the relation `(T - q)(T + 1) = 0` at `s₀` and `T² = 1` at `s₁` is not
its extended affine Hecke algebra: the second rule is asked at both simple affine reflections. -/
theorem not_isExtendedAffineHeckeAlgebra_sl2_laurentUnequal :
    ¬ sl2Base.IsExtendedAffineHeckeAlgebra (coxeterSystem.standardBasis .laurentUnequal) :=
  fun h => by
    have h1 := basis_mul_self h (s := coxeterSystem.simple 1)
      (by rw [coxeterSystem_simple, sl2_simpleReflections]; exact Set.mem_insert_of_mem _ rfl)
    have h2 := (coxeterSystem.standardBasis_simple_mul_self_coeff _ 1 h1).1
    exact T_one_ne_one (sub_eq_zero.1 h2)

/-- The basis `((-1)^ℓ(w) T_w)` of the extended affine Hecke algebra of `SL₂` does not satisfy
the two rules. -/
theorem not_isExtendedAffineHeckeAlgebra_sl2_unitsSMul :
    ¬ sl2Base.IsExtendedAffineHeckeAlgebra
      ((coxeterSystem.standardBasis (.laurent _)).unitsSMul fun w => (-1) ^ length sl2Base w) :=
  not_isExtendedAffineHeckeAlgebra_unitsSMul isExtendedAffineHeckeAlgebra_sl2
    (sl2_simpleReflections ▸ Set.mem_insert (simpleAffine 0) _)

variable {H H' : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H] [Ring H'] [Algebra ℤ[T;T⁻¹] H']
  {t : Module.Basis sl2.iwahoriWeylGroup ℤ[T;T⁻¹] H}
  {t' : Module.Basis sl2.iwahoriWeylGroup ℤ[T;T⁻¹] H'}

/-- In an extended affine Hecke algebra of `SL₂` the product `T_{s₁} T_{s₀}` of the basis
elements of the two simple affine reflections is the basis element of the translation by the
coroot. -/
theorem sl2_basis_simpleAffine_mul (h : sl2Base.IsExtendedAffineHeckeAlgebra t) :
    t (simpleAffine 1) * t (simpleAffine 0) = t (translation 1) := by
  rw [h.1 _ _ (by
    rw [simpleAffine_one_mul_zero, sl2_length_translation]
    exact congrArg₂ (· + ·) (iwahoriLength_simpleAffine 1).symm
      (iwahoriLength_simpleAffine 0).symm), simpleAffine_one_mul_zero]

/-- In an extended affine Hecke algebra of `SL₂` the basis elements of the translations by
dominant coweights multiply as the translations do. -/
theorem sl2_basis_translation_mul (h : sl2Base.IsExtendedAffineHeckeAlgebra t) (k m : ℕ) :
    t (translation k) * t (translation m) = t (translation (k + m)) := by
  rw [h.1 _ _ (by
    rw [translation_mul, sl2_length_translation, sl2_length_translation, sl2_length_translation]
    omega), translation_mul]

open Classical in
/-- Changing the sign of the single basis element `T_x`, `x` the translation by the coroot, in
the extended affine Hecke algebra of `SL₂` breaks the first rule, for `T_{s₁} T_{s₀}`. -/
theorem not_isExtendedAffineHeckeAlgebra_sl2_unitsSMul_translation :
    ¬ sl2Base.IsExtendedAffineHeckeAlgebra
      ((coxeterSystem.standardBasis (.laurent _)).unitsSMul
        fun w => if w = translation 1 then -1 else 1) := fun h' => by
  have hne : ∀ i, simpleAffine i ≠ translation 1 := fun i hi =>
    absurd (affineMap_injective (congrArg Subtype.val hi)).1 (by decide)
  have h1 := sl2_basis_simpleAffine_mul h'
  rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply,
    if_neg (hne 1), if_neg (hne 0), if_pos rfl, one_smul, one_smul, Units.neg_smul, one_smul,
    sl2_basis_simpleAffine_mul isExtendedAffineHeckeAlgebra_sl2] at h1
  have h2 := congrArg
    (fun x => (coxeterSystem.standardBasis (.laurent _)).repr x (translation 1)) h1
  simp only [map_neg, Module.Basis.repr_self, Finsupp.neg_apply, Finsupp.single_eq_same] at h2
  refine C_ne_zero_of_ne (a := 2) two_ne_zero ?_
  rw [map_ofNat C 2]
  linear_combination h2

/-- The two rules fix the product of the extended affine Hecke algebra of `SL₂`: the linear
bijection between two such algebras that matches their bases respects the products. -/
theorem sl2_basis_equiv_mul (h : sl2Base.IsExtendedAffineHeckeAlgebra t)
    (h' : sl2Base.IsExtendedAffineHeckeAlgebra t') (x y : H) :
    t.equiv t' (Equiv.refl _) (x * y) =
      t.equiv t' (Equiv.refl _) x * t.equiv t' (Equiv.refl _) y :=
  basis_equiv_mul coxeterSystem coxeterSystem_length
    (fun i => by
      rw [coxeterSystem_simple, sl2_simpleReflections]
      fin_cases i <;> simp)
    h h' x y

end SlTwo

section PglTwo

open IntegralRootDatum

/-- For `PGL₂` the coweights are `ℤ` with `⟨α, v⟩ = v` and `α^∨ = 2`, and `pgl2Element e k` is the
element `v ↦ e v + k` (`e = ±1`) of the extended affine Weyl group. The translation by any `k`
belongs to it, not only the translations by the multiples of the coroot, and has length `|k|`. -/
theorem pgl2_length_translation (k : ℤ) : length pgl2Base (pgl2Element 1 k) = k.natAbs := by
  change pgl2.iwahoriLength pgl2Base (pgl2Element 1 k) = _
  rw [iwahoriLength_pgl2Element, if_pos rfl]

/-- For `PGL₂` the element `v ↦ k - v` has length `|k - 1|`. -/
theorem pgl2_length_reflection (k : ℤ) :
    length pgl2Base (pgl2Element (-1) k) = (k - 1).natAbs := by
  change pgl2.iwahoriLength pgl2Base (pgl2Element (-1) k) = _
  rw [iwahoriLength_pgl2Element, if_neg (by decide)]

/-- For `PGL₂` the elements of length zero are the identity and `ω : v ↦ 1 - v`. -/
theorem pgl2_length_eq_zero_iff (x : pgl2.iwahoriWeylGroup) :
    length pgl2Base x = 0 ↔ x = 1 ∨ x = pgl2Element (-1) 1 := by
  obtain ⟨e, k, rfl⟩ := exists_eq_pgl2Element x
  rw [← pgl2Element_one_zero]
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [pgl2_length_translation]
    constructor
    · intro h
      exact Or.inl (by rw [show k = 0 by omega])
    · rintro (h | h)
      · rw [(pgl2Element_injective h).2]
        rfl
      · exact absurd (pgl2Element_injective h).1 (by decide)
  · rw [pgl2_length_reflection]
    constructor
    · intro h
      exact Or.inr (by rw [show k = 1 by omega])
    · rintro (h | h)
      · exact absurd (pgl2Element_injective h).1 (by decide)
      · rw [(pgl2Element_injective h).2]
        rfl

/-- For `PGL₂` the element `ω : v ↦ 1 - v` of length zero is not the identity: the extended
affine Weyl group is larger than the group generated by the affine reflections. -/
theorem pgl2_length_omega :
    length pgl2Base (pgl2Element (-1) 1) = 0 ∧ pgl2Element (-1) 1 ≠ 1 :=
  ⟨(pgl2_length_eq_zero_iff _).2 (Or.inr rfl), fun h =>
    absurd (pgl2Element_injective (h.trans pgl2Element_one_zero.symm)).1 (by decide)⟩

/-- For `PGL₂` no Coxeter system on the extended affine Weyl group has the length function of
the base: in a Coxeter system only the identity has length zero. -/
theorem pgl2_not_coxeterSystem_length {B : Type*} {C : CoxeterMatrix B}
    (cs : CoxeterSystem C pgl2.iwahoriWeylGroup) :
    ¬ ∀ w : pgl2.iwahoriWeylGroup, cs.length w = length pgl2Base w := fun h =>
  pgl2_length_omega.2 (cs.length_eq_zero_iff.1 ((h _).trans pgl2_length_omega.1))

/-- For `PGL₂` the simple affine reflections are `v ↦ -v` and `v ↦ 2 - v`. The translations by
`1` and `-1` have length one as well, and are not among them. -/
theorem pgl2_simpleReflections :
    simpleReflections pgl2Base = {pgl2Element (-1) 0, pgl2Element (-1) 2} :=
  Set.ext iwahoriLength_pgl2_eq_one_and_reflection_iff

variable {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  {t : Module.Basis pgl2.iwahoriWeylGroup ℤ[T;T⁻¹] H}

/-- In an extended affine Hecke algebra of `PGL₂`, `T_ω T_w = T_{ωw}` for every `w`, where
`ω : v ↦ 1 - v` is the element of length zero. -/
theorem pgl2_basis_omega_mul (h : pgl2Base.IsExtendedAffineHeckeAlgebra t)
    (w : pgl2.iwahoriWeylGroup) :
    t (pgl2Element (-1) 1) * t w = t (pgl2Element (-1) 1 * w) := by
  refine h.1 _ _ ?_
  obtain ⟨e, k, rfl⟩ := exists_eq_pgl2Element w
  rw [pgl2_length_omega.1, zero_add, pgl2Element_mul]
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [pgl2_length_translation, show (-1 : ℤˣ) * 1 = -1 from rfl, pgl2_length_reflection]
    simp only [Units.val_neg, Units.val_one]
    omega
  · rw [pgl2_length_reflection, show (-1 : ℤˣ) * -1 = 1 from rfl, pgl2_length_translation]
    simp only [Units.val_neg, Units.val_one]
    omega

/-- In an extended affine Hecke algebra of `PGL₂`, `T_w T_ω = T_{wω}` for every `w`. -/
theorem pgl2_basis_mul_omega (h : pgl2Base.IsExtendedAffineHeckeAlgebra t)
    (w : pgl2.iwahoriWeylGroup) :
    t w * t (pgl2Element (-1) 1) = t (w * pgl2Element (-1) 1) := by
  refine h.1 _ _ ?_
  obtain ⟨e, k, rfl⟩ := exists_eq_pgl2Element w
  rw [pgl2_length_omega.1, add_zero, pgl2Element_mul]
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [pgl2_length_translation, show (1 : ℤˣ) * -1 = -1 from rfl, pgl2_length_reflection]
    simp only [Units.val_one]
    omega
  · rw [pgl2_length_reflection, show (-1 : ℤˣ) * -1 = 1 from rfl, pgl2_length_translation]
    simp only [Units.val_neg, Units.val_one]
    omega

/-- In an extended affine Hecke algebra of `PGL₂`, `T_ω T_ω = 1`. -/
theorem pgl2_basis_omega_mul_self (h : pgl2Base.IsExtendedAffineHeckeAlgebra t) :
    t (pgl2Element (-1) 1) * t (pgl2Element (-1) 1) = 1 := by
  rw [pgl2_basis_omega_mul h, pgl2Element_mul, ← basis_one h, ← pgl2Element_one_zero]
  rfl

/-- In an extended affine Hecke algebra of `PGL₂` the basis element of the translation by the
fundamental coweight `1`, which is not a multiple of the coroot `2`, is `T_ω T_{s₁}`, where
`s₁ : v ↦ -v`. -/
theorem pgl2_basis_translation_one (h : pgl2Base.IsExtendedAffineHeckeAlgebra t) :
    t (pgl2Element 1 1) = t (pgl2Element (-1) 1) * t (pgl2Element (-1) 0) := by
  rw [pgl2_basis_omega_mul h, pgl2Element_mul]
  rfl

/-- In an extended affine Hecke algebra of `PGL₂`, `T_ω` conjugates the basis element of the
simple affine reflection `s₁ : v ↦ -v` to that of the other one, `s₀ : v ↦ 2 - v`:
`T_ω T_{s₁} T_ω = T_{s₀}`. -/
theorem pgl2_basis_omega_conj (h : pgl2Base.IsExtendedAffineHeckeAlgebra t) :
    t (pgl2Element (-1) 1) * t (pgl2Element (-1) 0) * t (pgl2Element (-1) 1) =
      t (pgl2Element (-1) 2) := by
  rw [pgl2_basis_omega_mul h, pgl2_basis_mul_omega h, pgl2Element_mul, pgl2Element_mul]
  rfl

/-- In an extended affine Hecke algebra of `PGL₂` the basis element `T_x` of the translation `x`
by the fundamental coweight, of length one, does not satisfy the quadratic relation of the
simple affine reflections: `T_x T_x` is the basis element of the translation by `2`. -/
theorem pgl2_basis_translation_one_mul_self (h : pgl2Base.IsExtendedAffineHeckeAlgebra t) :
    t (pgl2Element 1 1) * t (pgl2Element 1 1) = t (pgl2Element 1 2) ∧
      (t (pgl2Element 1 1) - algebraMap ℤ[T;T⁻¹] H (T 1)) * (t (pgl2Element 1 1) + 1) ≠ 0 := by
  have hx : pgl2Element 1 1 * pgl2Element 1 1 = pgl2Element 1 2 := by
    rw [pgl2Element_mul]
    rfl
  have h1 : t (pgl2Element 1 1) * t (pgl2Element 1 1) = t (pgl2Element 1 2) := by
    rw [h.1 _ _ (by
      rw [hx, pgl2_length_translation, pgl2_length_translation]
      rfl), hx]
  refine ⟨h1, fun h2 => ?_⟩
  rw [sub_mul, mul_add, mul_add, mul_one, mul_one, h1, ← Algebra.smul_def,
    Algebra.algebraMap_eq_smul_one, ← basis_one h, ← pgl2Element_one_zero] at h2
  have h3 := congrArg (fun x => t.repr x (pgl2Element 1 2)) h2
  have h21 : pgl2Element 1 2 ≠ pgl2Element 1 1 := fun h' =>
    absurd (pgl2Element_injective h').2 (by decide)
  have h20 : pgl2Element 1 2 ≠ pgl2Element 1 0 := fun h' =>
    absurd (pgl2Element_injective h').2 (by decide)
  simp only [map_add, map_sub, map_smul, map_zero, Module.Basis.repr_self, Finsupp.add_apply,
    Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h21,
    Finsupp.single_eq_of_ne h20, Finsupp.zero_apply, smul_eq_mul, mul_zero, add_zero,
    sub_zero] at h3
  exact one_ne_zero h3

end PglTwo

end ExtendedAffineSanity
