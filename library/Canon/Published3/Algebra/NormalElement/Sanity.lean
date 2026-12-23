import Canon.Lemmas.Links3.Algebra.NormalFamily
import Canon.Lemmas.Links3.Algebra.SkewPolynomialVariable
import Canon.Published3.Algebra.NormalElement
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Tests of normal elements and of regular families of them

* Central elements, units and products of normal elements are normal, and so is an element that
  commutes with generators of the algebra up to units;
* a regular normal element `z` has an automorphism `τ` with `z a = τ(a) z`;
* in a Noetherian ring left regular normal elements are regular on both sides;
* the variable of a skew polynomial ring is normal exactly when the endomorphism is onto; in a
  sequence it may be followed by constants that are normal only modulo the variable;
* in a commutative ring the left regular normalizing sequences are the weakly regular ones, and the
  order matters;
* the variables of a polynomial ring are a regular family; a repeated non-unit is not allowed.
-/

namespace Published3

section Normal

variable {A : Type*} [Ring A] {z w : A}

/-- Value. A central element is normal. -/
theorem isNormalElement_of_forall_commute (h : ∀ a, Commute z a) : IsNormalElement z :=
  isNormalElement_iff.2 ⟨fun a => ⟨a, h a⟩, fun a => ⟨a, (h a).symm⟩⟩

/-- Value. A unit is normal. -/
theorem isNormalElement_unit (u : Aˣ) : IsNormalElement (u : A) :=
  isNormalElement_iff.2 ⟨fun a => ⟨u * a * ↑u⁻¹, by simp [mul_assoc]⟩,
    fun a => ⟨↑u⁻¹ * a * u, by simp [mul_assoc]⟩⟩

/-- Property. A product of normal elements is normal. -/
theorem IsNormalElement.mul (hz : IsNormalElement z) (hw : IsNormalElement w) :
    IsNormalElement (z * w) := by
  rw [isNormalElement_iff] at hz hw ⊢
  refine ⟨fun a => ?_, fun a => ?_⟩
  · obtain ⟨b, hb⟩ := hw.1 a
    obtain ⟨c, hc⟩ := hz.1 b
    exact ⟨c, by rw [mul_assoc, hb, ← mul_assoc, hc, mul_assoc]⟩
  · obtain ⟨b, hb⟩ := hz.2 a
    obtain ⟨c, hc⟩ := hw.2 b
    exact ⟨c, by rw [← mul_assoc, hb, mul_assoc, hc, mul_assoc]⟩

/-- Property. A regular normal element `z` has an automorphism `τ` of the ring with
`z a = τ(a) z`. -/
theorem IsNormalElement.exists_ringEquiv (hz : IsNormalElement z) (h : IsRegular z) :
    ∃ τ : A ≃+* A, ∀ a, z * a = τ a * z := by
  rw [isNormalElement_iff] at hz
  choose f hf using hz.1
  choose g hg using hz.2
  have hr : ∀ {a b : A}, a * z = b * z → a = b := fun h' => h.right h'
  have hl : ∀ {a b : A}, z * a = z * b → a = b := fun h' => h.left h'
  refine ⟨{ toFun := f, invFun := g, left_inv := fun a => hl ?_, right_inv := fun a => hr ?_,
            map_mul' := fun a b => hr ?_, map_add' := fun a b => hr ?_ }, hf⟩
  · rw [← hg, hf]
  · rw [← hf, hg]
  · rw [← hf, ← mul_assoc, hf, mul_assoc, hf, mul_assoc]
  · rw [← hf, mul_add, hf, hf, add_mul]

/-- Property. In a left Noetherian ring a normal element that is left regular is regular. -/
theorem IsNormalElement.isRegular [IsNoetherianRing A] (hz : IsNormalElement z)
    (h : IsLeftRegular z) : IsRegular z := by
  refine ⟨h, isRightRegular_iff_left_eq_zero_of_mul.2 fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1
    (Module.End.eventually_disjoint_ker_pow_range_pow (LinearMap.toSpanSingleton A A z))
  have hf (m : ℕ) (a : A) : (LinearMap.toSpanSingleton A A z ^ m) a = a * z ^ m := by
    induction m generalizing a with
    | zero => simp
    | succ m ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ', ← mul_assoc]; rfl
  have hp (m : ℕ) : ∃ c, z ^ m * b = c * z ^ m := by
    induction m with
    | zero => exact ⟨b, by simp⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨d, hd⟩ := (isNormalElement_iff.1 hz).1 c
      exact ⟨d, by rw [pow_succ', mul_assoc, hc, ← mul_assoc, hd, mul_assoc]⟩
  obtain ⟨c, hc⟩ := hp (n + 1)
  have h1 := Submodule.disjoint_def.1 (hn (n + 1) n.le_succ) (z ^ (n + 1) * b)
    (by
      rw [LinearMap.mem_ker, hf, pow_succ' z n, ← mul_assoc, mul_assoc _ b, hb, mul_zero, zero_mul])
    ⟨c, by rw [hf, hc]⟩
  exact isLeftRegular_iff_right_eq_zero_of_mul.1 (h.pow (n + 1)) b h1

/-- Property. An element that commutes with the members of a generating set up to units of the
ground ring is normal. -/
theorem isNormalElement_of_adjoin_eq_top {R : Type*} [CommRing R] [Algebra R A] {S : Set A}
    (hS : Algebra.adjoin R S = ⊤) (h : ∀ x ∈ S, ∃ c : Rˣ, z * x = (c : R) • (x * z)) :
    IsNormalElement z := by
  refine isNormalElement_iff.2 ⟨fun a => ?_, fun a => ?_⟩
  all_goals
    have ha : a ∈ Algebra.adjoin R S := hS ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, hc⟩ := h x hx
      first
      | exact ⟨(c : R) • x, by rw [hc, smul_mul_assoc]⟩
      | exact ⟨((c⁻¹ : Rˣ) : R) • x, by
          rw [mul_smul_comm, hc, smul_smul, c.inv_mul, one_smul]⟩
    | algebraMap r => exact ⟨algebraMap R A r, by rw [Algebra.commutes]⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb⟩ := hx
      obtain ⟨c, hc⟩ := hy
      exact ⟨b + c, by simp only [mul_add, add_mul, hb, hc]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨b, hb⟩ := hx
      obtain ⟨c, hc⟩ := hy
      exact ⟨b * c, by
        first
        | rw [← mul_assoc, hb, mul_assoc, hc, mul_assoc]
        | rw [mul_assoc, hc, ← mul_assoc, hb, mul_assoc]⟩

/-- Value. The variable of a skew polynomial ring is normal exactly when the endomorphism of the
coefficients is onto. -/
theorem isNormalElement_X_iff {R : Type*} [Ring R] {σ : R →+* R} :
    IsNormalElement (SkewPolynomialRing.X σ) ↔ Function.Surjective σ := by
  rw [isNormalElement_iff]
  refine ⟨fun h a => ?_, fun h => ⟨SkewPolynomialRing.exists_X_mul_eq,
    SkewPolynomialRing.exists_mul_X_eq h⟩⟩
  obtain ⟨q, hq⟩ := h.2 (SkewPolynomialRing.C σ a)
  refine ⟨q.coeff 0, ?_⟩
  rw [← SkewPolynomialRing.coeff_X_mul_succ, ← hq, SkewPolynomialRing.coeff_mul_X_succ]
  exact SkewPolynomial.coeff_C_zero

end Normal

section Family

variable {ι : Type*}

/-- Property. In a left Noetherian ring the members of the sequence are regular on both sides modulo
the earlier ones, as in the notion of a regular normalizing sequence. -/
theorem IsLeftRegularNormalizingSequence.isRegular {A : Type*} [Ring A] [IsNoetherianRing A]
    {l : List A} (h : IsLeftRegularNormalizingSequence l) (i : ℕ) (hi : i < l.length) :
    IsRegular ((TwoSidedIdeal.span {a | a ∈ l.take i}).ringCon.mk' l[i]) := by
  have := isNoetherianRing_of_surjective A _ _
    (RingCon.mk'_surjective (TwoSidedIdeal.span {a | a ∈ l.take i}).ringCon)
  exact (h.isNormalElement i hi).isRegular (h.regular i hi)

/-- In a commutative ring the two-sided ideal generated by a set is the ideal generated by it. -/
theorem mem_twoSidedIdeal_span_iff {A : Type*} [CommRing A] {S : Set A} {a : A} :
    a ∈ TwoSidedIdeal.span S ↔ a ∈ Ideal.span S := by
  constructor
  · intro h
    induction h using TwoSidedIdeal.span_induction with
    | mem x hx => exact Ideal.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | neg x _ hx => exact neg_mem hx
    | left_absorb a x _ hx => exact Ideal.mul_mem_left _ a hx
    | right_absorb b x _ hx => exact Ideal.mul_mem_right b _ hx
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact TwoSidedIdeal.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx => exact TwoSidedIdeal.mul_mem_left _ a x hx

/-- Property. In a commutative ring a left regular normalizing sequence is a weakly regular
sequence. -/
theorem isLeftRegularNormalizingSequence_iff_isWeaklyRegular {A : Type*} [CommRing A] {l : List A} :
    IsLeftRegularNormalizingSequence l ↔ RingTheory.Sequence.IsWeaklyRegular A l := by
  have key (i : ℕ) (hi : i < l.length) :
      IsLeftRegular ((TwoSidedIdeal.span {a | a ∈ l.take i}).ringCon.mk' l[i]) ↔
        IsSMulRegular (A ⧸ (Ideal.ofList (l.take i) • ⊤ : Submodule A A)) l[i] := by
    rw [isLeftRegular_mk_iff, isSMulRegular_quotient_iff_mem_of_smul_mem]
    simp only [mem_twoSidedIdeal_span_iff, smul_eq_mul, Ideal.mul_top]
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  exact ⟨fun h i hi => (key i hi).1 (h.regular i hi), fun h => ⟨fun i hi =>
    (isNormalElement_of_forall_commute fun a => Commute.all _ _).mk _,
      fun i hi => (key i hi).2 (h i hi)⟩⟩

/-- Property. In a commutative ring a family is regular exactly when the members with the indices of
any list without repetitions are a weakly regular sequence. -/
theorem isLeftRegularNormalFamily_iff_isWeaklyRegular {A : Type*} [CommRing A] {z : ι → A} :
    IsLeftRegularNormalFamily z ↔
      ∀ l : List ι, l.Nodup → RingTheory.Sequence.IsWeaklyRegular A (l.map z) := by
  simp only [← isLeftRegularNormalizingSequence_iff_isWeaklyRegular]
  exact ⟨fun h => h.isSequence, fun h => ⟨h⟩⟩

/-- Value. The variables of a polynomial ring are a regular family. -/
theorem isLeftRegularNormalFamily_X {R : Type*} [CommRing R] :
    IsLeftRegularNormalFamily (MvPolynomial.X : ι → MvPolynomial ι R) := by
  classical
  rw [isLeftRegularNormalFamily_iff]
  refine ⟨fun i => isNormalElement_of_forall_commute fun a => Commute.all _ _,
    fun s i hi a ha => ?_⟩
  rw [mem_twoSidedIdeal_span_iff, MvPolynomial.mem_ideal_span_X_image] at ha ⊢
  intro m hm
  obtain ⟨j, hj, hm'⟩ := ha (m + Finsupp.single i 1) (by
    rwa [MvPolynomial.mem_support_iff, add_comm, MvPolynomial.coeff_X_mul,
      ← MvPolynomial.mem_support_iff])
  refine ⟨j, hj, ?_⟩
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  simpa [Finsupp.single_apply, hij] using hm'

/-- Property. For a family with one member, regularity is the normality and the left regularity of
this member. -/
theorem isLeftRegularNormalFamily_unique {A : Type*} [Ring A] [Unique ι] {z : ι → A} :
    IsLeftRegularNormalFamily z ↔ IsNormalElement (z default) ∧ IsLeftRegular (z default) := by
  rw [isLeftRegularNormalFamily_iff, isLeftRegular_iff_right_eq_zero_of_mul]
  have h0 : ∀ a : A, a ∈ TwoSidedIdeal.span (∅ : Set A) ↔ a = 0 := fun a =>
    ⟨fun h => by simpa using TwoSidedIdeal.mem_span_iff.1 h ⊥ (Set.empty_subset _),
      fun h => h ▸ zero_mem _⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1 _, fun a ha => ?_⟩
    have := h2 ∅ default (Finset.notMem_empty _) a
    simp only [Finset.coe_empty, Set.image_empty, h0] at this
    exact this ha
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => Unique.eq_default i ▸ h1, fun s i hi a ha => ?_⟩
    have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => hi (Subsingleton.elim j i ▸ hj)
    subst hs
    simp only [Finset.coe_empty, Set.image_empty, h0] at ha ⊢
    exact h2 a (Unique.eq_default i ▸ ha)

/-- Value. The variable of a skew polynomial ring is a regular family with one member exactly when
the endomorphism of the coefficients is bijective. -/
theorem isLeftRegularNormalFamily_skewVariable_iff {R : Type*} [Ring R] {σ : R →+* R} :
    IsLeftRegularNormalFamily (fun _ : Unit => SkewPolynomialRing.X σ) ↔ Function.Bijective σ := by
  rw [isLeftRegularNormalFamily_unique, isNormalElement_X_iff,
    SkewPolynomialRing.isLeftRegular_X_iff, and_comm, Function.Bijective]

/-- Property. If a regular family contains an element twice, then this element generates the unit
ideal. -/
theorem IsLeftRegularNormalFamily.one_mem {A : Type*} [Ring A] {z : ι → A}
    (h : IsLeftRegularNormalFamily z) {i j : ι} (hij : i ≠ j) (hz : z i = z j) :
    (1 : A) ∈ TwoSidedIdeal.span {z i} := by
  have h1 := (isLeftRegularNormalFamily_iff.1 h).2 {i} j (by simpa using hij.symm) 1
  simp only [Finset.coe_singleton, Set.image_singleton, mul_one] at h1
  exact h1 (hz ▸ TwoSidedIdeal.subset_span rfl)

/-- Non-example. The integers `2` and `6` are not a regular family: `6 * 1` is a multiple of `2`. -/
theorem not_isLeftRegularNormalFamily_two_six : ¬ IsLeftRegularNormalFamily ![(2 : ℤ), 6] := by
  intro h
  have h1 := (isLeftRegularNormalFamily_iff.1 h).2 {0} 1 (by simp) 1
  simp only [Finset.coe_singleton, Set.image_singleton, mem_twoSidedIdeal_span_iff,
    Ideal.mem_span_singleton] at h1
  exact absurd (h1 ⟨3, rfl⟩) (by decide)

/-- Value. In a skew polynomial ring the variable may be followed by a constant that is normal and
left regular in the ring of coefficients: only modulo the variable it has to be normal. -/
theorem isLeftRegularNormalizingSequence_X_C {R : Type*} [Ring R] {σ : R →+* R}
    (hσ : Function.Bijective σ) {a : R} (h : IsNormalElement a) (ha : IsLeftRegular a) :
    IsLeftRegularNormalizingSequence [SkewPolynomialRing.X σ, SkewPolynomialRing.C σ a] := by
  let ε : SkewPolynomialRing σ →+* R := SkewPolynomialRing.lift (RingHom.id R) 0 (by simp)
  have hε (b : R) : ε (SkewPolynomialRing.C σ b) = b := SkewPolynomialRing.lift_C ..
  have h0 : ε (SkewPolynomialRing.X σ) = 0 := SkewPolynomialRing.lift_X ..
  have hs : {x | x ∈ [SkewPolynomialRing.X σ, SkewPolynomialRing.C σ a].take 1} =
      {SkewPolynomialRing.X σ} := by simp
  have hX (q : SkewPolynomialRing σ) : q * SkewPolynomialRing.X σ ∈
      TwoSidedIdeal.span {SkewPolynomialRing.X σ} :=
    TwoSidedIdeal.mul_mem_left _ q _ (TwoSidedIdeal.subset_span rfl)
  have hI (p : SkewPolynomialRing σ) :
      p ∈ TwoSidedIdeal.span {SkewPolynomialRing.X σ} ↔ ε p = 0 := by
    refine ⟨fun hp => (TwoSidedIdeal.mem_ker ε).1 (TwoSidedIdeal.mem_span_iff.1 hp _
      (Set.singleton_subset_iff.2 ((TwoSidedIdeal.mem_ker ε).2 h0))), fun hp => ?_⟩
    obtain ⟨b, q, rfl⟩ := SkewPolynomialRing.exists_C_add_mul_X_eq p
    rw [map_add, map_mul, h0, mul_zero, add_zero, hε] at hp
    rw [hp, map_zero, zero_add]
    exact hX q
  have h1 := isLeftRegularNormalizingSequence_singleton.2
    ⟨isNormalElement_X_iff.2 hσ.2, SkewPolynomialRing.isLeftRegular_X_iff.2 hσ.1⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;>
    obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
  · exact h1.isNormalElement 0 Nat.one_pos
  · have hq (p : SkewPolynomialRing σ) :
        (TwoSidedIdeal.span {SkewPolynomialRing.X σ}).ringCon.mk' p =
          RingCon.mk' _ (SkewPolynomialRing.C σ (ε p)) := by
      refine (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ _ _).2 ((hI _).2 ?_))
      rw [map_sub, hε, sub_self]
    rw [hs]
    refine isNormalElement_iff.2 ⟨(RingCon.mk'_surjective _).forall.2 fun p => ?_,
      (RingCon.mk'_surjective _).forall.2 fun p => ?_⟩
    · obtain ⟨b, hb⟩ := (isNormalElement_iff.1 h).1 (ε p)
      refine ⟨RingCon.mk' _ (SkewPolynomialRing.C σ b), ?_⟩
      rw [hq p, List.getElem_cons_succ, List.getElem_cons_zero, ← map_mul, ← map_mul, hb, map_mul,
        map_mul]
    · obtain ⟨b, hb⟩ := (isNormalElement_iff.1 h).2 (ε p)
      refine ⟨RingCon.mk' _ (SkewPolynomialRing.C σ b), ?_⟩
      rw [hq p, List.getElem_cons_succ, List.getElem_cons_zero, ← map_mul, ← map_mul, hb, map_mul,
        map_mul]
  · exact h1.regular 0 Nat.one_pos
  · refine (isLeftRegular_mk_iff _ _).2 fun p hp => ?_
    rw [hs, hI] at hp ⊢
    refine isLeftRegular_iff_right_eq_zero_of_mul.1 ha _ ?_
    rw [← hε a, ← map_mul]
    exact hp

/-- Non-example. For the exchange of the factors of `ℤ × ℤ` the constant `(1, 2)` is not normal. -/
theorem not_isNormalElement_C : ¬ IsNormalElement (SkewPolynomialRing.C
    (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom (1, 2)) := by
  intro h
  obtain ⟨p, hp⟩ := (isNormalElement_iff.1 h).2 (SkewPolynomialRing.X _)
  have h1 := congrArg (SkewPolynomialRing.coeff · 1) hp
  have hX : SkewPolynomialRing.coeff
      (SkewPolynomialRing.X (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom) 1 = 1 :=
    SkewPolynomial.coeff_X_one
  simp only [SkewPolynomialRing.X_mul_C, SkewPolynomialRing.coeff_C_mul, hX] at h1
  have h2 : 1 * 1 = 2 * (SkewPolynomialRing.coeff p 1).2 := congrArg Prod.snd h1
  omega

/-- Value. In `ℤ[X] × ℤ` the elements `(2, 1)` and `(X, 0)` are a sequence in this order. -/
theorem isLeftRegularNormalizingSequence_two_X :
    IsLeftRegularNormalizingSequence [((2, 1) : Polynomial ℤ × ℤ), (Polynomial.X, 0)] := by
  have hn (z : Polynomial ℤ × ℤ) : IsNormalElement z :=
    isNormalElement_of_forall_commute fun a => Commute.all _ _
  refine ⟨fun i hi => (hn _).mk _, fun i hi => (isLeftRegular_mk_iff _ _).2 fun a ha => ?_⟩
  rw [mem_twoSidedIdeal_span_iff] at ha ⊢
  obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
  · simp only [List.take_zero, List.not_mem_nil, Set.ofPred_false, Ideal.span_empty,
      Ideal.mem_bot] at ha ⊢
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  · have hs : {x | x ∈ [((2, 1) : Polynomial ℤ × ℤ), (Polynomial.X, 0)].take 1} = {(2, 1)} := by
      simp
    rw [hs, Ideal.mem_span_singleton'] at ha ⊢
    obtain ⟨c, hc⟩ := ha
    refine ⟨(c.1.divX, a.2), Prod.ext ?_ (by simp)⟩
    ext n
    have h1 := congrArg (fun p => Polynomial.coeff (Prod.fst p) (n + 1)) hc
    simpa using h1

/-- Non-example. The element `(X, 0)` of `ℤ[X] × ℤ` has the annihilator `(0, 1)`, so that a sequence
cannot begin with it. -/
theorem not_isLeftRegularNormalizingSequence_X_two :
    ¬ IsLeftRegularNormalizingSequence [((Polynomial.X, 0) : Polynomial ℤ × ℤ), (2, 1)] := by
  intro h
  have h1 := mem_span_nil_iff.1 ((isLeftRegular_mk_iff _ _).1 (h.regular 0 (by simp)) (0, 1)
    (mem_span_nil_iff.2 (by simp)))
  exact absurd (congrArg Prod.snd h1) one_ne_zero

end Family

end Published3
