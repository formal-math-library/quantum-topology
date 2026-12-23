import Canon.RepresentationTheory.Modular.DecompositionNumber
import Mathlib.Algebra.MonoidAlgebra.Grading

universe u v

namespace DecompositionNumberSanity

open CategoryTheory Limits ZeroObject

section Head

variable (R : Type*) [Ring R]

/-- The trivial grading of `R` over itself: everything in degree `()`. -/
noncomputable instance unitDecomposition :
    DirectSum.Decomposition (fun _ : Unit => (⊤ : Submodule R R)) :=
  DirectSum.IsInternal.chooseDecomposition _
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_def.2 fun i => by simp) (by simp))

/-- Every submodule is homogeneous for the trivial grading. -/
theorem isHomogeneous_unit (N : Submodule R R) :
    N.IsHomogeneous (fun _ : Unit => (⊤ : Submodule R R)) := by
  unfold Submodule.IsHomogeneous DirectSum.SetLike.IsHomogeneous
  intro i x hx
  rw [DirectSum.decompose_of_mem_same (fun _ : Unit => (⊤ : Submodule R R)) (i := i)
    (Submodule.mem_top : x ∈ (⊤ : Submodule R R))]
  exact hx

/-- Characterisation (rt-def-graded-simple-module-l-k): in the graded head of `ℤ/4` (trivial
grading) the class of `2` is zero: the head is `ℤ/4 ⧸ (2)`, not `ℤ/4`. -/
theorem gradedHead_zmod_four_two :
    (Submodule.Quotient.mk (2 : ZMod 4) :
      Module.gradedHead (ZMod 4) (fun _ : Unit => (⊤ : Submodule (ZMod 4) (ZMod 4)))) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  refine Submodule.mem_sInf.2 fun N ⟨_, hN, hmax⟩ => ?_
  by_contra h2
  have h2' : (2 : ZMod 4) ∈ N ⊔ Submodule.span (ZMod 4) {2} :=
    Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hlt : N < N ⊔ Submodule.span (ZMod 4) {2} :=
    lt_of_le_of_ne le_sup_left fun he => h2 (he ▸ h2')
  have htop := hmax _ (isHomogeneous_unit _ _) hlt
  have h1 : (1 : ZMod 4) ∈ N ⊔ Submodule.span (ZMod 4) {2} := htop ▸ Submodule.mem_top
  obtain ⟨n, hn, m, hm, hnm⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
  have hn' : n = 1 - c * 2 := by rw [← hnm, smul_eq_mul]; ring
  have hsq : ∀ c : ZMod 4, (1 - c * 2) * (1 - c * 2) = 1 := by decide
  exact hN (Ideal.eq_top_of_isUnit_mem N hn (hn' ▸ IsUnit.of_mul_eq_one _ (hsq c)))

/-- Non-instance (rt-def-graded-simple-module-l-k): the graded head of the simple module `ℤ/2`
is not zero: `1` survives, so the head is not the zero module. -/
theorem gradedHead_zmod_two_ne_zero :
    (Submodule.Quotient.mk (1 : ZMod 2) :
      Module.gradedHead (ZMod 2) (fun _ : Unit => (⊤ : Submodule (ZMod 2) (ZMod 2)))) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  have h1 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
  have hbot := Submodule.mem_sInf.1 h ⊥ ⟨isHomogeneous_unit _ _, bot_ne_top, fun N' _ hlt => by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlt.ne'
    exact Ideal.eq_top_of_isUnit_mem N' (h1 x hx0 ▸ hx) isUnit_one⟩
  exact one_ne_zero ((Submodule.mem_bot _).1 hbot)

/-- Characterisation (rt-def-graded-simple-module-l-k), graded versus ungraded: in `K[x]` graded
by degree (over itself) the class of `x` is zero in the graded head. Every maximal graded ideal is
the irrelevant ideal `(x)`, so the head is `K`. -/
theorem gradedHead_addMonoidAlgebra_single_one (K : Type*) [Field K] :
    (Submodule.Quotient.mk (AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra K ℕ) :
      Module.gradedHead (AddMonoidAlgebra K ℕ)
        (AddMonoidAlgebra.grade K : ℕ → Submodule K (AddMonoidAlgebra K ℕ))) = 0 := by
  set 𝒜 := (AddMonoidAlgebra.grade K : ℕ → Submodule K (AddMonoidAlgebra K ℕ))
  rw [Submodule.Quotient.mk_eq_zero]
  refine Submodule.mem_sInf.2 fun N ⟨hhom, hN, hmax⟩ => ?_
  have hle : N ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := fun f hf => by
    change (DirectSum.decompose 𝒜 f 0 : AddMonoidAlgebra K ℕ) = 0
    obtain ⟨c, hc⟩ := (AddMonoidAlgebra.mem_grade_iff' K 0 _).1 (DirectSum.decompose 𝒜 f 0).2
    have hmem : (DirectSum.decompose 𝒜 f 0 : AddMonoidAlgebra K ℕ) ∈ N := hhom 0 hf
    rw [← hc] at hmem ⊢
    by_contra h0
    have hc0 : c ≠ 0 := fun h => h0 (by simp [h])
    refine hN (Ideal.eq_top_of_isUnit_mem N hmem ⟨⟨_, AddMonoidAlgebra.single 0 c⁻¹, ?_, ?_⟩, rfl⟩)
    · simp [AddMonoidAlgebra.single_mul_single, hc0, AddMonoidAlgebra.one_def]
    · simp [AddMonoidAlgebra.single_mul_single, hc0, AddMonoidAlgebra.one_def]
  have hX : (AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra K ℕ) ∈
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    change (DirectSum.decompose 𝒜 _ 0 : AddMonoidAlgebra K ℕ) = 0
    rw [DirectSum.decompose_of_mem_ne 𝒜 (AddMonoidAlgebra.single_mem_grade 1 (1 : K))
      one_ne_zero]
  have h1 : (1 : AddMonoidAlgebra K ℕ) ∉ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    change (DirectSum.decompose 𝒜 (1 : AddMonoidAlgebra K ℕ) 0 : AddMonoidAlgebra K ℕ) ≠ 0
    rw [DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem]
    exact one_ne_zero
  by_contra hXN
  have hlt : N < (HomogeneousIdeal.irrelevant 𝒜).toIdeal :=
    lt_of_le_of_ne hle fun he => hXN (he ▸ hX)
  exact h1 ((hmax _ (HomogeneousIdeal.irrelevant 𝒜).isHomogeneous hlt).symm ▸ Submodule.mem_top)

/-- Non-instance (rt-def-graded-simple-module-l-k), the ungraded counterpart: `x` is not in the
Jacobson radical of `K[x]` (it lies outside the maximal ideal `(x - 1)`), so the ungraded head
`K[x] ⧸ rad K[x]` keeps the class of `x`, which the graded head kills. -/
theorem single_one_one_not_mem_jacobson (K : Type*) [Field K] :
    (AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra K ℕ) ∉
      Module.jacobson (AddMonoidAlgebra K ℕ) (AddMonoidAlgebra K ℕ) := by
  let φ : AddMonoidAlgebra K ℕ →ₐ[K] K := AddMonoidAlgebra.lift K K ℕ 1
  have hφ : Function.Surjective φ := fun c => ⟨AddMonoidAlgebra.single 0 c, by simp [φ]⟩
  have : (RingHom.ker (φ : AddMonoidAlgebra K ℕ →+* K)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hφ
  intro h
  have h' := Ring.jacobson_le_of_isMaximal (RingHom.ker (φ : AddMonoidAlgebra K ℕ →+* K)) h
  simp [φ] at h'

/-- Degenerate (rt-def-graded-simple-module-l-k): the graded head of the zero module is zero,
for any ring and any grading. -/
theorem gradedHead_subsingleton (A : Type*) {M Z σ : Type*} [Ring A] [AddCommGroup M]
    [Module A M] [DecidableEq Z] [SetLike σ M] [AddSubmonoidClass σ M] (ℳ : Z → σ)
    [DirectSum.Decomposition ℳ] [Subsingleton M] : Subsingleton (Module.gradedHead A ℳ) :=
  ⟨fun a b => Submodule.Quotient.induction_on _ a fun x => Submodule.Quotient.induction_on _ b
    fun y => congrArg _ (Subsingleton.elim x y)⟩

/-- Characterisation (rt-def-graded-simple-module-l-k): for the trivial grading of `R` over
itself, the degree-`()` piece of `gradedHeadGrading` is the whole head. -/
theorem gradedHeadGrading_unit :
    Module.gradedHeadGrading R (fun _ : Unit => (⊤ : Submodule R R)) () = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
  exact ⟨m, AddSubmonoid.subset_closure (Submodule.mem_top : m ∈ (⊤ : Submodule R R)), rfl⟩

end Head

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The quotient `B / A` is `B` when `A = ⊥`. -/
noncomputable def cokernelOfLEIso {X : C} (A B : Subobject X) (h : A ≤ B) (hA : A = ⊥) :
    cokernel (Subobject.ofLE A B h) ≅ (B : C) := by
  subst hA
  exact cokernelIsoOfEq (((isZero_zero C).of_iso Subobject.botCoeIsoZero).eq_of_src _ _) ≪≫
    cokernelZeroIsoTarget

/-- The subobject `⊤` of `X` is `X`. -/
noncomputable def topIso {X : C} (B : Subobject X) (hB : B = ⊤) : (B : C) ≅ X := by
  subst hB
  exact asIso (⊤ : Subobject X).arrow

/-- A step with simple quotient is strict. -/
theorem ne_of_simple {X : C} {A B : Subobject X} (h : A ≤ B)
    (hs : Simple (cokernel (Subobject.ofLE A B h))) : A ≠ B := by
  rintro rfl
  have : Epi (Subobject.ofLE A A h) := by rw [Subobject.ofLE_refl]; infer_instance
  exact @Simple.not_isZero _ _ _ _ hs (isZero_cokernel_of_epi _)

/-- The series `0 ⊂ X` of a simple object. -/
noncomputable def singleSeries (X : C) [Simple X] : JordanHolderSeries X where
  length := 1
  toFun := ![⊥, ⊤]
  step i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change ∃ h : (⊥ : Subobject X) ≤ ⊤, Simple (cokernel (Subobject.ofLE ⊥ ⊤ h))
    exact ⟨bot_le, Simple.of_iso (cokernelOfLEIso ⊥ ⊤ bot_le rfl ≪≫ topIso ⊤ rfl)⟩
  head_eq_bot := rfl
  last_eq_top := rfl

/-- Every Jordan–Hölder series of a simple object has length `1`. -/
theorem length_eq_one_of_simple {X : C} [Simple X] (s : JordanHolderSeries X) :
    s.length = 1 := by
  rcases s with ⟨⟨n, f, step⟩, hh, hl⟩
  change f 0 = ⊥ at hh
  change f (Fin.last n) = ⊤ at hl
  have hlt : ∀ i : Fin n, f i.castSucc < f i.succ := fun i => by
    obtain ⟨h, hs⟩ := step i
    exact lt_of_le_of_ne h (ne_of_simple h hs)
  change n = 1
  match n, f, hlt, hh, hl with
  | 0, f, _, hh, hl => exact absurd (hh.symm.trans hl) bot_ne_top
  | 1, _, _, _, _ => rfl
  | m + 2, f, hlt, hh, _ =>
    have h01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hlt ⟨0, by omega⟩
    have h12 : f ⟨1, by omega⟩ < f ⟨2, by omega⟩ := hlt ⟨1, by omega⟩
    have h1 : f ⟨1, by omega⟩ = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left (ne_of_gt (lt_of_eq_of_lt hh.symm h01))
    exact absurd (h1 ▸ h12) not_top_lt

/-- Every factor of a series of a simple object `X` is `X`. -/
theorem factor_iso_of_simple {X : C} [Simple X] (s : JordanHolderSeries X) (i : Fin s.length) :
    Nonempty (s.factor i ≅ X) := by
  have hl := length_eq_one_of_simple s
  have hc : i.castSucc = 0 := Fin.ext (by simp; omega)
  have hs : i.succ = Fin.last s.length := Fin.ext (by simp; omega)
  exact ⟨cokernelOfLEIso _ _ _ (hc ▸ s.head_eq_bot) ≪≫ topIso _ (hs ▸ s.last_eq_top)⟩

/-- Test (rt-def-decomposition-number): if `Δ(λ) = L(λ)` is simple (e.g. semisimple `Rep G_k`),
then `d(λ, λ) = 1`. -/
theorem decompositionNumber_self (S : C) [Simple S] :
    decompositionNumber (fun _ : Unit => S) (fun _ => S) () () = 1 := by
  have : Nonempty (JordanHolderSeries S) := ⟨singleSeries S⟩
  have h : ∀ s : JordanHolderSeries S, s.multiplicity S = 1 := fun s => by
    rw [JordanHolderSeries.multiplicity,
      Nat.card_congr (Equiv.subtypeUnivEquiv (factor_iso_of_simple s)), Nat.card_eq_fintype_card,
      Fintype.card_fin, length_eq_one_of_simple s]
  simp [decompositionNumber, compositionMultiplicity, h]

/-- Degenerate (rt-def-decomposition-number): with `Δ(false) = 0`, `Δ(true) = L(true) = S`,
`d(false, true) = [0 : S] = 0`: the standard object of the FIRST index is decomposed. -/
theorem decompositionNumber_zero_standard (S : C) [Simple S] :
    decompositionNumber (fun b : Bool => if b then S else 0) (fun _ => S) false true = 0 := by
  show compositionMultiplicity (0 : C) S = 0
  have := Subobject.subsingleton_of_isZero (isZero_zero C)
  let s : JordanHolderSeries (0 : C) := ⟨RelSeries.singleton _ ⊥, rfl, Subsingleton.elim _ _⟩
  have hm : s.multiplicity S = 0 := Nat.card_eq_zero.2 (Or.inl ⟨fun i => Fin.elim0 i.1⟩)
  exact nonpos_iff_eq_zero.mp (iInf_le_of_le s (by simp [hm]))

/-- The class of a simple object `S` in `Gr(C)` is the basis element `[S]`. -/
theorem simpleClass_eq (S : C) [Simple S] :
    SimpleGrothendieckGroup.of S = Finsupp.single ⟨Quotient.mk _ S, S, ‹_›, rfl⟩ 1 := by
  have hn : Nonempty (JordanHolderSeries S) := ⟨singleSeries S⟩
  rw [SimpleGrothendieckGroup.of, dif_pos hn, JordanHolderSeries.grothendieckClass]
  have h : ∀ i : Fin hn.some.length,
      (Finsupp.single ⟨Quotient.mk _ (hn.some.factor i), hn.some.factor i,
        Exists.snd (hn.some.step i), rfl⟩ 1 : SimpleGrothendieckGroup C) =
      Finsupp.single ⟨Quotient.mk _ S, S, ‹_›, rfl⟩ 1 := fun i => by
    congr 2
    exact Quotient.sound (factor_iso_of_simple hn.some i)
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    length_eq_one_of_simple, one_smul]

/-- The class of the zero object in `Gr(C)` is `0`. -/
theorem zeroClass_eq : SimpleGrothendieckGroup.of (0 : C) = 0 := by
  have := Subobject.subsingleton_of_isZero (isZero_zero C)
  have hn : Nonempty (JordanHolderSeries (0 : C)) :=
    ⟨⟨RelSeries.singleton _ ⊥, rfl, Subsingleton.elim _ _⟩⟩
  rw [SimpleGrothendieckGroup.of, dif_pos hn, JordanHolderSeries.grothendieckClass]
  have hl : hn.some.length = 0 := by
    by_contra h
    obtain ⟨_, hs⟩ := hn.some.step ⟨0, by omega⟩
    exact ne_of_simple _ hs (Subsingleton.elim _ _)
  have : IsEmpty (Fin hn.some.length) := by rw [hl]; infer_instance
  exact Finset.sum_of_isEmpty _

/-- Test (rt-not-inverse-composition-factor-multiplicity-matrix): for `M = L = S` simple
(one index) the inverse matrix is `a = 1`, with sign `+1`. -/
theorem inverseMultiplicityMatrix_simple (S : C) [Simple S] :
    inverseMultiplicityMatrix (fun _ : Unit => S) (fun _ => S) () = Finsupp.single () 1 := by
  have key : ∀ a : Unit → Unit →₀ ℤ, (∀ ν, SimpleGrothendieckGroup.of ((fun _ : Unit => S) ν) =
      (a ν).sum fun μ n => n • SimpleGrothendieckGroup.of ((fun _ : Unit => S) μ)) ↔
      a = fun _ => Finsupp.single () 1 := by
    intro a
    constructor
    · intro h
      funext ν
      refine Finsupp.ext fun μ => ?_
      have h1 := congrArg (fun f => f ⟨Quotient.mk _ S, S, ‹_›, rfl⟩) (h ν)
      simp [simpleClass_eq, Finsupp.sum_fintype] at h1
      cases μ; cases ν; simpa using h1.symm
    · rintro rfl ν
      simp [simpleClass_eq, Finsupp.sum_fintype]
  have hex : ∃! a : Unit → Unit →₀ ℤ, ∀ ν, SimpleGrothendieckGroup.of ((fun _ : Unit => S) ν) =
      (a ν).sum fun μ n => n • SimpleGrothendieckGroup.of ((fun _ : Unit => S) μ) :=
    ⟨_, (key _).2 rfl, fun a ha => (key a).1 ha⟩
  rw [inverseMultiplicityMatrix, dif_pos hex]
  exact congrFun ((key _).1 (Classical.choose_spec hex).1) ()

/-- Degenerate (rt-not-inverse-composition-factor-multiplicity-matrix): if `M = 0` and `L = S`
is simple, no `a` satisfies `[S] = a [0]`, so `a` is `0` by convention. -/
theorem inverseMultiplicityMatrix_zero_standard (S : C) [Simple S] :
    inverseMultiplicityMatrix (fun _ : Unit => (0 : C)) (fun _ => S) = 0 := by
  rw [inverseMultiplicityMatrix, dif_neg]
  rintro ⟨a, ha, -⟩
  have h1 := congrArg (fun f => f ⟨Quotient.mk _ S, S, ‹_›, rfl⟩) (ha ())
  simp [simpleClass_eq, zeroClass_eq, Finsupp.sum] at h1

/-- Characterisation (rt-def-grothendieck-group-isomorphism-o-w): `α([Δ(x)]) = x`, with sign `+`. -/
theorem standardClassEquiv_apply_of {W : Type*} (Δ : W → C)
    (h : Function.Bijective (standardClassMap Δ)) (x : W) :
    standardClassEquiv Δ h (SimpleGrothendieckGroup.of (Δ x)) = Finsupp.single x 1 := by
  rw [standardClassEquiv, AddEquiv.symm_apply_eq]
  simp [standardClassMap]

/-- Non-instance (rt-def-grothendieck-group-isomorphism-o-w): if a standard object is zero,
`x ↦ [Δ(x)]` is not injective, so no `α` exists: `Δ(x)` must be nonzero. -/
theorem standardClassMap_not_bijective_of_zero :
    ¬Function.Bijective (standardClassMap (fun _ : Unit => (0 : C))) := fun h => by
  have := h.1 (show standardClassMap (fun _ : Unit => (0 : C)) (Finsupp.single () 1) =
    standardClassMap (fun _ : Unit => (0 : C)) 0 by simp [standardClassMap, zeroClass_eq])
  exact (Finsupp.single_ne_zero.2 one_ne_zero) this

variable {X W : Type*} [Add X] [SMul W X] (IsSimpleOf : X → ObjectProperty C)
  (le : X → X → Prop) (linked : Set X) (st ρ : X)

/-- Characterisation (rt-con-subquotient-around-steinberg-weight): a simple `L(λ)` with
`λ ≤ st + ρ`, linked to `st + ρ`, lies in `A`. -/
theorem simple_mem_steinbergSerreClass {ν : X} {M : C} (hM : IsSimpleOf ν M)
    (hle : le ν (st + ρ)) (hl : ν ∈ linked) :
    ObjectProperty.steinbergSerreClass IsSimpleOf le linked st ρ M :=
  fun _ _ hQ => hQ M ⟨ν, hM, hle, hl⟩

/-- Characterisation (rt-con-subquotient-around-steinberg-weight): a simple `L(λ)` of `A` with
`λ ∉ st + Wρ` lies in `𝒩`, so it becomes zero in `A/𝒩`. -/
theorem simple_mem_steinbergNegligibleClass {ν : X} {M : C} (hM : IsSimpleOf ν M)
    (hle : le ν (st + ρ)) (hl : ν ∈ linked) (hν : ∀ x : W, ν ≠ st + x • ρ) :
    ObjectProperty.steinbergNegligibleClass (W := W) IsSimpleOf le linked st ρ M :=
  fun _ _ hQ => hQ M ⟨ν, hM, hle, hl, hν⟩

/-- Characterisation (rt-con-subquotient-around-steinberg-weight): `𝒩 ⊆ A`. -/
theorem steinbergNegligibleClass_le :
    ObjectProperty.steinbergNegligibleClass (W := W) IsSimpleOf le linked st ρ ≤
      ObjectProperty.steinbergSerreClass IsSimpleOf le linked st ρ :=
  fun _ hM => hM _ (inferInstanceAs (ObjectProperty.serreClosure
      fun M => ∃ ν, IsSimpleOf ν M ∧ le ν (st + ρ) ∧ ν ∈ linked).IsSerreClass)
    fun _ ⟨_, h1, h2, h3, _⟩ => simple_mem_steinbergSerreClass IsSimpleOf le linked st ρ h1 h2 h3

/-- Degenerate (rt-con-subquotient-around-steinberg-weight): with no labelled simple objects,
`𝒩 = A` (both are the Serre closure of nothing). -/
theorem steinbergNegligibleClass_eq_of_no_simples :
    ObjectProperty.steinbergNegligibleClass (W := W) (C := C) (fun _ _ => False) le linked st ρ =
      ObjectProperty.steinbergSerreClass (C := C) (fun _ _ => False) le linked st ρ := by
  simp [ObjectProperty.steinbergNegligibleClass, ObjectProperty.steinbergSerreClass]

end Abelian

section QSchur

variable (k : Type u) [CommRing k] (N r : ℕ)

/-- Test (rt-def-q-schur-algebra): the Hecke quadratic relation `T² = (q - 1) T + q`, i.e.
`(T - q)(T + 1) = 0`. -/
theorem qPlaceOp_sq (q : k) (a b : Fin r) :
    SchurAlgebra.qPlaceOp k N r q a b * SchurAlgebra.qPlaceOp k N r q a b =
      (q - 1) • SchurAlgebra.qPlaceOp k N r q a b + q • (1 : Module.End k _) := by
  refine LinearMap.ext fun f => funext fun i => ?_
  have hj : (i ∘ Equiv.swap a b) ∘ Equiv.swap a b = i := by
    funext x; simp [Equiv.swap_apply_self]
  simp only [SchurAlgebra.qPlaceOp, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, hj]
  rcases lt_trichotomy (i a) (i b) with h | h | h
  · simp only [h.ne, h.ne', not_lt.2 h.le, h, if_true, if_false]; ring
  · simp only [h, if_true]; ring
  · simp only [h.ne, h.ne', not_lt.2 h.le, h, if_true, if_false]; ring

/-- Agreement (rt-def-q-schur-algebra): at `q = 1`, `T` is the place permutation `(a b)`, so
`S_1(N,r)` is cut out by the same operators as the Schur algebra `S(N,r)`. -/
theorem qPlaceOp_one (a b : Fin r) :
    SchurAlgebra.qPlaceOp k N r 1 a b = SchurAlgebra.permOp k N r (Equiv.swap a b) := by
  refine LinearMap.ext fun f => funext fun i => ?_
  by_cases h : i a = i b
  · have hi : i ∘ Equiv.swap a b = i := by
      funext x
      by_cases hxa : x = a
      · subst hxa; simp [h]
      · by_cases hxb : x = b
        · subst hxb; simp [h]
        · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]
    simp [SchurAlgebra.qPlaceOp, SchurAlgebra.permOp, h, hi]
  · simp [SchurAlgebra.qPlaceOp, SchurAlgebra.permOp, h]

/-- Agreement (rt-def-q-schur-algebra): the Schur algebra `S(N,r)` (the centraliser of all place
permutations) lies in `S_1(N,r)`. -/
theorem schurAlgebra_le_qSchurAlgebra_one (φ : Module.End k ((Fin r → Fin N) → k))
    (hφ : φ ∈ Subalgebra.centralizer k (Set.range (SchurAlgebra.permOp k N r))) :
    ∃ ψ : QSchurAlgebra k N r 1, (ψ : Module.End k _) = φ := by
  refine ⟨⟨φ, ?_⟩, rfl⟩
  rw [Subalgebra.mem_centralizer_iff] at hφ ⊢
  rintro _ ⟨t, rfl⟩
  dsimp only
  rw [qPlaceOp_one]
  exact hφ _ ⟨_, rfl⟩

end QSchur

section Lusztig

variable {B W X : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (dot : W → X → X) (base Xp dominant : Set X) (w₀ : W) (ch χ : X → X →₀ ℤ)

/-- Degenerate (rt-def-lusztig-s-conjecture-holds-k): the conjecture only constrains weights in
`X_p`; with `X_p = ∅` it holds for every character family. -/
theorem lusztigConjectureHolds_of_empty :
    cs.LusztigConjectureHolds dot base ∅ dominant w₀ ch χ :=
  fun _ _ _ h => h.elim

/-- Characterisation (rt-def-lusztig-s-conjecture-holds-k): the sum runs over the dominant `y·λ₀`
only; with no dominant weights the conjecture says `ch L(w·λ₀) = 0` on `X_p`. -/
theorem lusztigConjectureHolds_no_dominant_iff :
    cs.LusztigConjectureHolds dot base Xp ∅ w₀ ch χ ↔
      ∀ ν₀ ∈ base, ∀ w : W, dot w ν₀ ∈ Xp → ch (dot w ν₀) = 0 := by
  simp [CoxeterSystem.LusztigConjectureHolds]

/-- Test (rt-def-lusztig-s-conjecture-holds-k), rank one: type `A₁`, `W = {1, s}`, `w₀ = s`,
one base weight `ν₀` with `X_p = {s·ν₀}` and every weight dominant. The conjecture says exactly
`ch L(s·ν₀) = χ(s·ν₀)`. The `y = 1` term has `P_{s,1} = 0`, and the `y = s` term has
`P_{1,1} = 1` with sign `(-1)^{1+1} = +1`. This pins the sign, the KL indices
`(w₀y, w₀w)` and `w₀`. -/
theorem lusztigConjectureHolds_A1_iff {X : Type*} (dot : (CoxeterMatrix.A 1).Group → X → X)
    (ν₀ : X) (ch χ : X → X →₀ ℤ)
    (h : dot 1 ν₀ ≠ dot ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) ν₀) :
    (CoxeterMatrix.A 1).toCoxeterSystem.LusztigConjectureHolds dot {ν₀}
        {dot ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) ν₀} Set.univ
        ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) ch χ ↔
      ch (dot ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) ν₀) =
        χ (dot ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) ν₀) := by
  classical
  set cs := (CoxeterMatrix.A 1).toCoxeterSystem
  set s := cs.simple 0
  have hW : ∀ w : (CoxeterMatrix.A 1).Group, w = 1 ∨ w = s := fun w =>
    cs.simple_induction (p := fun w => w = 1 ∨ w = s) w
      (fun i => Or.inr (by rw [Subsingleton.elim i 0])) (Or.inl rfl) fun w w' hw hw' => by
        rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;>
          simp [s, cs.simple_mul_simple_self]
  have hs1 : (1 : (CoxeterMatrix.A 1).Group) ≠ s := fun he => by
    have h2 : cs.length s = 1 := cs.length_simple 0
    rw [← he, cs.length_one] at h2
    exact zero_ne_one h2
  have hsum : (∑ᶠ (y : (CoxeterMatrix.A 1).Group) (_ : dot y ν₀ ∈ Set.univ),
      ((-1) ^ (cs.length s + cs.length y) *
        (cs.klPolynomialClassical (s * y) (s * s)).eval 1) • χ (dot y ν₀)) = χ (dot s ν₀) := by
    simp only [Set.mem_univ, finsum_true]
    rw [finsum_eq_sum_of_support_subset (s := insert 1 ({s} : Finset (CoxeterMatrix.A 1).Group))
      _ fun y _ => by rcases hW y with rfl | rfl <;> simp, Finset.sum_pair hs1]
    simp [CoxeterSystem.klPolynomialClassical, CoxeterSystem.klPolynomial,
      CoxeterSystem.klPolynomialAux, cs.simple_mul_simple_self, cs.length_simple, hs1.symm, s]
  constructor
  · intro hL
    rw [hL ν₀ rfl s rfl, hsum]
  · rintro hch _ rfl w hw
    rcases hW w with rfl | rfl
    · exact absurd hw h
    · rw [hsum, hch]

end Lusztig

end DecompositionNumberSanity
