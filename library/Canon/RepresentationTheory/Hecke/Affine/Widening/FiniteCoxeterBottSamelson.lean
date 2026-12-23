import Canon.RepresentationTheory.Hecke.Affine

noncomputable section

namespace CoxeterSystem.BottSamelsonWidening

open LaurentPolynomial

open scoped Classical

section General

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `s` is a left descent of `s`.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem isLeftDescent_simple (i : B) : cs.IsLeftDescent (cs.simple i) i :=
  cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr <| by
    rw [cs.simple_mul_simple_self]; exact cs.not_isLeftDescent_one i

/-- A simple reflection is not `1`.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

/-- `h_s (a δ_e) = a δ_s`.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem heckeOperator_single_one (i : B) (a : ℤ[T;T⁻¹]) :
    cs.heckeOperator i (Finsupp.single 1 a) = Finsupp.single (cs.simple i) a := by
  simp [heckeOperator, cs.not_isLeftDescent_one i, Finsupp.smul_single]

/-- `h_s (a δ_s) = a δ_e + a (v⁻¹ − v) δ_s`.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem heckeOperator_single_simple (i : B) (a : ℤ[T;T⁻¹]) :
    cs.heckeOperator i (Finsupp.single (cs.simple i) a) =
      Finsupp.single 1 a + Finsupp.single (cs.simple i) (a * (T (-1) - T 1)) := by
  simp only [heckeOperator, Finsupp.linearCombination_single, isLeftDescent_simple cs i,
    ↓reduceIte, cs.simple_mul_simple_self]
  ext w
  simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> ring_nf

/-- `b_s δ_e = δ_s + v δ_e` and `b_s δ_s = δ_e + v⁻¹ δ_s`, as one formula on `a δ_e + c δ_s`.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem klGenerator_apply (i : B) (a c : ℤ[T;T⁻¹]) :
    (cs.klGenerator i : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
        (Finsupp.single 1 a + Finsupp.single (cs.simple i) c) =
      Finsupp.single 1 (T 1 * a + c) + Finsupp.single (cs.simple i) (a + c * T (-1)) := by
  have hs := simple_ne_one cs i
  simp only [klGenerator, Subalgebra.coe_add, Subalgebra.coe_algebraMap, LinearMap.add_apply,
    Module.algebraMap_end_apply, map_add, heckeGenerator, heckeOperator_single_one,
    heckeOperator_single_simple, Finsupp.smul_single, smul_eq_mul]
  ext w
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : (1 : W) = w <;> by_cases h2 : cs.simple i = w
  · exact absurd (h1.trans h2.symm) hs.symm
  all_goals simp only [h1, h2, if_true, if_false]; ring_nf

/-- `b_s b_s δ_e = (v² + 1) δ_e + (v + v⁻¹) δ_s`.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem klMonomial_pair_apply (i : B) :
    (cs.klMonomial [i, i] : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single 1 (T 2 + 1) + Finsupp.single (cs.simple i) (T 1 + T (-1)) := by
  have e : (Finsupp.single 1 1 : W →₀ ℤ[T;T⁻¹]) =
      Finsupp.single 1 1 + Finsupp.single (cs.simple i) 0 := by simp
  simp only [klMonomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Subalgebra.coe_mul, Module.End.mul_apply]
  rw [e, klGenerator_apply, klGenerator_apply]
  congr 2
  · simp only [mul_one, add_zero, zero_mul, ← T_add]; norm_num
  · simp only [mul_one, add_zero, zero_mul, one_mul]

/-- The coefficients of the Bott–Samelson element `b_s b_s` at `h_e` and at `h_s` are `v² + 1` and
`v + v⁻¹`, for every Coxeter system.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem standardCoeff_klMonomial_pair (i : B) :
    cs.standardCoeff (cs.klMonomial [i, i]) 1 = T 2 + 1 ∧
      cs.standardCoeff (cs.klMonomial [i, i]) (cs.simple i) = T 1 + T (-1) := by
  refine ⟨?_, ?_⟩ <;> rw [standardCoeff, klMonomial_pair_apply]
  · simp [simple_ne_one cs i]
  · simp [(simple_ne_one cs i).symm]

end General

/-- In a Coxeter system of type `A₁` every element is `1` or the simple reflection.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem eq_one_or_eq_simple {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 1) W)
    (w : W) : w = 1 ∨ w = cs.simple 0 := by
  obtain ⟨l, rfl⟩ := cs.wordProd_surjective w
  induction l with
  | nil => exact Or.inl cs.wordProd_nil
  | cons i l ih =>
    rw [cs.wordProd_cons, Subsingleton.elim i 0]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (mul_one _)
    · exact Or.inl (cs.simple_mul_simple_self 0)

/-- A group carrying a Coxeter system of type `A₁` is finite.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem finite_of_coxeterSystem_A1 {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A 1) W) : Finite W :=
  Finite.of_surjective (fun b : Bool ↦ bif b then cs.simple 0 else 1) fun w ↦ by
    rcases eq_one_or_eq_simple cs w with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩

/-- The translation by `m β` lies in `W_a`: it is the product of the affine reflections for `β`
at levels `m` and `0`.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem constVAdd_mem_affineWeylGroup {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (i : ι) (m : ℤ) :
    AffineEquiv.constVAdd R M (m • P.root i) ∈ P.affineWeylGroup := by
  have e : P.affineReflection i m * P.affineReflection i 0 =
      AffineEquiv.constVAdd R M (m • P.root i) := by
    ext x
    simp [RootPairing.reflection_same, vadd_eq_add]
  rw [← e]
  exact mul_mem (Subgroup.subset_closure ⟨(i, m), rfl⟩) (Subgroup.subset_closure ⟨(i, 0), rfl⟩)

/-- Over an ordered field the affine Weyl group of a root pairing with a root is infinite: it
contains the translations by `m β`, `m ∈ ℤ`.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem infinite_affineWeylGroup {ι R M N : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [Nonempty ι] : Infinite P.affineWeylGroup := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine Infinite.of_injective (fun m : ℤ ↦
    (⟨_, constVAdd_mem_affineWeylGroup P i m⟩ : P.affineWeylGroup)) fun m n h ↦ ?_
  have h0 := congrArg (fun w : P.affineWeylGroup ↦ (w : M ≃ᵃ[R] M) 0) h
  simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, add_zero] at h0
  rw [← sub_eq_zero, ← sub_smul, ← Int.cast_smul_eq_zsmul R, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact sub_eq_zero.mp (Int.cast_eq_zero.mp h0)
  · exact absurd h0 (P.ne_zero i)

/-- Mathlib's Coxeter system of type `A₁` on its Coxeter group `⟨s | s² = 1⟩`.

See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
abbrev csA1 : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

/-- Fact (1): in type `A₁` the Bott–Samelson element of the sequence `(s, s)` is
`b_s b_s = (v² + 1) h_e + (v + v⁻¹) h_s`: its coefficients at `h_e` and at `h_s`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem standardCoeff_klMonomial_A1 :
    csA1.standardCoeff (csA1.klMonomial [0, 0]) 1 = T 2 + 1 ∧
      csA1.standardCoeff (csA1.klMonomial [0, 0]) (csA1.simple 0) = T 1 + T (-1) :=
  standardCoeff_klMonomial_pair csA1 0

/-- The Coxeter group of type `A₁` is finite.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem finite_group_A1 : Finite (CoxeterMatrix.A 1).Group :=
  finite_of_coxeterSystem_A1 csA1

/-- Fact (2): the source's assumption fails for type `A₁`: no root pairing with a root over an
ordered field carries a Coxeter system of type `A₁` on its affine Weyl group, so the simple
reflection of `A₁` is no element of an `Ŝ`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem isEmpty_coxeterSystem_affineWeylGroup {ι R M N : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [Nonempty ι] :
    IsEmpty (CoxeterSystem (CoxeterMatrix.A 1) P.affineWeylGroup) :=
  ⟨fun cs ↦ by
    have := infinite_affineWeylGroup P
    have := finite_of_coxeterSystem_A1 cs
    exact not_finite P.affineWeylGroup⟩

/-- The widening of `CoxeterSystem.klMonomial`, in one statement: it is evaluated in type `A₁`,
whose Coxeter group is finite and is, for no root pairing with a root over an ordered field, its
affine Weyl group with an affine set of simple reflections (shown here over `ℚ`, for types in
`Type`).
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §5.3, unnumbered (p. 18).
Catalogue: rt-con-bott-samelson-element-h-affine-hecke-algebra. -/
theorem widening :
    (csA1.standardCoeff (csA1.klMonomial [0, 0]) 1 = T 2 + 1 ∧
      csA1.standardCoeff (csA1.klMonomial [0, 0]) (csA1.simple 0) = T 1 + T (-1)) ∧
      Finite (CoxeterMatrix.A 1).Group ∧
      ∀ {ι M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
        (P : RootPairing ι ℚ M N) [Nonempty ι],
        IsEmpty (CoxeterSystem (CoxeterMatrix.A 1) P.affineWeylGroup) :=
  ⟨standardCoeff_klMonomial_A1, finite_group_A1, fun P ↦ isEmpty_coxeterSystem_affineWeylGroup P⟩

end CoxeterSystem.BottSamelsonWidening
