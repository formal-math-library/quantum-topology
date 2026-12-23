import Canon.RepresentationTheory.Hecke.Ocneanu

noncomputable section

namespace CoxeterSystem.NormalizedBasisWidening

open LaurentPolynomial

section General

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Along a reduced word, `h_{s₁} ⋯ h_{s_k} δ_e = δ_{s₁ ⋯ s_k}` in the regular module.

See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, §1, Definition 1.12, p. 4.
Catalogue: rt-not-normalized-basis-element-t-x. -/
theorem prod_heckeGenerator_apply_single_one {ω : List B} (hω : cs.IsReduced ω) :
    ((ω.map cs.heckeGenerator).prod : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
      (Finsupp.single 1 1) = Finsupp.single (cs.wordProd ω) 1 := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    have hnd : ¬cs.IsLeftDescent (cs.wordProd ω) i := by
      have h1 := hω.eq
      rw [wordProd_cons, List.length_cons, ← hω'.eq] at h1
      exact cs.not_isLeftDescent_iff.mpr h1
    rw [List.map_cons, List.prod_cons, Subalgebra.coe_mul, Module.End.mul_apply, ih hω']
    simp [heckeGenerator, heckeOperator, hnd, wordProd_cons]

/-- `T̃_x δ_e = δ_x` in the regular module `A[W]`.

See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, §1, Definition 1.12, p. 4.
Catalogue: rt-not-normalized-basis-element-t-x. -/
theorem normalizedStandardBasis_apply_single_one (x : W) :
    (cs.normalizedStandardBasis x : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single x 1 := by
  obtain ⟨hred, hprod⟩ := (cs.exists_isReduced x).choose_spec
  rw [normalizedStandardBasis, prod_heckeGenerator_apply_single_one cs hred, ← hprod]

/-- `T̃_s = h_s`: the normalised basis element of a simple reflection is the generator.

See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, §1, Definition 1.12, p. 4.
Catalogue: rt-not-normalized-basis-element-t-x. -/
theorem normalizedStandardBasis_simple (i : B) :
    cs.normalizedStandardBasis (cs.simple i) = cs.heckeGenerator i := by
  obtain ⟨hred, hprod⟩ := (cs.exists_isReduced (cs.simple i)).choose_spec
  have hlen : (cs.exists_isReduced (cs.simple i)).choose.length = 1 := by
    rw [← hred.eq, ← hprod, length_simple]
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hlen
  have hs : cs.simple j = cs.simple i := by rw [hprod, hj, wordProd_cons, wordProd_nil, mul_one]
  rw [normalizedStandardBasis, hj, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  refine Subtype.ext ?_
  change cs.heckeOperator j = cs.heckeOperator i
  unfold heckeOperator IsLeftDescent
  rw [hs]

end General

/-- The printed case back: at Mathlib's `CoxeterMatrix.A 3` (the symmetric group `S_4`) the set of
simple reflections is finite, as Soergel assumes, and `T̃_{s_0} = h_{s_0}` there.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, §1, Notation 1.4 and Definition 1.12, p. 4.
Catalogue: rt-not-normalized-basis-element-t-x. -/
theorem typeA_normalizedStandardBasis_of_finite_simple :
    (Set.range (CoxeterMatrix.A 3).toCoxeterSystem.simple).Finite ∧
      (CoxeterMatrix.A 3).toCoxeterSystem.normalizedStandardBasis
          ((CoxeterMatrix.A 3).toCoxeterSystem.simple 0) =
        (CoxeterMatrix.A 3).toCoxeterSystem.heckeGenerator 0 :=
  ⟨Set.finite_range _, normalizedStandardBasis_simple _ 0⟩

end CoxeterSystem.NormalizedBasisWidening
