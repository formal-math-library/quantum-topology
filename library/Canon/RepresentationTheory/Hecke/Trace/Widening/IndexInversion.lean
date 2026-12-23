import Canon.RepresentationTheory.Hecke.Trace

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem.HeckeTraceWidening.IndexInversion

/-- The universal Coxeter matrix on `ℕ`: `m(i, i) = 1` and `m(i, j) = ∞` (entry `0`) for `i ≠ j`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial rings*,
§1, Notation 1.4, p. 2.

Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
def universalNat : CoxeterMatrix ℕ where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp
  off_diagonal := by
    intro i j h
    simp [h]

/-- The sign map of the universal Coxeter group on `ℕ` to `ℕ → ℤˣ`, `sᵢ ↦ -1` at `i`: it separates
the simple reflections.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial rings*,
§1, Notation 1.4, p. 2.

Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
def universalNatSigns : universalNat.Group →* (ℕ → ℤˣ) :=
  universalNat.toCoxeterSystem.lift ⟨fun i => Pi.mulSingle i (-1), by
    intro i i'
    by_cases h : i = i'
    · subst h
      ext j
      simp [universalNat, Pi.mulSingle_apply]
      split_ifs <;> simp
    · simp [universalNat, h]⟩

/-- The sign map sends `sᵢ` to `-1` at `i` and `1` elsewhere.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial rings*,
§1, Notation 1.4, p. 2.

Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
theorem universalNatSigns_simple (i : ℕ) :
    universalNatSigns (universalNat.toCoxeterSystem.simple i) = Pi.mulSingle i (-1) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- The coefficient law of `i`: the `δ_x`-coefficient of `i(h) δ_y` is the `δ_y`-coefficient of
`h δ_x`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial rings*,
§5, unnumbered (proof of Theorem 5.15), p. 18.

Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
theorem coeff_heckeIndexInversion {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (h : cs.heckeAlgebra) (x y : W) :
    ((cs.heckeIndexInversion h).unop : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
      (Finsupp.single y 1) x =
      (h : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single x 1) y := by
  exact Exists.choose_spec (p := fun g : cs.heckeAlgebra ↦ ∀ x y,
    (g : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single y 1) x =
      (h : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single x 1) y) _ x y

/-- `i(h_s) = h_s`: each `h_s` has a symmetric matrix in the basis `δ_w`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial rings*,
§5, unnumbered (proof of Theorem 5.15), p. 18.

Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
theorem heckeIndexInversion_heckeGenerator {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    (cs.heckeIndexInversion (cs.heckeGenerator i)).unop = cs.heckeGenerator i := by
  classical
  refine Subtype.ext <| Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| Finsupp.ext fun x ↦ ?_
  refine (coeff_heckeIndexInversion cs _ x w).trans ?_
  change cs.heckeOperator i (Finsupp.single x 1) w = cs.heckeOperator i (Finsupp.single w 1) x
  by_cases hxw : x = w
  · rw [hxw]
  · have hs : cs.simple i * x = w ↔ cs.simple i * w = x :=
      ⟨fun h ↦ by rw [← h, simple_mul_simple_cancel_left],
        fun h ↦ by rw [← h, simple_mul_simple_cancel_left]⟩
    simp only [heckeOperator, Finsupp.linearCombination_single, one_smul]
    split_ifs <;> simp [Finsupp.single_apply, hxw, Ne.symm hxw, hs]

/-- The universal Coxeter system on `ℕ`: an instance with infinitely many generators.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial rings*,
§1, Notation 1.4, p. 2.

Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
abbrev universalSystem : CoxeterSystem universalNat universalNat.Group :=
  universalNat.toCoxeterSystem

/-- Fact (1): `i` is defined on the Hecke algebra of the universal Coxeter system on `ℕ`, and
there `i(h₀ h₁) = h₁ h₀`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial rings*,
§5, unnumbered (proof of Theorem 5.15), p. 18.
Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
theorem heckeIndexInversion_universalSystem :
    (universalSystem.heckeIndexInversion
        (universalSystem.heckeGenerator 0 * universalSystem.heckeGenerator 1)).unop =
      universalSystem.heckeGenerator 1 * universalSystem.heckeGenerator 0 := by
  rw [map_mul, MulOpposite.unop_mul, heckeIndexInversion_heckeGenerator,
    heckeIndexInversion_heckeGenerator]

/-- Fact (2): at the same instance the standing assumption `|S| < ∞` of Soergel's Notation 1.4
fails: the set `S` of simple reflections of the universal Coxeter system on `ℕ` is infinite.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial rings*,
§1, Notation 1.4, p. 2.
Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
theorem not_finite_simpleReflections_universalSystem :
    ¬ (Set.range universalSystem.simple).Finite := by
  have hinj : Function.Injective universalSystem.simple := by
    intro i j hij
    change universalNat.toCoxeterSystem.simple i = universalNat.toCoxeterSystem.simple j at hij
    have h := congrFun (congrArg universalNatSigns hij) i
    rw [universalNatSigns_simple, universalNatSigns_simple, Pi.mulSingle_eq_same] at h
    by_contra hne
    rw [Pi.mulSingle_eq_of_ne hne] at h
    exact absurd h (by decide)
  exact Set.infinite_range_of_injective hinj

end CoxeterSystem.HeckeTraceWidening.IndexInversion
