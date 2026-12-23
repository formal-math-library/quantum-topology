/-
Tests for the cup product of two logarithm increments.
-/
import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.TorusCup
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Published2.LogarithmChange.Sanity
import Canon.Published2.LogarithmCup

/-!
# Tests for the cup product of two logarithm increments

* The value on a simplex, from any logarithms of the two functions on the simplex.
* The value on the boundary of a 3-chain is zero.
* The torus with its two functions of absolute value one: the fundamental cycle gives `(2πi)²`, and
  `-(2πi)²` with the two functions exchanged.
-/

namespace Published2.LogarithmCup.Sanity

open CategoryTheory Simplicial Opposite AlgebraicTopology LogarithmChangeSanity
open scoped Real

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Value. The increment of `f` on a singular simplex is the change of the logarithm along it. -/
theorem increment_apply (f : C(X, {z : ℂ // z ≠ 0})) (s : C(stdSimplex ℝ (Fin 2), X)) :
    increment f ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌)).symm s) =
      LogarithmChange.alongChain f (simplexChain s) := by
  rw [simplexChain_eq_singularSimplexChain]
  rfl

/-- Value. On a singular 2-simplex `s` let `L` and `M` be continuous logarithms of `f` and `g`. The
value is the change of `L` from the vertex `0` to the vertex `1` times the change of `M` from the
vertex `1` to the vertex `2`. -/
theorem alongChain_simplex (f g : C(X, {z : ℂ // z ≠ 0})) (s : C(stdSimplex ℝ (Fin 3), X))
    (L M : C(stdSimplex ℝ (Fin 3), ℂ)) (hL : ∀ x, Complex.exp (L x) = f (s x))
    (hM : ∀ x, Complex.exp (M x) = g (s x)) :
    alongChain f g (simplexChain s) =
      (L (stdSimplex.vertex 1) - L (stdSimplex.vertex 0)) *
        (M (stdSimplex.vertex 2) - M (stdSimplex.vertex 1)) := by
  have hv (i : Fin 3) (j : Fin 2) : stdFace i (stdSimplex.vertex j) =
      (stdSimplex.vertex (i.succAbove j) : stdSimplex ℝ (Fin 3)) := stdSimplex.map_vertex _ _
  have hf := LogarithmChangeSanity.alongChain_simplex f (s.comp (stdFace 2)) (L.comp (stdFace 2))
    fun x => hL _
  have hg := LogarithmChangeSanity.alongChain_simplex g (s.comp (stdFace 0)) (M.comp (stdFace 0))
    fun x => hM _
  rw [← increment_apply] at hf hg
  rw [alongChain, singularChainEval_simplexChain]
  refine (TorusCup.cochainCup_one_one_apply _ _ _ _).trans ?_
  refine (congrArg₂ (fun x y : ℂ => x * y) hf hg).trans ?_
  simp only [ContinuousMap.comp_apply, hv]
  rfl

/-- Value. The case of the identity of the standard simplex. -/
theorem alongChain_id (f g : C(stdSimplex ℝ (Fin 3), {z : ℂ // z ≠ 0}))
    (L M : C(stdSimplex ℝ (Fin 3), ℂ)) (hL : ∀ x, Complex.exp (L x) = f x)
    (hM : ∀ x, Complex.exp (M x) = g x) :
    alongChain f g (simplexChain (.id _)) =
      (L (stdSimplex.vertex 1) - L (stdSimplex.vertex 0)) *
        (M (stdSimplex.vertex 2) - M (stdSimplex.vertex 1)) :=
  alongChain_simplex f g (.id _) L M hL hM

/-- The cocycles with complex values do not depend on the ring of scalars. -/
theorem mem_cocycles_int_iff {n : ℕ} (φ : singularCochain X ℂ n) :
    φ ∈ singularCocyclesB ℤ X ℂ n ↔ φ ∈ singularCocyclesB ℂ X ℂ n := by
  rw [mem_singularCocycles, mem_singularCocycles, funext_iff, funext_iff]
  exact forall_congr' fun σ => by rw [singularCoboundary_apply, singularCoboundary_apply]

/-- The increment of a function is a cocycle. -/
theorem increment_mem (f : C(X, {z : ℂ // z ≠ 0})) : increment f ∈ singularCocyclesB ℂ X ℂ 1 := by
  have h : singularChainEval ℤ 1 (increment f) = LogarithmChange.alongChain f := chain_ext fun s =>
    (singularChainEval_simplexChain _ s).trans (increment_apply f s)
  rw [← mem_cocycles_int_iff, mem_singularCocycles]
  refine (singularChainEval_bijective ℤ 2).1 (LinearMap.ext fun c => ?_)
  rw [← singularChainEval_d, map_zero, LinearMap.zero_apply, h,
    LogarithmChangeSanity.alongChain_boundary]

/-- Link. On the class of a cycle the value is that of the cup product of the classes of the two
increments. -/
theorem kronecker_cupProduct_eq_alongChain (f g : C(X, {z : ℂ // z ≠ 0}))
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 2) :
    singularCohomologyB.kronecker ℤ X ℂ 2
        (cupProductB (p := 1) (q := 1) (LinearMap.mul ℤ ℂ)
          (Submodule.Quotient.mk ⟨increment f, (mem_cocycles_int_iff _).2 (increment_mem f)⟩)
          (Submodule.Quotient.mk ⟨increment g, (mem_cocycles_int_iff _).2 (increment_mem g)⟩))
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 2).hom z) =
      alongChain f g (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 2).hom z) :=
  singularCohomologyB.kronecker_mk_homologyπ ℤ _ z

/-- Property. The value on the boundary of a 3-chain is zero. -/
theorem alongChain_boundary (f g : C(X, {z : ℂ // z ≠ 0}))
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 3) :
    alongChain f g (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 3 2).hom c) = 0 :=
  singularChainEval_d_eq_zero ℤ ⟨_, (mem_cocycles_int_iff _).2
    (cochainCup_mem_singularCocycles (LinearMap.mul ℂ ℂ) (increment_mem f) (increment_mem g))⟩ c

section Torus

/-- The torus, as the product of two circles `ℝ / ℤ`. -/
abbrev Torus : Type := UnitAddCircle × UnitAddCircle

/-- The function `e^{2πit}` of one coordinate `t` of the torus. -/
noncomputable def wave (t : C(Torus, UnitAddCircle)) : C(Torus, {z : ℂ // z ≠ 0}) :=
  ⟨fun x => ⟨AddCircle.toCircle (t x), Circle.coe_ne_zero _⟩, by fun_prop⟩

/-- A barycentric coordinate. -/
noncomputable def coord {n : ℕ} (i : Fin n) : C(stdSimplex ℝ (Fin n), ℝ) :=
  ⟨fun x => x i, (continuous_apply i).comp continuous_subtype_val⟩

/-- The singular simplex of the torus with two given real coordinates. -/
noncomputable def simplex {n : ℕ} (a b : C(stdSimplex ℝ (Fin n), ℝ)) :
    C(stdSimplex ℝ (Fin n), Torus) :=
  ⟨fun x => (a x, b x), ((AddCircle.continuous_mk' 1).comp a.continuous).prodMk
    ((AddCircle.continuous_mk' 1).comp b.continuous)⟩

/-- The triangle of the torus with the corners `(0, 0)`, `(1, 0)`, `(1, 1)` of the unit square. -/
noncomputable def lower : C(stdSimplex ℝ (Fin 3), Torus) :=
  simplex (coord 1 + coord 2) (coord 2)

/-- The triangle of the torus with the corners `(0, 0)`, `(0, 1)`, `(1, 1)` of the unit square. -/
noncomputable def upper : C(stdSimplex ℝ (Fin 3), Torus) :=
  simplex (coord 2) (coord 1 + coord 2)

/-- The fundamental cycle of the torus. -/
noncomputable def torusChain : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Torus)).X 2 :=
  simplexChain lower - simplexChain upper

/-- Example. The chain of the torus is a cycle. -/
theorem d_torusChain : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Torus)).d 2 1).hom torusChain = 0 := by
  have h (x : stdSimplex ℝ (Fin 2)) : (stdFace 0 x) 1 = x 0 ∧ (stdFace 0 x) 2 = x 1 ∧
      (stdFace 1 x) 1 = 0 ∧ (stdFace 1 x) 2 = x 1 ∧ (stdFace 2 x) 1 = x 1 ∧ (stdFace 2 x) 2 = 0 :=
    ⟨stdFace_apply_succAbove 0 x 0, stdFace_apply_succAbove 0 x 1, stdFace_apply_self 1 x,
      stdFace_apply_succAbove 1 x 1, stdFace_apply_succAbove 2 x 1, stdFace_apply_self 2 x⟩
  have hone (x : stdSimplex ℝ (Fin 2)) : ((x 0 + x 1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : _) :=
    (congrArg _ ((Fin.sum_univ_two _).symm.trans x.2.2)).trans (AddCircle.coe_period 1)
  have h0 : lower.comp (stdFace 0) = upper.comp (stdFace 2) := by
    refine ContinuousMap.ext fun x => ?_
    obtain ⟨e1, e2, -, -, e5, e6⟩ := h x
    simp only [lower, upper, simplex, coord, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.add_apply, e1, e2, e5, e6, hone, add_zero]
  have h1 : lower.comp (stdFace 1) = upper.comp (stdFace 1) := by
    refine ContinuousMap.ext fun x => ?_
    obtain ⟨-, -, e3, e4, -, -⟩ := h x
    simp only [lower, upper, simplex, coord, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.add_apply, e3, e4, zero_add]
  have h2 : lower.comp (stdFace 2) = upper.comp (stdFace 0) := by
    refine ContinuousMap.ext fun x => ?_
    obtain ⟨e1, e2, -, -, e5, e6⟩ := h x
    simp only [lower, upper, simplex, coord, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.add_apply, e1, e2, e5, e6, hone, add_zero]
  rw [torusChain, map_sub, d_simplexChain, d_simplexChain, Fin.sum_univ_three, Fin.sum_univ_three,
    h0, h1, h2, sub_eq_zero]
  simp only [Fin.val_zero, Fin.val_two, pow_zero, even_two, Even.neg_pow, one_pow]
  abel

/-- Example (the torus). The two coordinate functions `e^{2πix}` and `e^{2πiy}` have the value
`(2πi)²` on the fundamental cycle of the torus, and `-(2πi)²` in the other order. -/
theorem alongChain_torus :
    alongChain (wave .fst) (wave .snd) torusChain = (2 * π * Complex.I) ^ 2 ∧
      alongChain (wave .snd) (wave .fst) torusChain = -(2 * π * Complex.I) ^ 2 := by
  let log (a : C(stdSimplex ℝ (Fin 3), ℝ)) : C(stdSimplex ℝ (Fin 3), ℂ) :=
    ⟨fun x => 2 * π * Complex.I * (a x : ℝ), by fun_prop⟩
  have hlog (a : ℝ) :
      Complex.exp (2 * π * Complex.I * a) = AddCircle.toCircle (a : UnitAddCircle) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1
    push_cast
    ring
  have hfst (a b : C(stdSimplex ℝ (Fin 3), ℝ)) x :
      Complex.exp (log a x) = wave .fst (simplex a b x) := hlog _
  have hsnd (a b : C(stdSimplex ℝ (Fin 3), ℝ)) x :
      Complex.exp (log b x) = wave .snd (simplex a b x) := hlog _
  rw [torusChain, map_sub, map_sub, lower, upper,
    alongChain_simplex _ _ _ _ _ (hfst _ _) (hsnd _ _),
    alongChain_simplex _ _ _ _ _ (hfst _ _) (hsnd _ _),
    alongChain_simplex _ _ _ _ _ (hsnd _ _) (hfst _ _),
    alongChain_simplex _ _ _ _ _ (hsnd _ _) (hfst _ _)]
  simp [log, coord, sq]

end Torus

end Published2.LogarithmCup.Sanity
