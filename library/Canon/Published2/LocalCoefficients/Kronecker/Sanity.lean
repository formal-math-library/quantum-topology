import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Published2.LocalCoefficients.Kronecker
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests for the Kronecker pairing with local coefficients

The pairing of two classes is the value of a cocycle on a cycle, over a field cohomology is the dual
space of homology, and for constant coefficients the pairing is the ordinary one.
-/

namespace Published2.LocalCoefficients.KroneckerTests

universe u v w

open CategoryTheory Simplicial Opposite Published2.Algebra

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- Value. The pairing of the class of a cocycle with the class of a cycle is the value of the
cocycle on the cycle. -/
theorem kronecker_class (L : LocalSystem.{u, v, w} R X) (n : ℕ)
    (c : LinearMap.ker ((cochainComplex (dual L)).d n (n + 1)).hom)
    (z : LinearMap.ker ((chainComplex L).d n ((ComplexShape.down ℕ).next n)).hom) :
    kronecker L n (cycleClass (cochainComplex (dual L)) (by simp) c)
      (cycleClass (chainComplex L) rfl z) = evaluation L n c.1 z.1 := by
  rw [kronecker, factor_apply]
  exact LinearMap.congr_fun (factor_apply _ _ _ z) c

/-! ### Coefficients in a field -/

/-- Every linear form on the chains is the value of one cochain. -/
theorem bijective_evaluation (L : LocalSystem.{u, v, w} R X) (n : ℕ) :
    Function.Bijective (evaluation L n) := by
  classical
  exact (DFinsupp.lsum R (M := fun σ : C(stdSimplex ℝ (Fin (n + 1)), X) =>
    L.obj ⟨σ (stdSimplex.vertex 0)⟩) (N := R)).bijective

/-- Property. Over a field the cohomology with coefficients in the dual system is the dual space of
the homology. -/
theorem bijective_kronecker {K : Type v} [Field K] (L : LocalSystem.{u, v, w} K X) (n : ℕ) :
    Function.Bijective (kronecker L n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := surjective_cycleClass (cochainComplex (dual L)) (i := n) (j := n + 1)
      (by simp) x
    have h (z) (hz : ((chainComplex L).d n ((ComplexShape.down ℕ).next n)).hom z = 0) :
        evaluation L n c.1 z = 0 :=
      (kronecker_class L n c ⟨z, hz⟩).symm.trans (LinearMap.congr_fun hx _)
    have h' : evaluation L n c.1 ∈
        ((chainComplex L).d n ((ComplexShape.down ℕ).next n)).hom.dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      exact (Submodule.mem_dualAnnihilator _).2 h
    obtain ⟨g, hg⟩ := h'
    obtain ⟨b, rfl⟩ := (bijective_evaluation L _).2 g
    refine (cycleClass_eq_zero_iff (cochainComplex (dual L))
      (k := (ComplexShape.down ℕ).next n) (by cases n <;> simp) (by simp) c).2 ⟨b, ?_⟩
    refine (bijective_evaluation L n).1 (LinearMap.ext fun z => ?_)
    exact (evaluation_d L _ n b z).trans (LinearMap.congr_fun hg z)
  · intro g
    obtain ⟨f, hf⟩ := (g ∘ₗ cycleClass (chainComplex L) (i := n) rfl).exists_extend
    obtain ⟨c, rfl⟩ := (bijective_evaluation L n).2 f
    have hf' (z) : evaluation L n c z.1 = g (cycleClass (chainComplex L) (i := n) rfl z) :=
      LinearMap.congr_fun hf z
    have hc : ((cochainComplex (dual L)).d n (n + 1)).hom c = 0 := by
      refine (bijective_evaluation L (n + 1)).1 (LinearMap.ext fun y => ?_)
      let z : LinearMap.ker ((chainComplex L).d n ((ComplexShape.down ℕ).next n)).hom :=
        ⟨(chainComplex L).d (n + 1) n y, LinearMap.mem_ker.2
          (ConcreteCategory.congr_hom ((chainComplex L).d_comp_d (n + 1) n _) y)⟩
      have hz := (cycleClass_eq_zero_iff (chainComplex L) (k := n + 1) (by simp) rfl z).2 ⟨y, rfl⟩
      refine (evaluation_d L n (n + 1) c y).trans ((hf' z).trans ?_)
      exact ((congrArg g hz).trans (map_zero g)).trans
        (LinearMap.congr_fun (map_zero (evaluation L (n + 1))) y).symm
    refine ⟨cycleClass (cochainComplex (dual L)) (by simp) ⟨c, hc⟩, LinearMap.ext fun x => ?_⟩
    obtain ⟨z, rfl⟩ := surjective_cycleClass (chainComplex L) rfl x
    exact (kronecker_class L n ⟨c, hc⟩ z).trans (hf' z)

/-! ### Constant coefficients -/

open AlgebraicTopology

open scoped Classical in
variable (R X) in
/-- The chains with coefficients in the constant system `R`, as singular chains over `R`. -/
noncomputable def toSingular (n : ℕ) : Chain (constant X (ModuleCat.of R R)) n →ₗ[R]
    (((singularChainComplexFunctor (ModuleCat.{max u v} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X n :=
  DFinsupp.lsum R (M := fun _ => R) fun σ => LinearMap.toSpanSingleton R _
    (singularSimplexChain R (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ))

/-- Link. With constant coefficients the values are those of singular cochains on singular
chains. -/
theorem evaluation_constant (n : ℕ) (φ : singularCochain X R n)
    (z : Chain (constant X (ModuleCat.of R R)) n) :
    evaluation (constant X (ModuleCat.of R R)) n (fun σ => LinearMap.toSpanSingleton R R
        (φ (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ))) z =
      singularChainEval R n φ (toSingular R X n z) := by
  classical
  refine LinearMap.congr_fun (f := evaluation (constant X (ModuleCat.of R R)) n _)
    (g := singularChainEval R n φ ∘ₗ toSingular R X n) (DFinsupp.lhom_ext fun σ (a : R) => ?_) z
  have h : toSingular R X n (DFinsupp.single σ a) = a • singularSimplexChain R
      (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ) := DFinsupp.lsum_single _ _ _ _
  refine (evaluation_single (constant X (ModuleCat.of R R)) _ σ a).trans ?_
  rw [LinearMap.comp_apply, h, map_smul, singularChainEval_singularSimplexChain]
  rfl

/-! ### Examples -/

open scoped Classical in
/-- Value. The cochain with the constant value `1` has the value `1` on an edge. -/
theorem evaluation_edge : evaluation (constant Unit (ModuleCat.of ℤ ℤ)) 1
    (fun _ => LinearMap.id (R := ℤ) (M := ℤ)) (DFinsupp.single (.const _ ()) (1 : ℤ)) = 1 :=
  evaluation_single (constant Unit (ModuleCat.of ℤ ℤ)) _ _ (1 : ℤ)

/-- The constant function `1` has the value `1` on every point. -/
theorem exists_kronecker_eq_one (x : X) :
    ∃ c z, kronecker (constant X (ModuleCat.of R R)) 0 c z = 1 := by
  classical
  let L : LocalSystem.{u, v, v} R X := constant X (ModuleCat.of R R)
  let c : Cochain (dual L) 0 := fun _ => LinearMap.id (R := R) (M := R)
  have hc : ((cochainComplex (dual L)).d 0 1).hom c = 0 := by
    refine (bijective_evaluation L 1).1 (LinearMap.ext fun z => (evaluation_d L 0 1 c z).trans ?_)
    rw [chainComplex_d]
    refine LinearMap.congr_fun (f := evaluation L 0 c ∘ₗ boundary L 0)
      (g := evaluation L 1 0) (DFinsupp.lhom_ext fun σ a => ?_) z
    rw [LinearMap.comp_apply, boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      evaluation_single, evaluation_single, evaluation_single]
    have h (b : R) : (-1 : ℤ) ^ 0 • b + (-1 : ℤ) ^ 1 • b = 0 := by simp
    exact h a
  let z : Chain L 0 := DFinsupp.single (.const _ x) (1 : R)
  have hz : ((chainComplex L).d 0 ((ComplexShape.down ℕ).next 0)).hom z = 0 := by
    rw [HomologicalComplex.shape _ _ _ (by simp)]
    rfl
  exact ⟨_, _, (kronecker_class L 0 ⟨c, hc⟩ ⟨z, hz⟩).trans (evaluation_single L c _ _)⟩

/-- Example. On a space with one point the pairing in degree `0` is not zero. -/
theorem exists_kronecker_unit : ∃ c z, kronecker (constant Unit (ModuleCat.of ℤ ℤ)) 0 c z = 1 :=
  exists_kronecker_eq_one ()

end Published2.LocalCoefficients.KroneckerTests
