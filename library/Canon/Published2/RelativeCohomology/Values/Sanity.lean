/-
Tests for the values of relative cohomology classes.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.AlgebraicTopology.RelativeValues
import Canon.Lemmas.SingularCohomology.LoopKronecker
import Canon.Published2.RelativeCohomology.Values

/-!
# Tests for the values of relative cohomology classes

Values on paths are additive and invariant under homotopy, values on cycles are the finite sums of
the values on simplices and vanish on boundaries, and they give the values on homology classes.
The examples are the real line relative to the points `0` and `1` and the circle relative to a
point.
-/

namespace Published2.RelativeCohomology.ValuesSanity

open AlgebraicTopology

universe u v w

section Path

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]
  [Module R A] {S : Set X} {x y z : X}

/-- Value. The value of the class of a cocycle on a path is the value of the cocycle on the
singular simplex of the path. -/
theorem pathValue_mk (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y) (φ : relativeCocycles R X A S 1) :
    pathValue R A S hx hy γ (Submodule.Quotient.mk φ) = φ.1 (SingularSimplex.ofPath γ) :=
  rfl

/-- Property. The value on a path followed by another path is the sum of the values. -/
theorem pathValue_trans (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (γ : Path x y) (δ : Path y z)
    (c : relativeCohomology R X A S 1) :
    pathValue R A S hx hz (γ.trans δ) c =
      pathValue R A S hx hy γ c + pathValue R A S hy hz δ c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact SingularCochain.map_ofPath_trans (relativeCocycles_mem_oneCocycles S φ) γ δ

/-- Property. The value on a reversed path is the opposite value. -/
theorem pathValue_symm (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y)
    (c : relativeCohomology R X A S 1) :
    pathValue R A S hy hx γ.symm c = -pathValue R A S hx hy γ c :=
  relativeCohomology.evalPath_symm S hx hy γ c

/-- Property. Homotopic paths have the same value. -/
theorem pathValue_eq_of_homotopic (hx : x ∈ S) (hy : y ∈ S) {γ δ : Path x y} (h : γ.Homotopic δ)
    (c : relativeCohomology R X A S 1) : pathValue R A S hx hy γ c = pathValue R A S hx hy δ c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact SingularCochain.map_ofPath_eq_of_homotopic (relativeCocycles_mem_oneCocycles S φ) h

/-- Link. The value on a path that the library uses without a source. -/
theorem pathValue_eq (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y) :
    pathValue R A S hx hy γ = relativeCohomology.evalPath R A S hx hy γ :=
  rfl

/-- Example. The class of the coboundary of the coordinate of the real line, relative to the points
`0` and `1`, takes the value `1` on every path from `0` to `1`. -/
theorem pathValue_line (γ : Path (0 : ℝ) 1) :
    pathValue ℝ ℝ {0, 1} (by simp) (by simp) γ (relativeCohomology.coboundaryClass ℝ
      (S := {0, 1}) eq_of_joined_of_totallyDisconnectedSpace id) = 1 :=
  (relativeCohomology.evalPath_coboundaryClass ℝ _ id _ _ γ).trans (sub_zero 1)

end Path

section Cycle

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]
  [Module R A] {S : Set X} {n : ℕ}

/-- Value. On a cycle `∑ rᵢ σᵢ` the value of a cocycle is the sum of its values on the singular
simplices `σᵢ`, each multiplied by its coefficient. -/
theorem cycleValue_eq_sum (φ : relativeCocycles R X A S n)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles n) :
    cycleValue R X A S n φ z =
      (singularChainLinearEquivFinsupp R X n
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom z)).sum
        fun σ r => r • φ.1 σ :=
  rfl

/-- Property. A cocycle vanishes on every boundary. -/
theorem cycleValue_toCycles (φ : relativeCocycles R X A S n)
    (b : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).X (n + 1)) :
    cycleValue R X A S n φ (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).toCycles (n + 1) n).hom b) = 0 := by
  have hb : ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).iCycles n).hom
      (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).toCycles (n + 1) n).hom b) =
      ((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).d (n + 1) n).hom b := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i]
  exact (congrArg (singularChainEval R n φ.1) hb).trans
    (singularChainEval_d_eq_zero R ⟨φ.1, φ.2.2⟩ b)

/-- Value. The value of the class of a cocycle on the homology class of a cycle is the value of the
cocycle on the cycle. -/
theorem homologyValue_mk (φ : relativeCocycles R X A S n)
    (z : (((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
      (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).cycles n) :
    homologyValue R X A S n (Submodule.Quotient.mk φ)
        (((((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
          (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X)).homologyπ n).hom z) =
      cycleValue R X A S n φ z :=
  singularCohomologyB.kronecker_mk_homologyπ R ⟨φ.1, φ.2.2⟩ z

/-- Link. On absolute classes the values are those of the Kronecker pairing of the library. -/
theorem homologyValue_eq (c : relativeCohomology R X A S n) :
    homologyValue R X A S n c =
      singularCohomologyB.kronecker R X A n (relativeCohomology.forget R X A S n c) :=
  rfl

/-- Example. The circle has, relative to each of its points, a class with any given value on the
homology class of the loop that runs once around it. -/
theorem exists_homologyValue_circle (a : A) (s : Circle) :
    ∃ (c : relativeCohomology R Circle A {s} 1)
      (z : (((singularChainComplexFunctor (ModuleCat.{w} R)).obj
        (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).cycles 1),
      ((((singularChainComplexFunctor (ModuleCat.{w} R)).obj
          (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).iCycles 1).hom z =
            singularSimplexChain R (SingularSimplex.ofPath (Circle.loop 0 1)) ∧
        homologyValue R Circle A {s} 1 c
            (((((singularChainComplexFunctor (ModuleCat.{w} R)).obj
              (ModuleCat.of R (ULift.{0} R))).obj (TopCat.of Circle)).homologyπ 1).hom z) = a := by
  obtain ⟨ω, z, -, hz, hω⟩ := exists_kronecker_circle_eq R a
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq ω
  refine ⟨Submodule.Quotient.mk ⟨φ.1, LinearMap.mem_ker.2 (funext fun σ => ?_), φ.2⟩, z, hz, hω⟩
  -- on a point a cocycle of degree one vanishes
  have := TopCat.subsingleton_toSSet_obj (X := ↥({s} : Set Circle))
    (Opposite.op (SimplexCategory.mk 1))
  have h := singularCoboundary_apply_of_subsingleton R ↥({s} : Set Circle) A 1
    (singularCochainMap R A 1 ((ContinuousMap.id Circle).restrict {s}) φ.1)
    ((TopCat.toSSet.obj (TopCat.of ↥({s} : Set Circle))).σ 0 σ)
  rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 φ.2, map_zero,
    if_neg (by decide), Subsingleton.elim ((TopCat.toSSet.obj _).δ 0 _) σ] at h
  exact h.symm

/-- Non-example. The class of the coboundary of a function vanishes on every homology class, also
when it is not zero. -/
theorem homologyValue_coboundaryClass (hS : ∀ x y : S, Joined x y → x = y) (g : X → A) :
    homologyValue R X A S 1 (relativeCohomology.coboundaryClass R hS g) = 0 := by
  have h : relativeCohomology.forget R X A S 1 (relativeCohomology.coboundaryClass R hS g) = 0 :=
    singularCohomologyB.mk_eq_zero_iff.2 ⟨functionCochain A g, rfl⟩
  rw [homologyValue_eq, h, map_zero]

end Cycle

end Published2.RelativeCohomology.ValuesSanity
