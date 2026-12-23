/-
Tests for the barycentric subdivision of singular chains and for chains of small simplices.
-/
import Canon.AlgebraicTopology.SingularHomology.BarycentricSubdivision
import Canon.AlgebraicTopology.SingularHomology.Excision
import Canon.Lemmas.Links2.Subdivision.Small
import Canon.Published2.LocalCoefficients.Subspace
import Canon.Published2.LocalCoefficients.Trivial
import Canon.Published2.Subdivision.LinearChain.Sanity
import Canon.Published2.Subdivision.Singular

/-!
# Tests for the subdivision of singular chains

Subdivision cuts a path into its two halves.  It is a chain map, natural in the space and chain
homotopic to the identity by the operator `T`, and it agrees with the operator of the library.  The
small chains are spanned by the small simplices, and repeated subdivision makes every chain small
when the interiors of the family cover the space.
-/

namespace Published2.SingularChain.Sanity

universe u v w

open CategoryTheory Opposite Simplicial Finsupp Published2.LinearChain

section Chains

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] {n : ℕ}

private theorem eq_barycentre {m : stdSimplex ℝ (Fin 2)} (hm : ∀ i, m i = 1 / 2) :
    m = barycentre (convex_stdSimplex ℝ _) ![stdSimplex.vertex 0, stdSimplex.vertex 1] := by
  refine Subtype.ext (funext fun i => (hm i).trans ?_)
  change _ = (∑ j, (((1 : ℕ) : ℝ) + 1)⁻¹ • ((![stdSimplex.vertex 0, stdSimplex.vertex 1] j :
    stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ)) i
  fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- Example. The subdivision of a path consists of its two halves, both running away from the
centre. -/
theorem subdivision_path (σ : C(stdSimplex ℝ (Fin 2), X)) {m : stdSimplex ℝ (Fin 2)}
    (hm : ∀ i, m i = 1 / 2) :
    subdivision R X 1 (single (((TopCat.of X).toSSetObjEquiv (op ⦋1⦌)).symm σ) 1 :
        (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ R) =
      (single (((TopCat.of X).toSSetObjEquiv (op ⦋1⦌)).symm
          (σ.comp (simplex (convex_stdSimplex ℝ _) ![m, stdSimplex.vertex 1]))) 1 -
        single (((TopCat.of X).toSSetObjEquiv (op ⦋1⦌)).symm
          (σ.comp (simplex (convex_stdSimplex ℝ _) ![m, stdSimplex.vertex 0]))) 1 :
        (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ R) := by
  refine (subdivision_single R _).trans ?_
  rw [LinearChain.Sanity.identity_segment,
    LinearChain.Sanity.subdivision_segment _ (eq_barycentre hm), map_sub]
  refine congrArg₂ _ ((pushforward_single R _ _ _).trans ?_) ((pushforward_single R _ _ _).trans ?_)
  · rw [Equiv.apply_symm_apply]
  · rw [Equiv.apply_symm_apply]

/-- Example. The operator `T` on a path with centre `m`. -/
theorem subdivisionHomotopy_path (σ : C(stdSimplex ℝ (Fin 2), X)) {m : stdSimplex ℝ (Fin 2)}
    (hm : ∀ i, m i = 1 / 2) :
    subdivisionHomotopy R X 1 (single (((TopCat.of X).toSSetObjEquiv (op ⦋1⦌)).symm σ) 1 :
        (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ R) =
      pushforward R (convex_stdSimplex ℝ _) σ 2
        (single ![m, stdSimplex.vertex 0, stdSimplex.vertex 1] 1 -
          (single ![m, stdSimplex.vertex 1, stdSimplex.vertex 1] 1 -
            single ![m, stdSimplex.vertex 0, stdSimplex.vertex 0] 1)) := by
  refine (subdivisionHomotopy_single R _).trans ?_
  rw [LinearChain.Sanity.identity_segment,
    LinearChain.Sanity.subdivisionHomotopy_segment _ (eq_barycentre hm), Equiv.apply_symm_apply]

/-- Example. Subdivision fixes the chains of dimension zero. -/
theorem subdivision_dimension_zero : subdivision R X 0 = LinearMap.id :=
  hom_ext R fun σ => subdivision_pushforward R _ σ _

/-- Property. Subdivision is a chain map. -/
theorem d_comp_subdivision :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom ∘ₗ
        subdivision R X (n + 1) =
      subdivision R X n ∘ₗ
        (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom :=
  LinearMap.ext (d_subdivision R)

/-- Property. The operator `T` is a chain homotopy from subdivision to the identity. -/
theorem d_comp_subdivisionHomotopy :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 2) (n + 1)).hom ∘ₗ
        subdivisionHomotopy R X (n + 1) + subdivisionHomotopy R X n ∘ₗ
        (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom =
      LinearMap.id - subdivision R X (n + 1) :=
  LinearMap.ext (d_subdivisionHomotopy R)

/-- Property. Subdivision is natural for continuous maps. -/
theorem map_comp_subdivision {Z : Type u} [TopologicalSpace Z] (g : C(X, Z)) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom ∘ₗ subdivision R X n =
      subdivision R Z n ∘ₗ (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom :=
  LinearMap.ext (map_subdivision R g)

/-- Property. The operator `T` is natural for continuous maps. -/
theorem map_comp_subdivisionHomotopy {Z : Type u} [TopologicalSpace Z] (g : C(X, Z)) :
    (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f (n + 1)).hom ∘ₗ
        subdivisionHomotopy R X n =
      subdivisionHomotopy R Z n ∘ₗ
        (((TopCat.singularChainComplexOver R).map (TopCat.ofHom g)).f n).hom :=
  LinearMap.ext (map_subdivisionHomotopy R g)

/-- Property. On the chain of a linear chain of a convex set, subdivision and the operator `T` are
those of linear chains. -/
theorem operators_pushforward {E : Type w} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {Y : Set E} (hY : Convex ℝ Y) (f : C(Y, X))
    (c : LinearChain Y n) :
    subdivision R X n (pushforward R hY f n c) =
        pushforward R hY f n (LinearChain.subdivision hY n c) ∧
      subdivisionHomotopy R X n (pushforward R hY f n c) =
        pushforward R hY f (n + 1) (LinearChain.subdivisionHomotopy hY n c) :=
  ⟨subdivision_pushforward R hY f c, subdivisionHomotopy_pushforward R hY f c⟩

end Chains

section Small

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] {ι : Type w} {U : ι → Set X}
  {n : ℕ}

/-- Property. A singular simplex is a small chain if and only if its image lies in a member of the
family. -/
theorem single_mem_smallChains_iff [Nontrivial R] (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (single s 1 : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) ∈ smallChains R U n ↔
      ∃ i, Set.range ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s) ⊆ U i := by
  refine (Finsupp.mem_supported R _).trans ?_
  rw [support_single s one_ne_zero, Finset.coe_singleton, Set.singleton_subset_iff]
  exact Set.exists_range_iff

/-- Example. For the family with the one member `X` all chains are small. -/
theorem smallChains_univ : smallChains R (fun _ : Unit => (Set.univ : Set X)) n = ⊤ :=
  top_unique fun c _ => (Finsupp.mem_supported R c).2 fun _ _ =>
    ⟨_, ⟨(), rfl⟩, Set.subset_univ _⟩

/-- Example. For the empty family only the zero chain is small. -/
theorem smallChains_empty (U : Empty → Set X) : smallChains R U n = ⊥ := by
  refine bot_unique fun c hc => (Submodule.mem_bot R).2 <| Finsupp.support_eq_empty.1 <|
    Finset.eq_empty_of_forall_notMem fun s hs => ?_
  obtain ⟨_, ⟨i, _⟩, _⟩ := (Finsupp.mem_supported R c).1 hc hs
  exact i.elim

/-- Property. The small chains form a subcomplex. -/
theorem d_mem {c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X (n + 1)}
    (hc : c ∈ smallChains R U (n + 1)) :
    (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).d (n + 1) n).hom c ∈
      smallChains R U n :=
  d_mem_smallChains R hc

/-- Property. Subdivision and the operator `T` preserve smallness. -/
theorem operators_mem {c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n}
    (hc : c ∈ smallChains R U n) :
    subdivision R X n c ∈ smallChains R U n ∧
      subdivisionHomotopy R X n c ∈ smallChains R U (n + 1) :=
  ⟨subdivision_mem_smallChains R hc, subdivisionHomotopy_mem_smallChains R hc⟩

/-- Property. If the interiors of the family cover the space, every chain becomes small after
finitely many subdivisions. -/
theorem exists_iterate_mem (hU : ⋃ i, interior (U i) = Set.univ)
    (c : ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n) :
    ∃ k, (subdivision R X n)^[k] c ∈ smallChains R U n :=
  (exists_subdivision_iterate_mem_smallChains R hU c).imp fun k hk => hk k le_rfl

/-- Link. The small chains are the chains on the small simplices of the library. -/
theorem smallChains_eq_library {X : TopCat.{u}} (U : ι → Set X) :
    smallChains R U n = Finsupp.supported R R ((TopCat.smallSimplices X U).obj (op ⦋n⦌)) :=
  congrArg (Finsupp.supported R R) (Set.ext fun _ => Set.exists_range_iff)

open LocalCoefficients in
/-- Link. The small chains with coefficients in the constant system `R` are the small singular
chains. -/
theorem map_smallChains_constant :
    (LocalCoefficients.smallChains (constant X (.of R R)) U n).map
      ((trivialIso R X).hom.f n).hom = smallChains R U n := by
  classical
  have key (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : R) :
      ((trivialIso R X).hom.f n).hom (DFinsupp.single σ a) =
        (single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ) a :
          (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) :=
    (congrArg (TensorProduct.rid R _) (constantEquiv_single (.of R R) σ a)).trans
      ((TensorProduct.rid_tmul _ _).trans (smul_single_one _ a))
  refine le_antisymm ?_ fun c hc => ?_
  · rintro _ ⟨(c : Chain (constant X (.of R R)) n), hc, rfl⟩
    rw [← DFinsupp.sum_single (f := c)]
    refine Set.mem_of_eq_of_mem (map_sum _ _ _) ?_
    refine Submodule.sum_mem _ fun σ hσ => ?_
    obtain ⟨i, hi⟩ := hc σ (DFinsupp.mem_support_iff.1 hσ)
    have h : (single (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ) (show R from c σ) :
        (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) ∈ smallChains R U n :=
      single_mem_supported R _ ⟨U i, ⟨i, rfl⟩, by rwa [Equiv.apply_symm_apply]⟩
    exact (key σ (c σ)) ▸ h
  · rw [← Finsupp.sum_single (f := (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R))]
    refine Submodule.sum_mem _ fun s hs => ?_
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (mem_supported R _).1 hc hs
    generalize (DFunLike.coe (F := (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ R) c s) = a
    refine ⟨DFinsupp.single ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s) a, fun τ hτ => ⟨i, ?_⟩,
      (key _ _).trans (by rw [Equiv.symm_apply_apply])⟩
    obtain rfl : τ = _ := by
      by_contra h'
      exact hτ (DFinsupp.single_eq_of_ne h')
    exact hi

end Small

section Library

variable {C : Type v} [Category.{w} C] [Preadditive C] [Limits.HasCoproducts.{u} C] (A : C)
  (X : TopCat.{u}) {n : ℕ}

/-- The singular chain of a linear chain gives the library's map from the coefficients to the
chains. -/
private theorem linearCombination_pushforward {m : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (c : LinearChain (stdSimplex ℝ (Fin (n + 1))) m) :
    linearCombination ℤ (TopCat.toSSet.obj X).ιChainComplex
        (pushforward ℤ (convex_stdSimplex ℝ _) σ m c) =
      TopCat.pushLinearChain A σ c := by
  suffices h : linearCombination ℤ (TopCat.toSSet.obj X).ιChainComplex ∘ₗ
      pushforward ℤ (convex_stdSimplex ℝ _) σ m = linearCombination ℤ fun w =>
        ((TopCat.toSSet.obj X).ιChainComplex ((X.toSSetObjEquiv (op ⦋m⦌)).symm
          (σ.comp (simplex (convex_stdSimplex ℝ _) w))) : A ⟶ _) from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  rw [linearCombination_single, one_smul]
  refine (congrArg (linearCombination ℤ (TopCat.toSSet.obj X).ιChainComplex)
    (pushforward_single ℤ (convex_stdSimplex ℝ _) σ w)).trans ?_
  exact (linearCombination_single ℤ 1 _).trans (one_smul ℤ _)

/-- Link. The operator `S` of the library, for chains with coefficients in an object of a category,
sends the summand of a singular simplex to the subdivision of that simplex. -/
theorem subdivision_eq_library (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ TopCat.barycentricSubdivision A X n =
      linearCombination ℤ (TopCat.toSSet.obj X).ιChainComplex (subdivision ℤ X n (single s 1 :
        (TopCat.toSSet.obj X) _⦋n⦌ →₀ ℤ)) := by
  refine (Limits.Cofan.IsColimit.fac
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan A n) _ s).trans ?_
  refine Eq.trans ?_ (congrArg _ (subdivision_single ℤ s).symm)
  refine Eq.trans ?_ (linearCombination_pushforward A X _ _).symm
  rw [LinearChain.Sanity.subdivision_eq_library]
  rfl

/-- Link. The operator `T` of the library sends the summand of a singular simplex to the chain `T`
of that simplex. -/
theorem subdivisionHomotopy_eq_library (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ TopCat.barycentricSubdivisionHomotopy A X n =
      linearCombination ℤ (TopCat.toSSet.obj X).ιChainComplex
        (subdivisionHomotopy ℤ X n (single s 1 : (TopCat.toSSet.obj X) _⦋n⦌ →₀ ℤ)) := by
  refine (Limits.Cofan.IsColimit.fac
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan A n) _ s).trans ?_
  refine Eq.trans ?_ (congrArg _ (subdivisionHomotopy_single ℤ s).symm)
  refine Eq.trans ?_ (linearCombination_pushforward A X _ _).symm
  rw [LinearChain.Sanity.subdivisionHomotopy_eq_library]
  rfl

end Library

end Published2.SingularChain.Sanity
