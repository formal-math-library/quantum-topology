import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Lemmas.Links2.LocalCoefficients.Relative
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Published2.LocalCoefficients.Map.Sanity
import Canon.Published2.LocalCoefficients.Relative
import Canon.Published2.LocalCoefficients.Subspace.Sanity
import Canon.Published2.LocalCoefficients.Trivial
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for relative homology with local coefficients

* the chains of the subspace, of the space and of the pair form a short exact sequence, and so the
  homology of the three is related by a long exact sequence;
* the homology relative to the empty subspace is the homology of the space, and the homology
  relative to the whole space is zero;
* with coefficients in the ring it is the relative singular homology;
* the homology of the interval relative to its end points is not zero in degree `1`;
* the induced maps are functorial, and carry the class of a chain to the class of its image.
-/

namespace Published2.LocalCoefficients.RelativeTests

universe u v w

open CategoryTheory

variable {R : Type v} [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] (L : LocalSystem.{u, v, w} R X) {M : LocalSystem.{u, v, w} R Y}
  {N : LocalSystem.{u, v, w} R Z}

section Sequence

/-- The projection of the singular chain complex of a space onto the one of a pair. -/
noncomputable def projection (A : Set X) : chainComplex L ⟶ relativeChainComplex L A :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (chainsIn L A n).mkQ) fun n => by
    rw [relativeChainComplex_d, chainComplex_d]
    rfl

/-- The inclusion of the singular chain complex of a subspace into the one of the space. -/
noncomputable def inclusion (A : Set X) :
    chainComplex (pullback ⟨((↑) : A → X), continuous_subtype_val⟩ L) ⟶ chainComplex L :=
  chainMap ⟨((↑) : A → X), continuous_subtype_val⟩ (𝟙 _)

theorem inclusion_projection (A : Set X) : inclusion L A ≫ projection L A = 0 := by
  ext n c
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  rw [← Tests.range_map_subtype]
  exact ⟨c, rfl⟩

/-- The singular chains of a subspace, of the space and of the pair form a short exact sequence. -/
theorem shortExact (A : Set X) : (ShortComplex.mk _ _ (inclusion_projection L A)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
      ((Tests.range_map_subtype L A n).trans (Submodule.ker_mkQ (chainsIn L A n)).symm)
  · refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun c hc => ?_)
    refine DFinsupp.ext fun σ => ?_
    exact (Tests.map_apply_comp (M := L) _ Subtype.val_injective (𝟙 _) c σ).symm.trans
      (congrArg (fun d : Chain L n => d _) hc)
  · exact (ModuleCat.epi_iff_surjective _).2 (Submodule.Quotient.mk_surjective (chainsIn L A n))

/-- The long exact sequence of a pair, at the homology of the pair. -/
theorem exact_relativeHomology (A : Set X) (n : ℕ) :
    (ShortComplex.mk _ _ ((shortExact L A).comp_δ (n + 1) n rfl)).Exact :=
  (shortExact L A).homology_exact₃ (n + 1) n rfl

/-- The chains relative to the empty subspace are the chains of the space, so the homology relative
to the empty subspace is the homology of the space. -/
theorem isIso_projection_empty : IsIso (projection L ∅) := by
  have (n : ℕ) : IsIso ((projection L ∅).f n) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2
      ⟨?_, Submodule.mkQ_surjective (chainsIn L ∅ n)⟩
    exact LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans (Tests.chainsIn_empty L n))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The homology relative to the whole space is zero. -/
theorem isZero_univ (n : ℕ) : Limits.IsZero (relativeHomology L (Set.univ : Set X) n) := by
  cases n
  · exact isZero_relativeHomology_zero_iff.2 fun c => ⟨0, by simp [Tests.chainsIn_univ]⟩
  · exact isZero_relativeHomology_succ_iff.2 fun c _ => ⟨0, by simp [Tests.chainsIn_univ]⟩

end Sequence

section Maps

/-- The induced map carries the class of a chain to the class of its image. -/
theorem projection_relativeChainMap {L : LocalSystem.{u, v, w} R X} (f : C(X, Y))
    (φ : L ⟶ pullback f M) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) :
    projection L A ≫ relativeChainMap f φ h = chainMap f φ ≫ projection M B :=
  rfl

/-- The identity of a pair and of the system induces the identity of the chains. -/
theorem relativeChainMap_id {L : LocalSystem.{u, v, w} R X} (φ : L ⟶ pullback (.id X) L)
    (hφ : ∀ x (a : L.obj x), φ.app x a = a) (A : Set X) :
    relativeChainMap (.id X) φ (Set.mapsTo_id A) = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext ?_
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  exact congrArg (Submodule.Quotient.mk (p := chainsIn L A n)) (Tests.map_id φ hφ n c)

/-- The identity of a pair and of the system induces the identity. -/
theorem relativeHomologyMap_id {L : LocalSystem.{u, v, w} R X} (φ : L ⟶ pullback (.id X) L)
    (hφ : ∀ x (a : L.obj x), φ.app x a = a) (A : Set X) (n : ℕ) :
    relativeHomologyMap (.id X) φ (Set.mapsTo_id A) n = 𝟙 _ :=
  (congrArg (HomologicalComplex.homologyMap · n) (relativeChainMap_id φ hφ A)).trans
    (HomologicalComplex.homologyMap_id _ n)

/-- A composite of maps of pairs induces the composite. -/
theorem relativeHomologyMap_comp {L : LocalSystem.{u, v, w} R X} {A : Set X} {B : Set Y} {C : Set Z}
    {f : C(X, Y)} {φ : L ⟶ pullback f M} (hf : Set.MapsTo f A B) {g : C(Y, Z)}
    {ψ : M ⟶ pullback g N} (hg : Set.MapsTo g B C) {χ : L ⟶ pullback (g.comp f) N}
    (hχ : ∀ x (a : L.obj x), χ.app x a = ψ.app ⟨f x.as⟩ (φ.app x a)) (n : ℕ) :
    relativeHomologyMap (g.comp f) χ (hg.comp hf) n =
      relativeHomologyMap f φ hf n ≫ relativeHomologyMap g ψ hg n := by
  have h : relativeChainMap (g.comp f) χ (hg.comp hf) =
      relativeChainMap f φ hf ≫ relativeChainMap g ψ hg := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext ?_
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    exact congrArg (Submodule.Quotient.mk (p := chainsIn N C n)) (Tests.map_comp f g φ ψ χ hχ n c)
  exact (congrArg (HomologicalComplex.homologyMap · n) h).trans
    (HomologicalComplex.homologyMap_comp _ _ n)

end Maps

section Interval

variable (A : ModuleCat.{w} R)

open scoped Classical in
/-- For a function `e` on the interval, the sum over the points `x` of a `0`-chain of `e x` times
the coefficient of `x`. -/
noncomputable def eval (e : unitInterval → R) : Chain (constant unitInterval A) 0 →ₗ[R] A :=
  DFinsupp.lsum R fun σ => e (σ (stdSimplex.vertex 0)) • LinearMap.id

open scoped Classical in
theorem eval_single (e : unitInterval → R) (σ : C(stdSimplex ℝ (Fin 1), unitInterval))
    (a : (constant unitInterval A).obj ⟨σ (stdSimplex.vertex 0)⟩) :
    eval A e (DFinsupp.single σ a) = e (σ (stdSimplex.vertex 0)) • (a : A) := by
  rw [eval, DFinsupp.lsum_single]
  rfl

open scoped Classical in
theorem eval_boundary_single (e : unitInterval → R) (σ : C(stdSimplex ℝ (Fin 2), unitInterval))
    (a : (constant unitInterval A).obj ⟨σ (stdSimplex.vertex 0)⟩) :
    eval A e (boundary (constant unitInterval A) 0 (DFinsupp.single σ a)) =
      e (σ (stdSimplex.vertex 1)) • (a : A) - e (σ (stdSimplex.vertex 0)) • (a : A) := by
  have h (i : Fin 2) : simplexMap i.succAbove (stdSimplex.vertex 0) =
    stdSimplex.vertex (i.succAbove 0) := stdSimplex.map_vertex _ _
  rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, eval_single, eval_single]
  simp only [ContinuousMap.comp_apply, h]
  rw [sub_eq_add_neg]
  refine congrArg₂ (· + ·) (one_smul ℤ _) (neg_one_smul ℤ _)

/-- The boundary of a `1`-chain of the two end points is zero. -/
theorem eval_boundary_eq_zero (e : unitInterval → R) {c : Chain (constant unitInterval A) 1}
    (hc : c ∈ chainsIn _ {0, 1} 1) : eval A e (boundary _ 0 c) = 0 := by
  classical
  rw [← DFinsupp.sum_single (f := c), DFinsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have h : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) :=
    (Set.toFinite {0, 1}).countable.isTotallyDisconnected _ (hc σ (DFinsupp.mem_support_iff.1 hσ))
      (isPreconnected_range σ.continuous) ⟨_, rfl⟩ ⟨_, rfl⟩
  rw [eval_boundary_single, h]
  exact sub_self _

open scoped Classical in
/-- The boundary of a path is a chain of every subspace which contains its ends. -/
theorem boundary_single_mem {L : LocalSystem.{u, v, w} R X} (σ : C(stdSimplex ℝ (Fin 2), X))
    (a : L.obj ⟨σ (stdSimplex.vertex 0)⟩) {B : Set X} (h : ∀ i, σ (stdSimplex.vertex i) ∈ B) :
    boundary L 0 (DFinsupp.single σ a) ∈ chainsIn L B 0 := by
  rw [boundary_single]
  refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
  intro τ hτ
  obtain rfl : τ = _ := by
    by_contra h'
    exact hτ (DFinsupp.single_eq_of_ne h')
  rintro _ ⟨x, rfl⟩
  obtain rfl : x = stdSimplex.vertex (0 : Fin 1) :=
    (inferInstance : Subsingleton (stdSimplex ℝ (Fin 1))).elim _ _
  exact Set.mem_of_eq_of_mem (congrArg σ (stdSimplex.map_vertex _ _)) (h _)

/-- The homology of the interval relative to its end points is not zero in degree `1`: the class of
the interval with a non-zero coefficient is not zero. -/
theorem not_isZero_interval [Nontrivial A] :
    ¬ Limits.IsZero (relativeHomology (constant unitInterval A) {0, 1} 1) := by
  classical
  intro h
  let σ : C(stdSimplex ℝ (Fin 2), unitInterval) := stdSimplexHomeomorphUnitInterval
  have h0 : σ (stdSimplex.vertex 0) = 0 := stdSimplexHomeomorphUnitInterval_zero
  have h1 : σ (stdSimplex.vertex 1) = 1 := stdSimplexHomeomorphUnitInterval_one
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨d, hd⟩ := isZero_relativeHomology_succ_iff.1 h _
    (boundary_single_mem (L := constant unitInterval A) σ a
      (Fin.forall_fin_two.2 ⟨Or.inl h0, Or.inr h1⟩))
  let e : unitInterval → R := fun x => if x = 1 then 1 else 0
  have he : e (σ (stdSimplex.vertex 1)) • a - e (σ (stdSimplex.vertex 0)) • a = a := by
    simp [e, h0, h1]
  have hdd := congrArg (eval A e) (LinearMap.congr_fun (boundary_comp_boundary _ 0) d)
  have := eval_boundary_eq_zero A e hd
  rw [map_sub, map_sub, sub_eq_zero] at this
  exact ha (he.symm.trans ((eval_boundary_single A e σ a).symm.trans
    (this.symm.trans (hdd.trans (map_zero _)))))

end Interval

section Constant

open AlgebraicTopology Opposite Simplicial Limits

variable (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X]

/-- The singular chains with coefficients in a ring are those with coefficients in the constant
system of the ring. -/
noncomputable def ordinaryEquiv (n : ℕ) :
    (singularChainComplexB R X).X n ≃ₗ[R] Chain (constant X (ModuleCat.of R R)) n :=
  (singularChainLinearEquivFinsupp R X n).trans
    (constantEquiv (ModuleCat.of R R) n ≪≫ₗ TensorProduct.rid R _).symm

open scoped Classical in
theorem ordinaryEquiv_simplex {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ordinaryEquiv R X n (singularSimplexChain R σ) =
      DFinsupp.single ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) (1 : R) := by
  have h : TensorProduct.rid R (((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n)
      (constantEquiv (ModuleCat.of R R) n
        (DFinsupp.single ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) (1 : R))) =
      Finsupp.single σ (1 : R) := by
    rw [constantEquiv_single, Equiv.symm_apply_apply]
    exact one_smul R _
  exact (LinearEquiv.symm_apply_eq _).2
    ((singularChainLinearEquivFinsupp_singularSimplexChain R σ).trans h.symm)

/-- The singular chain complex with coefficients in a ring is the one with coefficients in the
constant system of the ring. -/
noncomputable def ordinaryIso :
    singularChainComplexB R X ≅ chainComplex (constant X (ModuleCat.of R R)) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (ordinaryEquiv R X n).toModuleIso) <| by
    classical
    rintro _ n rfl
    refine ModuleCat.hom_ext (singularChain_linearMap_ext R fun σ => ?_)
    refine (congrArg ((chainComplex (constant X (ModuleCat.of R R))).d (n + 1) n).hom
      (ordinaryEquiv_simplex R X σ)).trans ?_
    refine Eq.trans ?_ (congrArg (ordinaryEquiv R X n) (d_singularSimplexChain R σ)).symm
    rw [chainComplex_d, map_sum]
    refine (boundary_apply (L := constant X (ModuleCat.of R R)) n _).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, ordinaryEquiv_simplex]
    exact congrArg _ (along_single (constant X (ModuleCat.of R R)) _ _ (1 : R))

/-- The isomorphism is natural. -/
theorem ordinaryIso_naturality {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) :
    singularChainMap R f ≫ (ordinaryIso R Y).hom =
      (ordinaryIso R X).hom ≫ chainMap (M := constant Y (ModuleCat.of R R)) f (𝟙 _) := by
  classical
  ext n : 1
  refine ModuleCat.hom_ext (singularChain_linearMap_ext R fun σ => ?_)
  refine (congrArg (ordinaryEquiv R Y n) (map_singularSimplexChain R f σ)).trans ?_
  refine (ordinaryEquiv_simplex R Y _).trans ?_
  refine Eq.trans ?_ (congrArg (map f _ n) (ordinaryEquiv_simplex R X σ)).symm
  exact (map_single (L := constant X (ModuleCat.of R R)) (M := constant Y (ModuleCat.of R R)) f
    (𝟙 (constant X (ModuleCat.of R R))) (n := n) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ)
      (1 : R)).symm

variable {X}

/-- With coefficients in the ring the relative homology is the relative singular homology. -/
theorem nonempty_iso_relativeHomology (A : Set X) (n : ℕ) :
    Nonempty (relativeHomology (constant X (ModuleCat.of R R)) A n ≅
      AlgebraicTopology.relativeHomology R Set.univ A (Set.subset_univ A) n) := by
  let L : LocalSystem.{u, v, v} R X := constant X (ModuleCat.of R R)
  let e : singularChainComplexB R (Set.univ : Set X) ≅ singularChainComplexB R X :=
    ((singularChainComplexFunctor (ModuleCat.{max u v} R)).obj
      (ModuleCat.of R (ULift.{u} R))).mapIso (TopCat.isoOfHomeo (X := TopCat.of (Set.univ : Set X))
        (Y := TopCat.of X) (Homeomorph.Set.univ X))
  have h : inclusionChainMap R Set.univ A (Set.subset_univ A) ≫ (e ≪≫ ordinaryIso R X).hom =
      (ordinaryIso R A).hom ≫ inclusion L A := by
    refine Eq.trans ?_ (ordinaryIso_naturality R A ⟨((↑) : A → X), continuous_subtype_val⟩)
    rw [Iso.trans_hom, ← Category.assoc]
    exact congrArg (· ≫ _) (Functor.map_comp _ _ _).symm
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso
    (((shortExact L A).gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel _)) ≪≫
      (cokernel.mapIso _ _ (ordinaryIso R A) (e ≪≫ ordinaryIso R X) h).symm)⟩

end Constant

end Published2.LocalCoefficients.RelativeTests
