import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris

/-!
# Homology of a space with a discrete homotopy model

A continuous map to a discrete space counts the components of a chain of points. When it has a
section that is a homotopy inverse, the space has no reduced homology in positive degree and the
count is injective in degree zero.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Finsupp

namespace Canon

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace ι]
  [DiscreteTopology ι] [TopologicalSpace κ] [DiscreteTopology κ] {n : ℕ}

/-- The chain of points counted by the values of a map to a discrete space. -/
def chainCount (c : C(X, ι)) : singularChains X 0 →+ (ι →₀ ℤ) :=
  evalChain fun σ ↦ single (c (σ (stdSimplex.vertex 0))) 1

omit [DiscreteTopology ι] in
/-- The count of a single point. -/
@[simp]
lemma chainCount_toChain (c : C(X, ι)) (σ : SingularSimplex X 0) :
    chainCount c σ.toChain = single (c (σ (stdSimplex.vertex 0))) 1 :=
  evalChain_toChain _ σ

/-- A boundary has count zero, a simplex being connected. -/
lemma chainCount_boundary (c : C(X, ι)) (w : singularChains X 1) :
    chainCount c (singularBoundary X 0 w) = 0 :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := (chainCount c).comp (singularBoundary X 0)) (g := 0)
      fun τ ↦ by
        have hc : ∀ s t, c (τ s) = c (τ t) := fun s t ↦
          PreconnectedSpace.constant inferInstance (f := fun u ↦ c (τ u)) (by fun_prop)
        rw [AddMonoidHom.comp_apply, singularBoundary_toChain, Fin.sum_univ_two]
        simp [SingularSimplex.face, hc _ (stdSimplex.vertex 0)]) w

omit [DiscreteTopology ι] in
/-- The count of a pushed chain is the count along the composite. -/
lemma chainCount_pushChain (c : C(Y, ι)) (f : C(X, Y)) (z : singularChains X 0) :
    chainCount c (pushChain f 0 z) = chainCount (c.comp f) z :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := (chainCount c).comp (pushChain f 0)) fun σ ↦ by simp) z

omit [DiscreteTopology ι] [DiscreteTopology κ] in
/-- Composing with a map of discrete spaces moves the count along it. -/
lemma chainCount_comp (g : C(ι, κ)) (c : C(X, ι)) (z : singularChains X 0) :
    chainCount (g.comp c) z = mapDomain g (chainCount c z) :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := chainCount (g.comp c))
      (g := (mapDomain.addMonoidHom g).comp (chainCount c)) fun σ ↦ by simp) z

/-- The count of the components of a class of degree zero. -/
def componentCount (c : C(X, ι)) : ReducedHomology X 0 →+ (ι →₀ ℤ) :=
  QuotientAddGroup.lift _ ((chainCount c).comp (reducedCycles X 0).subtype) fun z hz ↦ by
    obtain ⟨w, hw⟩ := mem_reducedBoundaries.1 hz
    show chainCount c z.1 = 0
    rw [← hw, chainCount_boundary]

lemma componentCount_reducedClass (c : C(X, ι)) (z : reducedCycles X 0) :
    componentCount c (reducedClass z) = chainCount c z.1 := rfl

/-- The component count is natural. -/
lemma componentCount_reducedMap (c : C(Y, ι)) (f : C(X, Y)) (a : ReducedHomology X 0) :
    componentCount c (reducedMap f 0 a) = componentCount (c.comp f) a := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  exact chainCount_pushChain c f z.1

/-- The component count along a further map of discrete spaces. -/
lemma componentCount_comp (g : C(ι, κ)) (c : C(X, ι)) (a : ReducedHomology X 0) :
    componentCount (g.comp c) a = mapDomain g (componentCount c a) := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  exact chainCount_comp g c z.1

omit [DiscreteTopology ι] in
/-- On a discrete space the count is injective on chains of points. -/
lemma chainCount_id_injective : Function.Injective (chainCount (ContinuousMap.id ι)) := by
  let back : (ι →₀ ℤ) →+ singularChains ι 0 := liftAddHom fun i ↦
    zmultiplesHom _ (SingularSimplex.toChain (ContinuousMap.const _ i : SingularSimplex ι 0))
  refine Function.LeftInverse.injective (g := back) fun z ↦ ?_
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := back.comp (chainCount (ContinuousMap.id ι))) (g := AddMonoidHom.id _) fun σ ↦ ?_) z
  simp only [AddMonoidHom.comp_apply, chainCount_toChain, AddMonoidHom.id_apply, back,
    liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
  exact congrArg _ (ContinuousMap.ext fun t ↦ congrArg σ (Subsingleton.elim _ t))

variable {c : C(X, ι)} {s : C(ι, X)} (h : (s.comp c).Homotopic (ContinuousMap.id X))

include h

/-- With a homotopy inverse from the discrete space, the component count is injective. -/
theorem componentCount_injective : Function.Injective (componentCount c) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  rw [← reducedMap_id a, ← reducedMap_eq_of_homotopic h, reducedMap_comp]
  suffices e : reducedMap c 0 a = 0 by rw [e, map_zero]
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  rw [componentCount_reducedClass] at ha
  rw [reducedMap_reducedClass, reducedClass_eq_zero]
  refine ⟨0, ?_⟩
  rw [map_zero]
  refine (chainCount_id_injective (ι := ι) ?_).symm
  show chainCount (ContinuousMap.id ι) (pushChain c 0 z.1) = chainCount (ContinuousMap.id ι) 0
  rw [chainCount_pushChain, map_zero, ContinuousMap.id_comp, ha]

/-- With a homotopy inverse from a discrete space there is no reduced homology in positive
degree. -/
theorem subsingleton_reducedHomology_of_discreteModel :
    Subsingleton (ReducedHomology X (n + 1)) := by
  have : Subsingleton (singularHomology (n + 1) ι) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) (n + 1)
        (ModuleCat.of ℤ ℤ) (TopCat.of ι) n.succ_ne_zero)
  have : Subsingleton (ReducedHomology ι (n + 1)) :=
    (reducedHomologyEquiv ι n).injective.subsingleton
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  rw [← reducedMap_id a, ← reducedMap_eq_of_homotopic h, reducedMap_comp,
    Subsingleton.elim (reducedMap c _ a) 0, map_zero]


omit h in
/-- With a section, every finitely supported function of total zero is the count of a class. -/
theorem exists_componentCount_eq (hs : ∀ i, c (s i) = i) (m : ι →₀ ℤ)
    (hm : (m.sum fun _ a ↦ a) = 0) : ∃ y, componentCount c y = m := by
  let pt : ι → singularChains X 0 := fun i ↦
    SingularSimplex.toChain (ContinuousMap.const _ (s i) : SingularSimplex X 0)
  let z := m.sum fun i a ↦ a • pt i
  have hz : z ∈ reducedCycles X 0 := by
    show chainAugmentation X z = 0
    simp only [z, map_finsuppSum, map_zsmul, pt, chainAugmentation_toChain, smul_eq_mul, mul_one]
    exact hm
  refine ⟨reducedClass ⟨z, hz⟩, ?_⟩
  rw [componentCount_reducedClass]
  simp only [z, map_finsuppSum, map_zsmul, pt, chainCount_toChain, ContinuousMap.const_apply, hs,
    smul_single, smul_eq_mul, mul_one]
  exact Finsupp.sum_single m

end Canon
