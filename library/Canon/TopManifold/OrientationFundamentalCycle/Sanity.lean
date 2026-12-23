/-
Tests for fundamental cycles of oriented topological manifolds.
-/
import Canon.TopManifold.OrientationFundamentalCycle
import Canon.TopManifold.ROrientation.Sanity
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.TopManifold.ChainCoefficient
import Canon.Lemmas.TopManifold.CircleCycle
import Canon.Lemmas.TopManifold.Closed

/-!
# Tests for `TopManifold.OrientationFundamentalCycle`

* A fundamental cycle is the same thing, up to boundaries, as a class of `H_n(M; ℤ)` which goes
  to `μ_x` at every point (`restrict_class`, `nonempty_orientationFundamentalCycle_iff`).
* The loop once round the circle is a fundamental cycle for the orientation that it induces, and
  twice the loop and the reversed loop are none (`exists_orientationFundamentalCycle_circle`,
  `chain_ne_two_smul_circleChain`, `chain_ne_neg_circleChain`).
* On a space without boundary its class is a relative fundamental class
  (`isRelativeFundamentalClass_ofChain`).
* A manifold which is not compact has none (`isEmpty_orientationFundamentalCycle_euclidean`).
* The class of a fundamental cycle of a closed manifold is unique
  (`ofChain_eq_of_isClosedManifold`).
* A homeomorphism carries fundamental cycles to fundamental cycles of the transported
  orientation (`exists_orientationFundamentalCycle_map`).
-/

namespace TopManifold

namespace OrientationFundamentalCycleTests

open CategoryTheory Opposite Simplicial AlgebraicTopology Set

variable {n : ℕ} {M : Type} [TopologicalSpace M] {μ : ROrientation ℤ n M}

/-- A cycle relative to the empty set is one relative to any set equal to it. -/
theorem isCycleModulo_of_eq_empty (c : OrientationFundamentalCycle μ) (B : Set M) (hB : B = ∅) :
    IsCycleModulo ℤ univ B (subset_univ _) n c.chain := by
  subst hB
  exact c.isCycle

/-- **Property.**  The class in `H_n(M; ℤ)` of a fundamental cycle restricts to `μ_x` at every
point. -/
theorem restrict_class (c : OrientationFundamentalCycle μ) (x : M) :
    (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ x)) n).hom
        (relativeHomology.ofChain ℤ univ (univ : Set M)ᶜ (subset_univ _) n c.chain) =
      (μ.toFun x).val :=
  (restrict_ofChain_univ x (isCycleModulo_of_eq_empty c _ compl_univ)).trans (c.class_at x)

/-- **The definition in the form of the source.**  There is a fundamental cycle exactly when
some class of `H_n(M; ℤ)` goes to `μ_x` at every point `x`. -/
theorem nonempty_orientationFundamentalCycle_iff :
    Nonempty (OrientationFundamentalCycle μ) ↔ ∃ z : homologyAlong ℤ (univ : Set M) n,
      ∀ x, (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ x)) n).hom z =
        (μ.toFun x).val := by
  refine ⟨fun ⟨c⟩ => ⟨_, restrict_class c⟩, fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨y, hy, rfl⟩ := exists_cycleClass ℤ n z
  obtain ⟨c, rfl⟩ := toRelativeChainComplex_f_surjective (univ : Set M) (univ : Set M)ᶜ
    (subset_univ _) n ℤ y
  have hc : IsCycleModulo ℤ univ (univ : Set M)ᶜ (subset_univ _) n c := hy
  have h0 : ∀ B : Set M, (univ : Set M)ᶜ = B → IsCycleModulo ℤ univ B (subset_univ _) n c := by
    rintro _ rfl
    exact hc
  exact ⟨⟨c, h0 _ compl_univ, fun x => (restrict_ofChain_univ x hc).symm.trans (hz x)⟩⟩

/-- **Compatibility.**  If `M` has empty boundary, the class of a fundamental cycle for `μ` is a
relative fundamental class for any orientation `μ'` of the interior which corresponds to `μ`
under the inclusion. -/
theorem isRelativeFundamentalClass_ofChain (hB : manifoldBoundary n M = ∅)
    (c : OrientationFundamentalCycle μ) (μ' : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ)
    (hμ : ∀ x : ↥(manifoldBoundary n M)ᶜ, (relativeHomology.map ℤ
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary n M)ᶜ, M))
      (subset_univ ({x}ᶜ : Set ↥(manifoldBoundary n M)ᶜ)) (subset_univ ({(x : M)}ᶜ : Set M))
      (mapsTo_univ _ _) (fun _ hy hyx => hy (Subtype.ext hyx)) n).hom (μ'.toFun x).val =
        (μ.toFun x).val) :
    IsRelativeFundamentalClass μ'
      (relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c.chain) := by
  intro x
  rw [hμ x, ← c.class_at x]
  unfold relativeHomology.ofChain
  refine (relativeHomology.map_cycleClass ℤ (subset_univ _) n (ContinuousMap.id M)
    (subset_univ _) (mapsTo_univ _ _) _ _ (isCycleModulo_of_eq_empty c _ hB)).trans ?_
  rw [show restrictPair (ContinuousMap.id M) (mapsTo_univ _ _ :
    MapsTo (ContinuousMap.id M) univ univ) = ContinuousMap.id _ from rfl, singularChainMap_id]
  rfl

/-- **Property.**  The boundary of a fundamental cycle vanishes as a chain of `M`. -/
theorem d_chain_eq_zero {m : ℕ} {N : Type} [TopologicalSpace N] {ν : ROrientation ℤ (m + 1) N}
    (c : OrientationFundamentalCycle ν) :
    ((singularChainComplexB ℤ (univ : Set N)).d (m + 1) m).hom c.chain = 0 :=
  d_eq_zero_of_isCycleModulo_univ_compl (isCycleModulo_of_eq_empty c _ compl_univ)

/-- **Property.**  The class at a point of a fundamental cycle generates the local homology. -/
theorem span_class_at_eq_top (c : OrientationFundamentalCycle μ) (x : M) :
    Submodule.span ℤ {relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) n c.chain} = ⊤ := by
  rw [c.class_at x]
  exact (μ.toFun x).span_eq_top

/-- **Uniqueness.**  Two fundamental cycles of a closed manifold of positive dimension have the
same homology class. -/
theorem ofChain_eq_of_isClosedManifold {m : ℕ} {N : Type} [TopologicalSpace N]
    (hN : IsClosedManifold (m + 1) N) {ν : ROrientation ℤ (m + 1) N}
    (c c' : OrientationFundamentalCycle ν) :
    relativeHomology.ofChain ℤ univ (univ : Set N)ᶜ (subset_univ _) (m + 1) c.chain =
      relativeHomology.ofChain ℤ univ (univ : Set N)ᶜ (subset_univ _) (m + 1) c'.chain := by
  have := hN.1
  exact ofChain_univ_eq_of_forall_point
    (isClosedManifold_iff_isTopologicalManifold.1 hN).1
    (isCycleModulo_of_eq_empty c _ compl_univ) (isCycleModulo_of_eq_empty c' _ compl_univ)
    fun x => (c.class_at x).trans (c'.class_at x).symm

/-- **Non-example.**  Euclidean space of positive dimension, which is not compact, has no
fundamental cycle: a finite chain misses some point. -/
theorem isEmpty_orientationFundamentalCycle_euclidean (m : ℕ)
    (ν : ROrientation ℤ (m + 1) (EuclideanSpace ℝ (Fin (m + 1)))) :
    IsEmpty (OrientationFundamentalCycle ν) := by
  refine ⟨fun c => ?_⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let F := singularChainLinearEquivFinsupp ℤ (univ : Set E) (m + 1) c.chain
  let val : C(↥(univ : Set E), E) := ⟨Subtype.val, continuous_subtype_val⟩
  let K : Set E := ⋃ σ ∈ F.support,
    range (val.comp (TopCat.toSSetObjEquiv (TopCat.of ↥(univ : Set E)) (op ⦋m + 1⦌) σ))
  have hK : IsCompact K :=
    F.support.isCompact_biUnion fun σ _ => isCompact_range (ContinuousMap.continuous _)
  obtain ⟨x, hx⟩ : ∃ x : E, x ∉ K := by
    by_contra h
    exact noncompact_univ E ((eq_univ_of_forall fun x => not_not.1 fun hx => h ⟨x, hx⟩) ▸ hK)
  have h0 : ((toRelativeChainComplex ℤ (univ : Set E) {x}ᶜ (subset_univ _)).f (m + 1)).hom
      c.chain = 0 := by
    rw [singularChain_eq_sum_smul_ofSimplex ℤ (m + 1) c.chain, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    let s := val.comp (TopCat.toSSetObjEquiv (TopCat.of ↥(univ : Set E)) (op ⦋m + 1⦌) σ)
    have hs : ∀ t, s t ∈ ({x}ᶜ : Set E) := fun t ht =>
      hx (mem_iUnion₂.2 ⟨σ, hσ, t, ht⟩)
    refine ((((toRelativeChainComplex ℤ (univ : Set E) {x}ᶜ (subset_univ _)).f (m + 1)).hom).map_smul
      _ _).trans ?_
    suffices h : ((toRelativeChainComplex ℤ (univ : Set E) {x}ᶜ (subset_univ _)).f (m + 1)).hom
        (singularChainComplexB.ofSimplex ℤ (m + 1)
          (TopCat.toSSetObjEquiv (TopCat.of ↥(univ : Set E)) (op ⦋m + 1⦌) σ)) = 0 by
      rw [h]; exact smul_zero _
    refine Eq.trans (congrArg _ ?_)
      (toRelativeChainComplex_inclusionChainMap_apply ℤ (univ : Set E) {x}ᶜ (subset_univ _)
        (m + 1) (singularChainComplexB.ofSimplex ℤ (m + 1) (corestrict s _ hs)))
    exact (inclusionChainMap_ofSimplex ℤ (univ : Set E) {x}ᶜ (subset_univ _) (m + 1) s hs).symm
  refine LocalOrientation.val_ne_zero (Homeomorph.refl E).toOpenPartialHomeomorph (mem_univ x)
    (ν.toFun x) ?_
  rw [← c.class_at x]
  unfold relativeHomology.ofChain
  rw [h0]
  exact cycleClass_zero ℤ (m + 1)

/-- **Property.**  A homeomorphism carries a fundamental cycle to one of the orientation that
it transports. -/
theorem exists_orientationFundamentalCycle_map {N : Type} [TopologicalSpace N]
    (c : OrientationFundamentalCycle μ) (f : M ≃ₜ N) (ν : ROrientation ℤ n N)
    (hν : ∀ x, (ν.toFun (f x)).val = (relativeHomology.map ℤ (f : C(M, N)) (subset_univ {x}ᶜ)
      (subset_univ {f x}ᶜ) (mapsTo_univ _ _) (show MapsTo (f : C(M, N)) ({x}ᶜ : Set M) ({f x}ᶜ : Set N) from fun _ hy h => hy (f.injective h)) n).hom
        (μ.toFun x).val) :
    ∃ c' : OrientationFundamentalCycle ν, c'.chain =
      ((singularChainMap ℤ (restrictPair (f : C(M, N))
        (mapsTo_univ _ _ : MapsTo (f : C(M, N)) univ univ))).f n).hom c.chain := by
  have push : ∀ {Y : Type} [TopologicalSpace Y] (g : C(M, Y)) (B : Set Y),
      IsCycleModulo ℤ univ B (subset_univ _) n
        (((singularChainMap ℤ (restrictPair g (mapsTo_univ g univ))).f n).hom c.chain) := by
    intro Y _ g B
    have h := isCycle_map ℤ (relativeChainMap ℤ g (empty_subset _) (subset_univ B)
      (mapsTo_univ g univ) (mapsTo_empty g B)) n _ c.isCycle
    have e := congrArg (fun φ => (φ.f n).hom c.chain) (toRelativeChainComplex_relativeChainMap ℤ g
      (empty_subset (univ : Set M)) (subset_univ B) (mapsTo_univ g univ) (mapsTo_empty g B))
    exact (congrArg (IsCycle ℤ _ n) e).mp h
  refine ⟨⟨_, push _ ∅, fun y => ?_⟩, rfl⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  have hx : IsCycleModulo ℤ univ {x}ᶜ (subset_univ _) n c.chain := by
    have h := push (ContinuousMap.id M) {x}ᶜ
    rw [show restrictPair (ContinuousMap.id M) (mapsTo_univ _ _ :
      MapsTo (ContinuousMap.id M) univ univ) = ContinuousMap.id _ from rfl,
      singularChainMap_id] at h
    exact h
  rw [hν x, ← c.class_at x]
  exact (relativeHomology.map_cycleClass ℤ (subset_univ _) n (f : C(M, N)) (subset_univ _)
    (mapsTo_univ _ _) (show MapsTo (f : C(M, N)) ({x}ᶜ : Set M) ({f x}ᶜ : Set N) from fun _ hy h => hy (f.injective h)) _ hx).symm

/-- The loop once round the circle is a cycle relative to the empty set. -/
theorem isCycleModulo_circleChain :
    IsCycleModulo ℤ univ (∅ : Set UnitAddCircle) (empty_subset _) 1 (circleChain ℤ ![0, 1]) :=
  isCycle_toRelativeChainComplex_circleChain_one ℤ ∅ (a := 0) (b := 1) (m := 1) (by norm_num)

/-- The circle has the orientation given at each point by the loop once round it. -/
theorem exists_rOrientation_circle :
    ∃ ν : ROrientation ℤ 1 UnitAddCircle, ∀ x, (ν.toFun x).val =
      relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) 1 (circleChain ℤ ![0, 1]) := by
  refine exists_rOrientation_of_isLocallyConsistent _
    (fun x => span_cycleClass_circleChain ℤ x) fun _ => ⟨univ, isOpen_univ, mem_univ _,
      relativeHomology.ofChain ℤ univ (univ : Set UnitAddCircle)ᶜ (subset_univ _) 1
        (circleChain ℤ ![0, 1]), fun y _ => ?_⟩
  exact restrict_ofChain_univ y
    (isCycle_toRelativeChainComplex_circleChain_one ℤ _ (a := 0) (b := 1) (m := 1) (by norm_num))

/-- **Example.**  The loop once round the circle is a fundamental cycle for an orientation. -/
theorem exists_orientationFundamentalCycle_circle :
    ∃ ν : ROrientation ℤ 1 UnitAddCircle,
      (∀ x, (ν.toFun x).val =
        relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) 1 (circleChain ℤ ![0, 1])) ∧
      ∃ c : OrientationFundamentalCycle ν, c.chain = circleChain ℤ ![0, 1] := by
  obtain ⟨ν, hν⟩ := exists_rOrientation_circle
  exact ⟨ν, hν, ⟨_, isCycleModulo_circleChain, fun x => (hν x).symm⟩, rfl⟩

/-- **Non-example.**  For the orientation induced by the loop once round the circle, the
reversed loop is no fundamental cycle. -/
theorem chain_ne_neg_circleChain (ν : ROrientation ℤ 1 UnitAddCircle)
    (hν : ∀ x, (ν.toFun x).val =
      relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) 1 (circleChain ℤ ![0, 1]))
    (c : OrientationFundamentalCycle ν) : c.chain ≠ -circleChain ℤ ![0, 1] := by
  intro h
  obtain ⟨Φ, hΦ⟩ := isClosedManifold_unitAddCircle.exists_chart (0 : UnitAddCircle)
  refine LocalOrientation.neg_val_ne Φ hΦ (ν.toFun 0) ?_
  exact (congrArg Neg.neg (hν 0)).trans
    ((ofChain_neg _ _ _ _ _).symm.trans ((congrArg _ h.symm).trans (c.class_at 0)))

/-- **Non-example.**  Twice the loop once round the circle is a fundamental cycle for no
orientation induced by that loop. -/
theorem chain_ne_two_smul_circleChain (ν : ROrientation ℤ 1 UnitAddCircle)
    (hν : ∀ x, (ν.toFun x).val =
      relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) 1 (circleChain ℤ ![0, 1]))
    (c : OrientationFundamentalCycle ν) :
    c.chain ≠ circleChain ℤ ![0, 1] + circleChain ℤ ![0, 1] := by
  intro h
  obtain ⟨Φ, hΦ⟩ := isClosedManifold_unitAddCircle.exists_chart (0 : UnitAddCircle)
  have hc := isCycle_toRelativeChainComplex_circleChain_one ℤ ({(0 : UnitAddCircle)}ᶜ)
    (a := 0) (b := 1) (m := 1) (by norm_num)
  have h1 : (ν.toFun 0).val = (ν.toFun 0).val + (ν.toFun 0).val := by
    conv_lhs => rw [← c.class_at 0, h]
    rw [hν 0]
    unfold relativeHomology.ofChain
    rw [map_add]
    exact cycleClass_add ℤ 1 _ _ hc hc
  exact LocalOrientation.val_ne_zero Φ hΦ (ν.toFun 0) (left_eq_add.1 h1)

end OrientationFundamentalCycleTests

end TopManifold
