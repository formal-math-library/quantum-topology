/-
Tests for the skein relations of a ribbon category and for the classes of ribbon graphs.
-/
import Canon.Published2.RibbonSkein.Relations
import Canon.Skein.Module.RibbonCoefficients.Sanity

/-!
# Tests for skein relations and classes of ribbon graphs

* The skein module is the free module on isotopy classes divided by the submodule of skein
  relations, and the class of a graph is the image of its basis vector.
* A combination of isotopy classes is a skein relation exactly when the same combination of classes
  in the skein module is zero.  Instances in an oriented cube are relations, and every submodule
  that contains the instances contains the relations.
* Values: in space the unknot coloured by a vector space `W` minus `dim W` times the empty graph is
  a relation.  The empty graph alone is none for a pointed category over `ℤ/2`, so neither the whole
  free module nor the zero submodule is the submodule of relations.  For an automorphism which is no
  ribbon structure there are no relations.
* Isotopic graphs have one class, the classes span the skein module, and in space the class of the
  unknot is its dimension times the class of the empty graph.
-/

namespace Published2.RibbonSkein.RelationsSanity

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB _root_.RibbonSkein
  _root_.RibbonSkein.RibbonCoefficientsSanity
open scoped Manifold ContDiff

variable {k : Type*} [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [Preadditive V] [Linear k V] [MonoidalPreadditive V]
  [MonoidalLinear k V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {θ : 𝟭 V ≅ 𝟭 V}

/-! ### The submodule of relations -/

/-- Test. The skein module is the quotient of the free module on the isotopy classes of ribbon
graphs by the submodule of skein relations. -/
theorem skeinModule_eq (θ : 𝟭 V ≅ 𝟭 V) (o : Manifold.Orientation I M) :
    skeinModule k θ o =
      ((EmbeddedRibbonGraph.Class V o →₀ k) ⧸ Published2.RibbonSkein.relationSubmodule k θ o) :=
  rfl

/-- Test. The combination of the isotopy classes of an instance of the skein relation, in any
oriented coordinate cube, is a skein relation. -/
theorem sum_single_mem {n : ℕ} {c : Fin n → k} {T : Fin n → InManifold V o}
    {β : ℝ × ℝ × ℝ → M} {X Y : FreeMonoidalCategory (V × Bool)}
    {D : Fin n → RibbonDiagramB V X Y} (h : IsRelationInstance θ o c T β D) :
    ∑ i, Finsupp.single (EmbeddedRibbonGraph.Class.mk (T i)) (c i) ∈
      Published2.RibbonSkein.relationSubmodule k θ o :=
  Submodule.subset_span (sum_single_mem_relations h)

/-- Test. A submodule which contains the combination of every instance of the skein relation
contains all skein relations. -/
theorem relationSubmodule_le (N : Submodule k (EmbeddedRibbonGraph.Class V o →₀ k))
    (hN : ∀ (n : ℕ) (c : Fin n → k) (T : Fin n → InManifold V o) (β : ℝ × ℝ × ℝ → M)
      (X Y : FreeMonoidalCategory (V × Bool)) (D : Fin n → RibbonDiagramB V X Y),
      IsRelationInstance θ o c T β D →
        ∑ i, Finsupp.single (EmbeddedRibbonGraph.Class.mk (T i)) (c i) ∈ N) :
    Published2.RibbonSkein.relationSubmodule k θ o ≤ N := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, c, T, β, X, Y, D, h, rfl⟩
  exact hN n c T β X Y D h

/-- Test. A combination of isotopy classes of ribbon graphs is a skein relation exactly when the
same combination of their classes in the skein module is zero. -/
theorem sum_single_mem_iff {ι : Type*} (s : Finset ι) (c : ι → k) (T : ι → InManifold V o) :
    ∑ i ∈ s, Finsupp.single (EmbeddedRibbonGraph.Class.mk (T i)) (c i) ∈
        Published2.RibbonSkein.relationSubmodule k θ o ↔
      ∑ i ∈ s, c i • Published2.RibbonSkein.graphClass k θ (T i) = 0 := by
  have h : skeinModule.toSkein k θ o
      (∑ i ∈ s, Finsupp.single (EmbeddedRibbonGraph.Class.mk (T i)) (c i)) =
      ∑ i ∈ s, c i • Published2.RibbonSkein.graphClass k θ (T i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Finsupp.single (EmbeddedRibbonGraph.Class.mk (T i)) (c i) =
      c i • Finsupp.single (EmbeddedRibbonGraph.Class.mk (T i)) (1 : k) by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, skeinModule.toSkein_single]
    rfl
  rw [← h]
  exact skeinModule.toSkein_eq_zero_iff.symm

/-- Value. For finite-dimensional vector spaces over a field `K`, with the trivial twist, the unknot
of space coloured by `W` minus `dim W` times the empty graph is a skein relation. -/
theorem unknot_sub_mem (K : Type) [Field K] (W : FGModuleCat K) :
    Finsupp.single (EmbeddedRibbonGraph.Class.mk (unknot W)) (1 : K) -
        Finsupp.single (EmbeddedRibbonGraph.Class.mk (emptyGraph (V := FGModuleCat K)))
          (Module.finrank K W : K) ∈
      Published2.RibbonSkein.relationSubmodule K (Iso.refl (𝟭 (FGModuleCat K)))
        spaceManifoldOrientation := by
  have h := (sum_single_mem_iff (k := K) (θ := Iso.refl (𝟭 (FGModuleCat K))) Finset.univ
    ![1, -(Module.finrank K W : K)] ![unknot W, emptyGraph]).2 (by
      rw [Fin.sum_univ_two]
      show (1 : K) • skeinModule.mk K _ (unknot W) +
        -(Module.finrank K W : K) • skeinModule.mk K _ emptyGraph = 0
      rw [mk_unknot_fgModuleCat, one_smul, neg_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at h
  simpa [sub_eq_add_neg] using h

/-- Non-example. For the pointed category of a bicharacter with values in `ℤ/2`, in any oriented
manifold and for any twist, the empty graph alone is not a skein relation. -/
theorem single_void_notMem {G : Type u} [AddCommGroup G]
    {b : TensorCat.Bicharacter G (ZMod 2)}
    (θ : 𝟭 (TensorCat.Pointed b) ≅ 𝟭 (TensorCat.Pointed b)) (o : Manifold.Orientation I M) :
    Finsupp.single (EmbeddedRibbonGraph.Class.mk (InManifold.void o)) 1 ∉
      Published2.RibbonSkein.relationSubmodule (ZMod 2) θ o := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_linearMap_mk_void_eq_one θ o
  have h0 : skeinModule.mk (ZMod 2) θ (InManifold.void o) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 h
  rw [h0, map_zero] at hφ
  exact zero_ne_one hφ

/-- Test. When `θ` is not a ribbon structure the submodule of skein relations is zero. -/
theorem relationSubmodule_eq_bot (hθ : ¬ TensorCat.IsRibbon θ) :
    Published2.RibbonSkein.relationSubmodule k θ o = ⊥ := by
  refine le_bot_iff.1 (relationSubmodule_le _ fun n c T β X Y D h => ?_)
  exact absurd h.isRibbon hθ

/-! ### Classes -/

/-- Test. The class of a ribbon graph is the image of the basis vector of its isotopy class in the
quotient by the skein relations. -/
theorem graphClass_eq_mkQ (T : InManifold V o) :
    Published2.RibbonSkein.graphClass k θ T =
      (Published2.RibbonSkein.relationSubmodule k θ o).mkQ
        (Finsupp.single (EmbeddedRibbonGraph.Class.mk T) 1) :=
  rfl

/-- Test. Isotopic ribbon graphs have the same class. -/
theorem graphClass_eq_of_isotopic {T T' : InManifold V o} (h : EmbeddedRibbonGraph.Isotopic T T') :
    Published2.RibbonSkein.graphClass k θ T = Published2.RibbonSkein.graphClass k θ T' :=
  mk_eq_mk_of_isotopic h

/-- Test. The classes of the ribbon graphs span the skein module. -/
theorem span_range_graphClass :
    Submodule.span k (Set.range
      (Published2.RibbonSkein.graphClass k θ : InManifold V o → skeinModule k θ o)) = ⊤ :=
  span_range_mk_eq_top

/-- Value. For finite-dimensional vector spaces over a field `K`, with the trivial twist, the class
of the unknot of space coloured by `W` is `dim W` times the class of the empty graph. -/
theorem graphClass_unknot (K : Type) [Field K] (W : FGModuleCat K) :
    Published2.RibbonSkein.graphClass K (Iso.refl (𝟭 (FGModuleCat K))) (unknot W) =
      (Module.finrank K W : K) •
        Published2.RibbonSkein.graphClass K (Iso.refl (𝟭 (FGModuleCat K))) emptyGraph :=
  mk_unknot_fgModuleCat K W

/-- Value. For the pointed category of a bicharacter with values in `ℤ/2` the class of the empty
graph is not zero, in any oriented manifold and for any twist. -/
theorem graphClass_void_ne_zero {G : Type u} [AddCommGroup G]
    {b : TensorCat.Bicharacter G (ZMod 2)}
    (θ : 𝟭 (TensorCat.Pointed b) ≅ 𝟭 (TensorCat.Pointed b)) (o : Manifold.Orientation I M) :
    Published2.RibbonSkein.graphClass (ZMod 2) θ (InManifold.void o) ≠ 0 := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_linearMap_mk_void_eq_one θ o
  have h0 : skeinModule.mk (ZMod 2) θ (InManifold.void o) = 0 := h
  rw [h0, map_zero] at hφ
  exact zero_ne_one hφ

end Published2.RibbonSkein.RelationsSanity
