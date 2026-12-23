/-
Tests for disk unions.
-/
import Canon.FactorizationHomology.DiskOperad.Sanity
import Canon.FactorizationHomology.Models.DisksOver
import Canon.Lemmas.FurtherTheory.FactorizationHomology.SphereGluing
import Canon.Published3.FactorizationHomology.DiskUnions

/-!
# Tests for disk unions

* The empty space, `ℝ^n`, its open balls and the disjoint unions of disk unions are disk unions.  The
  number of disks is determined by the space.  The disk unions of dimension zero are the finite
  discrete spaces.
* A compact space with a point is no disk union in positive dimension, nor are infinitely many disks
  or the punctured space.
* A manifold is an object of the ∞-category of disks, and in the image of its inclusion in
  manifolds, exactly when it is a disk union; the subcategory is full.
* The objects of the disks over `M` are the embeddings of disk unions in `M`.  They form a full
  subcategory of the slice, in which the embeddings over `M` are morphisms.
-/

namespace Published3

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology

/-! ### Disk unions -/

section Spaces

variable {n : ℕ}

/-- Example. The empty space is a disk union, of no copies of `ℝ^n`. -/
theorem isDiskUnion_empty (n : ℕ) : IsDiskUnion n PEmpty.{u + 1} :=
  ⟨0, ⟨@Homeomorph.empty _ _ _ _ _ _⟩⟩

/-- Example. Euclidean space is a disk union. -/
theorem isDiskUnion_euclideanSpace (n : ℕ) : IsDiskUnion n (EuclideanSpace ℝ (Fin n)) :=
  ⟨1, ⟨(Homeomorph.uniqueProd _ _).symm⟩⟩

/-- Property. Being a disk union is invariant under homeomorphisms. -/
theorem IsDiskUnion.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : IsDiskUnion n X) (e : Y ≃ₜ X) : IsDiskUnion n Y := by
  obtain ⟨m, ⟨f⟩⟩ := h
  exact ⟨m, ⟨e.trans f⟩⟩

/-- Example. An open ball of Euclidean space is a disk union. -/
theorem isDiskUnion_ball (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IsDiskUnion n (Metric.ball c r) :=
  (isDiskUnion_euclideanSpace n).of_homeomorph <|
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target c hr).symm).trans <|
      (OpenPartialHomeomorph.univBall c r).toHomeomorphSourceTarget.symm.trans <|
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source c r)).trans
          (Homeomorph.Set.univ _)

/-- Property. The number of copies of `ℝ^n` is determined by the space. -/
theorem IsDiskUnion.existsUnique {X : Type*} [TopologicalSpace X] (h : IsDiskUnion n X) :
    ∃! m : ℕ, Nonempty (X ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨m, ⟨e⟩⟩ := h
  exact ⟨m, ⟨e⟩, fun l ⟨f⟩ => nonempty_homeomorph_fin_prod_euclidean_iff.1 ⟨f.symm.trans e⟩⟩

/-- Property. A disk union is a finitary manifold. -/
theorem IsDiskUnion.isFinitaryManifold {X : Type} [TopologicalSpace X] (h : IsDiskUnion n X) :
    IsFinitaryManifold n X := by
  obtain ⟨m, ⟨e⟩⟩ := h
  exact (isFinitaryManifold_fin_prod_euclidean m n).of_homeomorph e.symm

/-- Property. The disjoint union of two disk unions is a disk union. -/
theorem IsDiskUnion.sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsDiskUnion n X) (hY : IsDiskUnion n Y) : IsDiskUnion n (X ⊕ Y) := by
  obtain ⟨k, ⟨e⟩⟩ := hX
  obtain ⟨l, ⟨f⟩⟩ := hY
  exact ⟨k + l, ⟨(e.sumCongr f).trans (Homeomorph.sumProdDistrib.symm.trans
    (finSumFinEquiv.toHomeomorphOfDiscrete.prodCongr (.refl _)))⟩⟩

/-- Non-example. In positive dimension a compact space with a point is not a disk union. -/
theorem not_isDiskUnion_of_compactSpace (hn : 0 < n) (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] : ¬ IsDiskUnion n X := by
  rintro ⟨m, ⟨e⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : CompactSpace (Fin m × EuclideanSpace ℝ (Fin n)) := e.compactSpace
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := isCompact_range (f := fun y : Fin m × EuclideanSpace ℝ (Fin n) => y.2) continuous_snd
  rw [Set.range_eq_univ.2 fun y => ⟨((e x).1, y), rfl⟩] at h
  exact noncompact_univ _ h

/-- Property. In dimension zero the disk unions are the finite discrete spaces. -/
theorem isDiskUnion_zero_iff {X : Type*} [TopologicalSpace X] :
    IsDiskUnion 0 X ↔ Finite X ∧ DiscreteTopology X := by
  have : Unique (EuclideanSpace ℝ (Fin 0)) := Unique.mk' _
  constructor
  · rintro ⟨m, ⟨e⟩⟩
    exact ⟨.of_equiv _ e.toEquiv.symm, e.isEmbedding.discreteTopology⟩
  · rintro ⟨_, _⟩
    exact ⟨Nat.card X, ⟨((Finite.equivFin _).trans
      (Equiv.prodUnique _ _).symm).toHomeomorphOfDiscrete⟩⟩

/-- Non-example. The disjoint union of infinitely many copies of `ℝ^n` is not a disk union. -/
theorem not_isDiskUnion_nat_prod : ¬ IsDiskUnion n (ℕ × EuclideanSpace ℝ (Fin n)) := fun h =>
  not_isFinitaryManifold_nat_prod_euclidean n h.isFinitaryManifold

/-- Non-example. The space `ℝ^n` without the origin is not a disk union for `n ≥ 2`, although it is
an open subset of `ℝ^n`. -/
theorem not_isDiskUnion_punctured (hn : 2 ≤ n) :
    ¬ IsDiskUnion n {x : EuclideanSpace ℝ (Fin n) // x ≠ 0} := fun ⟨m, ⟨e⟩⟩ =>
  (Mfld.isEmpty_homeomorph_punctured hn m).false e

end Spaces

/-! ### The ∞-category of disks -/

variable {n : ℕ}

/-- Property. A manifold is an object of the ∞-category of disks exactly when it is a disk union. -/
theorem mfldVertex_mem_diskUnions_iff (M : Mfld.{u} n) :
    IsFactorizationHomology.mfldVertex n M ∈ (diskUnions n).obj (op ⦋0⦌) ↔ IsDiskUnion n M :=
  pt_mem_diskOp_iff M

/-- Non-example. The circle is not an object of the ∞-category of disks. -/
theorem circle_notMem_diskUnions :
    IsFactorizationHomology.mfldVertex 1 (⟨.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      FurtherTheory.isFinitaryManifold_sphere 1⟩ : Mfld.{0} 1) ∉ (diskUnions 1).obj (op ⦋0⦌) :=
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  fun h => not_isDiskUnion_of_compactSpace one_pos
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ((mfldVertex_mem_diskUnions_iff _).1 h)

/-- Property. The ∞-category of disks is a full subcategory: a simplex of manifolds belongs to it as
soon as its vertices do. -/
theorem diskUnions_eq_fullSubcomplex (n : ℕ) :
    diskUnions.{u} n = fullSubcomplex _ {x | x ∈ (diskUnions n).obj (op ⦋0⦌)} := by
  ext Δ x
  exact mem_diskOp_iff_forall_vertex x.1

/-- Property. The image of the inclusion contains the manifolds that are disk unions. -/
theorem mem_range_diskInclusion_iff (M : Mfld.{u} n) :
    IsFactorizationHomology.mfldVertex n M ∈ Set.range ((diskInclusion n).app (op ⦋0⦌)) ↔
      IsDiskUnion n M := by
  rw [← mfldVertex_mem_diskUnions_iff]
  exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- Example. The line is in the image of the inclusion. -/
theorem line_mem_range_diskInclusion :
    IsFactorizationHomology.mfldVertex 1 (Mfld.euclidean.{0} 1) ∈
      Set.range ((diskInclusion 1).app (op ⦋0⦌)) :=
  (mem_range_diskInclusion_iff _).2 ⟨1, ⟨Homeomorph.ulift.trans (Homeomorph.uniqueProd _ _).symm⟩⟩

/-! ### Disks over a manifold -/

open IsFactorizationHomology in
/-- Property. The objects of the disks over `M` are the embeddings in `M` of disk unions. -/
theorem mem_diskUnionsOver_iff {M : Mfld.{u} n}
    (k : (altSliceOver (SSet.yonedaEquiv.symm (mfldVertex n M))) _⦋0⦌) :
    k ∈ (diskUnionsOver n M).obj (op ⦋0⦌) ↔
      ∃ (D : Mfld.{u} n) (φ : D ⟶ M), IsDiskUnion n D ∧ k = sliceVertex φ := by
  constructor
  · intro hk
    obtain ⟨D, φ, hD, h⟩ := exists_eq_diskVertex ⟨k, hk⟩
    exact ⟨D, φ, (pt_mem_diskOp_iff D).1 hD, congrArg Subtype.val h⟩
  · rintro ⟨D, φ, hD, rfl⟩
    exact (diskVertex φ ((pt_mem_diskOp_iff D).2 hD)).2

/-- Property. The disks over `M` are a full subcategory of the slice over `M`. -/
theorem diskUnionsOver_eq_fullSubcomplex (M : Mfld.{u} n) :
    diskUnionsOver n M = fullSubcomplex _ {x | x ∈ (diskUnionsOver n M).obj (op ⦋0⦌)} := by
  ext Δ x
  refine (mem_diskOp_iff_forall_vertex _).trans (forall_congr' fun v => ?_)
  rw [← NatTrans.naturality_apply]
  rfl

/-- Property. An embedding `f : D' → D` of disk unions, followed by an embedding of `D` in `M`, is a
morphism of disks over `M`. -/
theorem exists_edge_mem_diskUnionsOver {D' D M : Mfld.{u} n} (f : D' ⟶ D) (φ : D ⟶ M)
    (hD' : IsDiskUnion n D') (hD : IsDiskUnion n D) :
    ∃ e ∈ (diskUnionsOver n M).obj (op ⦋1⦌), ((altSliceOver.forget _).app _ e).1 =
      (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  obtain ⟨e, he⟩ := IsFactorizationHomology.exists_edge_diskVertex f φ
    ((pt_mem_diskOp_iff D').2 hD') ((pt_mem_diskOp_iff D).2 hD)
  exact ⟨e.edge.1, e.edge.2, congrArg Subtype.val he⟩

/-- Example. The line is a disk over itself. -/
theorem exists_diskUnionsOver_line :
    ∃ k ∈ (diskUnionsOver 1 (Mfld.euclidean.{0} 1)).obj (op ⦋0⦌), (altSliceOver.forget _).app _ k =
      IsFactorizationHomology.mfldVertex 1 (Mfld.euclidean.{0} 1) :=
  ⟨_, (mem_diskUnionsOver_iff _).2
    ⟨_, 𝟙 _, ⟨1, ⟨Homeomorph.ulift.trans (Homeomorph.uniqueProd _ _).symm⟩⟩, rfl⟩,
    IsFactorizationHomology.forget_app_sliceVertex _⟩

end Published3
