/-
Tests of the finite disjoint unions of disks in a manifold.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Retractive
import Canon.AlgebraicTopology.FactorizationHomology.TopologicalChiral
import Canon.Lemmas.Links2.DiskOpens
import Canon.Lemmas.Manifold.BallChart
import Canon.Published2.DiskOpens
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests of the finite disjoint unions of disks in a manifold
-/

namespace Published2.DiskOpens.Sanity

open Function Metric Set TopologicalSpace
open scoped Manifold ContDiff

section Topological

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {U V : Opens M}

/-- The empty set is the disjoint union of no disks. -/
theorem bot_mem : (⊥ : Opens ℝ) ∈ diskUnions 1 ℝ :=
  bot_mem_diskUnions

/-- The whole space `ℝⁿ` is one disk. -/
theorem top_mem : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ∈ diskUnions n _ :=
  mem_diskUnions_of_homeomorph (Homeomorph.Set.univ _)

/-- Five points are a disjoint union of disks of dimension zero. -/
theorem five_points_mem : (⊤ : Opens (Fin 5)) ∈ diskUnions 0 (Fin 5) :=
  mem_diskUnions_of_finite (fun i => ⟨{i}, isOpen_discrete _⟩)
    (fun i j h => Opens.coe_disjoint.1 (by simpa using h)) (by ext; simp)
    fun i => ⟨@Homeomorph.homeomorphOfUnique _ _ _ _ (Set.uniqueSingleton i) _⟩

/-- Infinitely many disks are not allowed: the natural numbers are no finite disjoint union of
points. -/
theorem nat_not_mem : (⊤ : Opens ℕ) ∉ diskUnions 0 ℕ := by
  rintro ⟨k, ⟨e⟩⟩
  have h : Finite (⊤ : Opens ℕ) := Finite.of_equiv _ e.symm.toEquiv
  exact Set.infinite_univ (α := ℕ) (Set.toFinite _)

/-- The disks have the dimension `n`: the line is no disjoint union of points. -/
theorem line_not_mem : (⊤ : Opens ℝ) ∉ diskUnions 0 ℝ := by
  rintro ⟨k, ⟨e⟩⟩
  have h : Finite (⊤ : Opens ℝ) := Finite.of_equiv _ e.symm.toEquiv
  exact Set.infinite_univ (α := ℝ) (Set.toFinite _)

/-- A compact disjoint union of disks of positive dimension is empty. -/
theorem eq_bot_of_isCompact (hn : n ≠ 0) (hU : U ∈ diskUnions n M) (h : IsCompact (U : Set M)) :
    U = ⊥ := by
  obtain ⟨k, ⟨e⟩⟩ := hU
  have := isCompact_iff_compactSpace.1 h
  have : CompactSpace (Fin k × EuclideanSpace ℝ (Fin n)) := e.compactSpace
  by_contra hb
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty U).1 hb
  have h1 : CompactSpace (EuclideanSpace ℝ (Fin n)) := by
    have h2 := isCompact_range (continuous_snd : Continuous (Prod.snd :
      Fin k × EuclideanSpace ℝ (Fin n) → _))
    have : Nonempty (Fin k) := ⟨(e ⟨x, hx⟩).1⟩
    rw [Prod.snd_surjective.range_eq] at h2
    exact ⟨h2⟩
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  exact not_compactSpace_iff.2 inferInstance h1

/-- The order of `Disj(M)` is inclusion. -/
theorem le_iff (A B : diskUnions n M) : A ≤ B ↔ ((A : Opens M) : Set M) ⊆ (B : Opens M) :=
  Iff.rfl

/-- The set that indexes the disks may be any finite set. -/
theorem mem_iff_finite : U ∈ diskUnions n M ↔ ∃ (S : Type) (_ : Finite S)
    (_ : TopologicalSpace S) (_ : DiscreteTopology S),
      Nonempty (U ≃ₜ S × EuclideanSpace ℝ (Fin n)) := by
  refine ⟨fun ⟨k, h⟩ => ⟨Fin k, inferInstance, inferInstance, inferInstance, h⟩, ?_⟩
  rintro ⟨S, _, _, _, ⟨e⟩⟩
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin S
  exact ⟨k, ⟨e.trans ((Homeomorph.mk f).prodCongr (.refl _))⟩⟩

/-- The members of `Disj(M)` are the disk unions of the library's theory of sections. -/
theorem isDiskUnion_iff : U.IsDiskUnion n ↔ U ∈ diskUnions n M :=
  exists_congr fun _ => Nonempty.congr
    (fun e => e.trans
      ((Homeomorph.refl _).prodCongr (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph))
    fun e => e.trans ((Homeomorph.refl _).prodCongr (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph)

/-- The partially ordered set `Disj(M)` is that of the library's theory of topological chiral
homology. -/
theorem nonempty_orderIso : Nonempty (Topology.DisjointDisks n M ≃o diskUnions n M) :=
  ⟨{ toFun := fun A => ⟨⟨A.1, A.2.1⟩, A.2.2⟩
     invFun := fun A => ⟨A.1, A.1.2, A.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_rel_iff' := Iff.rfl }⟩

end Topological

section Smooth

/-- The complement of a point in a sphere is a smooth disk. -/
theorem compl_singleton_mem {n : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (⟨{v}ᶜ, isOpen_compl_singleton⟩ : Opens _) ∈ smoothDiskUnions (𝓡 n) n
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := mem_smoothDiskUnions_of_chart (e := stereographic' n v)
    (IsManifold.subset_maximalAtlas ⟨v, rfl⟩) (stereographic'_target v)
  convert h
  exact (stereographic'_source v).symm

/-- The whole circle is no disjoint union of disks, although it is a union of two disks. -/
theorem circle_not_mem : (⊤ : Opens (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∉
    smoothDiskUnions (𝓡 1) 1 (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro h
  have h1 := eq_bot_of_isCompact one_ne_zero (smoothDiskUnions_subset h) isCompact_univ
  have h2 : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact top_ne_bot h1

/-- An open ball of `ℝⁿ` is a smooth disk. -/
theorem ball_mem {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (⟨ball c r, isOpen_ball⟩ : Opens _) ∈ smoothDiskUnions (𝓡 n) n (EuclideanSpace ℝ (Fin n)) := by
  refine mem_smoothDiskUnions_iff_exists_isLocalDiffeomorph.2 ⟨1,
    fun _ => OpenPartialHomeomorph.univBall c r, fun _ x => ?_, fun _ x y h => ?_,
    fun i j h => (h (Subsingleton.elim i j)).elim, ?_⟩
  · exact (Manifold.partialDiffeomorphUnivBall c hr).isLocalDiffeomorphAt _ _ _
      (by simp [Manifold.partialDiffeomorphUnivBall])
  · exact (OpenPartialHomeomorph.univBall c r).injOn (by simp) (by simp) h
  · rw [iUnion_const, ← image_univ, ← OpenPartialHomeomorph.univBall_source c r,
      OpenPartialHomeomorph.image_source_eq_target, OpenPartialHomeomorph.univBall_target c hr]
    rfl

/-- The union of two disjoint open balls of `ℝⁿ` is a smooth disjoint union of disks. -/
theorem sup_ball_mem {n : ℕ} (c d : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : r + s ≤ dist c d) : (⟨ball c r, isOpen_ball⟩ ⊔ ⟨ball d s, isOpen_ball⟩ : Opens _) ∈
      smoothDiskUnions (𝓡 n) n (EuclideanSpace ℝ (Fin n)) :=
  sup_mem_smoothDiskUnions (ball_mem c hr) (ball_mem d hs)
    (Opens.coe_disjoint.1 (ball_disjoint_ball h))

/-- Every point of a smooth manifold without boundary lies in a smooth disk. -/
theorem exists_mem {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (x : M) :
    ∃ U ∈ smoothDiskUnions (𝓡 n) n M, x ∈ U := by
  obtain ⟨i, hi, hinj, hx⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin n)) x
  exact ⟨hi.image, mem_smoothDiskUnions_iff_exists_isLocalDiffeomorph.2 ⟨1, fun _ => i,
    fun _ => hi, fun _ => hinj, fun i j h => (h (Subsingleton.elim i j)).elim, iUnion_const _⟩,
    0, hx⟩

end Smooth

end Published2.DiskOpens.Sanity
