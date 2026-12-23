/-
Tests for Moore spaces: spheres, the one-point and two-point spaces, spaces that are not Moore
spaces, and the dependence on the group and on the degree.
-/
import Canon.Topology.MooreSpace
import Canon.AlgebraicTopology.CellularHomology.BoundaryFormula
import Canon.Lemmas.CWComplex.HemiIcosahedronHomology
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularHomology.AugmentationIso
import Canon.Lemmas.SingularHomology.ReducedValues
import Canon.Lemmas.TopManifold.FlatModels
import Canon.Lemmas.Topology.CWComplex.Points
import Canon.Lemmas.Topology.CWComplex.Sphere
import Canon.Lemmas.Topology.MooreSuspension

/-!
# Tests for Moore spaces

* In a positive degree the notion is the classical one, in terms of the singular homology of
  Mathlib: `Topology.isMooreSpace_succ_iff`; in degree one it is that of a CW complex whose
  reduced integral homology is concentrated in degree one: `Topology.isMooreSpace_one_iff`.
  A Moore space of positive degree is path-connected, and a Moore space of degree zero is
  path-connected only when its group is trivial.
* The group of a Moore space is determined up to isomorphism, the degree is determined when the
  group is not trivial, and the notion is invariant under homeomorphisms and under isomorphisms
  of groups.
* Up to suspension the homology alone decides: the double suspension of a CW complex is a Moore
  space exactly when its reduced homology lies in one degree:
  `Topology.isMooreSpace_iteratedSuspension_two_iff`.
* The sphere `S^d` is a Moore space `M(ℤ, d)`, and it is a Moore space `M(G, n)` only for
  `n = d` and `G ≅ ℤ`; the circle is a Moore space although it is not simply connected.  The
  two-point space is the case `d = 0`.
* A one-point space is a Moore space for the trivial group only; the empty space is not a
  Moore space.
* The two-point space with the indiscrete topology has a cell structure by points and the
  homology of a point, but it is not Hausdorff and is not a Moore space.
* The six-vertex triangulation of the real projective plane is a Moore space `M(ℤ / 2, 1)`, and
  it is a Moore space `M(G, n)` only for `n = 1` and `G ≅ ℤ / 2`: the group is seen with its
  torsion.
-/

namespace Topology

open TopCat AlgebraicTopology

section Properties

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] {n m : ℕ}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a positive degree `n + 1` the notion is the classical one: a path-connected CW complex
whose singular homology is `G` in degree `n + 1` and zero in the other positive degrees, simply
connected when `n + 1 > 1`. -/
theorem isMooreSpace_succ_iff (G : Type*) [AddCommGroup G] (n : ℕ) (X : Type)
    [TopologicalSpace X] :
    IsMooreSpace G (n + 1) X ↔
      T2Space X ∧ Nonempty (CWComplex (Set.univ : Set X)) ∧ PathConnectedSpace X ∧
        Nonempty (((singularHomologyFunctor (ModuleCat ℤ) (n + 1)).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of X) ≃+ G) ∧
        (∀ k, k ≠ n → Subsingleton (((singularHomologyFunctor (ModuleCat ℤ) (k + 1)).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))) ∧
        (0 < n → SimplyConnectedSpace X) := by
  constructor
  · rintro ⟨hne, ht2, hcw, ⟨e⟩, hvan, hsc⟩
    have h0 := hvan 0 (Nat.succ_ne_zero n).symm
    refine ⟨ht2, hcw, pathConnectedSpace_of_subsingleton_reducedSingularHomology_zero ℤ X h0,
      ⟨(reducedSingularHomologySuccLinearEquiv ℤ X n).symm.toAddEquiv.trans e⟩,
      fun k hk => ?_, fun hn => hsc (Nat.succ_lt_succ hn)⟩
    have := hvan (k + 1) (fun h => hk (Nat.succ_injective h))
    exact (reducedSingularHomologySuccLinearEquiv ℤ X k).symm.toEquiv.subsingleton
  · rintro ⟨ht2, hcw, hpc, ⟨e⟩, hvan, hsc⟩
    refine ⟨hpc.nonempty, ht2, hcw,
      ⟨(reducedSingularHomologySuccLinearEquiv ℤ X n).toAddEquiv.trans e⟩, fun k hk => ?_,
      fun hn => hsc (Nat.lt_of_succ_lt_succ hn)⟩
    cases k with
    | zero => exact subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace ℤ X
    | succ k =>
      have := hvan k (fun h => hk (congrArg Nat.succ h))
      exact (reducedSingularHomologySuccLinearEquiv ℤ X k).toEquiv.subsingleton

/-- In degree one the notion is that of a CW complex whose reduced integral homology is
concentrated in degree one, where it is `G`: nothing is asked of the fundamental group. -/
theorem isMooreSpace_one_iff (G : Type*) [AddCommGroup G] (X : Type) [TopologicalSpace X] :
    IsMooreSpace G 1 X ↔
      (Nonempty X ∧ T2Space X ∧ Nonempty (CWComplex (Set.univ : Set X))) ∧
        Nonempty (reducedSingularHomology ℤ (TopCat.of X) 1 ≃+ G) ∧
        ∀ k, k ≠ 1 → Subsingleton (reducedSingularHomology ℤ (TopCat.of X) k) :=
  ⟨fun ⟨hne, ht2, hcw, he, hvan, _⟩ => ⟨⟨hne, ht2, hcw⟩, he, hvan⟩,
    fun ⟨⟨hne, ht2, hcw⟩, he, hvan⟩ => ⟨hne, ht2, hcw, he, hvan, fun h => absurd h (lt_irrefl 1)⟩⟩

/-- A Moore space of positive degree is path-connected. -/
theorem IsMooreSpace.pathConnectedSpace (h : IsMooreSpace G n X) (hn : n ≠ 0) :
    PathConnectedSpace X := by
  obtain ⟨hne, -, -, -, hvan, -⟩ := h
  exact pathConnectedSpace_of_subsingleton_reducedSingularHomology_zero ℤ X (hvan 0 hn.symm)

/-- A Moore space of degree zero is path-connected exactly when its group is trivial. -/
theorem IsMooreSpace.subsingleton_iff_pathConnectedSpace (h : IsMooreSpace G 0 X) :
    Subsingleton G ↔ PathConnectedSpace X := by
  obtain ⟨hne, -, -, ⟨e⟩, -, -⟩ := h
  rw [← subsingleton_reducedSingularHomology_zero_iff ℤ X]
  exact ⟨fun _ => e.toEquiv.subsingleton, fun _ => e.symm.toEquiv.subsingleton⟩

/-- The group of a Moore space of a given degree is determined up to isomorphism. -/
theorem IsMooreSpace.nonempty_addEquiv (h : IsMooreSpace G n X) (h' : IsMooreSpace G' n X) :
    Nonempty (G ≃+ G') := by
  obtain ⟨-, -, -, ⟨e⟩, -, -⟩ := h
  obtain ⟨-, -, -, ⟨e'⟩, -, -⟩ := h'
  exact ⟨e.symm.trans e'⟩

/-- A Moore space for a group is a Moore space for every isomorphic group. -/
theorem IsMooreSpace.of_addEquiv (h : IsMooreSpace G n X) (e : G ≃+ G') :
    IsMooreSpace G' n X := by
  obtain ⟨hne, ht2, hcw, ⟨e'⟩, hvan, hsc⟩ := h
  exact ⟨hne, ht2, hcw, ⟨e'.trans e⟩, hvan, hsc⟩

/-- A space that is a Moore space in two different degrees is one for trivial groups only. -/
theorem IsMooreSpace.subsingleton_of_ne (h : IsMooreSpace G n X) (h' : IsMooreSpace G' m X)
    (hnm : n ≠ m) : Subsingleton G := by
  obtain ⟨-, -, -, ⟨e⟩, -, -⟩ := h
  obtain ⟨-, -, -, -, hvan, -⟩ := h'
  have := hvan n hnm
  exact e.symm.toEquiv.subsingleton

/-- A space homeomorphic to a Moore space is a Moore space, for the same group and degree. -/
theorem IsMooreSpace.of_homeomorph (h : IsMooreSpace G n X) (f : X ≃ₜ Y) :
    IsMooreSpace G n Y := by
  obtain ⟨hne, ht2, hcw, ⟨e⟩, hvan, hsc⟩ := h
  refine ⟨hne.map f, f.t2Space, nonempty_cwComplex_of_homeomorph hcw f,
    ⟨(reducedSingularHomologyLinearEquivOfHomeomorph ℤ f n).symm.toAddEquiv.trans e⟩,
    fun k hk => ?_, fun hn => ?_⟩
  · have := hvan k hk
    exact (reducedSingularHomologyLinearEquivOfHomeomorph ℤ f k).symm.toEquiv.subsingleton
  · have := hsc hn
    exact f.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The form with a given cell structure.  For a Hausdorff space with a CW structure on the
whole space and a positive degree `n`, the structure `Topology.IsCWMooreSpace` asks that the
singular homology is `G` in degree `n` and zero in the other positive degrees, that the
augmentation of the homology of degree zero is an isomorphism, and that the space is simply
connected when `n > 1`.  This is the same notion. -/
theorem isCWMooreSpace_iff_isMooreSpace (G : Type) [AddCommGroup G] (n : ℕ) [NeZero n]
    (X : Type) [TopologicalSpace X] [CWSpace X] : IsCWMooreSpace G n X ↔ IsMooreSpace G n X := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [isMooreSpace_succ_iff]
  constructor
  · rintro ⟨⟨e⟩, hz, hε, hsc⟩
    refine ⟨inferInstance, ⟨CWSpace.toCWComplex⟩,
      pathConnectedSpace_of_isIso_singularHomology₀ε ℤ X hε, ⟨e.toLinearEquiv.toAddEquiv⟩,
      fun j hj => ?_, fun hk => hsc (by omega)⟩
    exact ModuleCat.isZero_iff_subsingleton.1
      (hz (j + 1) (Nat.succ_ne_zero j) fun h => hj (Nat.succ_injective h))
  · rintro ⟨-, -, hpc, ⟨e⟩, hvan, hsc⟩
    refine ⟨⟨e.toIntLinearEquiv.toModuleIso⟩,
      fun i hi₀ hin => ?_, ?_, fun hn => hsc (by omega)⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀
      exact ModuleCat.isZero_iff_subsingleton.2 (hvan j fun h => hin (congrArg Nat.succ h))
    · have : PathConnectedSpace (TopCat.of X) := hpc
      infer_instance

end Properties

section Suspensions

/-- **Homology alone, up to suspension.**  Sources that speak of Moore spaces up to suspension ask
for the homology alone, and this is the same notion: the double reduced suspension of a CW complex
`X`, at a vertex, is a Moore space `M(G, n + 2)` exactly when the reduced homology of `X` is `G` in
degree `n` and zero in every other degree. -/
theorem isMooreSpace_iteratedSuspension_two_iff {X : PointedTopCat.{0}} [CWSpace X.right]
    (hX : X.pt ∈ (RelCWComplex.skeleton (Set.univ : Set X.right) 0 : Set X.right)) (G : Type*)
    [AddCommGroup G] (n : ℕ) :
    IsMooreSpace G (n + 2) ((PointedTopCat.iteratedSuspension 2).obj X).right ↔
      Nonempty (reducedSingularHomology ℤ X.right n ≃+ G) ∧
        ∀ k, k ≠ n → Subsingleton (reducedSingularHomology ℤ X.right k) := by
  refine ⟨fun ⟨_, _, _, ⟨e⟩, hvan, _⟩ => ?_,
    fun ⟨hG, h⟩ => isMooreSpace_iteratedSuspension_two hX hG h⟩
  have hw : X.IsWellPointed := ⟨isClosed_singleton, CWComplex.exists_deformation_to_point X.pt⟩
  have f (k : ℕ) : Nonempty (reducedSingularHomology ℤ
      ((PointedTopCat.iteratedSuspension 2).obj X).right (k + 2) ≃+
        reducedSingularHomology ℤ X.right k) :=
    ⟨((hw.suspension.nonempty_reducedSingularHomology_suspension_linearEquiv ℤ (k + 1)).some.trans
      (hw.nonempty_reducedSingularHomology_suspension_linearEquiv ℤ k).some).toAddEquiv⟩
  refine ⟨⟨(f n).some.symm.trans e⟩, fun k hk => ?_⟩
  have := hvan (k + 2) (by omega)
  exact (f k).some.symm.toEquiv.subsingleton

end Suspensions

section Spheres

/-- **Spheres.** The sphere `S^d` is a Moore space `M(ℤ, d)`; for `d = 1` this is the circle,
which is not simply connected. -/
theorem isMooreSpace_sphere (d : ℕ) :
    IsMooreSpace ℤ d (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨e⟩ := nonempty_reducedSingularHomology_sphere_linearEquiv ℤ d
  exact ⟨(NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype, inferInstance,
    EuclideanSpace.nonempty_cwComplex_sphere d, ⟨e.toAddEquiv⟩,
    fun k hk => subsingleton_reducedSingularHomology_sphere ℤ hk,
    fun hd => EuclideanSpace.simplyConnectedSpace_sphere hd⟩

/-- The sphere `S^d` is a Moore space `M(G, n)` only for `n = d` and `G` infinite cyclic. -/
theorem isMooreSpace_sphere_iff (G : Type*) [AddCommGroup G] (n d : ℕ) :
    IsMooreSpace G n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ↔
      n = d ∧ Nonempty (G ≃+ ℤ) := by
  constructor
  · intro h
    have hnd : n = d := by
      by_contra hne
      have := (isMooreSpace_sphere d).subsingleton_of_ne h (Ne.symm hne)
      exact one_ne_zero (α := ℤ) (Subsingleton.elim _ _)
    subst hnd
    exact ⟨rfl, h.nonempty_addEquiv (isMooreSpace_sphere n)⟩
  · rintro ⟨rfl, ⟨e⟩⟩
    exact (isMooreSpace_sphere n).of_addEquiv e.symm

/-- The unit circle of the complex plane is a Moore space `M(ℤ, 1)`, and it is not simply
connected: simple connectivity is asked in degrees greater than one only. -/
theorem isMooreSpace_circle_and_not_simplyConnectedSpace :
    IsMooreSpace ℤ 1 Circle ∧ ¬ SimplyConnectedSpace Circle :=
  ⟨(isMooreSpace_sphere 1).of_homeomorph Circle.homeomorphEuclideanSphere.symm,
    Circle.not_simplyConnectedSpace⟩

/-- The one-point compactification of `ℝ^d` is a Moore space `M(ℤ, d)`. -/
theorem isMooreSpace_onePoint (d : ℕ) : IsMooreSpace ℤ d (OnePoint (Fin d → ℝ)) :=
  (isMooreSpace_sphere d).of_homeomorph
    (onePointEquivSphereOfFinrankEq (ι := Fin (d + 1)) (V := Fin d → ℝ) (by simp)).symm

/-- The two-point space is a Moore space `M(ℤ, 0)`. -/
theorem isMooreSpace_bool : IsMooreSpace ℤ 0 Bool := by
  obtain ⟨e⟩ := nonempty_reducedSingularHomology_zero_linearEquiv_of_two ℤ Bool
    Bool.false_ne_true (fun c => by cases c <;> simp)
  refine ⟨inferInstance, inferInstance, ⟨inferInstance⟩, ⟨e.toAddEquiv⟩, fun k hk => ?_,
    fun h => absurd h (by decide)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact subsingleton_reducedSingularHomology_succ_of_totallyDisconnectedSpace ℤ Bool k

/-- The two-point space is a Moore space `M(G, n)` only for `n = 0` and `G` infinite cyclic. -/
theorem isMooreSpace_bool_iff (G : Type*) [AddCommGroup G] (n : ℕ) :
    IsMooreSpace G n Bool ↔ n = 0 ∧ Nonempty (G ≃+ ℤ) := by
  constructor
  · intro h
    have hn : n = 0 := by
      by_contra hne
      have := isMooreSpace_bool.subsingleton_of_ne h (Ne.symm hne)
      exact one_ne_zero (α := ℤ) (Subsingleton.elim _ _)
    subst hn
    exact ⟨rfl, h.nonempty_addEquiv isMooreSpace_bool⟩
  · rintro ⟨rfl, ⟨e⟩⟩
    exact isMooreSpace_bool.of_addEquiv e.symm

/-- The two-point space is not a Moore space `M(0, 1)`, although its reduced homology vanishes
in all positive degrees: it does not vanish in degree zero. -/
theorem not_isMooreSpace_bool_one : ¬ IsMooreSpace Unit 1 Bool := fun h =>
  absurd ((isMooreSpace_bool_iff Unit 1).1 h).1 one_ne_zero

end Spheres

section Points

/-- A one-point space is a Moore space `M(0, n)` in every degree. -/
theorem isMooreSpace_of_unique (G : Type*) [AddCommGroup G] [Subsingleton G] (n : ℕ)
    (X : Type) [TopologicalSpace X] [Unique X] : IsMooreSpace G n X := by
  have := subsingleton_reducedSingularHomology_of_unique ℤ X n
  exact ⟨inferInstance, inferInstance, ⟨inferInstance⟩,
    ⟨⟨⟨fun _ => 0, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩⟩,
    fun k _ => subsingleton_reducedSingularHomology_of_unique ℤ X k, fun _ => inferInstance⟩

/-- The one-point space is a Moore space for the trivial group only. -/
theorem isMooreSpace_unit_iff (G : Type*) [AddCommGroup G] (n : ℕ) :
    IsMooreSpace G n Unit ↔ Subsingleton G := by
  constructor
  · rintro ⟨-, -, -, ⟨e⟩, -, -⟩
    have := subsingleton_reducedSingularHomology_of_unique ℤ Unit n
    exact e.symm.toEquiv.subsingleton
  · intro _
    exact isMooreSpace_of_unique G n Unit

/-- The one-point space is a Moore space `M(0, 1)`: its reduced homology vanishes in degree
zero as well. -/
theorem isMooreSpace_unit_one : IsMooreSpace Unit 1 Unit :=
  isMooreSpace_of_unique Unit 1 Unit

/-- The one-point space is not a Moore space for the group of integers. -/
theorem not_isMooreSpace_unit_int (n : ℕ) : ¬ IsMooreSpace ℤ n Unit := fun h =>
  not_subsingleton ℤ ((isMooreSpace_unit_iff ℤ n).1 h)

/-- The empty space is not a Moore space. -/
theorem not_isMooreSpace_of_isEmpty (G : Type*) [AddCommGroup G] (n : ℕ) (X : Type)
    [TopologicalSpace X] [IsEmpty X] : ¬ IsMooreSpace G n X := fun h =>
  not_isEmpty_of_nonempty X (h := h.1) inferInstance

/-- The empty space is not a Moore space `M(0, 0)`, although its reduced homology vanishes. -/
theorem not_isMooreSpace_empty : ¬ IsMooreSpace Unit 0 Empty :=
  not_isMooreSpace_of_isEmpty Unit 0 Empty

/-- The two-point space with the indiscrete topology has a cell structure, with its points as
cells, and the reduced homology of a point, but it is not a Moore space `M(0, 0)`: it is not
Hausdorff, so it is not a CW complex. -/
theorem not_isMooreSpace_indiscrete :
    Nonempty (CWComplex (Set.univ : Set (WithTopology Bool ⊤))) ∧
      (∀ k, Subsingleton (reducedSingularHomology ℤ (TopCat.of (WithTopology Bool ⊤)) k)) ∧
      ¬ IsMooreSpace Unit 0 (WithTopology Bool ⊤) := by
  have := contractibleSpace_of_indiscreteTopology (X := WithTopology Bool ⊤)
  refine ⟨nonempty_cwComplex_of_indiscreteTopology,
    subsingleton_reducedSingularHomology_of_contractibleSpace ℤ _, fun h => ?_⟩
  refine not_t2Space_of_indiscreteTopology (X := WithTopology Bool ⊤)
    (x := WithTopology.toTopology ⊤ false) (y := WithTopology.toTopology ⊤ true) (fun e => ?_)
    h.2.1
  exact Bool.false_ne_true ((WithTopology.toTopology_injective ⊤) e)

end Points

section Torsion

/-- The six-vertex triangulation of the real projective plane: the union, in `ℝ^6`, of the ten
triangles spanned by the unit vectors of the rows of the table.  Every two vertices span an
edge, and every edge lies in exactly two triangles. -/
abbrev SixVertexProjectivePlane : Type :=
  (AbstractSimplicialComplex.ofFacets
    ![![0, 1, 2], ![0, 1, 5], ![0, 2, 3], ![0, 3, 4], ![0, 4, 5], ![1, 2, 4], ![1, 3, 4],
      ![1, 3, 5], ![2, 3, 5], ![2, 4, 5]] HemiIcosahedron.exists_facet_eq).stdRealization

/-- **A Moore space with torsion.**  The six-vertex projective plane is a Moore space
`M(ℤ / 2, 1)`: its reduced homology is cyclic of order two in degree one and vanishes in the
other degrees. -/
theorem isMooreSpace_sixVertexProjectivePlane :
    IsMooreSpace (ZMod 2) 1 SixVertexProjectivePlane :=
  ⟨HemiIcosahedron.pathConnectedSpace.nonempty, inferInstance, ⟨HemiIcosahedron.cwComplex⟩,
    HemiIcosahedron.nonempty_reducedSingularHomology_one_addEquiv,
    fun _ hk => HemiIcosahedron.subsingleton_reducedSingularHomology hk,
    fun h => absurd h (lt_irrefl 1)⟩

/-- The six-vertex projective plane is a Moore space `M(G, n)` only for `n = 1` and `G` cyclic
of order two. -/
theorem isMooreSpace_sixVertexProjectivePlane_iff (G : Type*) [AddCommGroup G] (n : ℕ) :
    IsMooreSpace G n SixVertexProjectivePlane ↔ n = 1 ∧ Nonempty (G ≃+ ZMod 2) := by
  constructor
  · intro h
    have hn : n = 1 := by
      by_contra hne
      have := isMooreSpace_sixVertexProjectivePlane.subsingleton_of_ne h (Ne.symm hne)
      exact one_ne_zero (α := ZMod 2) (Subsingleton.elim _ _)
    subst hn
    exact ⟨rfl, h.nonempty_addEquiv isMooreSpace_sixVertexProjectivePlane⟩
  · rintro ⟨rfl, ⟨e⟩⟩
    exact isMooreSpace_sixVertexProjectivePlane.of_addEquiv e.symm

/-- The group of a Moore space is seen with its torsion: the six-vertex projective plane, whose
first homology group is finite and not trivial, is not a Moore space `M(0, 1)`, and it is not
a Moore space `M(ℤ, 1)`. -/
theorem not_isMooreSpace_sixVertexProjectivePlane :
    ¬ IsMooreSpace Unit 1 SixVertexProjectivePlane ∧
      ¬ IsMooreSpace ℤ 1 SixVertexProjectivePlane := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, ⟨e⟩⟩ := (isMooreSpace_sixVertexProjectivePlane_iff Unit 1).1 h
    exact one_ne_zero (α := ZMod 2) (e.symm.injective (Subsingleton.elim _ _))
  · obtain ⟨-, ⟨e⟩⟩ := (isMooreSpace_sixVertexProjectivePlane_iff ℤ 1).1 h
    have : Finite ℤ := Finite.of_equiv (ZMod 2) e.symm.toEquiv
    exact not_finite ℤ

end Torsion

end Topology
