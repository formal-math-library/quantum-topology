/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Invariant
import Canon.Lemmas.StateSum.Examples
import Canon.Lemmas.StateSum.FamilyInvariance
import Canon.Lemmas.StateSum.InvariantBridge
import Canon.Lemmas.StateSum.IsoEquivalence
import Canon.Lemmas.StateSum.Relabel
import Canon.Lemmas.SimplicialComplex.JoinSphere
import Canon.Lemmas.StateSum.SimplicialInvariant
import Canon.Lemmas.StateSum.SphereValue
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.StateSum.DijkgraafWitten
import Canon.Lemmas.FiniteGauge.LensStateSum
import Canon.Lemmas.Triangulation.LensSingularManifold
import Canon.Lemmas.Triangulation.NegSigns
import Canon.Lemmas.Hopf.FDRepGroupAlgebra
import Canon.TensorCat.SemisimpleSpherical.Sanity

/-!
# Tests for the state sum invariant of a spherical category

The state sum `StateSum.invariant k J M P` of an additive spherical category, a set `J` of
simple objects with one member in each isomorphism class and an oriented singular 3-manifold is
tested on values and on the properties that Barrett and Westbury use in the proof of their main
theorem.

* A value that holds for every category: `1` on the empty complex, whatever the system `J` of
  simple objects.
* The stated default: `0` on a complex that is not a singular manifold (a segment), for a set
  of orderings that is not an orientation (the 3-sphere with no positive tetrahedron), and for
  a set of simple objects that misses an isomorphism class (the empty set) or has two
  isomorphic members; and `0` on a triangulation of the 3-sphere whose vertices carry a
  relation that is cyclic on one triangle, not a strict total order on every simplex.
* The unit object alone, when every simple object is isomorphic to it: the value is `K⁻ᵛ` on
  every oriented singular manifold with `v` vertices.
* The pointed category of a finite abelian group `G` with the pivotal structure of a character
  with values `±1`, a finite semisimple spherical category of dimension `|G|` all of whose
  objects are simple: the state sum is `1 / |G|` on the boundary of the 4-simplex and on its
  stellar subdivision on a tetrahedron, two triangulations of the 3-sphere.  On the second one
  the dimensions `±1` of the labels of the edges do not cancel.  For the sign character of
  `ℤ/2`, where one simple object has dimension `-1`: `1/2` on both.
* Something that fails: for the sign character of `ℤ/2` the unit object alone is not a full
  system of simple objects, and the state sum with it is `0` by convention, not `1/2`.
* Structure: on an oriented singular manifold the state sum is the sum over labellings and
  states of the products of the traces `tr (β ≫ (1 ⊗ δ) ≫ (α ⊗ 1) ≫ γ)` of the tetrahedra,
  computed in any dual pairs of families of morphisms; it does not change when the vertices are
  renamed by an order-preserving map, nor when the chosen simple objects are replaced by
  isomorphic ones; and for a finite semisimple spherical category of non-zero dimension it does
  not depend on the orders of the simplices, which need not come from one total order of the
  vertices.
* Every finite semisimple spherical category of non-zero dimension `K`, whatever the dimensions
  of its simple objects: the state sum does not change when an oriented singular manifold is
  subdivided on a face, and it is `K⁻¹` on the boundary of the 4-simplex and on its stellar
  subdivision on a tetrahedron.  Here the dimensions of the labels of the edges are the weights
  of the sums over the labels of the edges at a vertex.  It is `K⁻¹` also on the join of the
  boundaries of two triangles, a 3-sphere whose simplices are ordered by a relation that is
  cyclic on one of the two triangles, hence by no total order of the vertices.
* Hopf algebras and finite groups: for the finite-dimensional modules of an involutory Hopf
  algebra `A` whose dimension is not zero in the field, with the tensor product of the
  coproduct, the 3-sphere has the value `1 / dim A`; for the representations of a finite group
  `G` over an algebraically closed field in which `|G|` is not zero it is `1 / |G|`, and `1/6`
  for the symmetric group on three letters over `ℂ`, a category with a simple object of
  dimension `2` and non-commutative fusion data.
* Vector spaces: the unit object is a full system of simple objects and every oriented singular
  manifold has the value `1`.  The category has infinitely many simple objects, all of them
  isomorphic: the labels are the members of the chosen system only.
* Cocycles and orientation: for the category of `G`-graded vector spaces with the associator of
  a 3-cocycle `ω` the state sum of a triangulated oriented 3-manifold is the Dijkgraaf–Witten
  sum `|G|⁻ᵛ ∑ ∏ ω^{±1}`; on a triangulation of the lens space `L(3,1)` with a generator of
  `H³(ℤ/3, U(1))` it is `i/√3`, and `-i/√3` for the opposite orientation.  So the state sum is
  not real in general and it tells an orientation from its opposite.
-/

namespace StateSum

namespace InvariantSanity

open CategoryTheory MonoidalCategory TensorCat TensorNetwork PreAbstractSimplicialComplex

universe u v w u₁ v₁

/-! ### Reindexing a family of objects -/

section Family

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
  {J : Type v} (S : J → C) {V : Type*} [LT V] [DecidableEq V]

/-- The state sum of a family of objects is `K⁻ᵛ` times the weighted sum over the labellings of
the simplicial invariants of the state sum model of the family. -/
theorem familyInvariant_eq_labelSum (M : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) :
    familyInvariant k S M P = (PivotalCategoryB.categoryDim k S)⁻¹ ^ M.vertices.ncard *
      labelSum (familyModel (scalarTraceForm k) S)
        (fun j => PivotalCategoryB.scalarDim k (S j)) M P :=
  rfl

/-- The state sum of a family of objects does not change when the family is reindexed along a
bijection. -/
theorem familyInvariant_comp_equiv {J' : Type w} (e : J' ≃ J)
    (M : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) :
    familyInvariant k (S ∘ e) M P = familyInvariant k S M P := by
  have hdim : PivotalCategoryB.categoryDim k (S ∘ e) = PivotalCategoryB.categoryDim k S :=
    finsum_comp_equiv e (f := fun j => PivotalCategoryB.scalarDim k (S j) ^ 2)
  rw [familyInvariant_eq_labelSum, familyInvariant_eq_labelSum, hdim,
    ← labelSum_familyModel_comp (scalarTraceForm k) S e M P]
  rfl

end Family

/-! ### Values that hold for every category, and the default -/

section Values

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  (J : Set {X : C // IsSimpleObject k X})

/-- On an oriented singular manifold the state sum is `K⁻ᵛ`, for the dimension `K` of the
category, times the weighted sum over the labellings by the chosen simple objects, one from
each isomorphism class, of the simplicial invariants of the state sum model of their family. -/
theorem invariant_eq_labelSum [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    {V : Type*} [LT V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {P : Set (Fin 4 → V)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    invariant k J K P = (IsAdditiveSpherical.categoryDim k C)⁻¹ ^ K.vertices.ncard *
      labelSum (familyModel (scalarTraceForm k) fun a : J => (a.1.1 : C))
        (fun a : J => PivotalCategoryB.scalarDim k (a.1.1 : C)) K P :=
  invariant_eq_inv_pow_mul_finsum k J hJ hK hP

/-- The state sum of the empty complex is `1`, whatever the simple objects chosen, one from each
isomorphism class: there are no vertices, one labelling and one state. -/
theorem invariant_bot
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    {V : Type*} [LinearOrder V] :
    invariant k J (⊥ : PreAbstractSimplicialComplex V) ∅ = 1 := by
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hM : (⊥ : PreAbstractSimplicialComplex V).IsSingularManifold :=
    ⟨Set.finite_empty, fun s hs => absurd hs id, fun s hs => absurd hs id,
      fun s hs => absurd hs id⟩
  have hP : (⊥ : PreAbstractSimplicialComplex V).IsOrientation ∅ :=
    isOrientation_empty_iff.2 ⟨Set.finite_empty, fun s hs => absurd hs id⟩
  have hE : IsEmpty (⊥ : PreAbstractSimplicialComplex V).OrdEdge :=
    isEmpty_ordEdge_of_card_le_one fun s hs => absurd hs id
  have hv : (⊥ : PreAbstractSimplicialComplex V).vertices = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv => hv
  rw [invariant_eq_labelSum k J hJ hM hP, hv, Set.ncard_empty, pow_zero, one_mul,
    labelSum_of_isEmpty_ordEdge _ _ hM hP]

/-- The default outside the domain: a segment, two vertices joined by an edge, is not a singular
3-manifold, since its edge lies in no tetrahedron, and its state sum is `0` by convention. -/
theorem invariant_segment (P : Set (Fin 4 → Fin 2)) :
    invariant k J (skeleton (Fin 2) 1) P = 0 :=
  if_neg fun h =>
    not_isSingularManifold_of_card_le_three (K := skeleton (Fin 2) 1)
      ⟨{0, 1}, ⟨Finset.insert_nonempty _ _, Finset.card_le_two⟩, by decide⟩
      (fun s hs => hs.2.trans (by norm_num)) h.1

/-- The default outside the domain: the empty set of orderings is not an orientation of the
boundary of the 4-simplex, which has tetrahedra, and the state sum is `0` by convention. -/
theorem invariant_sphere_empty : invariant k J (skeleton (Fin 5) 3) ∅ = 0 :=
  if_neg fun h =>
    absurd (((isOrientation_empty_iff (K := skeleton (Fin 5) 3)).1 h.2.1).2 {0, 1, 2, 3}
      ⟨Finset.insert_nonempty _ _, by decide⟩) (by decide)

/-- The default outside the domain: the empty set of simple objects is not a choice of one
simple object from each isomorphism class, since the unit object is simple, and the state sum
computed with it is `0` by convention on every complex, the empty one included. -/
theorem invariant_empty_set {V : Type*} [LT V] [DecidableEq V]
    (M : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) :
    invariant k (∅ : Set {X : C // IsSimpleObject k X}) M P = 0 :=
  if_neg fun h => by
    obtain ⟨a, ⟨ha, -⟩, -⟩ := h.2.2 (𝟙_ C) (isSimpleObject_unit k)
    exact ha

/-- The default outside the domain: a set of simple objects with two different isomorphic
members is not a choice of one simple object from each isomorphism class, and the state sum
computed with it is `0` by convention on every complex. -/
theorem invariant_eq_zero_of_iso_of_ne {a b : {X : C // IsSimpleObject k X}} (ha : a ∈ J)
    (hb : b ∈ J) (hab : a ≠ b) (e : (a : C) ≅ (b : C)) {V : Type*} [LinearOrder V]
    (M : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) : invariant k J M P = 0 :=
  if_neg fun h => by
    obtain ⟨c, -, hc⟩ := h.2.2 a a.2
    exact hab ((hc a ⟨ha, ⟨Iso.refl _⟩⟩).trans (hc b ⟨hb, ⟨e⟩⟩).symm)

/-- The default outside the domain: a relation that is not a strict total order on every
simplex.  On the six vertices `JoinVertex` the relation `<` is cyclic on `0, 1, 2`, so that it
does not order the triangle `{0, 1, 2}` of the boundary of the 4-simplex on the vertices
`0, …, 4`; the complex is a singular manifold with an orientation, and its state sum is `0` by
convention, every simplicial invariant being `0`. -/
theorem invariant_cyclicSimplexBoundary :
    invariant k J cyclicSimplexBoundary cyclicSimplexBoundaryOrientation = 0 := by
  unfold invariant
  split_ifs
  · rw [finsum_eq_zero_of_forall_eq_zero fun ℓ => by
      rw [simplicialInvariant_of_not_isVertexOrder _ _ _
        not_isVertexOrder_cyclicSimplexBoundary, zero_mul], mul_zero]
  · rfl

end Values

/-! ### The unit object alone -/

section UnitObject

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- When the unit object alone is a choice of one simple object from each isomorphism class,
that is, when every simple object is isomorphic to it, as for vector spaces, the state sum of
every oriented singular manifold is `K⁻ᵛ`, where `K` is the dimension of the category and `v`
the number of vertices: there is one labelling and one state, and every tetrahedron has weight
`1`. -/
theorem invariant_unit
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X},
        a ∈ ({(⟨𝟙_ C, isSimpleObject_unit k⟩ : {X : C // IsSimpleObject k X})} : Set _) ∧
          Nonempty (X ≅ (a : C)))
    {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
    {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    invariant k {(⟨𝟙_ C, isSimpleObject_unit k⟩ : {X : C // IsSimpleObject k X})} K P =
      (IsAdditiveSpherical.categoryDim k C)⁻¹ ^ K.vertices.ncard := by
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    IsAdditiveSpherical.algebraMap_bijective
  have h := labelSum_familyModel_comp (K := K) (P := P) (scalarTraceForm k)
    (fun a : ({(⟨𝟙_ C, isSimpleObject_unit k⟩ : {X : C // IsSimpleObject k X})} : Set _) =>
      (a.1.1 : C))
    (Equiv.Set.singleton (⟨𝟙_ C, isSimpleObject_unit k⟩ : {X : C // IsSimpleObject k X})).symm
    (fun a => PivotalCategoryB.scalarDim k (a.1.1 : C))
  have h1 : labelSum (familyModel (scalarTraceForm k) (fun _ : Unit => 𝟙_ C))
      (fun _ => PivotalCategoryB.scalarDim k (𝟙_ C)) K P = 1 := by
    rw [PivotalCategoryB.scalarDim_unit k hunit]
    exact labelSum_unit_family k hunit hK hP
  rw [invariant_eq_labelSum k _ hJ hK hP, ← h]
  exact (congrArg _ h1).trans (mul_one _)

end UnitObject

/-! ### The pointed category of a finite abelian group -/

section Pointed

attribute [local instance] Pointed.finite_hom

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- In a pointed category the set of all simple objects contains exactly one object from each
isomorphism class of simple objects: isomorphic objects are equal. -/
theorem existsUnique_mem_univ_pointed (X : Pointed c) (hX : IsSimpleObject k X) :
    ∃! a : {X : Pointed c // IsSimpleObject k X},
      a ∈ (Set.univ : Set {X : Pointed c // IsSimpleObject k X}) ∧
        Nonempty (X ≅ (a : Pointed c)) := by
  refine ⟨⟨X, hX⟩, ⟨trivial, ⟨Iso.refl _⟩⟩, fun b hb => Subtype.ext ?_⟩
  obtain ⟨e⟩ := hb.2
  have h := Pointed.deg_eq_of_iso e
  obtain ⟨⟨g⟩, hg⟩ := b
  obtain ⟨x⟩ := X
  exact congrArg TensorCat.Pointed.mk h.symm

/-- The pointed category of a finite abelian group `G` with the pivotal structure of a character
with values `±1` has dimension `|G|`. -/
theorem categoryDim_pointed [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
    IsAdditiveSpherical.categoryDim k (Pointed c) = (Nat.card G : k) := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  rw [IsAdditiveSpherical.categoryDim_eq_of_existsUnique Set.univ
    (existsUnique_mem_univ_pointed c)]
  exact Pointed.categoryDim_simpleObjects κ hκ h2

/-- **The 3-sphere.**  For the pointed category of a finite abelian group `G` with the pivotal
structure of a character with values `±1`, a finite semisimple spherical category of dimension
`|G|` in which every object is simple, the state sum of the boundary of the 4-simplex is
`1 / |G|`. -/
theorem invariant_pointed_sphere [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
    invariant k (Set.univ : Set {X : Pointed c // IsSimpleObject k X}) (skeleton (Fin 5) 3)
      (simplexBoundaryOrientation 4) = (Nat.card G : k)⁻¹ := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  rw [invariant_eq_familyInvariant k _ (existsUnique_mem_univ_pointed c)
    (isSingularManifold_skeleton (by simp)) isOrientation_skeleton,
    ← familyInvariant_comp_equiv k _ (Pointed.equivSimpleObjects c)]
  change familyInvariant k (fun g : G => (⟨g⟩ : Pointed c)) _ _ = _
  rw [familyInvariant_eq_labelSum, Pointed.labelSum_sphere κ hκ h2,
    Pointed.categoryDim_of_mul_self_eq_one κ hκ h2, ncard_vertices_skeleton_fin]
  by_cases h : (Nat.card G : k) = 0
  · rw [h]
    simp
  · field_simp

/-- **A second triangulation of the 3-sphere.**  The stellar subdivision of the boundary of the
4-simplex on a tetrahedron has the same state sum `1 / |G|`, as the theorem of Barrett and
Westbury predicts.  Four of its six vertices lie on an odd number of edges, so that the
dimensions `±1` of the labels of the edges do not cancel: without the product of the
dimensions of the edges the value would be different. -/
theorem invariant_pointed_stellarSphere [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
    invariant k (Set.univ : Set {X : Pointed c // IsSimpleObject k X}) stellarSphere
      stellarSphereOrientation = (Nat.card G : k)⁻¹ := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  have := Fintype.ofFinite G
  rw [invariant_eq_familyInvariant k _ (existsUnique_mem_univ_pointed c)
    isSingularManifold_stellarSphere isOrientation_stellarSphere,
    ← familyInvariant_comp_equiv k _ (Pointed.equivSimpleObjects c)]
  change familyInvariant k (fun g : G => (⟨g⟩ : Pointed c)) _ _ = _
  have hd : (fun g : G => PivotalCategoryB.scalarDim k (⟨g⟩ : Pointed c)) =
      fun g => (κ g : k) :=
    funext fun g => Pointed.scalarDim_of_mul_self_eq_one κ hκ h2 ⟨g⟩
  have hsum : ∑ᶠ g, (κ g : k) * (κ g : k) = (Nat.card G : k) := by
    have h1 : ∀ g, (κ g : k) * (κ g : k) = 1 := fun g => by
      rw [← Units.val_mul, h2, Units.val_one]
    simp only [h1]
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card]
  rw [familyInvariant_eq_labelSum, hd,
    Pointed.labelSum_stellarSphere κ hκ h2 (fun g => (κ g : k))
      (fun u v => by rw [hκ, Units.val_mul])
      (fun u => by rw [← Units.val_mul, h2, Units.val_one]),
    hsum, Pointed.categoryDim_of_mul_self_eq_one κ hκ h2, ncard_vertices_stellarSphere]
  by_cases h : (Nat.card G : k) = 0
  · rw [h]
    simp
  · field_simp

end Pointed

/-! ### The sign character of `ℤ/2` -/

section Sign

attribute [local instance] Pointed.finite_hom

variable (c : Bicharacter (ZMod 2) ℚ)

/-- For the pointed category of `ℤ/2` over `ℚ` with the sign character, whose two simple objects
have the dimensions `1` and `-1`, the state sum of the 3-sphere is `1/2`. -/
theorem invariant_sign_sphere :
    letI := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
      Pointed.signCharacter_add Pointed.signCharacter_mul_self
    invariant ℚ (Set.univ : Set {X : Pointed c // IsSimpleObject ℚ X}) (skeleton (Fin 5) 3)
      (simplexBoundaryOrientation 4) = 1 / 2 := by
  rw [invariant_pointed_sphere c Pointed.signCharacter Pointed.signCharacter_add
    Pointed.signCharacter_mul_self, Nat.card_zmod]
  norm_num

/-- For the sign character of `ℤ/2` the state sum of the subdivided 3-sphere is `1/2` as well.
Here the dimensions `-1` of the labels of the edges enter: the sum without them is `0`. -/
theorem invariant_sign_stellarSphere :
    letI := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
      Pointed.signCharacter_add Pointed.signCharacter_mul_self
    invariant ℚ (Set.univ : Set {X : Pointed c // IsSimpleObject ℚ X}) stellarSphere
      stellarSphereOrientation = 1 / 2 := by
  rw [invariant_pointed_stellarSphere c Pointed.signCharacter Pointed.signCharacter_add
    Pointed.signCharacter_mul_self, Nat.card_zmod]
  norm_num

/-- For the sign character of `ℤ/2` the empty set of simple objects gives the value `0` by
convention even on the empty complex, where every choice of one simple object from each
isomorphism class gives the value `1`. -/
theorem invariant_sign_bot_empty :
    letI := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
      Pointed.signCharacter_add Pointed.signCharacter_mul_self
    invariant ℚ (∅ : Set {X : Pointed c // IsSimpleObject ℚ X})
      (⊥ : PreAbstractSimplicialComplex ℕ) ∅ = 0 := by
  let _ := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
    Pointed.signCharacter_add Pointed.signCharacter_mul_self
  exact invariant_empty_set ℚ _ _

/-- Something that fails: for the sign character of `ℤ/2` the unit object alone is not a choice
of one simple object from each isomorphism class, the simple object of degree `1` being
isomorphic to no member of the set, and the state sum computed with it is `0` by convention;
with both simple objects the 3-sphere has the value `1/2`. -/
theorem invariant_sign_sphere_unit :
    letI := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
      Pointed.signCharacter_add Pointed.signCharacter_mul_self
    invariant ℚ {(⟨𝟙_ (Pointed c), isSimpleObject_unit ℚ⟩ :
          {X : Pointed c // IsSimpleObject ℚ X})} (skeleton (Fin 5) 3)
        (simplexBoundaryOrientation 4) = 0 := by
  let _ := Pointed.pivotalOfCharacter (b := c) Pointed.signCharacter Pointed.signCharacter_add
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) Pointed.signCharacter
    Pointed.signCharacter_add Pointed.signCharacter_mul_self
  refine if_neg fun h => ?_
  obtain ⟨a, ⟨ha, ⟨e⟩⟩, -⟩ := h.2.2 _ (Pointed.equivSimpleObjects c 1).1.2
  rw [Set.mem_singleton_iff] at ha
  subst ha
  have h1 : (1 : ZMod 2) = 0 := Pointed.deg_eq_of_iso e
  exact absurd h1 (by decide)

end Sign

/-! ### Structure: the sum of traces, renaming of vertices, isomorphic simple objects,
subdivision, the 3-sphere for every category -/

section Structure

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  (J : Set {X : C // IsSimpleObject k X})

/-- Families of morphisms `b ⟶ a ⊗ c` between the chosen simple objects: one for every triple
`a`, `b`, `c` of members of `J` and every index in `I₀`. -/
abbrev SplitFamily (I₀ : Type w) : Type (max w u₁ v₁) :=
  ∀ a b c : J, I₀ → ((b.1.1 : C) ⟶ (a.1.1 : C) ⊗ (c.1.1 : C))

/-- Families of morphisms `a ⊗ c ⟶ b` between the chosen simple objects: one for every triple
`a`, `b`, `c` of members of `J` and every index in `I₀`. -/
abbrev FuseFamily (I₀ : Type w) : Type (max w u₁ v₁) :=
  ∀ a b c : J, I₀ → ((a.1.1 : C) ⊗ (c.1.1 : C) ⟶ (b.1.1 : C))

/-- The families `B` and `B'` are dual: for all `a`, `b`, `c` in `J` the morphisms
`B a b c i : b ⟶ a ⊗ c` and `B' a b c j : a ⊗ c ⟶ b` are a dual pair for the trace pairing
`(f, g) ↦ tr (f ≫ g)` of `Hom(b, a ⊗ c)` with `Hom(a ⊗ c, b)`. -/
def IsDualFamily {I₀ : Type w} [Fintype I₀] (B : SplitFamily k J I₀) (B' : FuseFamily k J I₀) :
    Prop :=
  ∀ a b c : J,
    IsDualPair (tracePairing (sphericalTrace k) (b.1.1 : C) ((a.1.1 : C) ⊗ (c.1.1 : C)))
      (B a b c) (B' a b c)

open Classical in
/-- The weight of an ordered tetrahedron `σ = (v₀ v₁ v₂ v₃)` in the sum of traces, for families
`B` of morphisms `b ⟶ a ⊗ c` and `B'` of morphisms `a ⊗ c ⟶ b` between the chosen simple
objects, a labelling `ℓ` of the ordered edges by these objects and states `s` of the ordered
triangles.  Write `ℓᵢⱼ` for the label of the edge `vᵢ vⱼ` and `sᵢ` for the state of the face
opposite to `vᵢ`.  If `σ` is positive (`σ ∈ P`) the weight is the trace of the endomorphism

`ℓ₀₃ ⟶ ℓ₀₁ ⊗ ℓ₁₃ ⟶ ℓ₀₁ ⊗ (ℓ₁₂ ⊗ ℓ₂₃) ⟶ (ℓ₀₁ ⊗ ℓ₁₂) ⊗ ℓ₂₃ ⟶ ℓ₀₂ ⊗ ℓ₂₃ ⟶ ℓ₀₃`

of `ℓ₀₃`, built from `B` at the faces `(013)`, `(123)` in the states `s₂`, `s₀`, the associator
and `B'` at the faces `(012)`, `(023)` in the states `s₃`, `s₁`; if `σ` is negative it is the
trace of the composite in the opposite direction, with `B` and `B'` exchanged. -/
noncomputable def tetrahedronTrace {I₀ : Type w} (B : SplitFamily k J I₀) (B' : FuseFamily k J I₀)
    {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
    (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → J) (s : K.OrdTriangle → I₀)
    (σ : K.OrdTetrahedron) : k :=
  if σ.toFun ∈ P then
    sphericalTrace k ((ℓ σ.face1.edge1).1.1 : C)
      (B (ℓ σ.face0.edge0) (ℓ σ.face1.edge1) (ℓ σ.face3.edge1) (s σ.face1) ≫
        ((ℓ σ.face0.edge0).1.1 : C) ◁
          B (ℓ σ.face3.edge0) (ℓ σ.face3.edge1) (ℓ σ.face3.edge2) (s σ.face3) ≫
        (α_ ((ℓ σ.face0.edge0).1.1 : C) ((ℓ σ.face3.edge0).1.1 : C)
          ((ℓ σ.face3.edge2).1.1 : C)).inv ≫
        B' (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face3.edge0) (s σ.face0) ▷
          ((ℓ σ.face3.edge2).1.1 : C) ≫
        B' (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (ℓ σ.face3.edge2) (s σ.face2))
  else
    sphericalTrace k ((ℓ σ.face1.edge1).1.1 : C)
      (B (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (ℓ σ.face3.edge2) (s σ.face2) ≫
        B (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face3.edge0) (s σ.face0) ▷
          ((ℓ σ.face3.edge2).1.1 : C) ≫
        (α_ ((ℓ σ.face0.edge0).1.1 : C) ((ℓ σ.face3.edge0).1.1 : C)
          ((ℓ σ.face3.edge2).1.1 : C)).hom ≫
        ((ℓ σ.face0.edge0).1.1 : C) ◁
          B' (ℓ σ.face3.edge0) (ℓ σ.face3.edge1) (ℓ σ.face3.edge2) (s σ.face3) ≫
        B' (ℓ σ.face0.edge0) (ℓ σ.face1.edge1) (ℓ σ.face3.edge1) (s σ.face1))

/-- **The state sum as a sum of traces.**  On an oriented singular manifold, and for any dual
families `B`, `B'` of morphisms `b ⟶ a ⊗ c` and `a ⊗ c ⟶ b` between the chosen simple objects
(`IsDualFamily`), the state sum is `K⁻ᵛ` times the sum over the labellings `ℓ` of the edges and
the states `s` of the triangles of the product over the tetrahedra of the traces
`tr (β ≫ (1 ⊗ δ) ≫ (α ⊗ 1) ≫ γ)` for the positive and `tr (γ ≫ (α ⊗ 1) ≫ (1 ⊗ δ) ≫ β)` for the
negative ones (`tetrahedronTrace`), times the dimensions of the labels of the edges.  In
particular the sum does not depend on the dual families. -/
theorem invariant_eq_sum_trace
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    {I₀ : Type w} [Fintype I₀] (B : SplitFamily k J I₀) (B' : FuseFamily k J I₀)
    (hB : IsDualFamily k J B B')
    {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
    {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    invariant k J K P =
      (IsAdditiveSpherical.categoryDim k C)⁻¹ ^ K.vertices.ncard *
      ∑ᶠ ℓ : K.OrdEdge → J,
        (∑ᶠ s : K.OrdTriangle → I₀, ∏ᶠ σ : K.OrdTetrahedron,
          tetrahedronTrace k J B B' P ℓ s σ) *
          ∏ᶠ e : K.OrdEdge, sphericalTrace k ((ℓ e).1.1 : C) (𝟙 _) := by
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    IsAdditiveSpherical.algebraMap_bijective
  unfold IsDualFamily at hB
  rw [sphericalTrace_eq_scalarTraceForm] at hB ⊢
  rw [invariant_eq_combSum k J hJ B B' hB hK hP]
  unfold LabelModel.combSum combSum
  congr 1
  refine finsum_congr fun ℓ => ?_
  congr 1
  refine finsum_congr fun s => finprod_congr fun σ => ?_
  unfold tetScalar tetrahedronTrace
  rw [sphericalTrace_eq_scalarTraceForm]
  split_ifs <;> rfl

/-- The state sum of an oriented singular manifold does not change when its vertices are renamed
by a map that preserves their order. -/
theorem invariant_map_of_strictMonoOn (hC : IsNonDegenerate C) [Finite J]
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    {V W : Type*}
    [LinearOrder V] [LinearOrder W] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (f : V → W)
    (hf : StrictMonoOn f K.vertices) :
    invariant k J (K.map f) ((fun v => f ∘ v) '' P) = invariant k J K P := by
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    IsAdditiveSpherical.algebraMap_bijective
  obtain ⟨N, B, B', hB⟩ :=
    exists_isDualPair_scalarTraceForm k hunit hC (fun a : J => (a.1.1 : C))
  have hvert : ∀ v ∈ P, ∀ i, v i ∈ K.vertices := fun v hv i =>
    subset_vertices_of_mem (hP.1 v hv).2
      (Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_univ i)))
  rw [invariant_eq_combSum k J hJ B B' hB (hK.map_of_injOn hf.injOn)
      (hP.map_of_injOn hf.injOn),
    invariant_eq_combSum k J hJ B B' hB hK hP, ncard_vertices_map hf.injOn]
  congr 1
  exact combSum_map_of_strictMonoOn f hf _ _ _ hvert

/-- The state sum does not change when the chosen simple objects, one from each isomorphism
class, are replaced by isomorphic ones (Barrett and Westbury, Proposition 3.3, as used at the
start of the proof of their Theorem 5.1). -/
theorem invariant_eq_of_iso (hC : IsNonDegenerate C) (J' : Set {X : C // IsSimpleObject k X})
    [Finite J]
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hJ' : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J' ∧ Nonempty (X ≅ (a : C)))
    (e : J ≃ J') (φ : ∀ a : J, (a.1.1 : C) ≅ ((e a).1.1 : C)) {V : Type*}
    [LT V] [DecidableEq V] (K : PreAbstractSimplicialComplex V) [K.IsOrdered]
    (P : Set (Fin 4 → V)) :
    invariant k J' K P = invariant k J K P := by
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
    IsAdditiveSpherical.algebraMap_bijective
  by_cases h : K.IsSingularManifold ∧ K.IsOrientation P
  · obtain ⟨hK, hP⟩ := h
    have : Finite J' := Finite.of_equiv J e
    obtain ⟨N, B, B', hB⟩ :=
      exists_isDualPair_scalarTraceForm k hunit hC (fun a : J => (a.1.1 : C))
    obtain ⟨N', B₁, B₁', hB₁⟩ :=
      exists_isDualPair_scalarTraceForm k hunit hC (fun a : J' => (a.1.1 : C))
    rw [invariant_eq_combSum k J' hJ' B₁ B₁' hB₁ hK hP,
      invariant_eq_combSum k J hJ B B' hB hK hP]
    congr 1
    exact LabelModel.combSum_eq_of_equivalence _ _
      (categoryLabelModel_equivalence (fun X Y f g => scalarTraceForm_comp_comm k f g) _ _ e φ
        B B' hB B₁ B₁' hB₁) hK hP
  · unfold invariant
    rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩, if_neg fun h' => h ⟨h'.1, h'.2.1⟩]

/-- **Independence of the orders of the simplices.**  For a finite semisimple spherical
category of non-zero dimension and one simple object chosen in every isomorphism class, the
state sum of an oriented singular manifold whose simplices are ordered does not change when its
vertices are renamed by any map that is injective on them, whatever the orders of the simplices
of the image, which the map need not respect: the state sum does not depend on the simplicial
structure (Barrett and Westbury, Theorem 3.9, as used in the proof of their Theorem 5.1). -/
theorem invariant_map_of_injOn (hC : IsFiniteSemisimpleSpherical k C)
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    {V W : Type w} [LT V] [DecidableEq V] [LT W] [DecidableEq W]
    {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {P : Set (Fin 4 → V)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (f : V → W) [(K.map f).IsOrdered]
    (hf : Set.InjOn f K.vertices) :
    invariant k J (K.map f) ((fun v => f ∘ v) '' P) = invariant k J K P :=
  (invariant_eq_of_orientedPLHomeomorphic hC J J hJ hJ hdim K P (K.map f) _ hK hP
    (hK.map_of_injOn hf) (hP.map_of_injOn hf)
    (orientedPLHomeomorphic_map hP
      (hK.1.preimage Finset.singleton_injective.injOn).countable hf)).symm

/-- **Invariance under a stellar subdivision, for every category.**  For a finite semisimple
spherical category of non-zero dimension, whatever the dimensions of its simple objects, and one
simple object chosen in every isomorphism class, the state sum of an oriented singular manifold
does not change when the complex is subdivided on a face, with a new vertex and the induced
orientation: the move of the proof of Barrett and Westbury's Theorem 5.1, in which the sum over
the labels of the new edges, weighted by their dimensions, produces the factor `K` that the
power of `K⁻¹` of the new vertex cancels. -/
theorem invariant_stellarSubdivision (hC : IsFiniteSemisimpleSpherical k C)
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    {V : Type w} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
    {P : Set (Fin 4 → V)} (hK : K.IsSingularManifold) (hP : K.IsOrientation P) {s : Finset V}
    (hs : s ∈ K.faces) {a : V} (ha : a ∉ K.vertices) [(K.stellarSubdivisionB s a).IsOrdered] :
    invariant k J (K.stellarSubdivisionB s a) (stellarOrientation P s a) = invariant k J K P :=
  (invariant_eq_of_orientedPLHomeomorphic hC J J hJ hJ hdim K P _ _ hK hP
    (hK.stellarSubdivisionB hs ha) (hP.stellarOrientation hK hs ha)
    (orientedPLHomeomorphic_stellarSubdivision hK hP hs ha)).symm

/-- **The 3-sphere, for every category.**  For a finite semisimple spherical category of
non-zero dimension `K`, whatever the dimensions of its simple objects, and one simple object
chosen in every isomorphism class, the state sum of the boundary of the 4-simplex is `K⁻¹`.
The sum over the labels of the four edges at one vertex, weighted by their dimensions, replaces
the four tetrahedra at that vertex by one and gives a factor `K`; the two remaining tetrahedra,
mirror images of each other, give `K³` by the orthogonality of the tetrahedron weights, again
with the dimensions of the labels as weights; and the five vertices give `K⁻⁵`. -/
theorem invariant_sphere (hC : IsFiniteSemisimpleSpherical k C)
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    invariant k J (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) =
      (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
  have := fun X Y : C => IsAdditiveSpherical.finite_hom (k := k) X Y
  have hS : ∀ j : J, IsSimpleObject k (j.1.1 : C) := fun j => j.1.2
  have hSinj : ∀ i j : J, Nonempty ((i.1.1 : C) ≅ (j.1.1 : C)) → i = j := fun i j hij => by
    obtain ⟨a, -, ha⟩ := hJ _ i.1.2
    exact Subtype.ext ((ha i.1 ⟨i.2, ⟨Iso.refl _⟩⟩).trans (ha j.1 ⟨j.2, hij⟩).symm)
  have hSall : ∀ X : C, IsSimpleObject k X → ∃ j : J, Nonempty (X ≅ (j.1.1 : C)) :=
    fun X hX => by
      obtain ⟨a, ⟨haJ, ha⟩, -⟩ := hJ X hX
      exact ⟨⟨a, haJ⟩, ha⟩
  rw [IsAdditiveSpherical.categoryDim_eq_of_existsUnique J hJ] at hdim ⊢
  rw [invariant_eq_familyInvariant k J hJ (isSingularManifold_skeleton (by simp))
    isOrientation_skeleton]
  exact familyInvariant_sphere hC _ hS hSinj hSall hdim

/-- **A second triangulation of the 3-sphere, for every category.**  The stellar subdivision of
the boundary of the 4-simplex on a tetrahedron, with six vertices and eight tetrahedra, has the
same state sum `K⁻¹`, for every finite semisimple spherical category of non-zero dimension
`K`. -/
theorem invariant_stellarSphere (hC : IsFiniteSemisimpleSpherical k C)
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    invariant k J stellarSphere stellarSphereOrientation =
      (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
  unfold stellarSphere stellarSphereOrientation
  rw [invariant_stellarSubdivision k J hC hJ hdim
      ((isSingularManifold_skeleton (by simp)).map (Fin.castSucc_injective 5))
      (isOrientation_skeleton.map (Fin.castSucc_injective 5)) mem_faces_map_castSucc_sphere
      notMem_vertices_map_castSucc_sphere,
    invariant_map_of_injOn k J hC hJ hdim (isSingularManifold_skeleton (by simp))
      isOrientation_skeleton Fin.castSucc (Fin.castSucc_injective 5).injOn,
    invariant_sphere k J hC hJ hdim]

/-- **A 3-sphere whose simplices are ordered by no total order of the vertices.**  On the join
of the boundaries of two triangles, with the relation `0 < 1 < 2 < 0` on the first triangle,
`3 < 4 < 5` on the second and the vertices of the first below those of the second, every
simplex is totally ordered but the six vertices are not.  The state sum of this oriented
simplicial 3-sphere is `K⁻¹` as well, for every finite semisimple spherical category of non-zero
dimension `K`. -/
theorem invariant_joinSphere (hC : IsFiniteSemisimpleSpherical k C)
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    invariant k J joinSphere joinSphereOrientation =
      (IsAdditiveSpherical.categoryDim k C)⁻¹ := by
  have hS := (isSingularManifold_skeleton (V := Fin 5) (by simp)).map (Fin.castSucc_injective 5)
  have hO := isOrientation_skeleton.map (Fin.castSucc_injective 5)
  -- the same complex, with its six vertices in their usual order
  have h : invariant k J joinSphere joinSphereOrientation =
      invariant k J (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2} 5)
        (stellarOrientation ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4)
          {0, 1, 2} 5) :=
    invariant_eq_of_orientedPLHomeomorphic hC J J hJ hJ hdim _ _ _ _
      isSingularManifold_joinSphere isOrientation_joinSphere
      isSingularManifold_joinSphere isOrientation_joinSphere
      (IsPLInvariant.OrientedPLHomeomorphic.refl isOrientation_joinSphere
        (Set.to_countable _))
  rw [h, invariant_stellarSubdivision k J hC hJ hdim hS hO mem_faces_map_castSucc_triangle
      notMem_vertices_map_castSucc_last,
    invariant_map_of_injOn k J hC hJ hdim (isSingularManifold_skeleton (by simp))
      isOrientation_skeleton Fin.castSucc (Fin.castSucc_injective 5).injOn,
    invariant_sphere k J hC hJ hdim]

end Structure

/-! ### Hopf algebras and finite groups -/

section Hopf

/-- **Involutory Hopf algebras.**  Let `A` be a finite-dimensional Hopf algebra whose antipode
is an involution and whose dimension is not zero in the ground field, and let the endomorphisms
of every simple `A`-module be the scalars.  The finite-dimensional `A`-modules, with the tensor
product of the coproduct and the pivotal structure of the element `1`, are a finite semisimple
spherical category of dimension `dim A`, and the state sum of the boundary of the 4-simplex is
`1 / dim A`, for every choice of one simple module from each isomorphism class. -/
theorem invariant_fdRep_sphere {k : Type u} [Field k] {A : Type v} [Ring A] [HopfAlgebra k A]
    [Module.Finite k A] (hinv : ∀ x : A, HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = x)
    (hdim : (Module.finrank k A : k) ≠ 0)
    (hsplit : ∀ M : Hopf.FDRep k A, Simple M → IsSimpleObject k M) :
    letI := Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hinv)
    ∀ [IsAdditiveSpherical k (Hopf.FDRep k A)]
      (J : Set {X : Hopf.FDRep k A // IsSimpleObject k X}),
      (∀ X : Hopf.FDRep k A, IsSimpleObject k X →
        ∃! a : {X : Hopf.FDRep k A // IsSimpleObject k X},
          a ∈ J ∧ Nonempty (X ≅ (a : Hopf.FDRep k A))) →
      invariant k J (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) =
        (Module.finrank k A : k)⁻¹ := by
  let _ := Hopf.FDRep.pivotalCategory (Hopf.isPivotalElem_one_iff.2 hinv)
  intro _ J hJ
  have hC := Hopf.FDRep.isFiniteSemisimpleSpherical_of_isInvolutory hinv hdim hsplit
  have hK := Hopf.FDRep.categoryDim_eq_finrank_of_simple hinv hdim hsplit
  rw [invariant_sphere k J hC hJ (by rw [hK]; exact hdim), hK]

/-- **Finite groups.**  For the representations of a finite group `G` over an algebraically
closed field in which the order of `G` is not zero, that is, for the modules of the group
algebra, the state sum of the boundary of the 4-simplex is `1 / |G|`, for every choice of one
irreducible representation from each isomorphism class.  The group need not be abelian, and
the irreducible representations may have any dimensions. -/
theorem invariant_monoidAlgebra_sphere (k : Type u) [Field k] [IsAlgClosed k] (G : Type v)
    [Group G] [Finite G] (hG : (Nat.card G : k) ≠ 0) :
    letI := Hopf.FDRep.pivotalCategory
      (Hopf.isPivotalElem_one_iff.2 (Hopf.isInvolutory_monoidAlgebra k G))
    ∀ [IsAdditiveSpherical k (Hopf.FDRep k (MonoidAlgebra k G))]
      (J : Set {X : Hopf.FDRep k (MonoidAlgebra k G) // IsSimpleObject k X}),
      (∀ X : Hopf.FDRep k (MonoidAlgebra k G), IsSimpleObject k X →
        ∃! a : {X : Hopf.FDRep k (MonoidAlgebra k G) // IsSimpleObject k X},
          a ∈ J ∧ Nonempty (X ≅ (a : Hopf.FDRep k (MonoidAlgebra k G)))) →
      invariant k J (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) =
        (Nat.card G : k)⁻¹ := by
  let _ := Hopf.FDRep.pivotalCategory
    (Hopf.isPivotalElem_one_iff.2 (Hopf.isInvolutory_monoidAlgebra k G))
  intro _ J hJ
  have hC := Hopf.FDRep.isFiniteSemisimpleSpherical_monoidAlgebra k G hG
  have hK := Hopf.FDRep.categoryDim_monoidAlgebra k G hG
  rw [invariant_sphere k J hC hJ (by rw [hK]; exact hG), hK]

/-- **The symmetric group on three letters.**  The complex representations of the symmetric
group on three letters are an additive spherical category; a choice of one irreducible
representation from each isomorphism class exists, and the state sum of the boundary of the
4-simplex computed with it is `1/6`.  Here one simple object has dimension `2`, so that the
weights of the tetrahedra are not all signs. -/
theorem invariant_perm_three_sphere :
    letI := Hopf.FDRep.pivotalCategory
      (Hopf.isPivotalElem_one_iff.2 (Hopf.isInvolutory_monoidAlgebra ℂ (Equiv.Perm (Fin 3))))
    ∃ (_ : IsAdditiveSpherical ℂ (Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
      (J : Set {X : Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) // IsSimpleObject ℂ X}),
      (∀ X : Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))), IsSimpleObject ℂ X →
        ∃! a : {X : Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) // IsSimpleObject ℂ X},
          a ∈ J ∧ Nonempty (X ≅ (a : Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))) ∧
      invariant ℂ J (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) = 1 / 6 := by
  let _ := Hopf.FDRep.pivotalCategory
    (Hopf.isPivotalElem_one_iff.2 (Hopf.isInvolutory_monoidAlgebra ℂ (Equiv.Perm (Fin 3))))
  have hcard : (Nat.card (Equiv.Perm (Fin 3)) : ℂ) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  have hG : (Nat.card (Equiv.Perm (Fin 3)) : ℂ) ≠ 0 := by
    rw [hcard]
    norm_num
  have hC := Hopf.FDRep.isFiniteSemisimpleSpherical_monoidAlgebra ℂ (Equiv.Perm (Fin 3)) hG
  have hA : IsAdditiveSpherical ℂ (Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) := hC.1.1
  obtain ⟨J₀, hJ₀s, hJ₀⟩ := SemisimpleSphericalSanity.exists_set_of_isSemisimpleSpherical ℂ hC.1
  have hJ : ∀ X : Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))), IsSimpleObject ℂ X →
      ∃! a : {X : Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) // IsSimpleObject ℂ X},
        a ∈ {a : {X : Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) //
          IsSimpleObject ℂ X} | (a : Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∈ J₀} ∧
          Nonempty (X ≅ (a : Hopf.FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) := by
    intro X hX
    obtain ⟨a, ⟨ha, hiso⟩, huniq⟩ := hJ₀ X hX
    exact ⟨⟨a, hJ₀s a ha⟩, ⟨ha, hiso⟩, fun b hb => Subtype.ext (huniq b.1 hb)⟩
  refine ⟨hA, _, hJ, ?_⟩
  rw [invariant_monoidAlgebra_sphere ℂ (Equiv.Perm (Fin 3)) hG _ hJ, hcard]
  norm_num

end Hopf

/-! ### Vector spaces -/

section Vec

open SemisimpleSphericalSanity

/-- **Vector spaces.**  In the category of finite-dimensional vector spaces every simple object
is isomorphic to the unit object, the ground field, so that the unit object alone is a choice
of one simple object from each isomorphism class; the dimension of the category is `1`, and the
state sum of every oriented singular manifold is `1`. -/
theorem invariant_fgModuleCat (K : Type u) [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]
    {V : Type*} [LT V] [DecidableEq V] {M : PreAbstractSimplicialComplex V} [M.IsOrdered]
    {P : Set (Fin 4 → V)} (hM : M.IsSingularManifold) (hP : M.IsOrientation P) :
    haveI := fgModuleCat_isAdditiveSpherical (K := K)
    invariant K {(⟨𝟙_ (FGModuleCat.{u} K), isSimpleObject_unit K⟩ :
      {X : FGModuleCat.{u} K // IsSimpleObject K X})} M P = 1 := by
  have := fgModuleCat_isAdditiveSpherical (K := K)
  have hJ : ∀ X : FGModuleCat.{u} K, IsSimpleObject K X →
      ∃! a : {X : FGModuleCat.{u} K // IsSimpleObject K X},
        a ∈ ({⟨𝟙_ _, StateSum.isSimpleObject_unit K⟩} : Set _) ∧
          Nonempty (X ≅ (a : FGModuleCat.{u} K)) := by
    intro X hX
    have := (isSimpleObject_fgModuleCat_iff_simple K X).1 hX
    exact ⟨_, ⟨rfl, fgModuleCat_simple_iso X⟩, fun a ha => ha.1⟩
  rw [invariant_unit K hJ hM hP, categoryDim_fgModuleCat K, inv_one, one_pow]

/-- For the rational vector spaces of finite dimension and the unit object as the one chosen
simple object, the state sum of the boundary of the 4-simplex is `1`.  The category has
infinitely many simple objects, the one-dimensional spaces, all isomorphic to the unit object:
the edges are labelled by the chosen object only, and a sum over the labellings by all simple
objects would have infinitely many terms equal to `1`. -/
theorem invariant_fgModuleCat_sphere [PivotalCategoryB (FGModuleCat.{0} ℚ)] :
    haveI := fgModuleCat_isAdditiveSpherical (K := ℚ)
    invariant ℚ {(⟨𝟙_ (FGModuleCat.{0} ℚ), isSimpleObject_unit ℚ⟩ :
      {X : FGModuleCat.{0} ℚ // IsSimpleObject ℚ X})} (skeleton (Fin 5) 3)
      (simplexBoundaryOrientation 4) = 1 :=
  invariant_fgModuleCat ℚ (isSingularManifold_skeleton (by simp)) isOrientation_skeleton

end Vec

/-! ### Cocycles and orientation: the Dijkgraaf–Witten sum -/

section Cocycle

open groupCohomology TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type} [CommGroup G]
  [Finite G]

omit [Finite G] in
/-- In the category of `G`-graded vector spaces with the associator of a 3-cocycle, the
one-dimensional spaces `VecG.single g` in the degrees `g` of `G` are a choice of one simple
object from each isomorphism class. -/
theorem existsUnique_mem_range_single (ω : mulCocycles₃ G ℂˣ) (Y : VecG ℂ ω)
    (hY : IsSimpleObject ℂ Y) :
    ∃! a : {Y : VecG ℂ ω // IsSimpleObject ℂ Y},
      a ∈ Set.range (fun g : G =>
        (⟨VecG.single ℂ ω g, VecG.isSimpleObject_single g⟩ :
          {Y : VecG ℂ ω // IsSimpleObject ℂ Y})) ∧ Nonempty (Y ≅ (a : VecG ℂ ω)) := by
  obtain ⟨g, ⟨e⟩, hg⟩ := VecG.existsUnique_iso_single hY
  refine ⟨⟨VecG.single ℂ ω g, VecG.isSimpleObject_single g⟩, ⟨⟨g, rfl⟩, ⟨e⟩⟩, ?_⟩
  rintro a ⟨⟨h, rfl⟩, ⟨e'⟩⟩
  rw [hg h ⟨e'⟩]

/-- **The Dijkgraaf–Witten sum.**  Let `ω` be a 3-cocycle of a finite abelian group `G` with
values of modulus `1`.  For the category of `G`-graded vector spaces whose associator is given
by `ω`, labelled by the one-dimensional spaces in the degrees of `G`, the state sum of a
triangulated oriented 3-manifold is the Dijkgraaf–Witten sum of `ω`: `|G|⁻ᵛ` times the sum over
the colourings of the edges by `G` that are closed on every triangle of the product over the
tetrahedra of the values of `ω`, inverted on the negative tetrahedra.  Here the weight of a
tetrahedron is a value of the associator, and the orientation decides which tetrahedra carry
the inverse. -/
theorem invariant_vecG_eq_dijkgraafWitten (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (o : T.Orientation 3) :
    invariant ℂ (Set.range fun g : G =>
        (⟨VecG.single ℂ (mulCocycles₃.reverseInv ω hω) g, VecG.isSimpleObject_single g⟩ :
          {Y : VecG ℂ (mulCocycles₃.reverseInv ω hω) // IsSimpleObject ℂ Y}))
      T.complex.toPreAbstractSimplicialComplex o.positiveOrderings = T.dijkgraafWitten o ω := by
  have hfin : ∀ Y Z : VecG ℂ (mulCocycles₃.reverseInv ω hω), Module.Finite ℂ (Y ⟶ Z) :=
    VecG.finite_hom
  have hP := o.isOrientation_positiveOrderings hK
  have hinj : Function.Injective (fun g : G =>
      (⟨VecG.single ℂ (mulCocycles₃.reverseInv ω hω) g, VecG.isSimpleObject_single g⟩ :
        {Y : VecG ℂ (mulCocycles₃.reverseInv ω hω) // IsSimpleObject ℂ Y})) := fun g g' hgg =>
    VecG.single_iso_iff.1 ⟨eqToIso (congrArg Subtype.val hgg)⟩
  rw [invariant_eq_familyInvariant ℂ _ (existsUnique_mem_range_single _) hK hP,
    ← familyInvariant_comp_equiv ℂ _ (Equiv.ofInjective _ hinj)]
  exact familyInvariant_single_eq_dijkgraafWitten ω hω hK o

/-- **A value that is not real.**  On the triangulation `LensThreeOne.triangulation` of the lens
space `L(3,1)`, with its orientation, and for the 3-cocycle `LensThreeOne.cocycle` of `ℤ/3`, a
generator of `H³(ℤ/3, U(1))`, the state sum of the category of graded vector spaces is
`i/√3`. -/
theorem invariant_lens :
    invariant ℂ (Set.range fun g : Multiplicative (ZMod 3) =>
        (⟨VecG.single ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
            LensThreeOne.isMulCocycle₃_cocycle) g, VecG.isSimpleObject_single g⟩ :
          {Y : VecG ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
            LensThreeOne.isMulCocycle₃_cocycle) // IsSimpleObject ℂ Y}))
      LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
      LensThreeOne.orientation.positiveOrderings = Complex.I / (Real.sqrt 3 : ℝ) := by
  rw [invariant_vecG_eq_dijkgraafWitten LensThreeOne.cocycle
    LensThreeOne.isMulCocycle₃_cocycle LensThreeOne.isSingularManifold,
    LensThreeOne.dijkgraafWitten_cocycle_eq_I_div_sqrt]

/-- **The opposite orientation.**  With the opposite orientation of the same triangulation of
the lens space `L(3,1)`, in which every tetrahedron changes its sign, the state sum is the
complex conjugate `-i/√3`: the invariant tells the oriented manifold from its mirror image, and
the set of positive tetrahedra enters the value. -/
theorem invariant_lens_negSigns :
    invariant ℂ (Set.range fun g : Multiplicative (ZMod 3) =>
        (⟨VecG.single ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
            LensThreeOne.isMulCocycle₃_cocycle) g, VecG.isSimpleObject_single g⟩ :
          {Y : VecG ℂ (mulCocycles₃.reverseInv LensThreeOne.cocycle
            LensThreeOne.isMulCocycle₃_cocycle) // IsSimpleObject ℂ Y}))
      LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
      LensThreeOne.orientation.negSigns.positiveOrderings = -Complex.I / (Real.sqrt 3 : ℝ) := by
  rw [invariant_vecG_eq_dijkgraafWitten LensThreeOne.cocycle
    LensThreeOne.isMulCocycle₃_cocycle LensThreeOne.isSingularManifold,
    dijkgraafWitten_negSigns, LensThreeOne.dijkgraafWitten_cocycle_eq_I_div_sqrt, map_div₀,
    Complex.conj_I, Complex.conj_ofReal]

end Cocycle

end InvariantSanity

end StateSum
