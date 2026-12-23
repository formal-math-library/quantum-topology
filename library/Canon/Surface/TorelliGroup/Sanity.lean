/-
Tests for the Torelli group of an oriented surface.
-/
import Canon.Surface.TorelliGroup
import Canon.Lemmas.SingularHomology.MapCoefficients
import Canon.Surface.Torelli.Sanity
import Canon.Topology.MappingClassGroup.Torelli
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Tests for `Surface.torelliGroup`

* The homomorphism to the automorphisms of `H₁(S; ℤ)` sends the class of a diffeomorphism to
  the map that the diffeomorphism induces; a mapping class belongs to the Torelli group exactly
  when it fixes every element of `H₁(S; ℤ)`, and exactly when one, hence every, diffeomorphism
  of the class induces the identity; two mapping classes act in the same way exactly when they
  differ by an element of the Torelli group, which is a normal subgroup.
* It is the Torelli group `Surface.torelli` of the surface without marked points; a diffeomorphism
  is in it exactly when it acts trivially on `H₁(S; ℤ)` formed in abelian groups
  (`Homeomorph.homologyAction`).
* The torus, the closed surface of genus one: the class of the linear diffeomorphism of a
  matrix `A` of `SL(2, ℤ) = Sp(2, ℤ)` acts on the classes of the two coordinate circles by the
  matrix `A`, so that every matrix of `Sp(2, ℤ)` arises; the class belongs to the Torelli group
  only for `A = 1`, so the Dehn twist about a curve that does not separate and the half turn
  are outside.
* The closed annulus: the Dehn twist about the core circle, a curve that separates, is a member
  of infinite order.
-/

namespace Surface.TorelliGroupSanity

universe u

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff commutatorElement

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- **The action of a mapping class.**  The homomorphism from the mapping class group to the
automorphisms of `H₁(S; ℤ)` sends the class of a diffeomorphism `f` to the map induced by `f`
on the first singular homology group of `S` with integer coefficients. -/
theorem action_mk_hom (f : diffeoGroup o (∅ : Set S)) :
    (torelliGroup.action o (QuotientGroup.mk f : Mod o (∅ : Set S))).hom =
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S))) :=
  rfl

/-- **The definition of the source.**  A mapping class belongs to the Torelli group exactly
when it fixes every element of `H₁(S; ℤ)`. -/
theorem mem_torelliGroup_iff_forall (φ : Mod o (∅ : Set S)) :
    φ ∈ torelliGroup o ↔
      ∀ c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of S),
          (torelliGroup.action o φ).hom.hom c = c := by
  change torelliGroup.action o φ = 1 ↔ _
  constructor
  · intro h c
    rw [h]
    rfl
  · intro h
    ext c
    exact h c

/-- The class of a diffeomorphism `f` of `S` belongs to the Torelli group exactly when `f`
induces the identity of the first singular homology group `H₁(S; ℤ)`; this does not depend on
the diffeomorphism chosen in the class. -/
theorem mk_mem_torelliGroup_iff (f : diffeoGroup o (∅ : Set S)) :
    (QuotientGroup.mk f : Mod o (∅ : Set S)) ∈ torelliGroup o ↔
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S))) = 𝟙 _ := by
  change torelliGroup.action o (QuotientGroup.mk f) = 1 ↔ _
  rw [← action_mk_hom]
  exact ⟨fun h => by rw [h]; rfl, fun h => Aut.ext h⟩

/-- **The exact sequence.**  Two mapping classes induce the same automorphism of `H₁(S; ℤ)`
exactly when they differ by an element of the Torelli group: the quotient of the mapping class
group by the Torelli group is the group of the automorphisms of `H₁(S; ℤ)` that mapping classes
induce. -/
theorem action_eq_action_iff (φ ψ : Mod o (∅ : Set S)) :
    torelliGroup.action o φ = torelliGroup.action o ψ ↔ φ⁻¹ * ψ ∈ torelliGroup o := by
  change _ ↔ torelliGroup.action o (φ⁻¹ * ψ) = 1
  rw [map_mul, map_inv, inv_mul_eq_one]

/-- The Torelli group is a normal subgroup of the mapping class group. -/
theorem torelliGroup_normal : (torelliGroup o).Normal :=
  MonoidHom.normal_ker _

/-- **The link with the Torelli group of a marked surface.**  The Torelli group of the surface
is `Surface.torelli` for the empty set of marked points, defined through the homology of the
complement of the marked points. -/
theorem torelliGroup_eq_torelli : torelliGroup o = torelli o ∅ := by
  ext φ
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rw [mk_mem_torelliGroup_iff, TorelliSanity.mk_mem_torelli_iff,
    TorelliSanity.homologyAction_empty_eq_id_iff]

/-- A diffeomorphism is in the Torelli group exactly when it acts trivially on the singular
homology `H₁(S; ℤ)` formed in abelian groups. -/
theorem mk_mem_torelliGroup_iff_homologyAction (f : diffeoGroup o (∅ : Set S)) :
    (QuotientGroup.mk f : Mod o (∅ : Set S)) ∈ torelliGroup o ↔
      Homeomorph.homologyAction 1 (f : S ≃ₜ S) = 1 := by
  rw [mk_mem_torelliGroup_iff]
  let F := forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  let e := singularHomologyMapIso F 1 (ModuleCat.of ℤ (ULift.{u} ℤ))
  let φ := TopCat.ofHom ((f : S ≃ₜ S) : C(S, S))
  have key : Homeomorph.homologyAction 1 (f : S ≃ₜ S) = 1 ↔
      ((singularHomologyFunctor AddCommGrpCat.{u} 1).obj (F.obj (ModuleCat.of ℤ
        (ULift.{u} ℤ)))).map φ = 𝟙 _ :=
    ⟨fun h => congrArg Iso.hom h, fun h => Iso.ext h⟩
  rw [key, ← NatIso.naturality_1 e φ]
  constructor
  · intro h
    rw [Functor.comp_map, h, F.map_id]
    exact (congrArg (e.inv.app _ ≫ ·) (Category.id_comp _)).trans (e.inv_hom_id_app _)
  · intro h
    apply F.map_injective
    rw [← cancel_epi (e.inv.app _), ← cancel_mono (e.hom.app _), Category.assoc]
    simpa using h

end General

section Torus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- **The torus, a closed surface of genus one: the matrix of a mapping class.**  The class of
the linear diffeomorphism `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` acts on the classes of the two
coordinate circles of the torus by the matrix `A` with rows `(a, b)` and `(c, d)`: for a class
`x` of the circle, the image of `x` in the `k`-th coordinate circle is sent to a class whose
projection to the `j`-th circle is `A j k` times `x`.  So every matrix of
`SL(2, ℤ) = Sp(2, ℤ)` is the matrix of a mapping class. -/
theorem action_modHom_coordCircle (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (j k : Fin 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)) :
    Hurewicz.circleHomologyOneEquiv ULift.moduleEquiv
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom (Torus.coordProj j))).hom
          ((torelliGroup.action o (Torus.modHom o A)).hom.hom
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (Torus.coordCircle k))).hom x))) =
      A j k * Hurewicz.circleHomologyOneEquiv ULift.moduleEquiv x := by
  rw [Torus.modHom_apply, action_mk_hom, Torus.coe_slDiffeo,
    ← Hurewicz.circleHomologyOneEquiv_map_zpowMap ULift.moduleEquiv (A j k) x,
    ← Torus.coordProj_comp_monomialMap_comp_coordCircle A.1 j k]
  have e : TopCat.ofHom ((Torus.coordProj j).comp ((Torus.monomialMap A.1).comp
      (Torus.coordCircle k))) =
        TopCat.ofHom (Torus.coordCircle k) ≫ TopCat.ofHom (Torus.monomialMap A.1) ≫
          TopCat.ofHom (Torus.coordProj j) := rfl
  rw [e, Functor.map_comp, Functor.map_comp]
  rfl

/-- The mapping class of the linear diffeomorphism `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)`
belongs to the Torelli group only when the matrix is the identity. -/
theorem modHom_mem_torelliGroup_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Torus.modHom o A ∈ torelliGroup o ↔ A = 1 := by
  rw [torelliGroup_eq_torelli]
  exact TorelliSanity.modHom_mem_torelli_iff o A

/-- On the classes of the linear diffeomorphisms the action on the first homology is faithful:
distinct matrices of `SL(2, ℤ)` give distinct automorphisms of `H₁` of the torus. -/
theorem action_comp_modHom_injective :
    Function.Injective ((torelliGroup.action o).comp (Torus.modHom o)) := by
  refine (injective_iff_map_eq_one _).2 fun A hA => ?_
  exact (modHom_mem_torelliGroup_iff o A).1 hA

/-- **A class outside.**  The Dehn twist `(z, w) ↦ (z * w, w)` of the torus about a curve that
does not separate is not in the Torelli group, and neither is any of its non-trivial powers. -/
theorem modHom_twistMatrix_pow_notMem_torelliGroup {k : ℕ} (hk : k ≠ 0) :
    Torus.modHom o Torus.twistMatrix ^ k ∉ torelliGroup o := by
  rw [torelliGroup_eq_torelli]
  exact TorelliSanity.modHom_twistMatrix_pow_notMem_torelli o hk

/-- The half turn `(z, w) ↦ (z⁻¹, w⁻¹)` of the torus, which acts as `-1` on the first homology,
is not in the Torelli group: the Torelli group is not the whole mapping class group. -/
theorem modHom_neg_one_notMem_torelliGroup :
    Torus.modHom o (-1) ∉ torelliGroup o := by
  rw [torelliGroup_eq_torelli]
  exact TorelliSanity.modHom_neg_one_notMem_torelli o

/-- The matrix with rows `(0, -1)` and `(1, 0)`. -/
def quarterTurn : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by decide⟩

/-- The matrix with rows `(1, 1)` and `(0, 1)`. -/
def shear : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by decide⟩

/-- The Torelli group of the torus does not contain the commutator subgroup of the mapping class
group: the commutator of the classes of the linear diffeomorphisms of the matrices with rows
`(0, -1), (1, 0)` and `(1, 1), (0, 1)` is not in the Torelli group. -/
theorem not_commutator_le_torelliGroup :
    ¬ commutator (Mod o (∅ : Set (Circle × Circle))) ≤ torelliGroup o := by
  intro h
  have hmem : Torus.modHom o ⁅quarterTurn, shear⁆ ∈
      commutator (Mod o (∅ : Set (Circle × Circle))) := by
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h1 := (modHom_mem_torelliGroup_iff o _).1 (h hmem)
  revert h1
  decide

end Torus

section Annulus

open AnnulusTwist

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1))

/-- **A real member.**  The Dehn twist about the core circle of the closed annulus, a simple
closed curve that separates the annulus, belongs to the Torelli group of the annulus: it can be
untwisted by a homotopy that rotates one boundary circle. -/
theorem mk_twist_mem_torelliGroup :
    (QuotientGroup.mk ⟨twist 1, twist_one_mem_diffeoGroup o⟩ : Mod o ∅) ∈ torelliGroup o := by
  rw [torelliGroup_eq_torelli]
  exact TorelliSanity.mk_twist_mem_torelli o

/-- The Torelli group of the annulus is not trivial: the Dehn twist about the core circle is a
member of infinite order. -/
theorem exists_mem_torelliGroup_not_isOfFinOrder : ∃ φ ∈ torelliGroup o, ¬ IsOfFinOrder φ := by
  rw [torelliGroup_eq_torelli]
  exact TorelliSanity.exists_mem_torelli_not_isOfFinOrder o

end Annulus

end Surface.TorelliGroupSanity
