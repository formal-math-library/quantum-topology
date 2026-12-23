/-
Tests for the fundamental group of a maximal abelian covering.
-/
import Mathlib.GroupTheory.Solvable
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Manifold3.PoincareSphere
import Canon.Published2.Homology.Hurewicz.Sanity
import Canon.Published2.MaximalAbelianCovering

/-!
# Tests for the fundamental group of a maximal abelian covering

* The class of a loop is sent to the class of its image; the inverse lifts a loop.
* A loop of the covering is a boundary if and only if its image lies in the second derived group:
  the first homology group of the covering is the quotient of the first two derived groups.
* The covering space is simply connected if and only if the fundamental group of the base is
  commutative.
* For the orbit space `S³ / G` of a finite group `G` of unit quaternions, the covering has a
  fundamental group with as many elements as the commutator subgroup of `G`.  The Poincaré sphere
  has a maximal abelian covering, whose fundamental group has 120 elements.
-/

namespace Published2.MaximalAbelianCovering.Sanity

universe u

open AlgebraicTopology Manifold3

/-- The class of a loop in the covering space is sent to the class of its image. -/
theorem fundamentalGroupEquiv_mk (E X : Type) [TopologicalSpace E] [TopologicalSpace X]
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E] (p : C(E, X))
    (hp : IsMaximalAbelianCovering p) (x : E) (γ : Path x x) :
    (fundamentalGroupEquiv hp x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :
      FundamentalGroup X (p x)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map p.continuous)) :=
  rfl

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- A loop of the covering space is a boundary if and only if its image lies in the second derived
group `G''` of the fundamental group `G` of the base: the first homology group of the covering is
`G' / G''`. -/
theorem hurewiczMap_eq_one_iff (hp : IsMaximalAbelianCovering p) (x : E)
    (γ : FundamentalGroup E x) :
    Homology.hurewiczMap x γ = 1 ↔
      (fundamentalGroupEquiv hp x γ : FundamentalGroup X (p x)) ∈
        derivedSeries (FundamentalGroup X (p x)) 2 := by
  have := hp.2.1
  have h : (commutator (FundamentalGroup E x)).map (FundamentalGroup.map p x) =
      derivedSeries (FundamentalGroup X (p x)) 2 := by
    rw [derivedSeries_succ, derivedSeries_one, ← hp.range_map_eq_commutator x,
      MonoidHom.range_eq_map, ← Subgroup.map_commutator]
    rfl
  rw [← MonoidHom.mem_ker, (Homology.HurewiczSanity.surjective_and_ker_eq_commutator x).2, ← h]
  exact (Subgroup.mem_map_iff_mem
    (hp.1.isCoveringMap.injective_path_homotopic_map x x)).symm

/-- All loops of the covering space are null-homotopic if and only if the fundamental group of the
base is commutative. -/
theorem subsingleton_fundamentalGroup_iff (hp : IsMaximalAbelianCovering p) (x : E) :
    Subsingleton (FundamentalGroup E x) ↔ ∀ a b : FundamentalGroup X (p x), a * b = b * a := by
  rw [(fundamentalGroupEquiv hp x).toEquiv.subsingleton_congr]
  refine ⟨fun h a b => ?_, fun h => ?_⟩
  · exact commutatorElement_eq_one_iff_mul_comm.1 ((Subgroup.mem_bot).1
      ((Subgroup.eq_bot_of_subsingleton (commutator (FundamentalGroup X (p x)))) ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)))
  · have hbot : commutator (FundamentalGroup X (p x)) = ⊥ := by
      rw [commutator_def, eq_bot_iff, Subgroup.commutator_le]
      exact fun a _ b _ => Subgroup.mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 (h a b))
    rw [hbot]
    infer_instance

/-- For a finite group `G` of unit quaternions, the maximal abelian covering of the orbit space
`S³ / G` has a fundamental group with as many elements as the commutator subgroup of `G`. -/
theorem card_fundamentalGroup_sphereQuotient {E : Type} [TopologicalSpace E]
    (G : Subgroup (Metric.sphere (0 : Quaternion ℝ) 1)) [Finite G]
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (SphereQuotient G))) E]
    {p : C(E, SphereQuotient G)} (hp : IsMaximalAbelianCovering p) (x : E) :
    Nat.card (FundamentalGroup E x) = Nat.card (commutator G) := by
  obtain ⟨e⟩ := SphereQuotient.nonempty_fundamentalGroup_mulEquiv G (p x)
  have h : (commutator (FundamentalGroup (SphereQuotient G) (p x))).map e.toMonoidHom =
      commutator G := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective]
    rfl
  rw [Nat.card_congr (fundamentalGroupEquiv hp x).toEquiv, ← h]
  exact Nat.card_congr (e.subgroupMap _).toEquiv

/-- **The Poincaré sphere**, the quotient of the three-sphere by the binary icosahedral group, has a
maximal abelian covering, whose fundamental group has 120 elements. -/
theorem exists_card_fundamentalGroup_poincareSphere :
    ∃ (E : Type) (_ : TopologicalSpace E)
      (_ : AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.binaryIcosahedral))) E)
      (p : C(E, SphereQuotient Quaternion.binaryIcosahedral)), IsMaximalAbelianCovering p ∧
        ∀ x : E, Nat.card (FundamentalGroup E x) = 120 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
    (SphereQuotient Quaternion.binaryIcosahedral)
  obtain ⟨E, _, _, p, hp⟩ := (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3))
    (SphereQuotient Quaternion.binaryIcosahedral)).exists_isMaximalAbelianCovering
  refine ⟨E, _, _, p, hp, fun x => (card_fundamentalGroup_sphereQuotient _ hp x).trans ?_⟩
  have h : commutator Quaternion.binaryIcosahedral = ⊤ := eq_top_iff.2 fun g _ =>
    (QuotientGroup.eq_one_iff g).1 (Subsingleton.elim (Abelianization.of g) 1)
  rw [h, Subgroup.card_top]
  exact Quaternion.card_binaryIcosahedral

end Published2.MaximalAbelianCovering.Sanity
