/-
Dehn filling does not increase the Turaev–Viro invariants.
-/
import Canon.Bridge.Proofs.TuraevViro.FilledModel
import Canon.Bridge.Proofs.TuraevViro.TubesMonotone
import Canon.Lemmas.SingularHomology.TubeRemovalBetti
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.DehnFilling
import Canon.TopManifold.ROrientation
import Canon.TuraevViro.GromovNorm.Proofs.StateSumComparison
import Canon.TuraevViro.GromovNorm.Statements

/-!
# Dehn filling does not increase the Turaev–Viro invariants

All boundary tori are filled, so that the manifold and its filling are exteriors of framed tubes
in one closed oriented manifold. The SO(3) invariants are then sums of squares, the one for fewer
tubes a part of the other, and the power of two grows with the tubes as well.

## Main results

* `TuraevViro.norm_invariantOdd_le_of_boundaryTori`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace TuraevViro

/-- The dimension of the mod 2 homology in degree two is a topological invariant. -/
private theorem finrank_homology_two_congr {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) :
    Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M)) =
      Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of N)) :=
  LinearEquiv.finrank_eq (((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) e)).toLinearEquiv

/-- The Turaev–Viro invariants do not increase under Dehn filling, for a manifold with an atlas of
the half-space and an orientation of the complement of its boundary. -/
theorem norm_invariantOdd_le_of_boundaryTori {M' : Type} [TopologicalSpace M']
    [T2Space M'] [CompactSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] {k : ℕ} (_ : 0 < k)
    (B : Manifold3.BoundaryTori M' k)
    (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M')ᶜ)
    {ι : Type} [Finite ι] (tori : ι → Set M') (slope : ι → Circle → M') {M : Type}
    [TopologicalSpace M] (hM : Manifold3.IsDehnFilling M' tori slope M)
    (T' : GluedTetrahedra M') (T : GluedTetrahedra M) (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    (∀ A : ℂˣ, (A : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / r) →
      ((T.invariantSO3 r A).im = 0 ∧ 0 ≤ (T.invariantSO3 r A).re) ∧
        ((T'.invariantSO3 r A).im = 0 ∧ 0 ≤ (T'.invariantSO3 r A).re) ∧
          ‖T.invariantSO3 r A‖ ≤ ‖T'.invariantSO3 r A‖) ∧
    ((T.invariantOdd r).im = 0 ∧ 0 ≤ (T.invariantOdd r).re) ∧
      ((T'.invariantOdd r).im = 0 ∧ 0 ≤ (T'.invariantOdd r).re) ∧
        ‖T.invariantOdd r‖ ≤ ‖T'.invariantOdd r‖ := by
  obtain ⟨X, t, S, ht, ⟨e'⟩, ⟨e⟩⟩ := hM.exists_tubesModel B μ
  classical
  let f : Fin (Fintype.card S) ↪ Fin k :=
    (Fintype.equivFin S).symm.toEmbedding.trans (Embedding.subtype _)
  have hf : range f = S := by
    ext x
    exact ⟨fun ⟨j, hj⟩ => hj ▸ ((Fintype.equivFin S).symm j).2,
      fun hx => ⟨Fintype.equivFin S ⟨x, hx⟩, by simp [f]⟩⟩
  have hset : (⋃ i ∈ S, t i '' {p | ‖p.2‖ < 1}) = ⋃ j, (t ∘ f) j '' {p | ‖p.2‖ < 1} := by
    exact (congrArg (fun R : Set (Fin k) => ⋃ i ∈ R, t i '' {p | ‖p.2‖ < 1}) hf).symm.trans
      biUnion_range
  have hE := ht.isTopologicalManifoldWithBoundary_exterior
  have hES := (ht.comp_embedding f).isTopologicalManifoldWithBoundary_exterior
  have hball : ∀ i, Topology.IsOpenEmbedding (t i) := fun i => (ht.tube i).isOpenEmbedding
  have hc : T.numClosedComponents = Nat.card {C : ConnectedComponents X.carrier //
      ∀ i ∈ S, ∀ z, ConnectedComponents.mk (t i z) ≠ C} := by
    refine T.numClosedComponents_eq_card_free hball S
      (hES.1.of_homeomorph (Homeomorph.setCongr (congrArg compl hset.symm))) ?_ e
    rw [← Canon.image_manifoldBoundary (Homeomorph.setCongr (congrArg compl hset.symm)), hES.2.2]
    ext x
    constructor
    · rintro ⟨y, ⟨j, p, hp, hy⟩, rfl⟩
      exact ⟨f j, hf.subset (mem_range_self j), p, hp, hy⟩
    · rintro ⟨i, hi, p, hp, hx⟩
      obtain ⟨j, rfl⟩ : i ∈ range f := hf.symm.subset hi
      exact ⟨(Homeomorph.setCongr (congrArg compl hset.symm)).symm x, ⟨j, p, hp, hx⟩,
        Homeomorph.apply_symm_apply _ _⟩
  have hu : (⋃ i ∈ (univ : Set (Fin k)), t i '' {p | ‖p.2‖ < 1}) =
      ⋃ i, t i '' {p | ‖p.2‖ < 1} := biUnion_univ _
  have hc' : T'.numClosedComponents = Nat.card {C : ConnectedComponents X.carrier //
      ∀ i, ∀ z, ConnectedComponents.mk (t i z) ≠ C} := by
    rw [T'.numClosedComponents_eq_card_free hball univ
      (hE.1.of_homeomorph (Homeomorph.setCongr (congrArg compl hu.symm))) ?_
      (e'.trans (Homeomorph.setCongr (congrArg compl hu.symm)))]
    · simp
    rw [← Canon.image_manifoldBoundary (Homeomorph.setCongr (congrArg compl hu.symm)), hE.2.2]
    ext x
    constructor
    · rintro ⟨y, ⟨i, p, hp, hy⟩, rfl⟩
      exact ⟨i, mem_univ i, p, hp, hy⟩
    · rintro ⟨i, -, p, hp, hx⟩
      exact ⟨(Homeomorph.setCongr (congrArg compl hu.symm)).symm x, ⟨i, p, hp, hx⟩,
        Homeomorph.apply_symm_apply _ _⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hb := SingularHomology.TubeRemoval.finrank_homology_two_sub_closedComponents_exterior_mono
    (ZMod 2) t hball (fun i j hij => ht.disjoint hij) S
  rw [← finrank_homology_two_congr e, ← finrank_homology_two_congr e', ← hc, ← hc'] at hb
  obtain ⟨x, x', hx, hx', hx0, hxx⟩ := ht.exists_invariantSO3_le_of_embedding f
    (e.trans (Homeomorph.setCongr (congrArg compl hset))) e' T T' hr h3
  exact T.norm_le_of_invariantSO3_eq T' hr h3 hx hx' hx0 hxx hb

end TuraevViro

end
