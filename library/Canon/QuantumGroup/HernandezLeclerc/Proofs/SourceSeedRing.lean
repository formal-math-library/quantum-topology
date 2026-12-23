/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.SourceMutated
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.GrothendieckRing

/-!
# The Grothendieck ring of `C_1` at the source-mutated seed

The isomorphism of the seed of Hernandez and Leclerc, composed with the change of seed, is an
isomorphism of the cluster algebra of the source-mutated seed with the Grothendieck ring of `C_1`
that takes `x_i` to `[L(Y_{i,q^ξ_i})]` and `f_i` to `[L(Y_{i,q^ξ_i} Y_{i,q^(ξ_i+2)})]`.  Cluster
monomials and cluster variables of the two seeds have the same images.

## Main statements

* `QuantumGroup.QuantumAffine.exists_classRingIso_sourceMutated`.
-/

noncomputable section

open Cluster MvPolynomial SkewSymmetrizableSeed

namespace QuantumGroup.QuantumAffine

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}

/-- The cluster algebras of the two seeds are both the Grothendieck ring of `C_1`, compatibly
with cluster monomials and cluster variables. -/
theorem exists_classRingIso_sourceMutated (hfin : C.IsFiniteType)
    (hsimple : C.IsIndecomposable) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
      algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)
    let S := (x, sourceMutatedMatrix C.cartan I₀)
    let S' := (x, (-hernandezLeclercMatrix C.cartan I₀))
    let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
    HasFiniteClusterType S C.cartan ∧
    ∃ (Φ : clusterSubring S →+ RepGroup C q) (Φ' : clusterSubring S' →+ RepGroup C q),
      IsClassRingIso C q mem Φ ∧ IsClassRingIso C q mem Φ' ∧
      Φ '' {a | (a : FractionRing _) ∈ clusterMonomials S} =
        Φ' '' {a | (a : FractionRing _) ∈ clusterMonomials S'} ∧
      Φ '' {a | (a : FractionRing _) ∈ clusterVariables S} =
        Φ' '' {a | (a : FractionRing _) ∈ clusterVariables S'} ∧
      (∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
      ∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring S', (a : FractionRing _) = x (Fin.castAdd n i) ∧
            Φ' a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S', (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ' a = RepGroup.of C q V := by
  classical
  intro x S S' mem
  obtain ⟨-, ⟨-, -, -, hfinite, -⟩, Φ', hΦ', hval⟩ :=
    exists_classRingIso_neighbours_of_exists_isTensorProduct hfin hsimple hd hI₀ hq
      fun V W => exists_isTensorProduct hfin hsimple hq V W
  obtain ⟨σ, hσl, hσr, hvar, hmon, hsub⟩ :=
    exists_ringHom_sourceMutatedMatrix (cartan_comm_of_isSymmetric hd)
      (cartan_eq_neg_one_of_neg hfin hd) hI₀
  have hσmem : ∀ a : clusterSubring S, σ a ∈ clusterSubring S' := fun a =>
    hsub.le (Subring.mem_map.2 ⟨a, a.2, rfl⟩)
  let e : clusterSubring S →+* clusterSubring S' :=
    (σ.comp (clusterSubring S).subtype).codRestrict _ hσmem
  have he : ∀ a, (e a : FractionRing (MvPolynomial (Fin (n + n)) ℚ)) = σ a := fun a => rfl
  have hinj : Function.Injective e := fun a b h =>
    Subtype.ext (σ.injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective e := fun b => by
    obtain ⟨a, ha, hab⟩ := Subring.mem_map.1 (hsub.ge b.2)
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  obtain ⟨hi, hrange, ⟨V₁, hV₁, hmem₁, h₁⟩, htens, hmul⟩ := hΦ'
  let Φ : clusterSubring S →+ RepGroup C q := Φ'.comp e.toAddMonoidHom
  have himage : ∀ Z Z' : Set (FractionRing (MvPolynomial (Fin (n + n)) ℚ)), σ '' Z = Z' →
      Φ '' {a | (a : FractionRing _) ∈ Z} = Φ' '' {a | (a : FractionRing _) ∈ Z'} := by
    intro Z Z' hZ
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨e a, show (e a).1 ∈ Z' from hZ ▸ ⟨a, ha, (he a).symm⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, rfl⟩ := hsurj b
      obtain ⟨w, hw, hwa⟩ := (hZ.symm ▸ hb : (e a).1 ∈ σ '' Z)
      exact ⟨a, show a.1 ∈ Z from σ.injective (hwa.trans (he a)) ▸ hw, rfl⟩
  refine ⟨hasFiniteClusterType_of_cartanCounterpart hfin hd ?_ ?_ ?_, Φ, Φ',
      ⟨hi.comp hinj, ?_, ⟨V₁, hV₁, hmem₁, ?_⟩, htens, ?_⟩,
    ⟨hi, hrange, ⟨V₁, hV₁, hmem₁, h₁⟩, htens, hmul⟩, himage _ _ hmon, himage _ _ hvar,
    fun i => ⟨?_, ?_⟩, fun i => ⟨(hval i).1, (hval i).2.1⟩⟩
  · intro i j
    rw [sourceMutatedMatrix_castAdd (cartan_eq_neg_one_of_neg hfin hd),
      sourceMutatedMatrix_castAdd (cartan_eq_neg_one_of_neg hfin hd)]
    simpa [neg_eq_iff_eq_neg] using
      hernandezLeclercMatrix_skew (cartan_comm_of_isSymmetric hd) hI₀ i j
  · refine (hfinite.preimage σ.injective.injOn).subset fun z hz => ?_
    exact hvar.le ⟨z, hz, rfl⟩
  · refine Eq.trans ?_ (cartanCounterpart_hernandezLeclercMatrix (I₀ := I₀) hfin hd)
    ext i j
    simp only [Matrix.cartanCounterpart, Matrix.of_apply,
      sourceMutatedMatrix_castAdd (cartan_eq_neg_one_of_neg hfin hd),
      Matrix.neg_apply, abs_neg]
  · rw [← hrange]
    exact SetLike.coe_injective (hsurj.range_comp Φ')
  · show Φ' (e 1) = _
    rw [map_one, h₁]
  · intro a b V W U hV hW hU ha hb
    show Φ' (e (a * b)) = _
    rw [map_mul]
    exact hmul (e a) (e b) V W U hV hW hU ha hb
  · by_cases h : i ∈ I₀
    · obtain ⟨V, hV, a, ha, hΦa⟩ := (hval i).2.2
      obtain ⟨b, rfl⟩ := hsurj a
      refine ⟨V, by simpa [bipartiteHeight, h] using hV, b, σ.injective ?_, hΦa⟩
      rw [← he, ha]
      exact ((hσl i).trans (if_pos h)).symm
    · obtain ⟨V, hV, a, ha, hΦa⟩ := (hval i).1
      obtain ⟨b, rfl⟩ := hsurj a
      refine ⟨V, by simpa [bipartiteHeight, h] using hV, b, σ.injective ?_, hΦa⟩
      rw [← he, ha]
      exact ((hσl i).trans (if_neg h)).symm
  · obtain ⟨V, hV, a, ha, hΦa⟩ := (hval i).2.1
    obtain ⟨b, rfl⟩ := hsurj a
    refine ⟨V, hV, b, σ.injective ?_, hΦa⟩
    rw [← he, ha]
    exact (hσr i).symm

end QuantumGroup.QuantumAffine
