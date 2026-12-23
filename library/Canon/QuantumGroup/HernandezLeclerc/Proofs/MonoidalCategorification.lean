/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Categorification
import Canon.QuantumGroup.HernandezLeclerc.Proofs.SimpleClasses
import Canon.QuantumGroup.HernandezLeclerc.Proofs.SourceSeedRing
import Canon.QuantumGroup.HernandezLeclerc.Statements

/-!
# `C_1` is a monoidal categorification: proofs

The three theorems on cluster monomials and `C_1`, all at the source-mutated seed.
-/

noncomputable section

open Finset

namespace QuantumGroup.QuantumAffine

open Cluster SkewSymmetrizableSeed

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}


/-- The principal part of the source-mutated matrix is skew-symmetric. -/
theorem sourceMutatedMatrix_skew (hfin : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (i j : Fin n) :
    sourceMutatedMatrix C.cartan I₀ (Fin.castAdd n i) (mutableEquiv n j) =
      -sourceMutatedMatrix C.cartan I₀ (Fin.castAdd n j) (mutableEquiv n i) := by
  rw [sourceMutatedMatrix_castAdd (cartan_eq_neg_one_of_neg hfin hd),
    sourceMutatedMatrix_castAdd (cartan_eq_neg_one_of_neg hfin hd)]
  simpa [neg_eq_iff_eq_neg] using
    hernandezLeclercMatrix_skew (cartan_comm_of_isSymmetric hd) hI₀ i j

/-- `C_1` categorifies the cluster algebra of the source-mutated seed. -/
theorem exists_monoidalCategorification_sourceMutated (hfin : C.IsFiniteType)
    (hsimple : C.IsIndecomposable) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
      algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (MvPolynomial.X u)
    let S := (x, sourceMutatedMatrix C.cartan I₀)
    let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
    HasFiniteClusterType S C.cartan ∧
    ∃ Φ : clusterSubring S →+ RepGroup C q,
      (IsMonoidalCategorification C q mem S Φ ∧
        Set.BijOn Φ {a | (a : FractionRing _) ∈ clusterMonomials S}
          (RepGroup.of C q '' {V | mem V ∧ IsRealSimple C q V})) ∧
      ∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V := by
  classical
  intro x S mem
  obtain ⟨htype, Φ, Φ', hΦ, hΦ', hmon, -, hval, hval'⟩ :=
    exists_classRingIso_sourceMutated hfin hsimple hd hI₀ hq
  refine ⟨htype, Φ, ?_, hval⟩
  refine isMonoidalCategorification_of_image_clusterMonomials hfin hq
    ⟨fun _ => 1, fun _ => Int.one_pos, fun i j => by
      simpa using sourceMutatedMatrix_skew hfin hd hI₀ i j⟩ hΦ ?_
  exact hmon.trans (image_clusterMonomials_eq_simple hfin hsimple hd hI₀ hq Φ' hΦ' hval')

open MvPolynomial

variable (C q I₀)

/-- **Nakajima**: the cluster monomials go bijectively to the classes of the real simple objects.

Route: Nakajima's proof realises the truncated q-characters by perverse sheaves on graded quiver
varieties and quiver Grassmannians, and finds the cluster monomials by cluster tilting theory, the
formula of Caldero and Chapoton and the canonical decompositions of Kac and Schofield.
Departure: none of this is used, the proof is algebraic.
Truncated weight multiplicities of a simple module are ranks of residue pairings
(`finrank_lWeightSpace_truncation`), these ranks obey the rule of reflections
(`isReflectionRule_bipartiteRank`), so the truncation is the expansion of the exponents at a
bipartite seed, which is a cluster monomial, and every cluster monomial occurs by its leading
exponent (`Cluster.clusterMonomials_hernandezLeclercMatrix`).  The isomorphism with the ring of
classes is `exists_classRingIso_sourceMutated`; as in the source, the T-system gives the first
exchange relations (`qCharacter_tSystem`), and characters determine classes
(`exists_injective_addMonoidHom_qCharacter`). -/
theorem exists_clusterMonomials_eq_realSimple_proved (hADE : C.IsADE)
    (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
      algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)
    let S := (x, sourceMutatedMatrix C.cartan I₀)
    let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
    ∃ Φ : clusterSubring S →+ RepGroup C q, IsClassRingIso C q mem Φ ∧
      (∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
      Set.BijOn Φ {a | (a : FractionRing _) ∈ clusterMonomials S}
        (RepGroup.of C q '' {V | mem V ∧ IsRealSimple C q V}) := by
  intro x S mem
  obtain ⟨-, Φ, ⟨hΦ, hbij⟩, hval⟩ :=
    exists_monoidalCategorification_sourceMutated (q := q) hADE.2 hsimple hADE.1.1 hI₀ hq
  exact ⟨Φ, hΦ.1, hval, hbij⟩

/-- **Hernandez–Leclerc**: monoidal categorification in types `A_n` and `D_4`.

Route: Hernandez and Leclerc compare truncated q-characters with the F-polynomials of Fomin and
Zelevinsky and check pairs of compatible roots type by type, which is enough by their theorem on
tensor products with simple pairs of factors and by the cluster expansion of Fomin and Zelevinsky.
Departure: none of these results is used.  Simple classes and cluster monomials are identified in
every simply laced type (`image_clusterMonomials_eq_simple`), so the case is that of
`exists_monoidalCategorification_sourceMutated`, at the source-mutated seed; the hypothesis on the
type is not used. -/
theorem exists_monoidalCategorification_typeA_D4_proved (hADE : C.IsADE)
    (hsimple : C.IsIndecomposable)
    (_htype : C.cartan.SameCartanKillingType (CartanMatrix.A n) ∨
      C.cartan.SameCartanKillingType (CartanMatrix.D 4))
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    ∃ B : Matrix (Fin (n + n)) (mutableLabels n) ℤ,
      (Cluster.principalPart B).transpose = -Cluster.principalPart B ∧
      let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
        algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)
      let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
      HasFiniteClusterType (x, B) C.cartan ∧
      ∃ Φ : clusterSubring (x, B) →+ RepGroup C q,
        IsMonoidalCategorification C q mem (x, B) Φ ∧
        ∀ i, ∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring (x, B), (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V := by
  obtain ⟨htype', Φ, ⟨hΦ, -⟩, hval⟩ :=
    exists_monoidalCategorification_sourceMutated (q := q) hADE.2 hsimple hADE.1.1 hI₀ hq
  refine ⟨sourceMutatedMatrix C.cartan I₀, Matrix.ext fun i j => ?_, htype', Φ, hΦ,
    fun i => (hval i).2⟩
  obtain ⟨a, rfl⟩ := (mutableEquiv n).surjective i
  obtain ⟨b, rfl⟩ := (mutableEquiv n).surjective j
  simpa [Cluster.principalPart] using sourceMutatedMatrix_skew hADE.2 hADE.1.1 hI₀ b a

/-- **Nakajima**: `C_1` is a monoidal categorification in every type `A`, `D`, `E`.

Route: the T-system (`qCharacter_tSystem`) gives the first exchange relations and the isomorphism
with the ring of classes (`exists_classRingIso_sourceMutated`). Departure: in place of graded quiver
varieties, the cluster characters of Caldero, Chapoton and Keller, cluster tilting theory and
canonical decompositions, simple classes and cluster monomials are identified by residue ranks
(`image_clusterMonomials_eq_simple`). Then `isMonoidalCategorification_of_image_clusterMonomials`
takes real objects from squares of cluster monomials and prime ones from the irreducibility of
cluster variables in the cluster algebra (`Cluster.eq_one_or_neg_one_of_mul_eq_clusterVariable`). -/
theorem exists_monoidalCategorification_ADE_proved (hADE : C.IsADE)
    (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
      algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)
    let S := (x, sourceMutatedMatrix C.cartan I₀)
    let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
    HasFiniteClusterType S C.cartan ∧
    ∃ Φ : clusterSubring S →+ RepGroup C q, IsMonoidalCategorification C q mem S Φ ∧
      ∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V := by
  intro x S mem
  obtain ⟨htype, Φ, ⟨hΦ, -⟩, hval⟩ :=
    exists_monoidalCategorification_sourceMutated (q := q) hADE.2 hsimple hADE.1.1 hI₀ hq
  exact ⟨htype, Φ, hΦ, hval⟩

end QuantumGroup.QuantumAffine
