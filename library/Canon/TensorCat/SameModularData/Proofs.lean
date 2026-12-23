/-
Proofs that modular categories are not determined by their modular data.
-/
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.TensorCat.MignardSchauenburg.CenterTraces
import Canon.Lemmas.TensorCat.MignardSchauenburg.Inequivalent
import Canon.Lemmas.TensorCat.MignardSchauenburg.Model
import Canon.Lemmas.TensorCat.MignardSchauenburg.ModularData
import Canon.TensorCat.SameModularData.Statements
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Modular categories are not determined by their modular data: proofs

Proofs of the two statements of `Canon.TensorCat.SameModularData.Statements`. The modular
categories are the centres of the graded vector spaces on a non-abelian group of order `p q`
twisted by the cocycles inflated from the cyclic group of order `p` at the squares
`1 ^ 2, 2 ^ 2, …` (`TensorCat.exists_inflated_family`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

open CategoryTheory MonoidalCategory MignardSchauenburg VecG

/-- For every `n` there are a prime `p > 2n`, a group with a frame and, for `i < n`, the centres
for the cocycles of the squares `(i + 1) ^ 2`: pairwise with the same modular data and pairwise
not braided equivalent. -/
theorem exists_inflated_family (n : ℕ) :
    ∃ (p : ℕ) (_ : NeZero p) (G : Type) (_ : Group G) (_ : Finite G)
      (π : G →* Multiplicative (ZMod p)),
      (∀ i j : Fin n, HaveSameModularData ℂ (centerTwist ℂ (inflCocycle π ((i.val + 1) ^ 2)))
        (centerTwist ℂ (inflCocycle π ((j.val + 1) ^ 2)))) ∧
      ∀ i j : Fin n, i ≠ j → ¬ IsBraidedEquivalent ℂ
        (DrinfeldCenter (VecG ℂ (inflCocycle π ((i.val + 1) ^ 2))))
        (DrinfeldCenter (VecG ℂ (inflCocycle π ((j.val + 1) ^ 2)))) := by
  obtain ⟨p, q, G, _, _, hp, hq, hnp, ⟨F⟩⟩ := exists_frame (2 * n + 2)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  have hne : ∀ i : Fin n, ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := fun i h => by
    have := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega
  refine ⟨p, inferInstance, G, inferInstance, inferInstance, F.proj,
    fun i j => F.haveSameModularData hp2 (hne i) (hne j), fun i j hij => ?_⟩
  refine F.not_isBraidedEquivalent hp2 (hne j) fun h => hij ?_
  push_cast at h
  refine Fin.ext ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · have h' : ((i.val + 1 : ℕ) : ZMod p) = ((j.val + 1 : ℕ) : ZMod p) := by exact_mod_cast h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h'
    omega
  · rw [eq_neg_iff_add_eq_zero] at h
    have h' : ((i.val + 1 + (j.val + 1) : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h')
    omega

/-- **Modular data do not classify modular tensor categories.**

Route: the source takes the centres of `Vect_G^{ω^u}` for a non-abelian group of order `pq`. Its
Lemma 3.1 (pairwise inequivalence) rests on Morita equivalence and the classification of
group-theoretical categories (Etingof–Nikshych–Ostrik, Naidu, Goff–Mason–Ng); departure:
`MignardSchauenburg.Frame.not_isBraidedEquivalent` proves it directly from the transported double
braiding and a power of a self-braiding. In its Proposition 4.1 the simple objects, quoted from
Dijkgraaf–Pasquier–Roche, are `MignardSchauenburg.Frame.labelEquiv`, and the formulas of
Coste–Gannon–Ruelle for the modular data are `VecG.endScalar_sPairing_center` and
`VecG.twistScalar_eq_of_diag`; departure: the Galois conjugation of these formulas and the Galois
symmetry of modular data in its Corollary 4.2 (Coste–Gannon; Dong–Lin–Ng) are replaced by
`MignardSchauenburg.Frame.haveSameModularData`, which computes the modular data of the cocycles of
squares in one labelling. Modularity, which the source quotes, is
`VecG.isModular_pivotalTwist_drinfeldCenter` and
`DrinfeldCenter.hasTrivialMugerCenter_of_isFusion`. -/
theorem exists_haveSameModularData_not_isBraidedEquivalent_proved :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RigidCategory C)
      (_ : PivotalCategoryB C)
      (D : Type 1) (_ : Category.{0} D) (_ : Preadditive D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : RigidCategory D)
      (_ : PivotalCategoryB D),
      (IsFusion ℂ C ∧ IsSpherical C ∧ HasTrivialMugerCenter C) ∧
      (IsFusion ℂ D ∧ IsSpherical D ∧ HasTrivialMugerCenter D) ∧
      HaveSameModularData ℂ (pivotalTwist C pivotalIso pivotalIso_naturality)
        (pivotalTwist D pivotalIso pivotalIso_naturality) ∧
      ¬ IsBraidedEquivalent ℂ C D := by
  obtain ⟨p, _, G, _, _, π, hsame, hne⟩ := exists_inflated_family 2
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hmod : ∀ u, IsFusion ℂ (DrinfeldCenter (VecG ℂ (inflCocycle π u))) ∧
      IsSpherical (DrinfeldCenter (VecG ℂ (inflCocycle π u))) ∧
      HasTrivialMugerCenter (DrinfeldCenter (VecG ℂ (inflCocycle π u))) := fun u =>
    ⟨(isModular_pivotalTwist_drinfeldCenter ℂ _ hG).1.1, inferInstance,
      DrinfeldCenter.hasTrivialMugerCenter_of_isFusion ℂ inferInstance⟩
  exact ⟨DrinfeldCenter (VecG ℂ (inflCocycle π ((((0 : Fin 2) : ℕ) + 1) ^ 2))), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    DrinfeldCenter (VecG ℂ (inflCocycle π ((((1 : Fin 2) : ℕ) + 1) ^ 2))), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hmod _, hmod _, hsame 0 1, hne 0 1 (by decide)⟩

open Classical in
/-- **Arbitrarily large families of modular categories sharing their modular data.**

Route: the source's centres of `Vect_G^{ω^u}` for a non-abelian group of order `p q`, with a prime
`p > 2n` and a prime `q ≡ 1` modulo `p` from Dirichlet's theorem `Nat.exists_prime_gt_modEq_one`.
The source's Lemma 3.1 (pairwise inequivalence) is
`MignardSchauenburg.Frame.not_isBraidedEquivalent`; departure: Morita equivalence and the
classification of group-theoretical categories, which it cites (Etingof–Nikshych–Ostrik, Ostrik,
Naidu, Goff–Mason–Ng), are not used. Its Corollary 4.2 is
`MignardSchauenburg.Frame.haveSameModularData`, for the cocycles of `1 ^ 2, …, n ^ 2`; departure:
this computes their modular data in one labelling of the simple objects
(`MignardSchauenburg.Frame.labelEquiv`, quoted there from Dijkgraaf–Pasquier–Roche), where the
source combines its Proposition 4.1, the Galois conjugation of the modular data, with the Galois
symmetry of modular data (Coste–Gannon; Dong–Lin–Ng). The formulas of Coste–Gannon–Ruelle for the
modular data are `VecG.endScalar_sPairing_center` and `VecG.twistScalar_eq_of_diag`. Modularity is
`VecG.isModular_pivotalTwist_drinfeldCenter`. -/
theorem exists_family_haveSameModularData_not_isBraidedEquivalent_proved (n : ℕ) (_hn : 1 ≤ n) :
    ∃ (C : Fin n → Type 1) (_ : ∀ i, Category.{0} (C i)) (_ : ∀ i, Preadditive (C i))
      (_ : ∀ i, Linear ℂ (C i)) (_ : ∀ i, MonoidalCategory (C i))
      (_ : ∀ i, BraidedCategory (C i)) (_ : ∀ i, RightRigidCategory (C i))
      (θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)),
      (∀ i, IsModularTensorCategory ℂ (θ i)) ∧
      (∀ i j, HaveSameModularData ℂ (θ i) (θ j)) ∧
      ∀ i j, i ≠ j → ¬ IsBraidedEquivalent ℂ (C i) (C j) := by
  obtain ⟨p, _, G, _, _, π, hsame, hne⟩ := exists_inflated_family n
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨fun i => DrinfeldCenter (VecG ℂ (inflCocycle π ((i.val + 1) ^ 2))),
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => centerTwist ℂ _, fun i => ?_, hsame, hne⟩
  obtain ⟨hpre, hfin, hS⟩ := isModular_pivotalTwist_drinfeldCenter ℂ
    (inflCocycle π ((i.val + 1) ^ 2)) hG
  let _ := Fintype.ofFinite
    (SimpleClass (DrinfeldCenter (VecG ℂ (inflCocycle π ((i.val + 1) ^ 2)))))
  exact ⟨hpre, inferInstance, (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 (Matrix.nondegenerate_iff_det_ne_zero.1 hS))⟩

end TensorCat
