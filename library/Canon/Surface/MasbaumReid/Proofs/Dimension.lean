/-
A lower bound on the dimension of the SO(3) spaces.
-/
import Canon.Bridge.Proofs.BHMV.SplittingFinite
import Canon.Lemmas.WRT.EmptyVector
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalDimension

/-!
# The dimension of the spaces at a root of order `2 r`

The state space of the standard handlebody maps onto the space of a Heegaard splitting compatibly
with the operators of the skeins of the surface.  As these give all endomorphisms of the state
space and the space of the splitting is not zero, the map is bijective, and the colourings of a
row of petals bound the dimension below.

## Main results

* `WRT.HeegaardSplitting.le_finrank_bhmvSpace`: at a primitive root of order `2 (2 m + 1)` and
  positive genus the dimension is at least `m`.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon.TL

/-- The truncated rule for the product with the colour zero. -/
theorem truncatedCG_self {k a : ℕ} (ha : a ≤ k) :
    truncatedCG k 0 a a = 1 ∧ truncatedCG k a a 0 = 1 := by
  constructor <;> simp only [truncatedCG] <;> rw [if_pos] <;> omega

/-- Every colouring of a row of petals contributes. -/
theorem one_le_petalMultiplicity {k : ℕ} : ∀ {g : ℕ} (a : Fin g → ℕ), (∀ j, a j ≤ k) →
    1 ≤ petalMultiplicity k a 0
  | 0, a, _ => by simp [petalMultiplicity]
  | g + 1, a, ha => by
    have hl := truncatedCG_self (ha (Fin.last g))
    have ih := one_le_petalMultiplicity (fun j => a j.castSucc) fun j => ha j.castSucc
    rw [petalMultiplicity]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨a (Fin.last g), by have := ha (Fin.last g); omega⟩ : Fin (k + 1))))
    rw [hl.2, mul_one]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (0 : Fin (k + 1))))
    simp only [Fin.val_zero, hl.1, mul_one]
    exact ih

end Canon.TL

open Skein Skein.OtherBridge Canon

namespace WRT.HeegaardSplitting

-- The further imports offer second instances for the smooth line; keep those of the statements.
attribute [local instance 10000] ContMDiffAdd.toIsManifold chartedSpaceSelf

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F]
  {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : HeegaardSplitting oF g)

/-- **The lower bound.** -/
theorem le_finrank_bhmvSpace (hg : 1 ≤ g) {m : ℕ} (hm : 1 ≤ m) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) :
    m ≤ finrank ℂ (BHMVSpace s ℂ A) := by
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨ΦL, -, hΦL⟩ := exists_hom_of_triple s.lowerOrientation ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨ΦS, -, hΦS⟩ := exists_hom_of_triple s.orientation ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨π, -, hπ⟩ := exists_algHom_surjective_of_triple oF ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨c, hc, Θ, hΘs, hΘ⟩ :=
    s.exists_stateSpace_intertwiner ΦL hΦL ΦS hΦS π hπ (p := 2 * m + 1) (by omega) hA
  have hA' : IsPrimitiveRoot A (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.1 hA
  have : Module.Finite ℂ (bhmvStateSpace ℂ A [g]) := BHMVPlanar.finite_bhmvStateSpace
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * (2 * m + 1), by omega, hA'.pow_eq_one⟩)
    (hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)) [g]
  obtain ⟨Φ, hΦs, hΦ⟩ :=
    BHMVPlanar.exists_surjective_algHom_isTQFTOperator (p := 2 * m + 1) (by omega) hA hc
  have hne : BHMVSpace.mk s ℂ A (Skein.SkeinModule.mk s.lowerOrientation ℂ A ∅) ≠ 0 :=
    s.mk_mk_empty_ne_zero ℂ A
  have hinj : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hker
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
    refine hne ?_
    obtain ⟨u, hu⟩ := hΘs (BHMVSpace.mk s ℂ A (Skein.SkeinModule.mk s.lowerOrientation ℂ A ∅))
    obtain ⟨f, hf⟩ := Projective.exists_dual_ne_zero ℂ hv0
    obtain ⟨x, hx⟩ := hΦs ((f v)⁻¹ • f.smulRight u)
    have h := hΘ Φ hΦ x v
    rw [LinearMap.mem_ker.1 hv, map_zero, hx, LinearMap.smul_apply, LinearMap.smulRight_apply,
      inv_smul_smul₀ hf, hu] at h
    exact h.symm
  rw [← (LinearEquiv.ofBijective Θ ⟨hinj, hΘs⟩).finrank_eq]
  refine le_trans ?_ (BHMVPlanar.sum_petalMultiplicity_le_finrank (g := g) (r := 2 * m + 1)
    (s := 2 * m + 1) (m := m) (by omega) (by omega) (by omega)
    ((hA.pow (by omega) (rfl : 2 * (2 * m + 1) = 2 * (2 * m + 1))).pow_of_coprime 2
      (Nat.coprime_two_left.2 ⟨m, rfl⟩) |> fun h => by rwa [← pow_mul] at h)
    (hA.pow (by omega) rfl))
  refine le_trans ?_ (Finset.sum_le_sum fun a _ =>
    Canon.TL.one_le_petalMultiplicity (fun j => (a j : ℕ)) fun j => by have := (a j).isLt; omega)
  simpa using Nat.le_self_pow (by omega : g ≠ 0) m

end WRT.HeegaardSplitting

end
