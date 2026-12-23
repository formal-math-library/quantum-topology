import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourNullSkein
import Canon.Other.Proofs.Lemmas.Skein.Encircling.ColourStack
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily
import Canon.Other.Proofs.TQFT.BHMV.StateSpace

/-!
# Strands through a disc at a root of unity

When `A ^ 4` has order `r`, the colour `r - 1` on a loop round `r - 1` strands is zero in the state
space, while by the loop lemma it is a nonzero multiple of the strands up to links with two fewer
on some level. So `r - 1` strands through a disc are a combination of such links.

## Main results

* `Canon.BHMVPlanar.mkQ_threadEach_eq_zero`, `Canon.BHMVPlanar.eval_S_loopEigen_ne_zero`
* `Canon.BHMVPlanar.vector_mem_map_fewerSpan`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein Skein.Encircling

variable {genera : List ℕ} {K : Type*} [Field K] {A : Kˣ}
  {φ : EuclideanSpace ℝ (Fin 3) → standardHandlebodyUnion genera}
  {C : Set (TangentBundle (𝓡 3) (standardHandlebodyUnion genera))}
  {L₀ : FramedLink (𝓡 3) (standardHandlebodyUnion genera)} {X : Finset ℝ}

/-- In the state space at a root of unity a skein with the colour `r - 1` on a component is
zero. -/
theorem mkQ_threadEach_eq_zero {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    (J : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (Q : Fin J.numComponents → K[X]) (i : Fin J.numComponents)
    (hQ : Q i = Chebyshev.S K ((r : ℤ) - 1)) :
    Submodule.mkQ (pairingRadical K A
        (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
        Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera))
      (SkeinModule.threadEach (standardHandlebodyOrientation genera) A J Q) = 0 := by
  have hpow : A ^ (4 * r) = 1 := by rw [pow_mul, ← hA, pow_orderOf_eq_one]
  have hne : A ^ 4 ≠ 1 := fun h => by
    rw [h, orderOf_one] at hA
    omega
  have hreg : ∀ x : K, (((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K)) * x = 0 → x = 0 :=
    fun x hx => (mul_eq_zero.1 hx).resolve_left fun h => hne (by
      have e : A ^ (2 : ℤ) = A ^ (-2 : ℤ) := Units.ext (sub_eq_zero.1 h)
      rw [zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add] at e
      simpa using e)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact mem_pairingRadical.2 fun L hL => SkeinModule.unionMap_threadEach_eq_zero hreg
    (by omega) hpow (fun x hx => (mul_eq_zero.1 hx).resolve_left hrK) _ _ _ L hL J Q i hQ

/-- The colour `r - 1` does not vanish at the value of a loop round `r - 1` strands. -/
theorem eval_S_loopEigen_ne_zero {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r)
    (hrK : (r : K) ≠ 0) :
    (Chebyshev.S K ((r : ℤ) - 1)).eval (loopEigen A (r - 1)) ≠ 0 := by
  have h2 : ((A : K) ^ (2 * r)) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * r * 2 = 4 * r by ring, ← Units.val_pow_eq_pow_val, pow_mul, ← hA,
      pow_orderOf_eq_one, Units.val_one]
  rw [loopEigen, show 2 * (r - 1) + 2 = 2 * r by omega, Units.val_inv_eq_inv_val, inv_pow]
  rcases sq_eq_one_iff.1 h2 with h | h <;> rw [h]
  · rw [inv_one, show (-1 : K) - 1 = -2 by ring, Chebyshev.S_eval_neg_two]
    push_cast
    rw [sub_add_cancel, mul_ne_zero_iff]
    exact ⟨((Int.negOnePow _).isUnit.map (Int.castRingHom K)).ne_zero, hrK⟩
  · rw [inv_neg, inv_one, show -(-1 : K) - -1 = 2 by ring, Chebyshev.S_eval_two]
    push_cast
    rwa [sub_add_cancel]

/-- In the state space at a root of unity `r - 1` strands through a disc are combinations of
links with two fewer on some level of the box. -/
theorem vector_mem_map_fewerSpan {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r)
    (hrK : (r : K) ≠ 0) (hφ : IsPositiveEmbedding (standardHandlebodyOrientation genera) φ)
    (hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0) (hn : X.card + 2 = r)
    (h₀ : HoldsInBox φ C (lineSet (insert 0 X)) L₀) :
    bhmvStateSpace.vector K A L₀ ∈
      (fewerSpan (standardHandlebodyOrientation genera) K A φ C (r - 1)).map
        (Submodule.mkQ (pairingRadical K A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
          Subtype.val_injective
          (isOrientationPreserving_standardHandlebodyOrientation genera))) := by
  set q := Submodule.mkQ (pairingRadical K A
    (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
    Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera))
  obtain ⟨J, i, Q, hQ, hmem⟩ := exists_threadEach_stack hφ A hX h₀ (n := r - 1) (by omega)
    (Chebyshev.S K ((r : ℤ) - 1))
  have hz : q (SkeinModule.threadEach (standardHandlebodyOrientation genera) A J Q) = 0 :=
    mkQ_threadEach_eq_zero hr hA hrK J Q i hQ
  have h := Submodule.mem_map_of_mem (f := q) hmem
  rw [map_sub, hz, zero_sub, map_smul] at h
  exact (Submodule.smul_mem_iff _ (eval_S_loopEigen_ne_zero hr hA hrK)).1 (neg_mem_iff.1 h)

end Canon.BHMVPlanar
