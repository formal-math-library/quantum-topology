import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylGroupFiniteType
import Mathlib.Data.Fintype.Lattice

/-!
# Existence of the longest element

In finite type a reduced word of greatest length is a word of the longest element.
-/

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- Every element of the Weyl group is the product of a reduced word. -/
lemma exists_isReducedWord {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hg : g ∈ D.weylGroup) :
    ∃ w, D.IsReducedWord w ∧ D.wordProd w = g := by
  classical
  obtain ⟨u, hu⟩ := D.exists_wordProd_eq hg
  have h : ∃ n, ∃ w : List I, w.length = n ∧ D.wordProd w = g := ⟨_, u, rfl, hu⟩
  obtain ⟨w, hlen, hw⟩ := Nat.find_spec h
  exact ⟨w, fun v hv => hlen ▸ Nat.find_le ⟨v, rfl, hv.trans hw⟩, hw⟩

/-- In finite type there is a reduced word of the longest element. -/
theorem IsFiniteType.exists_isLongestWord (hD : D.IsFiniteType) :
    ∃ w, D.IsLongestWord w := by
  have := D.finite_weylGroup hD
  choose f hred hprod using fun g : D.weylGroup => exists_isReducedWord g.2
  obtain ⟨g, hg⟩ := Finite.exists_max fun g => (f g).length
  refine ⟨f g, hred g, fun i => ?_⟩
  refine (hD.nonneg_or_nonpos (D.wordProd_mem_weylGroup (f g)) i).resolve_left fun hp => ?_
  let h : D.weylGroup := g * ⟨_, D.simpleReflection_mem_weylGroup i⟩
  have hh : D.wordProd (f h) = D.wordProd (f g) * D.simpleReflection i := by
    rw [hprod, hprod]
    rfl
  have hn : D.wordProd (f h) (single i 1) ≤ 0 := by
    rw [hh, LinearEquiv.mul_apply, simpleReflection_single_self, map_neg]
    exact neg_nonpos.2 hp
  obtain ⟨v, hlen, hv⟩ := hD.exists_exchange i (f h) hn
  have hvg : D.wordProd v = D.wordProd (f g) := mul_right_cancel (hv.symm.trans hh)
  have := hred g v hvg
  have := hg h
  omega

end Canon.CartanDatum
