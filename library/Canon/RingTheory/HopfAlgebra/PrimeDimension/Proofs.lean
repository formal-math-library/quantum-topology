/-
Proofs of Zhu's theorem and its consequences.
-/
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.Hopf.PrimeDimension
import Canon.RingTheory.HopfAlgebra.PrimeDimension.Statements

/-!
# Proofs of the classification of Hopf algebras of prime dimension

All three results come from a group-like element whose powers span the algebra.
-/

open Coalgebra TensorProduct

universe u v w

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {p : ℕ} (hp : p.Prime)

namespace HopfAlgebra

include hp

/-- Proof of `HopfAlgebra.nonempty_bialgEquiv_monoidAlgebra_of_prime_finrank`.

Route: the published proof settles dimension two by commutativity, reduces to the absence of
non-trivial group-like elements in the algebra and its dual (`Hopf.convPow_finrank_eq_one`,
`Hopf.exists_isGroupLikeElem_ne_one_of_algHom`), gets the fourth power of the antipode from
Radford's formula (`Hopf.antipode_fourth_of_leftIntegralOn`) and semisimplicity from the trace
(`Hopf.isSemisimpleRing_of_trace_antipode_sq_ne_zero`). Departure: the semisimple case does not
use the classification of fusion categories of prime dimension; instead the squares of the sizes
of the blocks of the Drinfeld double divide `p ^ 2`
(`Hopf.isIntegral_finrank_div_sq_block`), so the double is commutative and gives a character
(`Hopf.exists_algHom_ne_counit_of_isSemisimpleRing`). -/
theorem nonempty_bialgEquiv_monoidAlgebra_of_prime_finrank_proved (H : Type v) [Ring H]
    [HopfAlgebra k H] (hH : Module.finrank k H = p) :
    Nonempty (H ≃ₐc[k] MonoidAlgebra k (Multiplicative (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : FiniteDimensional k H := Module.finite_of_finrank_pos (hH ▸ hp.pos)
  exact Hopf.nonempty_bialgEquiv_monoidAlgebra_of_finrank_eq_prime hH

/-- Proof of `HopfAlgebra.finrank_monoidAlgebra_and_exists_bialgEquiv_of_prime_finrank`.

Route: both algebras are isomorphic to the group algebra by Zhu's theorem
(`Hopf.nonempty_bialgEquiv_monoidAlgebra_of_finrank_eq_prime`).  As in the published proof a
group-like element other than `1` gives the isomorphism (`Hopf.exists_groupLike_orderOf_eq_prime`),
and one of the dual gives one of the algebra (`Hopf.exists_isGroupLikeElem_ne_one_of_algHom`).
Without any, the algebra is semisimple: in dimension two it is commutative, and in odd dimension
Radford's formula for the fourth power of the antipode (`Hopf.antipode_fourth_of_leftIntegralOn`)
makes the trace of its square nonzero (`Hopf.isSemisimpleRing_of_trace_antipode_sq_ne_zero`).  Maps
of bialgebras respect antipodes by `Hopf.bialgHom_antipode`.  Departure: the semisimple case does
not use the classification of fusion categories of prime dimension, but a character of the algebra
(`Hopf.exists_algHom_ne_counit_of_isSemisimpleRing`). -/
theorem finrank_monoidAlgebra_and_exists_bialgEquiv_of_prime_finrank_proved :
    Module.finrank k (MonoidAlgebra k (Multiplicative (ZMod p))) = p ∧
      (∀ g : Multiplicative (ZMod p),
        IsGroupLikeElem k (MonoidAlgebra.single g (1 : k)) ∧
          antipode k (MonoidAlgebra.single g (1 : k)) = MonoidAlgebra.single g⁻¹ 1) ∧
      ∀ (H : Type v) (H' : Type w) [Ring H] [HopfAlgebra k H] [Ring H'] [HopfAlgebra k H'],
        Module.finrank k H = p → Module.finrank k H' = p →
          ∃ e : H ≃ₐc[k] H', ∀ x : H, e (antipode k x) = antipode k (e x) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, fun g => ⟨?_, ?_⟩, fun H H' _ _ _ _ hH hH' => ?_⟩
  · rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod p)) k),
      Fintype.card_multiplicative, ZMod.card]
  · exact MonoidAlgebra.isGroupLikeElem_single_one g
  · simp
  · have : FiniteDimensional k H := Module.finite_of_finrank_pos (hH ▸ hp.pos)
    have : FiniteDimensional k H' := Module.finite_of_finrank_pos (hH' ▸ hp.pos)
    obtain ⟨e⟩ := Hopf.nonempty_bialgEquiv_monoidAlgebra_of_finrank_eq_prime (p := p) hH
    obtain ⟨e'⟩ := Hopf.nonempty_bialgEquiv_monoidAlgebra_of_finrank_eq_prime (p := p) hH'
    exact ⟨e.trans e'.symm, fun x => Hopf.bialgHom_antipode ((e.trans e'.symm) : H →ₐc[k] H') x⟩

/-- Proof of `HopfAlgebra.isCommutative_isCocomm_isCyclic_groupLike_of_prime_finrank`.

Route: as in the published proof, an algebra without group-like elements other than `1` in it and in
its dual has an antipode whose fourth power is the identity, by Radford's formula
(`Hopf.antipode_fourth_of_leftIntegralOn`), and is semisimple by the trace of its square
(`Hopf.isSemisimpleRing_of_trace_antipode_sq_ne_zero`).  So there is a group-like element of order
`p`, whose powers span the algebra (`Hopf.exists_groupLike_orderOf_eq_prime`); hence it is
commutative and cocommutative, and its group-like elements are these powers by their linear
independence (`Hopf.exists_forall_isGroupLikeElem_iff_of_finrank_eq_prime`).  Departure: the
semisimple case does not use the classification of fusion categories of prime dimension, but a
character of the algebra (`Hopf.exists_algHom_ne_counit_of_isSemisimpleRing`). -/
theorem isCommutative_isCocomm_isCyclic_groupLike_of_prime_finrank_proved (H : Type v) [Ring H]
    [HopfAlgebra k H] (hH : Module.finrank k H = p) :
    (∀ a b : H, a * b = b * a) ∧
      (∀ a : H, TensorProduct.comm k H H (comul a) = comul a) ∧
      (∀ g : H, g ≠ 0 ∧ comul g = g ⊗ₜ[k] g ↔ IsGroupLikeElem k g) ∧
      IsCyclic (GroupLike k H) ∧ Nat.card (GroupLike k H) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : FiniteDimensional k H := Module.finite_of_finrank_pos (hH ▸ hp.pos)
  refine ⟨Hopf.mul_comm_of_finrank_eq_prime hH,
    fun a => LinearMap.congr_fun (Hopf.comm_comul_of_finrank_eq_prime hH) a,
    fun g => ⟨fun ⟨hg, hc⟩ => ⟨?_, hc⟩, fun hg => ⟨hg.ne_zero, hg.comul_eq_tmul_self⟩⟩, ?_⟩
  · have h := congrArg (TensorProduct.lid k H) (rTensor_counit_comul (R := k) g)
    rw [hc] at h
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul] at h
    exact (smul_left_injective k hg) (h.trans (one_smul k g).symm)
  · obtain ⟨g, ho, hiff⟩ := Hopf.exists_forall_isGroupLikeElem_iff_of_finrank_eq_prime (p := p) hH
    let f : Fin p → GroupLike k H := fun i => ⟨g ^ (i : ℕ), (hiff _).2 ⟨i, i.2, rfl⟩⟩
    have hcard : Nat.card (GroupLike k H) = p := by
      rw [← Nat.card_congr (Equiv.ofBijective f ⟨fun i j h => Fin.ext
        (pow_injOn_Iio_orderOf (ho.symm ▸ i.2) (ho.symm ▸ j.2) (congrArg GroupLike.val h)),
        fun x => by
          obtain ⟨i, hi, hx⟩ := (hiff _).1 x.isGroupLikeElem_val
          exact ⟨⟨i, hi⟩, GroupLike.ext hx⟩⟩), Nat.card_fin]
    exact ⟨isCyclic_of_prime_card hcard, hcard⟩

end HopfAlgebra
