import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.PlatMembership
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.MixedFormEven
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralSlot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CentralValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.Parity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.DimensionParity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.RootColourSlots

/-!
# One slot of the induction on root colours

If the quantum traces of a central element of the completed core on the colours in the root lattice
lie in the Habiro ring in `q`, also without finitely many levels of the twist, then so do the
values of its Cartan part at these weights, as the quantum dimensions do, and by parity its twist
value.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 6 and 8, with the grading replaced by parity.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.twistFormValue_mem_range_habiroSeries`: the slot.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open Canon.HabiroRing (seriesValue)

namespace Canon

namespace FormalQuantumGroup

variable {I : Type} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- **One slot**: a central element of the completed core whose quantum traces on the colours in
the root lattice outside finitely many levels of the twist lie in the Habiro ring in `q` has twist
values there, if they lie in that in `v`. -/
theorem IsStandardData.twistFormValue_mem_range_habiroSeries [Nonempty I]
    (h : IsStandardData D d w) {y : RootPower D.a d 1}
    (hy : y ∈ evenPlainMixedCompletion D d w 1) (hcen : ∀ x, Commute y x)
    {c : (Fin 1 → PBWIndex w) → PowerSeries ℂ} (hc : IsAdicNull (PowerSeries.X : PowerSeries ℂ) c)
    (hyc : HasAdicSum (PowerSeries.X : PowerSeries ℂ)
      (fun J ↦ c J • coreTensorBasis D d w h J) y)
    {ε : ℤˣ} {z : PowerSeries ℂ} (hz : IsTwistFormValue D d w ε y z)
    (hzR : z ∈ (seriesValue (constantCoeff_parameterHom_T 1)).range) (A : Finset ℤ)
    (htr : ∀ (r : I →₀ ℤ) (m : I → ℕ), D.weightLattice.rootHom r = (fun i ↦ (m i : ℤ)) →
      D.twistExponentOfRoot r ∉ A →
        cartanEval (fun j ↦ ((D.d j * (m j : ℤ) : ℤ) : ℂ)) (cartanPart fun J ↦ c fun _ ↦ J) *
          parameterHom (D.dimensionLaurent m) ∈ habiroSeries.range) :
    z ∈ habiroSeries.range := by
  have hD := h.isFiniteType
  have := hD.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  obtain ⟨v, hv⟩ : ∃ v : (HabiroRing ℤ)ˣ, (v : HabiroRing ℤ) = HabiroRing.q ℤ :=
    ⟨(IsUnit.of_mul_eq_one _ (HabiroRing.exists_q_mul_eq_one (R := ℤ)).choose_spec).unit, rfl⟩
  have hU : ∀ a : PBWIndex w →₀ ℤ[T;T⁻¹],
      (a.sum fun J r ↦ parameterHom r • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J)) ∈
        (mixedPower D d w 1).toAddSubgroup →
      ∀ κ, pbwScale D ((0, κ, 0) : PBWIndex w) ∣ a (0, κ, 0) := fun a ha κ ↦
    h.pbwScale_dvd_of_mem_mixedPower (a := a) ha (0, κ, 0)
  obtain ⟨g, hg, hgF, -⟩ := exists_approximant_of_mem_mixedCompletion
    (U := (mixedPower D d w 1).toAddSubgroup) h hv hU hc hyc hy
  refine hD.mem_range_habiroSeries_of_approximant A hv ε hg hgF (fun r hr hA ↦ ?_)
    (CartanDatum.forall_eventually_dvd_sub_gaussValue_of_gaussSeries hgF
      (by rw [← Nat.card_eq_fintype_card]
          exact h.natCard_mul_twistDenominator_mul_eq hz hc hyc hcen)) hzR
  obtain ⟨m, hm⟩ : ∃ m : I → ℕ, D.weightLattice.rootHom r = fun i ↦ (m i : ℤ) :=
    ⟨_, funext fun i ↦ (Int.toNat_of_nonneg (hr i)).symm⟩
  have hval := CartanDatum.cartanEval_mem_range_seriesValue hv hg hgF
    ((fun i ↦ (m i : ℤ)) + D.weylVector)
  rw [add_sub_cancel_right] at hval
  rw [hm]
  obtain ⟨δ, hδ, hδ'⟩ := hD.exists_habiroSeries_eq_dimensionLaurent (n := m) ⟨r, hm⟩
  exact mem_range_habiroSeries_of_mul hval hδ (hδ'.symm ▸ htr r m hm hA)

end FormalQuantumGroup

end Canon

end
