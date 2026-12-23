import Canon.RingTheory.KTheory.ExtendedBloch.Statements
import Canon.Lemmas.ExtendedBloch.FlatteningSpace
import Canon.Lemmas.FurtherTheory.ChernSimons.RogersHom

/-!
# The extended Rogers dilogarithm is well defined

The extended Rogers dilogarithm is continuous in the log-parameters and kills the lifted five-term
relations and the transfer relations; its values at the flattenings of non-real shape determine it.
-/

noncomputable section

open FlattenedBloch (Flattening)
open FiniteTypeFoundations (extendedRogers)
open scoped Real

namespace ExtendedBloch

-- The statement's file reaches the normed ring `ℂ` through the normed field.
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

/-- **The extended Rogers dilogarithm is well defined on the extended Bloch group.**

Route: as in the source the function continues across the cuts
(`FiniteTypeFoundations.continuousAt_extendedRogers`) and satisfies the functional equation on all
lifted five-term configurations (`FiniteTypeFoundations.extendedRogers_fiveTerm`). For Rogers' real
functional equation, which the source quotes, stands `RogersSheets.fiveSum_eq_zero`: the signed sum
is locally constant, and its value is the limit at `x = t`, `y = t²`, `t ↓ 0`. For the linear
conditions on the `pᵢ` and `qᵢ`, which the source takes from its lemma on the map `ν`, stands
`RogersSheets.fiveSum_eq_of_exp_eq`. The transfer relations hold by the formula for the function
(`FlattenedBloch.fiveTermRelations_le_ker`). -/
theorem rogers_descends_proved :
    IsOpen {F : Flattening | F.z.1 ∈ Complex.slitPlane ∧ 1 - F.z.1 ∈ Complex.slitPlane} ∧
    Dense {F : Flattening | F.z.1 ∈ Complex.slitPlane ∧ 1 - F.z.1 ∈ Complex.slitPlane} ∧
    Continuous extendedRogers ∧
    (∀ R : Flattening → ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2), Continuous R →
      Set.EqOn R extendedRogers
        {F | F.z.1 ∈ Complex.slitPlane ∧ 1 - F.z.1 ∈ Complex.slitPlane} → R = extendedRogers) ∧
    (∀ z : PreBloch.Shape, extendedRogers ⟨z, 0, 0⟩ = QuotientAddGroup.mk (Complex.dilog z.1
      + Complex.log z.1 * Complex.log (1 - z.1) / 2 - (π : ℂ) ^ 2 / 6)) ∧
    ∃ φ : FlattenedBloch.blochGroup →+ ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2),
      ∀ (c : Flattening →₀ ℤ)
        (hc : (QuotientAddGroup.mk c : FlattenedBloch.PreBlochGroup) ∈ FlattenedBloch.blochGroup),
        φ ⟨QuotientAddGroup.mk c, hc⟩ = c.sum fun F n => n • extendedRogers F := by
  have : DiscreteTopology (AddSubgroup.zmultiples ((π : ℂ) ^ 2)) := inferInstance
  have : IsClosed (AddSubgroup.zmultiples ((π : ℂ) ^ 2) : Set ℂ) :=
    AddSubgroup.isClosed_of_discrete
  have hd : Dense {F : Flattening | F.z.1 ∈ Complex.slitPlane ∧ 1 - F.z.1 ∈ Complex.slitPlane} :=
    FlattenedBloch.dense_im_ne_zero.mono fun F (hF : F.z.1.im ≠ 0) => by
      simp [Complex.mem_slitPlane_iff, hF]
  refine ⟨(Complex.isOpen_slitPlane.preimage FlattenedBloch.continuous_shape).inter
      (Complex.isOpen_slitPlane.preimage (continuous_const.sub FlattenedBloch.continuous_shape)),
    hd, FlattenedBloch.continuous_extendedRogers,
    fun R hR h => hR.ext_on hd FlattenedBloch.continuous_extendedRogers h, fun z => ?_,
    FurtherTheory.ChernSimons.rogersHom.comp FlattenedBloch.blochGroup.subtype, fun c hc => rfl⟩
  simp [extendedRogers]

end ExtendedBloch

end
