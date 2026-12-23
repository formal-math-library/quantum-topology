/-
The identity functor gives the Crane–Yetter invariant exactly for modular categories.
-/
import Canon.Lemmas.StatementNotions.Dichromatic.DottedUnknot
import Canon.QuantumInvariant.Dichromatic.Proofs.CraneYetter
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.Value

/-!
# The range of `CY_C = I_id`

For a modular category the Crane–Yetter invariant is the dichromatic invariant of the identity
functor.  Conversely, if they agree on `S¹ × S³`, then `dim Ω_C` is its own quotient by the
dimension of the Müger centre, so the centre is trivial.

## Main results

* `StatementNotions.forall_isInvariant_id_iff_craneYetter_iff_isModular`.
-/

universe v u

noncomputable section

namespace StatementNotions

open CategoryTheory MonoidalCategory TensorCat Dichromatic
open scoped Manifold ContDiff

/-- **The identity functor gives the Crane–Yetter invariant exactly in the modular case.**  For a
ribbon fusion category over the complex numbers the dichromatic invariant of the identity functor
is the Crane–Yetter invariant on all closed connected oriented smooth 4-manifolds if and only if
the category is modular.

Route: one direction is `Dichromatic.isInvariant_id_iff_stateSum_proved`; for the other the value
of one dotted circle (`StatementNotions.IsInvariant.circle_prod_sphere`) for the identity and for
the inclusion in the centre gives the transparent dimension `1`, so a trivial Müger centre
(`StatementNotions.hasTrivialMugerCenter_of_transparentDim_id_eq_one`). -/
theorem forall_isInvariant_id_iff_craneYetter_iff_isModular {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) :
    letI : PivotalCategoryB C := twistPivotal θ hC.2.1
    (∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
      [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W) (z : ℂ),
      IsInvariant ℂ θ (𝟭 C) W o z ↔ HandleCalculus.IsCraneYetterInvariant ℂ θ W o z) ↔
      IsModular ℂ θ := by
  let : PivotalCategoryB C := twistPivotal θ hC.2.1
  have := hC.1
  have hmod := isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θ hC
    fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X
  constructor
  · intro h
    obtain ⟨W, _, _, _, _, _, _, _, o, p, hp⟩ :=
      exists_fourManifold_diffeomorphic_circle_prod_sphere
    obtain ⟨z, hz, -, -, _, _, _, θZ, -, hZ, hA, hL, hFull, hFaith, -, hincl⟩ :=
      isInvariant_id_iff_stateSum_proved.{0, v, v, u, u} θ hC W o
    have hid : IsInvariant ℂ θ (𝟭 C) W o z := (h W o z).2 ((hz z).2 rfl)
    have hval := (hz _).1 ((h W o _).1 (IsInvariant.circle_prod_sphere hid hp))
    have hZval := (hincl _).1 (IsInvariant.circle_prod_sphere ((hincl z).2 rfl) hp)
    have hN : kirbyDim ℂ C ≠ 0 := hid.2.2.2.2.2.2.2.1
    rw [HandleCalculus.Inclusion.transparentDim_eq_one hC hZ, div_one] at hZval
    rw [← hZval] at hval
    refine hmod.2 ⟨HandleCalculus.premodularDim_ne_zero ℂ hC,
      hasTrivialMugerCenter_of_transparentDim_id_eq_one hC ?_⟩
    rw [div_eq_iff hid.2.2.2.2.2.2.2.2.2.1] at hval
    exact mul_left_cancel₀ hN (hval.symm.trans (mul_one _).symm)
  · intro hm W _ _ _ _ _ _ _ o z
    obtain ⟨z₀, hz, hid, -⟩ := isInvariant_id_iff_stateSum_proved.{0, v, v, u, u} θ hC W o
    exact (hid (hmod.1 hm).2 z).trans (hz z).symm

end StatementNotions

end
