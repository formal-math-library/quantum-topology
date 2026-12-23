import Canon.Bridge.Proofs.Spin.Rokhlin
import Canon.Bridge.Proofs.WRT.KirbyMelvinFour
import Canon.Other.Proofs.QuantumInvariant.KirbyMelvin.TauFour.Proofs
import Canon.WRT.KirbyMelvin.Statements

/-!
# The invariant of level four as a sum over spin structures: proof

The formula of Kirby and Melvin over Rokhlin invariants, proved.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

/-- The formula of Kirby and Melvin for the invariant of level four.

Route: the spin structures and their Rokhlin invariants are those of the other part of the library
(`Manifold.SpinStructureB.otherEquiv`, `Manifold3.IsRokhlinInvariant.isRokhlinSpinInvariant`,
`Manifold3.isRokhlinInvariant_of_isSpinExtension`), and so are the values
(`WRT.IsKirbyMelvinValue.isKirbyMelvinInvariant`, `WRT.stabilizers_wittenRoot_four`). There
`Canon.kirbyMelvin_four_eq_sum_spin_proved` follows Kirby and Melvin: the manifold is surgery on a
framed link (`Canon.ClosedOrientedManifold.exists_gluing`) whose characteristic sublinks correspond
to the spin structures (`Canon.SpatialFramedLink.existsUnique_spin_of_isCharacteristicSet`,
`Canon.SpatialFramedLink.existsUnique_sublink`), of the cables in the value only those of these
sublinks do not vanish (`Canon.SpatialFramedLink.isKirbyMelvinValue_four_iff_sum`), and the value
has one phase for each of them
(`Canon.ClosedOrientedManifold.IsPresentedBy.isKirbyMelvinInvariant_four_iff_sum`). Departures: they
find the phase from the Jones polynomial at `i`, by the Arf invariant and `μ = σ - C·C + 8 Arf(C)`;
here it is the residue of the sublink, read off an even link to which an extension of the given link
is Kirby equivalent (`Canon.SpatialFramedLink.HasRokhlinResidue.exp_eq`). Every spin structure
bounds (`Canon.ClosedOrientedManifold.exists_spinFilling`), and Rokhlin's theorem is not cited but
proved from an ordered Morse function on the filling
(`Canon.Bordism.exists_hasSignature_residue`). -/
theorem isKirbyMelvinValue_four_iff_eq_sum_rokhlin_proved
    (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (p₀ : Manifold.OrientedFrameBundle M.orientation) :
    Finite (Manifold.SpinStructureB M.orientation p₀) ∧
      (∀ σ : Manifold.SpinStructureB M.orientation p₀,
        ∃! m : ZMod 16, Manifold3.IsRokhlinInvariant σ m) ∧
      ∀ μ : Manifold.SpinStructureB M.orientation p₀ → ZMod 16,
        (∀ σ : Manifold.SpinStructureB M.orientation p₀,
          Manifold3.IsRokhlinInvariant σ (μ σ)) →
          ∀ t : ℂ, IsKirbyMelvinValue 4 M.carrier M.orientation t ↔
            t = ∑ᶠ σ : Manifold.SpinStructureB M.orientation p₀,
              Complex.exp (-(3 * Real.pi * Complex.I * ((μ σ).val : ℂ)) / 8) := by
  classical
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  obtain ⟨S, ν, hS, hν, hval⟩ := Canon.kirbyMelvin_four_eq_sum_spin_proved M.toOther
  let e := Manifold.SpinStructureB.otherEquiv p₀ Canon.Bordism.finrank_three le_rfl
  let : Fintype (Canon.ManifoldSpinStructure M.toOther.orientation 3) := ⟨S, hS⟩
  let : Fintype (Manifold.SpinStructureB M.orientation p₀) := Fintype.ofEquiv _ e.symm
  have huniq : ∀ σ m, Manifold3.IsRokhlinInvariant σ m → m = ν (e σ) := fun σ m h =>
    (hν _ m).1 (h.isRokhlinSpinInvariant (M := M.toOther))
  refine ⟨inferInstance, fun σ => ?_, fun μ hμ t => ?_⟩
  · obtain ⟨W, _, τ, hτ⟩ := M.toOther.exists_spinFilling (e σ)
    obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle_filling
    obtain ⟨k, hk⟩ := Manifold.exists_isSignature_of_isFundamentalCycle (k := 1)
      (Manifold.IsFundamentalCycle.ofOther
        (o := Manifold.Orientation.ofOther W.orientation) (by simp) hz)
    have h : Manifold3.IsRokhlinInvariant (e.symm (e σ)) (k : ZMod 16) :=
      Manifold3.isRokhlinInvariant_of_isSpinExtension (M := M.toOther) p₀ hτ
        ((W.isSignature_one_iff k).1 hk)
    rw [Equiv.symm_apply_apply] at h
    exact ⟨_, h, fun m hm => (huniq σ m hm).trans (huniq σ _ h).symm⟩
  · have hsum : (∑ᶠ σ : Manifold.SpinStructureB M.orientation p₀,
        Complex.exp (-(3 * Real.pi * Complex.I * ((μ σ).val : ℂ)) / 8)) =
        ∑ s ∈ S, Complex.exp (-(3 * Real.pi * Complex.I * ((ν s).val : ℂ) / 8)) := by
      rw [finsum_eq_sum_of_fintype]
      refine Fintype.sum_equiv e _ _ fun σ => ?_
      rw [huniq σ _ (hμ σ), neg_div]
    have hone : ∀ s, IsKirbyMelvinValue 4 M.carrier M.orientation s →
        s = ∑ s' ∈ S, Complex.exp (-(3 * Real.pi * Complex.I * ((ν s').val : ℂ) / 8)) :=
      fun s hs => (hval s).1 (hs.isKirbyMelvinInvariant stabilizers_wittenRoot_four.1
        stabilizers_wittenRoot_four.2)
    rw [hsum]
    refine ⟨hone t, ?_⟩
    rintro rfl
    obtain ⟨s, hs⟩ := exists_isKirbyMelvinValue (r := 4) (by norm_num) M
    exact hone s hs ▸ hs

end WRT

end
