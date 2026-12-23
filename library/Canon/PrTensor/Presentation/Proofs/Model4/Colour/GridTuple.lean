import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CanonicalExists
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.HomExtension
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.IconExtension
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridPullbackId

/-!
# Grids and morphisms with prescribed restrictions to the single colours

Morita grids with canonical units on one colour are determined by their planes, so a family of
them is the family of restrictions to the single colours of one grid on all of them. Likewise a
family of morphisms between the restrictions of two grids is, up to icons, that of one morphism
between them.

## Main results

* `BraidedDualizability.BrTensModel.GridData.exists_pullback_eq`: the grid.
* `BraidedDualizability.BrTensModel.GridHom.exists_pullback_iso`: the morphism.
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

/-- Every family of Morita grids with canonical units on one colour is the family of restrictions
to the single colours of one such grid. -/
theorem GridData.exists_pullback_eq {φ : Fin m → ColourMap 1 m}
    (hφ : IsSingleColour fun a ↦ (φ a).toFun fun _ ↦ true) (X : Fin m → GridData k 1 P Q)
    (hX : ∀ a, (X a).IsMorita) (hX' : ∀ a, (X a).HasCanonicalUnits) :
    ∃ L : GridData k m P Q, L.IsMorita ∧ L.HasCanonicalUnits ∧
      ∀ a, L.pullback (φ a) OrderHom.id OrderHom.id = X a := by
  obtain ⟨L, hL, hL', h⟩ :=
    exists_plane_eq (B := fun a ↦ (X a).plane (fullColour 1)) fun a ↦ (hX a).plane _
  exact ⟨L, hL, hL', fun a ↦ (hL'.pullback (φ a) OrderHom.id OrderHom.id).ext_plane (hX' a)
    (h _ a (hφ.apply_self a) fun s hs ↦ (hφ a s).1 hs)⟩

/-- Between Morita grids with canonical units every family of morphisms of their restrictions to
the single colours is, up to icons, the family of restrictions of one morphism. -/
theorem GridHom.exists_pullback_iso {φ : Fin m → ColourMap 1 m}
    (hφ : IsSingleColour fun a ↦ (φ a).toFun fun _ ↦ true) {L L' : GridData k m P Q}
    (hL : L.IsMorita) (hU : L.HasCanonicalUnits) (hL' : L'.IsMorita) (hU' : L'.HasCanonicalUnits)
    (F : ∀ a, GridHom (L.pullback (φ a) OrderHom.id OrderHom.id)
      (L'.pullback (φ a) OrderHom.id OrderHom.id)) :
    ∃ G : GridHom L L', ∀ a,
      Nonempty (G.pullback (φ a) OrderHom.id OrderHom.id ≅ F a) := by
  obtain ⟨G, hG⟩ : ∃ G : GridHom L L',
      ∀ a, HEq (G.hom ((φ a).toFun fun _ ↦ true)) ((F a).hom fun _ ↦ true) := by
    rcases m with _ | m
    · obtain rfl : L = L' := hU.eq_of_isMorita hL hU' hL'
      exact ⟨GridHom.id L, fun a ↦ a.elim0⟩
    · exact exists_gridHom hL hL' φ hφ F 0
  exact ⟨G, fun a ↦ GridHom.nonempty_iso_of_single
    (single := fun (_ : Fin 1) (_ : Fin 1) ↦ true)
    (fun b x ↦ iff_of_true rfl (Subsingleton.elim x b))
    (hL.pullback (φ a) OrderHom.id OrderHom.id)
    fun _ ↦ eq_of_heq ((PlaneHom.heq_restrict_id _).trans (hG a))⟩

end BraidedDualizability.BrTensModel

end
