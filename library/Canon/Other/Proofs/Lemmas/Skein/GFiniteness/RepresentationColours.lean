import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.HomModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.StateCount

/-!
# The colours of the skein modules of a reductive group

For a reductive root datum with a non-degenerate braiding form the category of integral
representations, with any standard braiding and any ribbon structure, has the colours that the
finiteness proof for skein modules uses: the dominant weights that occur at each level.

## Main statements

* `Canon.Skein.nonempty_skeinColours_repQFd`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.Skein

/-- Integral representations of a reductive root datum have colours for counting. -/
theorem nonempty_skeinColours_repQFd {I X : Type} [AddCommGroup X] {D : CartanDatum I}
    {R : RootDatum D X} (hR : R.IsReductive) {d : ℕ} {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ}
    (hb : R.IsBraidingForm d b) (hbn : Function.Injective b) [BraidedCategory (RepQFd R d)]
    (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b) [RibbonCategory (RepQFd R d)] :
    Nonempty (SkeinColours (RepQFd R d) ℤ[T;T⁻¹]) := by
  have := hR.free
  have := hR.finite
  obtain ⟨F⟩ := RepQFd.nonempty_colourFamily (R := R) hR.finiteType hb.pos
  exact ⟨
    { Colour := X
      obj := F.obj
      proj := F.proj
      colours := F.colours
      lvl := RepQFd.level
      lvl_endsObject := RepQFd.level_endsObject
      colours_mono := F.colours_mono
      lvl_obj := fun N a ha => F.level_obj ha
      exists_proj_comp := fun a => ⟨F.scalar a, F.scalar_ne_zero a, F.proj_comp a⟩
      exists_decomposition := F.exists_decomposition hR.finiteType hb.pos
      finite_hom := RepQFd.finite_hom
      smul_eq_zero := fun c f h => RepQFd.smul_hom_eq_zero h
      scalar_bijective := RepQFd.scalar_bijective
      exists_pairing := RepQFd.exists_pairing_ne_zero hR.finiteType hb.pos
      exists_loops := F.exists_loopEndomorphisms hR hb hbn hbr
      one_le_stateCount := fun endPoint ends h N => by
        rw [F.graphStateCount_eq hR.finiteType hb hbr endPoint ends h]
        classical
        exact (F.colourCount hR.finiteType hb hbr).one_le_stateCount endPoint N
      exists_frequently_stateCount_le := fun p₁ p₂ ends₁ ends₂ h₁ h₂ hc₁ hc₂ hg k => by
        classical
        simp only [F.graphStateCount_eq hR.finiteType hb hbr p₁ ends₁ h₁,
          F.graphStateCount_eq hR.finiteType hb hbr p₂ ends₂ h₂]
        exact (F.colourCount hR.finiteType hb hbr).exists_frequently_stateCount_le p₁ p₂ hc₁ hc₂
          hg k }⟩

end Canon.Skein

end
