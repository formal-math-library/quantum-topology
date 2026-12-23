/-
Proof of Jones's classification of irreducible Hilbert annular Temperley-Lieb modules for δ > 2.
-/
import Canon.PlanarAlgebra.AnnularTL.Statements
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.NextWeight

/-!
# Irreducible Hilbert annular Temperley–Lieb modules for `δ > 2`
-/

universe u v

namespace AnnularTL

-- so that the instances are those of the statement, which does not see this structure on `ℂ`
attribute [local instance 50] CommCStarAlgebra.toNormedCommRing

/-- **Irreducible Hilbert annular Temperley–Lieb modules for `δ > 2`**: the lowest weight space is
a line on which the rotation, or the double loop, is a scalar, and this scalar, with the shading
when it is the zero of the double loop, determines the module.

Route: commuting corner operators of an irreducible module are scalars and the corner is a line
(`StarFamily.exists_scalar_of_generator`, `StarFamily.exists_nonneg_scalar`); a diagram with fewer
through curves factors through a smaller boundary (`ShadedDiagram.exists_factor`); equal vector
states give intertwining unitaries (`StarFamily.exists_intertwiner_iff_scalar_eq`).
The cap vectors at `[k + 1]` are a basis, their Gram matrix being strictly diagonally dominant
(`HilbertRep.finrank_succ_lowestWeight`).
Departure: `δ > 2` and finite dimension are used only for that basis; dominance replaces the
published determinant of the Gram matrix. -/
theorem irreducible_classification_of_two_lt_proved (δ : ℝ) (hδ : 2 < δ) :
    ((∀ x : ShadedObj, Diagram.IsShaded x x (Diagram.rotation x.size 0)) ∧
      (∀ (x y z : ShadedObj) (E : Diagram y.size z.size) (D : Diagram x.size y.size),
        Diagram.IsShaded y z E → Diagram.IsShaded x y D → Diagram.IsShaded x z (E.comp D)) ∧
      ∀ (x y : ShadedObj) (D : Diagram x.size y.size),
        Diagram.IsShaded x y D → Diagram.IsShaded y x D.adjoint) ∧
    (∀ V : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ,
      V.IsFiniteDimensional → V.IsIrreducible →
      (∀ k : ℕ+, V.HasLowestWeight k →
        Module.finrank ℂ (V.space (.marked k)) = 1 ∧
          (∃ ω : ℂ, ω ^ (k : ℕ) = 1 ∧
            V.map (ShadedDiagram.rho k) = ω • ContinuousLinearMap.id ℂ _) ∧
          Module.finrank ℂ (V.space (.marked (k + 1))) = 2 * ((k : ℕ) + 1)) ∧
      (V.HasLowestWeight 0 →
        ∃ t : ℝ, 0 ≤ t ∧
          ∀ s, V.map (ShadedDiagram.doubleLoop s) = (t : ℂ) • ContinuousLinearMap.id ℂ _)) ∧
    ∀ (V : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ)
      (W : HilbertRep.{v} ShadedObj.size Diagram.IsShaded δ),
      V.IsFiniteDimensional → V.IsIrreducible → W.IsFiniteDimensional → W.IsIrreducible →
      (∀ (k : ℕ+) (ω ω' : ℂ), V.HasLowestWeight k → W.HasLowestWeight k →
        V.map (ShadedDiagram.rho k) = ω • ContinuousLinearMap.id ℂ _ →
        W.map (ShadedDiagram.rho k) = ω' • ContinuousLinearMap.id ℂ _ →
        (V.UnitarilyEquivalent W ↔ ω = ω')) ∧
      ∀ t t' : ℝ, V.HasLowestWeight 0 → W.HasLowestWeight 0 →
        (∀ s, V.map (ShadedDiagram.doubleLoop s) = (t : ℂ) • ContinuousLinearMap.id ℂ _) →
        (∀ s, W.map (ShadedDiagram.doubleLoop s) = (t' : ℂ) • ContinuousLinearMap.id ℂ _) →
        (V.UnitarilyEquivalent W ↔ t = t' ∧
          (t = 0 → ∀ s, Nontrivial (V.space (.empty s)) ↔ Nontrivial (W.space (.empty s)))) := by
  have hc : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y),
      Diagram.IsShaded x z (E.1.comp D.1) := fun E D => E.2.comp D.2
  have ha : ∀ {x y : ShadedObj} (D : ShadedDiagram x y), Diagram.IsShaded y x D.1.adjoint :=
    fun D => D.2.adjoint
  refine ⟨⟨fun x => Diagram.rotation_zero.symm ▸ Diagram.isShaded_id x,
      fun _ _ _ E D hE hD => hc ⟨E, hE⟩ ⟨D, hD⟩, fun _ _ D hD => ha ⟨D, hD⟩⟩,
    fun V hfin hV => ⟨fun k hk => ⟨(HilbertRep.exists_omega @hc @ha hV hk).1,
      (HilbertRep.exists_omega @hc @ha hV hk).2,
      HilbertRep.finrank_succ_lowestWeight @hc @ha hδ hfin hV hk⟩, fun hk => ?_⟩,
    fun V W _ hV _ hW => ⟨fun k ω ω' hVk hWk hω hω' =>
      HilbertRep.unitarilyEquivalent_iff_omega @hc @ha hV hW hVk hWk hω hω',
      fun t t' hV0 hW0 ht ht' =>
        HilbertRep.unitarilyEquivalent_iff_loop @hc @ha hV hW hV0 hW0 ht ht'⟩⟩
  obtain ⟨-, t, ht, hd, -⟩ := HilbertRep.exists_loop_scalar @hc @ha hV hk
  exact ⟨t, ht, hd⟩

end AnnularTL
