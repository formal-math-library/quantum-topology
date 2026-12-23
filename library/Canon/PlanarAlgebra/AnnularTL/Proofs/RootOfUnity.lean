/-
Proof of the Jones-Reznikoff classification of Hilbert representations of annular Temperley-Lieb
at δ = 2cos(π/n).
-/
import Canon.PlanarAlgebra.AnnularTL.Statements
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.InvariantOfRep
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.FromForm
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.PositiveForm

/-!
# Hilbert representations of annular Temperley–Lieb at `δ = 2cos(π/n)`
-/

universe u v

namespace AnnularTL

-- so that the instances are those of the statement, which does not see this structure on `ℂ`
attribute [local instance 50] CommCStarAlgebra.toNormedCommRing

/-- **Jones–Reznikoff classification**: an irreducible Hilbert representation has one invariant,
this determines it up to unitary equivalence, and an invariant occurs exactly when its lowest
weight module carries a positive semidefinite invariant form; likewise for the affine category.

Route: lines and scalars at the lowest weight from commuting corners of irreducible
representations (`StarFamily.exists_eq_smul_id_of_commute`, `HilbertRep.exists_omega`,
`HilbertRep.exists_loop_scalar`); uniqueness from equal vector states
(`StarFamily.exists_intertwiner_of_state_eq`); the form from a representation is the inner product
on the images of a lowest weight vector (`HilbertRep.carriesPositiveForm`); a representation from a
form is its quotient by null vectors (`Invariant.exists_irreducible_of_carriesPositiveForm`). In the
affine category the lines and the uniqueness come from the same lemmas
(`FurtherNotions.AffineHilbertRep.IsIrreducible.exists_rotation_scalar`,
`FurtherNotions.AffineHilbertRep.IsIrreducible.unitarilyEquivalent_iff`), and the forms are those of the
cell modules (`FurtherNotions.AffineHilbertRep.HasInvariant.carriesPositiveCellForm`,
`FurtherNotions.CarriesPositiveCellForm.exists_irreducible`).
Departure: the value of `δ` is not used. -/
theorem irreducible_classification_root_of_unity_proved (n : ℕ) (_hn : 3 ≤ n) (δ : ℝ)
    (_hδ : δ = 2 * Real.cos (Real.pi / n)) :
    ((∀ x : ShadedObj, Diagram.IsShaded x x (Diagram.rotation x.size 0)) ∧
      (∀ (x y z : ShadedObj) (E : Diagram y.size z.size) (D : Diagram x.size y.size),
        Diagram.IsShaded y z E → Diagram.IsShaded x y D → Diagram.IsShaded x z (E.comp D)) ∧
      ∀ (x y : ShadedObj) (D : Diagram x.size y.size),
        Diagram.IsShaded x y D → Diagram.IsShaded y x D.adjoint) ∧
    (∀ V : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ, V.IsIrreducible →
      (∀ k : ℕ+, V.HasLowestWeight k →
        Module.finrank ℂ (V.lowestWeightVectors (.marked k)) = 1 ∧
          ∃ ω : ℂ, ω ^ (k : ℕ) = 1 ∧
            ∀ v ∈ V.lowestWeightVectors (.marked k), V.map (ShadedDiagram.rho k) v = ω • v) ∧
      (V.HasLowestWeight 0 →
        (∀ s, Module.rank ℂ (V.space (.empty s)) ≤ 1) ∧
          ∃ t : ℝ, 0 ≤ t ∧
            (∀ s, V.map (ShadedDiagram.doubleLoop s) = (t : ℂ) • ContinuousLinearMap.id ℂ _) ∧
            (0 < t → ∀ s, Nontrivial (V.space (.empty s))) ∧
            (t = 0 → ∃! s, Nontrivial (V.space (.empty s)))) ∧
      ∃! inv : Invariant, inv.IsValid ∧ V.HasInvariant inv) ∧
    (∀ (V : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ)
      (W : HilbertRep.{v} ShadedObj.size Diagram.IsShaded δ), V.IsIrreducible → W.IsIrreducible →
      ∀ inv inv' : Invariant, inv.IsValid → V.HasInvariant inv →
        inv'.IsValid → W.HasInvariant inv' → (V.UnitarilyEquivalent W ↔ inv = inv')) ∧
    (∀ inv : Invariant, inv.IsValid →
      (∀ V : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ, V.IsIrreducible →
          V.HasInvariant inv → inv.CarriesPositiveForm δ) ∧
        (inv.CarriesPositiveForm δ →
          ∃ V : HilbertRep.{0} ShadedObj.size Diagram.IsShaded δ,
            V.IsIrreducible ∧ V.HasInvariant inv ∧
              ∀ W : HilbertRep.{u} ShadedObj.size Diagram.IsShaded δ, W.IsIrreducible →
                W.HasInvariant inv → V.UnitarilyEquivalent W)) ∧
    (∀ V : FurtherNotions.AffineHilbertRep.{u} δ, V.IsIrreducible →
      (∃! inv : Invariant, V.HasInvariant inv) ∧
      ∀ inv : Invariant, V.HasInvariant inv →
        (inv.IsValid ↔ ∀ (x y : ShadedObj) (D D' : {D // Diagram.IsShaded x y D}),
          D.1.LooselyEquivalent D'.1 → V.map D = V.map D') ∧
        (∀ (k : ℕ+) (ω : ℂ), inv = .rotation k ω →
          Module.finrank ℂ (V.space (.marked k)) = 1 ∧ ‖ω‖ = 1 ∧
            ∃ z : ℂˣ, (z : ℂ) ^ 2 = ω ∧ FurtherNotions.CarriesPositiveCellForm (2 * k) z δ) ∧
        ∀ W : FurtherNotions.AffineHilbertRep.{v} δ, W.IsIrreducible →
          (V.UnitarilyEquivalent W ↔ W.HasInvariant inv)) ∧
    ∀ (k : ℕ+) (z : ℂˣ), FurtherNotions.CarriesPositiveCellForm (2 * k) z δ →
      ∃ V : FurtherNotions.AffineHilbertRep.{0} δ,
        V.IsIrreducible ∧ V.HasInvariant (.rotation k ((z : ℂ) ^ 2)) := by
  have hc : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y),
      Diagram.IsShaded x z (E.1.comp D.1) := fun E D => E.2.comp D.2
  have ha : ∀ {x y : ShadedObj} (D : ShadedDiagram x y), Diagram.IsShaded y x D.1.adjoint :=
    fun D => D.2.adjoint
  refine ⟨⟨fun x => Diagram.rotation_zero.symm ▸ Diagram.isShaded_id x,
      fun _ _ _ E D hE hD => hc ⟨E, hE⟩ ⟨D, hD⟩, fun _ _ D hD => ha ⟨D, hD⟩⟩,
    fun V hV => ⟨fun k hk => ?_, fun hk => HilbertRep.exists_loop_scalar @hc @ha hV hk,
    HilbertRep.existsUnique_invariant @hc @ha hV⟩,
    fun V W hV hW inv inv' hi hVi hi' hWi =>
      HilbertRep.unitarilyEquivalent_iff_invariant @hc @ha hV hW hi hVi hi' hWi,
    fun inv hvalid => ⟨fun V hV hVi => HilbertRep.carriesPositiveForm @hc @ha hV hVi, fun h => ?_⟩,
    fun V hV => ⟨hV.existsUnique_hasInvariant, fun inv hVi => ⟨hV.isValid_iff hVi, ?_,
      fun W hW => hV.unitarilyEquivalent_iff hW hVi⟩⟩,
    fun k z h => h.exists_irreducible⟩
  · obtain ⟨h1, ω, hω, hmap⟩ := HilbertRep.exists_omega @hc @ha hV hk
    refine ⟨?_, ω, hω, fun v _ => by rw [hmap]; rfl⟩
    have htop : V.lowestWeightVectors (.marked k) = ⊤ :=
      eq_top_iff.2 fun v _ => HilbertRep.mem_lowestWeightVectors hk v
    rw [htop]
    exact (finrank_top ℂ _).trans h1
  · obtain ⟨V, hV, hVi⟩ := inv.exists_irreducible_of_carriesPositiveForm hvalid h
    exact ⟨V, hV, hVi, fun W hW hWi =>
      (HilbertRep.unitarilyEquivalent_iff_invariant @hc @ha hV hW hvalid hVi hvalid hWi).2 rfl⟩
  · rintro k ω rfl
    have := hVi.2.1
    exact ⟨(hV.exists_rotation_scalar hVi.1).1, FurtherNotions.AffineHilbertRep.norm_rotation_scalar
      hVi.2.2, hVi.exists_carriesPositiveCellForm⟩

end AnnularTL
