import Canon.Other.Proofs.Lemmas.Skein.BandModel.Spanning
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Assembly
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Decomposition
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.LoopDecomposition
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Realization
import Canon.Other.Proofs.Lemmas.Skein.Diagram.MulticurveBasis
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# Colour models and loops of surfaces of finite type

Where band graphs obey the rules of the chord calculus, one band graph of a connected surface of
finite type is a colour model at every parameter, multicurves being a basis, and
leading-term data on its colours decompose into simple loops, the same loops at all parameters.

## Main results

* `Canon.Skein.BandModel.exists_bandGraph_isColourModel`
* `Canon.Skein.BandModel.exists_skein_loop_decomposition`
* `Canon.Skein.BandModel.exists_surfaceData`
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

open ChordCalculus StandardFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F}

/-- Where band graphs obey the rules of the chord calculus, a
connected surface of finite type has a band graph that is a colour model for every
parameter. -/
theorem exists_bandGraph_isColourModel [I.Boundaryless] [ConnectedSpace F]
    (hF : IsFiniteTypeSurface I F)
    (R : Type*) [CommRing R] (hrules : ∀ (A : Rˣ) (G : BandData F), IsBandGraph o G →
      ∃ C : Rules (Fin G.numEdges) R (SkeinAlgebra o R A),
        C.pos = G.sidePos ∧ C.disc = G.sideDisc ∧ C.val = diagramSkein o R A G) :
    ∃ G : BandData F, IsBandGraph o G ∧ ∀ A : Rˣ,
      ∃ C : Rules (Fin G.numEdges) R (SkeinAlgebra o R A), IsColourModel o G R A C := by
  obtain ⟨G, hG, htop⟩ := exists_bandGraph_adjoin_eq_top hF o
  refine ⟨G, hG, fun A => ?_⟩
  obtain ⟨C, hpos, hdisc, hval⟩ := hrules A G hG
  have : SecondCountableTopology F := by
    obtain ⟨-, S, _, _, _, _, -, ho, V, ⟨e⟩⟩ := hF
    have : SecondCountableTopology S := ho.1.secondCountable
    have : SecondCountableTopology ((V : Set S)ᶜ : Set S) := inferInstance
    exact e.secondCountableTopology
  refine ⟨C, hpos, hdisc, hval, ?_, (SkeinAlgebra.span_and_linearIndependent_flatLift o
    fun c hc => (isIntervalBundleWithZeroSection_prod I F).exists_basis hF.1 (c := c) hc).2⟩
  rw [← hval, ← hdisc]
  exact C.span_eq_top_of_adjoin_eq_top (by rw [hval, hdisc]; exact htop R A)

/-- Leading-term data of one shape on the colours of two colour models of a band graph decompose
into simple loops. -/
theorem exists_skein_loop_decomposition {G : BandData F} (hG : IsBandGraph o G) {k : Type*}
    [Field k] {ε ζ : kˣ} {C : Rules (Fin G.numEdges) k (SkeinAlgebra o k ε)}
    {C' : Rules (Fin G.numEdges) k (SkeinAlgebra o k ζ)}
    (hC : IsColourModel o G k ε C) (hC' : IsColourModel o G k ζ C')
    {S : Shape (Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1))}
    (hmon : colours hG.sidePos_injective G.sideDisc ≤ S.monoid)
    (hL : ∀ s ∈ S.L, s ∈ colours hG.sidePos_injective G.sideDisc)
    (D : Data S k (SkeinAlgebra o k ε)) (D' : Data S k (SkeinAlgebra o k ζ))
    (hD : ∀ s : S.L, D.basis s = C.colourVal s) (hD' : ∀ s : S.L, D'.basis s = C'.colourVal s)
    (s : S.L) :
    ∃ l : List S.L,
      (s : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ) =
        (l.map fun t : S.L =>
          (t : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ)).sum ∧
      (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve I F) (a b : k), a ≠ 0 ∧ b ≠ 0 ∧
        D.basis t = a • γ.skein o k ε ∧ D'.basis t = b • γ.skein o k ζ) ∧
      ∃ c : k, c ≠ 0 ∧ D.basis s = c • (l.map D.basis).prod := by
  refine ChordCalculus.Rules.exists_loop_decomposition (C := C) (C' := C')
    (g := fun γ : SimpleClosedCurve I F => γ.skein o k ε) (g' := fun γ => γ.skein o k ζ)
    (hC'.pos_eq.trans hC.pos_eq.symm) (hC'.disc_eq.trans hC.disc_eq.symm) ?_ ?_ hD hD' ?_ s
  · simpa only [hC.pos_eq, hC.disc_eq] using hmon
  · simpa only [hC.pos_eq, hC.disc_eq] using hL
  · rw [hC.pos_eq, hC.disc_eq, hC.val_eq, hC'.val_eq]
    intro l hl hcl _ hc
    obtain ⟨γ, hγ⟩ := exists_forall_diagramSkein_eq_flatLift (o := o) hG hl hc hcl
    exact ⟨γ, hγ k ε, hγ k ζ⟩

/-- Where band graphs obey the rules of the chord calculus over a field in which two is not zero,
the skein algebras of a connected surface of finite type at all parameters have leading-term data
of one shape, decomposing into simple loops. -/
theorem exists_surfaceData [I.Boundaryless] [ConnectedSpace F] (hF : IsFiniteTypeSurface I F)
    (k : Type*) [Field k] (h2 : (2 : k) ≠ 0)
    (hrules : ∀ (A : kˣ) (G : BandData F), IsBandGraph o G →
      ∃ C : Rules (Fin G.numEdges) k (SkeinAlgebra o k A),
        C.pos = G.sidePos ∧ C.disc = G.sideDisc ∧ C.val = diagramSkein o k A G) :
    ∃ (ι : Type) (_ : Finite ι) (S : Shape ι) (D : ∀ A : kˣ, Data S k (SkeinAlgebra o k A)),
      ∀ (ε ζ : kˣ) (s : S.L), ∃ l : List S.L,
        (s : ι → ℕ) = (l.map fun t : S.L => (t : ι → ℕ)).sum ∧
        (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve I F) (a b : k), a ≠ 0 ∧ b ≠ 0 ∧
          (D ε).basis t = a • γ.skein o k ε ∧ (D ζ).basis t = b • γ.skein o k ζ) ∧
        ∃ c : k, c ≠ 0 ∧ (D ε).basis s = c • (l.map (D ε).basis).prod := by
  obtain ⟨G, hG, hmodel⟩ := exists_bandGraph_isColourModel hF k hrules
  choose C hC using hmodel
  have ha : ((1 : kˣ) : k) ^ 2 + (↑(1 : kˣ)⁻¹ : k) ^ 2 ≠ 0 := by
    simpa [one_add_one_eq_two] using h2
  refine ⟨_, inferInstance, colourShape hF.1 (hC 1) ha hG,
    fun A => colourData hF.1 (hC 1) ha hG (hC A), fun ε ζ s => ?_⟩
  refine exists_skein_loop_decomposition hG (hC ε) (hC ζ) ?_ ?_ _ _
    (colourData_basis hF.1 (hC 1) ha hG (hC ε)) (colourData_basis hF.1 (hC 1) ha hG (hC ζ)) s
  · exact (colourClasses_monoid hG).symm.le
  · exact fun t ht => (colourClasses_monoid hG).le
        ((colourShape hF.1 (hC 1) ha hG).subset_closure ht)

end Canon.Skein.BandModel

end
