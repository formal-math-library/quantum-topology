import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Assembly
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Realization
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.SurfaceData
import Canon.Other.Proofs.Lemmas.Skein.ThreadedBasis.MulticurveBasis

/-!
# Leading-term data by diagrams of one band graph

Where band graphs obey the rules of the chord calculus, a connected surface of finite type has one
band graph and one shape such that at every parameter the skein algebra has data of this shape
whose basis consists of skeins of crossingless diagrams of the graph with the band counts of their
exponents. These are multiples of simple diagrams compatibly with their components and decompose
into simple loops, the same at all parameters, and the monoid of the shape is saturated. The flat
lifts of the multicurves of such a surface form a basis at every parameter.
-/

noncomputable section

open Module
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.Skein.BandModel

open ChordCalculus StandardFaces BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F}

variable (o) in
/-- The flat lifts of the multicurves form a basis of the skein algebra of a surface of finite
type at every parameter. -/
theorem exists_basis_flatLift_of_isFiniteTypeSurface [I.Boundaryless]
    (hF : IsFiniteTypeSurface I F) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ b : Basis (Multicurve I F) R (SkeinAlgebra o R A),
      ∀ D, b (Multicurve.mk D) = SkeinAlgebra.mk o R A D.flatLift := by
  have : SecondCountableTopology F := by
    obtain ⟨-, S, _, _, _, _, -, ho, V, ⟨e⟩⟩ := hF
    have : SecondCountableTopology S := ho.1.secondCountable
    have : SecondCountableTopology ((V : Set S)ᶜ : Set S) := inferInstance
    exact e.secondCountableTopology
  exact exists_flatLift_basis o R A fun c hc =>
    (isIntervalBundleWithZeroSection_prod I F).exists_basis hF.1 (c := c) hc

variable (o) in
/-- The unit of the skein algebra of a surface of finite type is free. -/
theorem eq_zero_of_smul_one_eq_zero [I.Boundaryless] (hF : IsFiniteTypeSurface I F)
    (R : Type*) [CommRing R] (A : Rˣ) (r : R) (hr : r • (1 : SkeinAlgebra o R A) = 0) : r = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_flatLift_of_isFiniteTypeSurface o hF R A
  rw [← show b (Multicurve.mk (SimpleDiagram.empty I F)) = 1 from
    (hb _).trans ((SimpleDiagram.empty I F).mk_flatLift_eq_prod o _ _)] at hr
  simpa using congrArg (fun x => b.repr x (Multicurve.mk (SimpleDiagram.empty I F))) hr

/-- **Data by diagrams.** One band graph carries data of one shape at every parameter, by skeins
of crossingless diagrams, by simple diagrams with their components, and by simple loops. -/
theorem exists_diagramData [I.Boundaryless] [ConnectedSpace F] (hF : IsFiniteTypeSurface I F)
    (k : Type*) [Field k] {a₀ : kˣ} (ha : (a₀ : k) ^ 2 + (↑a₀⁻¹ : k) ^ 2 ≠ 0)
    (hrules : ∀ (A : kˣ) (G : BandData F), IsBandGraph o G →
      ∃ C : Rules (Fin G.numEdges) k (SkeinAlgebra o k A),
        C.pos = G.sidePos ∧ C.disc = G.sideDisc ∧ C.val = diagramSkein o k A G) :
    ∃ (G : BandData F) (_ : IsBandGraph o G)
      (S : Shape (Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1)))
      (D : ∀ A : kˣ, Data S k (SkeinAlgebra o k A))
      (d : S.L → List (Port (Fin G.numEdges) × Port (Fin G.numEdges))),
      (∀ s, IsState G.sideDisc (d s) ∧ IsCrossingless G.sidePos (d s) ∧
        ∀ e, (ends (d s)).countP (fun u => side u = (e, false)) =
          (s : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ) (.inl e)) ∧
      (∀ A s, (D A).basis s = diagramSkein o k A G (d s)) ∧
      (∀ N : ℕ, 0 < N → ∀ x v : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ,
        v ∈ S.monoid → v + x ∈ S.monoid → N • x ∈ S.monoid → x ∈ S.monoid) ∧
      (∀ A : kˣ, LinearIndependent k fun q : Multicurve I F =>
        SkeinAlgebra.mk o k A (Quot.out q).flatLift) ∧
      (∀ A (s : S.L), ∃ (C : SimpleDiagram I F) (t : Fin C.numComponents → S.L) (c : k),
        (D A).basis s = c • SkeinAlgebra.mk o k A C.flatLift ∧
        ∑ i, (t i : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ) = s ∧
        ∀ i, ∃ a : k, (D A).basis (t i) = a • (C.component i).skein o k A) ∧
      ∀ (ε ζ : kˣ) (s : S.L), ∃ l : List S.L,
        (s : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ) =
          (l.map fun t : S.L =>
            (t : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ)).sum ∧
        (∀ t ∈ l, 0 < S.weight t ∧ ∃ (γ : SimpleClosedCurve I F) (a b : k), a ≠ 0 ∧ b ≠ 0 ∧
          (D ε).basis t = a • γ.skein o k ε ∧ (D ζ).basis t = b • γ.skein o k ζ) ∧
        ∃ c : k, c ≠ 0 ∧ (D ε).basis s = c • (l.map (D ε).basis).prod := by
  obtain ⟨G, hG, hmodel⟩ := exists_bandGraph_isColourModel hF k hrules
  choose C hC using hmodel
  refine ⟨G, hG, colourShape hF.1 (hC a₀) ha hG, fun A => colourData hF.1 (hC a₀) ha hG (hC A),
    fun s => colourState G.sidePos G.sideDisc
      (s : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ),
    ?_, ?_, ?_, fun A => (hC A).linearIndependent, ?_, ?_⟩
  · intro s
    have hs : (s : Fin G.numEdges ⊕ Fin (Fintype.card (Fin G.numEdges × Bool) + 1) → ℕ) ∈
        colours hG.sidePos_injective G.sideDisc := colourClasses_monoid hG ▸ s.2.1
    obtain ⟨h1, h2, -, h4⟩ :=
      colourState_spec hG.sidePos_injective (fun _ _ => G.sideDisc_mono) hs
    refine ⟨h1, h2, fun e => ?_⟩
    have := congrFun h4 (.inl e)
    simp only [colour, Sum.elim_inl] at this
    convert this
  · intro A s
    rw [colourData_basis hF.1 (hC a₀) ha hG (hC A) s, Rules.colourVal, (hC A).val_eq,
      (hC A).pos_eq, (hC A).disc_eq]
  · intro N hN x v
    rw [show (colourShape hF.1 (hC a₀) ha hG).monoid = colours hG.sidePos_injective G.sideDisc from
      colourClasses_monoid hG]
    exact colours_saturated hG.sidePos_injective G.sideDisc hN
  · exact fun A s => exists_colourData_basis_eq_smul hF.1 (hC a₀) ha hG (hC A) s
  · intro ε ζ s
    refine exists_skein_loop_decomposition hG (hC ε) (hC ζ) ?_ ?_ _ _
      (colourData_basis hF.1 (hC a₀) ha hG (hC ε)) (colourData_basis hF.1 (hC a₀) ha hG (hC ζ)) s
    · exact (colourClasses_monoid hG).symm.le
    · exact fun t ht => (colourClasses_monoid hG).le
        ((colourShape hF.1 (hC a₀) ha hG).subset_closure ht)

end Canon.Skein.BandModel

end
