/-
Proof that the Kauffman bracket skein algebra quantises the ring of characters.
-/
import Canon.Lemmas.Skein.GoldmanCommutator
import Canon.Skein.KauffmanQuantization.Statements

/-!
# The Kauffman bracket skein algebra quantises the Goldman bracket

The completed skein algebra is a deformation quantization of the ring of characters, and the
bracket that it induces takes Goldman's values on trace functions.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

attribute [local instance 2000] chartedSpaceSelf ContMDiffAdd.toIsManifold in
/-- **The Kauffman bracket skein algebra quantises the Goldman bracket.**

Route: the freeness of the skein module (Przytycki) is `Skein.SkeinAlgebra.free`; Reidemeister's
theorem for the diagrams of framed links on a surface, on which it rests, enters as
`Skein.Fibred.IsGermFamily.isValue_eq_of_local`, the invariance of the value of a diagram under the
moves that a moving link makes.  The isomorphism at `A = -1` with the ring of characters (Bullock,
Przytycki–Sikora) is `Skein.exists_quantumReduction`, with
`Surface.isReduced_groupSkeinAlgebra_fundamentalGroup` for the absence of nilpotents; the completion
is `Skein.exists_quantization_completion`.  The commutator of two curves is
`Goldman.IsDiagram.exists_commutator`, and the comparison with Goldman's formula is
`Skein.bracket_eq_crossingSum_of_isDiagram`.  Two departures: the Poisson
bracket is obtained from the skein algebra instead of being quoted from Goldman, so that what is
used of his work is only the homotopy invariance of the sum over crossings,
`Goldman.loopBracket_eq_of_transverse`; and its uniqueness,
`CharacterVariety.IsGoldmanBracket.unique`, is proved from the generation of the invariant ring by
trace functions, `CharacterVariety.traceAlgebra_eq_invariantRing`. -/
theorem kauffmanSkeinAlgebra_quantization_proved
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    {F : Type*} [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
    [ChartedSpace H F] [IsManifold J ∞ F] (o : Manifold.Orientation J F) (x : F) :
    ∃ P : PoissonAlgebra ℂ (CharacterVariety.invariantRing (FundamentalGroup F x)),
      CharacterVariety.IsGoldmanBracket o x 1 P ∧
      (∀ P', CharacterVariety.IsGoldmanBracket o x 1 P' → P' = P) ∧
      ∃ Q : PoissonAlgebra.Quantization P (Hadic.completion ℂ
          (SkeinModule (thickenedOrientation o) (PowerSeries ℂ) quantumParameter)),
        ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (c : C(Circle, F × ℝ)),
          L.HasCores (fun _ : Fin 1 => c) → ∀ γ : FundamentalGroup F x,
            FundamentalGroup.RepresentsLoop γ ((⟨Prod.fst, continuous_fst⟩ : C(F × ℝ, F)).comp c) →
            ∃ k : Hadic.completion ℂ
                (SkeinModule (thickenedOrientation o) (PowerSeries ℂ) quantumParameter),
              (∀ m, k.1 m = Ideal.Quotient.mk _
                (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) quantumParameter L)) ∧
              ∀ ρ, (Q.reduction k).1 ρ = -CharacterVariety.traceFun
                (Matrix.SpecialLinearGroup.coeMonoidHom :
                  Matrix.SpecialLinearGroup (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ) γ ρ := by
  obtain ⟨P, Q, hP, hQ⟩ := exists_quantization_isGoldmanBracket o x
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  refine ⟨P, hP, fun P' hP' => hP'.unique hP, Q, fun L c hc γ hγ => ⟨Hadic.toCompletion ℂ _
    (SkeinModule.mk (thickenedOrientation o) (PowerSeries ℂ) quantumParameter L),
    fun m => rfl, fun ρ => ?_⟩⟩
  rw [hQ 1 L _ hc (fun _ => γ) fun _ => hγ, Fin.prod_univ_one]
  rfl

end Skein
