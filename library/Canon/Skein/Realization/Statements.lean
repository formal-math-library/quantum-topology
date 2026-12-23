/-
Reidemeister's theorem for marked diagrams on a surface: statement.
-/
import Canon.Diagram.MarkedMoves
import Canon.Diagram.MarkedSymmetry
import Canon.Manifold.IBundle
import Canon.Skein.AmbientIsotopyB
import Canon.Skein.Realization

/-!
# Reidemeister's theorem for marked diagrams on a surface

Przytycki's variant of Reidemeister's theorem for framed links in an `I`-bundle over a surface:
two marked diagrams give the same framed link exactly when a sequence of moves on marked
diagrams and isotopies of the surface transforms one into the other in such a way that
corresponding components have equal Tait numbers.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace MarkedDiagram

/-- **Reidemeister's theorem for marked diagrams on a surface** (Proposition 3.6 of Przytycki's
*Fundamentals of Kauffman bracket skein modules*, Proposition IX.7.6 of his *Skein modules*).

Let `F` be a surface and `M` an oriented three-manifold which is a smooth `I`-bundle over `F`,
with projection `p` and zero section `s`; this is the product `F × [0, 1]` when `F` is
orientable and the twisted `I`-bundle when it is not.  Every marked diagram on `F` has a framed
link in `M`, a union of embedded annuli and Möbius bands.  For marked diagrams `D₁` and `D₂` on
`F`, any framed link of `D₁` is ambient isotopic in `M` to any framed link of `D₂` if and only if
there is a finite sequence of isotopies of `F` and moves `R̄₁`, `R̄₂`, `R̄₃`, each in either
direction, which transforms `D₁` into `D₂` and such that, under the correspondence `e` of the
components of `D₁` and `D₂` induced by the sequence, corresponding components have the same Tait
number.  Taking `D₂ = D₁`, all framed links of one marked diagram are ambient isotopic, so the
framed link of a diagram is one isotopy class.

Catalogue: qt-prop-reidemeister-theorem-for-framed-link-diagrams-on-a-surface
Convention: the equality of the framed links of the two diagrams is read as ambient isotopy in `M` of any two subsets realising them; the existence of a framed link of a diagram is part of the statement.
First proved or stated (we believe): Przytycki (1999), Fundamentals of Kauffman bracket skein modules. -/
theorem ambientIsotopic_isRealization_iff
    {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 2)
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
    [ChartedSpace H' F] [IsManifold J ∞ F]
    (o : Manifold.Orientation I M) (p : M → F) (s : F → M)
    (hps : Manifold.IsIBundleWithZeroSection I J p s)
    {n₁ n₂ : ℕ} (D₁ : MarkedDiagram J F n₁) (D₂ : MarkedDiagram J F n₂) :
    (∃ L, D₁.IsRealization o p L) ∧ (∃ L, D₂.IsRealization o p L) ∧
      ∀ L₁ L₂, D₁.IsRealization o p L₁ → D₂.IsRealization o p L₂ →
        (Skein.AmbientIsotopic I L₁ L₂ ↔
          ∃ e : Fin n₁ ≃ Fin n₂, D₁.MoveEquivalentVia e D₂ ∧
            ∀ i, D₁.tait i = D₂.tait (e i)) :=
  sorry

end MarkedDiagram

end Diagram
