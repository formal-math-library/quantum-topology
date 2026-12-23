/-
The Reidemeister theorem for marked diagrams on a surface: proof.
-/
import Canon.Skein.Realization.Statements
import Canon.Lemmas.Skein.MarkedReidemeister.HardDirection
import Canon.Lemmas.Skein.MarkedReidemeister.EasyDirection
import Canon.Lemmas.Diagram.MarkedRealization.Exists

/-!
# The Reidemeister theorem for marked diagrams on a surface: proof

Let `p : M → F` be the projection of a smooth `I`-bundle with zero section from an oriented
three-manifold onto a surface.  Every marked diagram on `F` has a framed link
(`Diagram.MarkedDiagram.exists_isRealizationBand`).  If framed links of two marked diagrams are
ambient isotopic, the diagrams are joined by isotopies of `F` and moves, and corresponding
components have the same Tait number
(`Diagram.MarkedDiagram.exists_moveEquivalentVia_of_ambientIsotopic`); conversely such a sequence
with equal Tait numbers gives an ambient isotopy of the framed links
(`Diagram.MarkedDiagram.ambientIsotopic_of_moveEquivalentVia`).
-/

open scoped Manifold ContDiff

namespace Diagram

namespace MarkedDiagram

/-- **Reidemeister's theorem for marked diagrams on a surface** (Przytycki, Proposition 3.6 of
*Fundamentals of Kauffman bracket skein modules*, Proposition IX.7.6 of *Skein modules*); proved.

Let `M` be an oriented three-manifold which is a smooth `I`-bundle with zero section over the
surface `F`.  Every marked diagram on `F` has a framed link in `M`.  Any framed link of a marked
diagram `D₁` is ambient isotopic to any framed link of a marked diagram `D₂` if and only if a
finite sequence of isotopies of `F` and moves `R̄₁`, `R̄₂`, `R̄₃` transforms `D₁` into `D₂` in
such a way that components which correspond under the sequence have the same Tait number.

Route: the source deduces the proposition from the classical Reidemeister theorem and from Hudson's
Theorem 6.2 (its Corollary 6.3: an isotopy is a composition of isotopies each of which moves the
points of a ball only). A framed link of a diagram exists by
`Diagram.MarkedDiagram.exists_isRealizationBand`. From an ambient isotopy to moves,
`Diagram.MarkedDiagram.exists_moveEquivalentVia_of_ambientIsotopic`: the isotopy carries the bands
of `D₁` to bands with the union of the bands of `D₂`; two families of bands with one union have,
after a renumbering and reversals of components, cores joined by a smooth family of core systems
(`Skein.IsTwistedBandFamily.exists_isCoreFamily_of_band_eq`); along a family of core systems a
marked shadow changes by isotopies of the surface and moves
(`Diagram.MarkedDiagram.exists_moveChain_of_isCoreFamily`), where the part of Hudson's theorem is
played by the local-to-global principle `Skein.Fibred.IsCoreFamily.rel_of_forall_isLocalFamily` (a
family of core systems is a chain of families each of which moves inside one fibre chart) and the
part of the classical Reidemeister theorem by
`Skein.Fibred.IsGermFamily.shadowStep_of_isLocalFamily` (general position in one chart: cusps,
tangencies and triple points give the three moves); two marked shadows of the same curves have the
same or the opposite marked corner at every vertex, which second moves repair
(`Diagram.MarkedDiagram.FlipEquivalent.moveEquivalentVia`); and the Tait numbers agree by
`Diagram.MarkedDiagram.tait_eq_of_image_eq` (the Tait number of a component is read off the
crossings of two level curves of its band). From moves to an ambient isotopy,
`Diagram.MarkedDiagram.ambientIsotopic_of_moveEquivalentVia`: an isotopy of the surface lifts to the
bands (`Diagram.MarkedDiagram.exists_framedOver_of_isotopicVia`), a move is made in a fibre chart
over its disc (`Diagram.MarkedDiagram.exists_framedOver_of_isMove`), the framing that arrives over
the last diagram differs from its blackboard framing by full twists, which are traded for kinks of
the diagram (`Diagram.MarkedDiagram.exists_kinked`), the Tait numbers show that there are none, and
two framed links of one diagram are ambient isotopic
(`Diagram.MarkedDiagram.exists_bandCarries_of_isRealizationBand`).

Departures: the proof is in the smooth category, not the piecewise linear one; Hudson's theorem for
the ambient isotopy is replaced by the local-to-global principle for the family of cores, and the
classical Reidemeister theorem is proved again for marked shadows in a fibre chart rather than
quoted; the comparison of framings by Tait numbers, which the source leaves to the reader, is
carried out in both directions. -/
theorem ambientIsotopic_isRealization_iff_proved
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
            ∀ i, D₁.tait i = D₂.tait (e i)) := by
  refine ⟨?_, ?_, fun L₁ L₂ h₁ h₂ => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb⟩ := exists_isRealizationBand hE hE' o hps D₁
    exact ⟨_, isRealization_iff.2 ⟨⟨s, hps⟩, b, hb, rfl⟩⟩
  · obtain ⟨b, hb⟩ := exists_isRealizationBand hE hE' o hps D₂
    exact ⟨_, isRealization_iff.2 ⟨⟨s, hps⟩, b, hb, rfl⟩⟩
  · exact exists_moveEquivalentVia_of_ambientIsotopic hE hE' o hps h₁ h₂
  · rintro ⟨e, hm, ht⟩
    exact ambientIsotopic_of_moveEquivalentVia hE hE' o hps h₁ h₂ hm ht

end MarkedDiagram

end Diagram
