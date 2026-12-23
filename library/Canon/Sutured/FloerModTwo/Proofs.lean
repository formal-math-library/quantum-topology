/-
Surface decomposition of sutured Floer homology over the field with two elements: proof.
-/
import Canon.Sutured.Floer.Proofs.InvarianceClauses
import Canon.Sutured.Floer.Proofs.SurfaceDecomposition
import Canon.Sutured.FloerModTwo.Proofs.Summands
import Canon.Sutured.FloerModTwo.Statements

/-!
# Surface decomposition modulo two: proof

* `Sutured.nonempty_homologyModTwo_equiv_directSum_outer_proved`: the theorem.
-/

open scoped Manifold ContDiff DirectSum

noncomputable section

-- The statement reaches the semiring of `ZMod 2` through its ring, not its field.
attribute [local instance 2000] CommSemiring.toSemiring CommRing.toCommSemiring CommRing.toRing
  ZMod.commRing

namespace Sutured

open FarFloer.Sutured

/-- **Surface decomposition modulo two**: along a nice surface the homology of the decomposed
manifold is the sum of the summands of the outer structures.

Route: Juhász passes to a good surface, an adapted diagram, a nice one and the decomposed diagram,
whose complex is the one of outer generators; these steps are cited in this order by
`Sutured.isSFH_surfaceDecomposition_proved`, from which the theorem follows.  Departure: Juhász
counts modulo two from the start, but here the counts are signed first.  Along generic paths they
reduce to those modulo two (`FarFloer.Sutured.hasReductionModTwo_balanced`), and integral homology
that is a sum of summands gives the same sum modulo two
(`FarFloer.Sutured.nonempty_homologyModTwo_equiv_directSum`). -/
theorem nonempty_homologyModTwo_equiv_directSum_outer_proved {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M}
    {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
    [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
    {o' : Manifold.Orientation (𝓡∂ 3) M'}
    (γ : SuturedManifold o) (γ' : SuturedManifold o') (S : DecomposingSurface γ)
    (hγ : γ.IsBalanced) (hγ' : γ'.IsBalanced) (hS : S.IsNice) (h : S.IsDecomposition γ') :
    (∃ D : BalancedDiagram γ, D.IsAdmissible ∧ (Nonempty M → Nonempty D.Surface)) ∧
    (∃ D' : BalancedDiagram γ', D'.IsAdmissible ∧ (Nonempty M' → Nonempty D'.Surface)) ∧
    ∀ (D : BalancedDiagram γ) [Nonempty D.Surface] (D' : BalancedDiagram γ')
      [Nonempty D'.Surface], D.IsAdmissible → D'.IsAdmissible →
      Nonempty (SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) ∧
      Nonempty (SurfaceFloerData (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)) ∧
      ∀ (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))
        (T' : SurfaceFloerData (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)),
        T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
          Nonempty (D'.homologyModTwo T' J' ≃ₗ[ZMod 2]
            ⨁ s : {s : γ.Spinc // S.IsOuter s}, D.spincHomologyModTwo T J s.1) := by
  obtain ⟨⟨E, hE, hEn, hlink⟩, -, -, hdec, -⟩ :=
    isSFH_surfaceDecomposition_proved γ γ' S hγ hγ' hS h
  obtain ⟨E', hE', -⟩ := hγ'.exists_admissibleDiagram
  refine ⟨⟨E, hE, hEn⟩, ⟨E', hE', fun _ => E'.nonempty_surface hγ'⟩, fun D _ D' _ hD hD' =>
    ⟨D.nonempty_surfaceFloerData, D'.nonempty_surfaceFloerData, fun T T' => ?_⟩⟩
  have hM : Nonempty M := ⟨D.inclusion (Classical.arbitrary _)⟩
  obtain ⟨_, _, _, _, _, _, _, _, hall⟩ := hdec hM
  have := hEn hM
  obtain ⟨T₀⟩ := E.nonempty_surfaceFloerData
  obtain ⟨or₀⟩ := T₀.nonempty_orientations
  obtain ⟨or, A, B, A', -, hor, -, hor', -, ⟨e⟩, -⟩ := hall E hE (.inr hlink) T₀ or₀
  obtain ⟨or', hor'⟩ := hor' D' hD' T'
  refine ((hor D hD T).2.and (hasReductionModTwo_balanced γ D hD T (or D T))).mono
    fun J ⟨⟨_, hB⟩, hJ⟩ => ?_
  refine (hor'.and (hasReductionModTwo_balanced γ' D' hD' T' or')).mono fun J' ⟨⟨a⟩, hJ'⟩ => ?_
  have b := fun s => (hB s).some
  exact nonempty_homologyModTwo_equiv_directSum hJ hJ' S.IsOuter
    (a.trans (e.trans (DFinsupp.mapRange.addEquiv fun s : {s : γ.Spinc // S.IsOuter s} =>
      (b s.1).symm)))

end Sutured

end
