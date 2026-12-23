/-
Proof of the surface decomposition theorem of sutured Floer homology.
-/
import Canon.Bridge.Proofs.Sutured.AdmissibleDiagramExistence
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.LinkedDiagram
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.SurfaceDiagram
import Canon.Lemmas.StatementNotions.SuturedFloer.Proofs.ModTwo
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.Orientations.Nonempty
import Canon.Sutured.Floer.Statements

/-!
# The surface decomposition theorem

The outer structures of a nice surface give the sutured Floer homology of the decomposed manifold,
which so is a direct summand.

## Main results

* `Sutured.isSFH_surfaceDecomposition_proved`: the theorem.
-/

open scoped Manifold ContDiff DirectSum
open FurtherNotions (DecomposedDiagram)
open StatementNotions (IsSuturedFloerHomology)

noncomputable section

namespace Sutured

open FarFloer.Sutured FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

section Systems

variable {γ : SuturedManifold o} {D₀ : BalancedDiagram γ} [Nonempty D₀.Surface]
  {T₀ : SurfaceFloerData (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper)} {or₀ : T₀.Orientations}
  {A : ModuleCat ℤ} {B : γ.Spinc → ModuleCat ℤ}

/-- Sutured Floer homology is finitely generated, as a diagram has finitely many generators. -/
theorem finite_of_isSuturedFloerHomology (h : IsSuturedFloerHomology or₀ A B) :
    Module.Finite ℤ A := by
  obtain ⟨J, ⟨⟨e⟩, -⟩, -⟩ := h.2.exists_and h.2
  have := finite_generator (D := D₀)
  have : Module.Finite ℤ (T₀.homology J or₀ Set.univ) := by
    unfold SurfaceFloerData.homology HeegaardFloer.CoherentOrientation.signedHomology
    infer_instance
  exact .equiv e.toIntLinearEquiv

/-- If every admissible diagram has systems with the groups of a given system, then the latter
extends to a choice of such systems. -/
theorem exists_extension_of_isSuturedFloerHomology (h₀ : IsSuturedFloerHomology or₀ A B)
    (h : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        ∃ or : T.Orientations, IsSuturedFloerHomology or A B) :
    ∃ or : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface]
        (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)), T.Orientations,
      or D₀ T₀ = or₀ ∧ ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
        ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
          IsSuturedFloerHomology (or D T) A B := by
  have hX : ∀ (D : BalancedDiagram γ) (_ : Nonempty D.Surface)
      (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)), ∃ or : T.Orientations,
        (D₀ = D → HEq T₀ T → HEq or₀ or) ∧ (D.IsAdmissible → IsSuturedFloerHomology or A B) := by
    intro D _ T
    by_cases hT : D₀ = D ∧ HEq T₀ T
    · obtain ⟨rfl, hT⟩ := hT
      obtain rfl := eq_of_heq hT
      exact ⟨or₀, fun _ _ => .rfl, fun _ => h₀⟩
    obtain ⟨or, hor⟩ : ∃ or : T.Orientations, D.IsAdmissible → IsSuturedFloerHomology or A B := by
      by_cases hD : D.IsAdmissible
      · exact (h D hD T).imp fun _ hor _ => hor
      · exact T.nonempty_orientations.elim fun or => ⟨or, fun hD' => absurd hD' hD⟩
    exact ⟨or, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hT, hor⟩
  choose or hor₀ hor using hX
  exact ⟨fun D hD T => or D hD T, (eq_of_heq (hor₀ D₀ _ T₀ rfl .rfl)).symm,
    fun D _ hD T => hor D _ T hD⟩

end Systems

/-- The proof of `Sutured.isSFH_surfaceDecomposition`.

Route: the published proof cites, in this order: reduction to good surfaces
(`Sutured.DecomposingSurface.exists_isGood`), an admissible adapted diagram of a good surface
(`FarFloer.Sutured.exists_adapted_admissible`), nice surface diagrams by permissible moves, which
keep manifold and outer structures (`FarFloer.Sutured.exists_nice_decomposition`), the decomposed
diagram (`FarFloer.Sutured.exists_decomposedDiagram`), its admissibility
(`Sutured.BalancedDiagram.isAdmissible_of_decomposed`), the outer generators as those of outer
structure (`FarFloer.Sutured.mem_outerGenerators_iff_forall`), the count of polygons on nice
diagrams (`FarFloer.Sutured.eventually_signedCount_eq_polygonSigns`) and the equal counts on the
outer and on the decomposed complex (`FurtherNotions.InducedSystem.exists_common_counts`), so that their
homology is isomorphic (`FurtherNotions.InducedSystem.exists_groups_of_induced`); the invariance it uses
tacitly is `FurtherTheory.SuturedGraded.HasGroupIn.transfer`, for the single structures of `(M, γ)`
and of `(M', γ')`. Departures: the count is signed, and the systems are compared through the
projection of the decomposed surface, where the published proof compares domains; the systems that a
surface diagram induces on its decomposed diagram, implicit there, exist by
`FurtherNotions.InducedSystem.exists_isInducedSystem`; and the groups move between diagrams as groups of
capped systems, which the given system has by `FurtherTheory.SuturedGraded.exists_linkedCappings`.
On the surface diagram one capped system has all these groups
(`FurtherTheory.SuturedGraded.exists_cappedOrientations_of_groups`), and what it induces has the
groups of a capped system of the decomposed diagram
(`FurtherNotions.InducedSystem.exists_carried_groups`), which move to all diagrams of `(M', γ')`. The
given system then extends to a choice of systems with the same groups
(`Sutured.exists_extension_of_isSuturedFloerHomology`). Over the field with two elements the moves
keep the group, and all systems have it
(`StatementNotions.SuturedFloer.exists_groupModTwo_systems`).  The published proof takes for granted
that there are diagrams, data and systems: an admissible diagram
(`Sutured.SuturedManifold.IsBalanced.exists_admissibleDiagram`) is stabilised until every lower
circle has another one in its component (`FurtherTheory.SuturedGraded.exists_linkedDiagram`), and
data and systems exist by `Sutured.BalancedDiagram.nonempty_surfaceFloerData` and
`Sutured.SurfaceFloerData.nonempty_orientations`. -/
theorem isSFH_surfaceDecomposition_proved {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
    [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
    (γ : SuturedManifold o) (γ' : SuturedManifold o') (S : DecomposingSurface γ)
    (hγ : γ.IsBalanced) (hγ' : γ'.IsBalanced) (hS : S.IsNice) (h : S.IsDecomposition γ') :
    (∃ D : BalancedDiagram γ, D.IsAdmissible ∧ (Nonempty M → Nonempty D.Surface) ∧
      ∀ i, ∃ j, j ≠ i ∧ D.lower j 1 ∈ connectedComponent (D.lower i 1)) ∧
    (∀ (D : BalancedDiagram γ) [Nonempty D.Surface],
      Nonempty (SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) ∧
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        Nonempty T.Orientations) ∧
    (∀ (D' : BalancedDiagram γ') [Nonempty D'.Surface],
      Nonempty (SurfaceFloerData (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)) ∧
      ∀ T' : SurfaceFloerData (Set.range ∘ D'.lower) (Set.range ∘ D'.upper),
        Nonempty T'.Orientations) ∧
    (Nonempty M → ∃ (D : BalancedDiagram γ) (_ : Nonempty D.Surface) (D' : BalancedDiagram γ')
        (_ : Nonempty D'.Surface) (Q : DecomposedDiagram (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)),
      D.IsAdmissible ∧ D'.IsAdmissible ∧
      (∀ (x : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s →
        (S.IsOuter s ↔ (x : D.SymProduct) ∈ HeegaardFloer.torus fun _ => Q.regionᶜ)) ∧
      ∀ (D₀ : BalancedDiagram γ) [Nonempty D₀.Surface], D₀.IsAdmissible →
        (ConnectedSpace D₀.Surface ∨
          ∀ i, ∃ j, j ≠ i ∧ D₀.lower j 1 ∈ connectedComponent (D₀.lower i 1)) →
        ∀ (T₀ : SurfaceFloerData (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper))
          (or₀ : T₀.Orientations),
        ∃ (or : ∀ (D₁ : BalancedDiagram γ) [Nonempty D₁.Surface]
            (T₁ : SurfaceFloerData (Set.range ∘ D₁.lower) (Set.range ∘ D₁.upper)), T₁.Orientations)
          (A : ModuleCat.{0} ℤ) (B : γ.Spinc → ModuleCat.{0} ℤ) (A' : ModuleCat.{0} ℤ),
          or D₀ T₀ = or₀ ∧
          (∀ (D₁ : BalancedDiagram γ) [Nonempty D₁.Surface], D₁.IsAdmissible →
            ∀ T₁ : SurfaceFloerData (Set.range ∘ D₁.lower) (Set.range ∘ D₁.upper),
              IsSuturedFloerHomology (or D₁ T₁) A B) ∧
          (∀ (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))
            (T' : SurfaceFloerData (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)),
            (∃ or' : T'.Orientations, Q.IsInducedSystem (or D T) or') ∧
            ∀ or' : T'.Orientations, Q.IsInducedSystem (or D T) or' →
              T'.HoldsForGenericPath fun J => Nonempty (T'.homology J or' Set.univ ≃+ A')) ∧
          (∀ (D₁' : BalancedDiagram γ') [Nonempty D₁'.Surface], D₁'.IsAdmissible →
            ∀ T₁' : SurfaceFloerData (Set.range ∘ D₁'.lower) (Set.range ∘ D₁'.upper),
              ∃ or₁' : T₁'.Orientations,
                T₁'.HoldsForGenericPath fun J => Nonempty (T₁'.homology J or₁' Set.univ ≃+ A')) ∧
          Module.Finite ℤ A ∧
          Nonempty (A' ≃+ ⨁ s : {s : γ.Spinc // S.IsOuter s}, B s) ∧
          ∃ C : ModuleCat.{0} ℤ, Nonempty (A ≃+ A' × C)) ∧
    ∃ A : ModuleCat.{0} ℤ, ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        T.HoldsForGenericPath fun J => ∀ or : T.Orientations,
          Nonempty (FurtherNotions.suturedFloerHomology (ZMod 2) J or ≃+ A) := by
  refine ⟨?_, fun D _ => ⟨D.nonempty_surfaceFloerData, fun T => T.nonempty_orientations⟩,
    fun D' _ => ⟨D'.nonempty_surfaceFloerData, fun T' => T'.nonempty_orientations⟩, fun _ => ?_,
    StatementNotions.SuturedFloer.exists_groupModTwo_systems hγ⟩
  · obtain ⟨_, hD, -⟩ := hγ.exists_admissibleDiagram
    obtain ⟨E, hE, hpair⟩ := exists_linkedDiagram hD
    exact ⟨E, hE, fun _ => E.nonempty_surface hγ, hpair⟩
  obtain ⟨D, hn, D', hn', Q, hD, hD', hO, hind, hall⟩ :=
    FurtherNotions.InducedSystem.exists_surfaceDiagram hγ hγ' hS h
  refine ⟨D, hn, D', hn', Q, hD, hD', hO, fun D₀ _ h₀ hlink T₀ or₀ => ?_⟩
  obtain ⟨A, B, A', B', hor₀, hγ₁, -, hγ₁', ⟨f⟩, hC⟩ :=
    hall D₀ h₀ (exists_linkedCappings (hlink.imp_right .inl)) T₀ or₀
  obtain ⟨or, hor, hAB⟩ := exists_extension_of_isSuturedFloerHomology hor₀ hγ₁
  refine ⟨or, A, B, A', hor, hAB, fun T T' => ⟨(hind T (or D T)).1 T', fun or' hi => ?_⟩,
    fun D₁' _ h₁' T₁' => (hγ₁' D₁' h₁' T₁').imp fun _ h => h.2.mono fun _ h => h.1,
    finite_of_isSuturedFloerHomology hor₀, ⟨f⟩, hC⟩
  obtain ⟨A₁, B₁, ⟨f₁⟩, -, h₁⟩ := (hind T (or D T)).2 A B (hAB D hD T)
  exact (h₁ T' or' hi).2.mono fun _ ⟨⟨e⟩, _⟩ => ⟨e.trans (f₁.trans f.symm)⟩

end Sutured

end
