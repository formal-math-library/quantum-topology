/-
Partners of systems on the linked sets of generators.
-/
import Canon.Lemmas.Sutured.Orientations.Nonempty
import Canon.Sutured.Floer

/-!
# Partners on linked sets

A move need not carry a mixed system to a system with the same group, as it may join generators
over which the system was mixed.  It carries, for each linked set of generators, some system that
agrees there with the given one up to signs of the generators.  This is enough for the trivial
group and for the integers, and one pair of systems is enough for the groups modulo two.

## Main definitions

* `FarFloer.Sutured.AgreeOnLinked`: two systems differ by signs of generators on a linked set.
* `FarFloer.Sutured.HasPartnerOn`: a partner for one system.
* `FarFloer.Sutured.HasLinkedPartners`: partners for systems on each linked set.

## Main results

* `FarFloer.Sutured.hasLinkedPartners_of_homology_int`: diagrams with homology the integers.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- Between generators linked to `x` the counts of the two systems differ by signs of the
generators. -/
def AgreeOnLinked {D : BalancedDiagram γ} [Nonempty D.Surface]
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (or₁ or : T.Orientations)
    (x : D.Generator) : Prop :=
  ∃ f : D.Generator → ℤˣ, ∀ (J : T.Path) (y z : D.Generator),
    Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y) →
    Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) z) →
    or₁.signedCount J.1 y z (D.IsCounted y z) = f y * f z * or.signedCount J.1 y z (D.IsCounted y z)

/-- The system on the diagram `D'` has a partner on `D` with the same homology for generic
paths. -/
def HasPartnerOn (D : BalancedDiagram γ) {D' : BalancedDiagram γ} [Nonempty D'.Surface]
    {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)} (or' : T'.Orientations) : Prop :=
  ∃ (_ : Nonempty D.Surface) (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
    (or : T.Orientations), T'.HoldsForGenericPath fun J' => T.HoldsForGenericPath fun J =>
      Nonempty (T'.homology J' or' univ ≃+ T.homology J or univ)

/-- For all data on the diagram `D'` some system has a partner on `D`, and for every system and
every generator so does one that agrees with it on the generators linked to this one. -/
def HasLinkedPartners (D D' : BalancedDiagram γ) : Prop :=
  ∀ [Nonempty D'.Surface] (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)),
    (∃ or₁ : T'.Orientations, HasPartnerOn D or₁) ∧
      ∀ (or' : T'.Orientations) (x : D'.Generator),
        ∃ or₁ : T'.Orientations, AgreeOnLinked or₁ or' x ∧ HasPartnerOn D or₁

/-- Diagrams with homology the integers for all data, paths and systems have linked partners. -/
theorem hasLinkedPartners_of_homology_int {D D' : BalancedDiagram γ} [Nonempty D.Surface]
    (h : ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (J : T.Path)
      (or : T.Orientations), Nonempty (T.homology J or univ ≃+ ℤ))
    (h' : ∀ [Nonempty D'.Surface] (T : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper))
      (J : T.Path) (or : T.Orientations), Nonempty (T.homology J or univ ≃+ ℤ)) :
    HasLinkedPartners D D' := by
  intro _ T'
  obtain ⟨T⟩ := D.nonempty_surfaceFloerData
  obtain ⟨or⟩ := _root_.Sutured.SurfaceFloerData.nonempty_orientations T
  obtain ⟨or₀⟩ := _root_.Sutured.SurfaceFloerData.nonempty_orientations T'
  have hiso : ∀ or₁ : T'.Orientations, HasPartnerOn D or₁ := fun or₁ =>
    ⟨inferInstance, T, or, SurfaceFloerData.holdsForGenericPath_of_forall fun J' =>
      SurfaceFloerData.holdsForGenericPath_of_forall fun J => by
        obtain ⟨u⟩ := h' T' J' or₁
        obtain ⟨v⟩ := h T J or
        exact ⟨u.trans v.symm⟩⟩
  exact ⟨⟨or₀, hiso or₀⟩, fun or' x => ⟨or', ⟨1, fun J y z _ _ => by simp⟩, hiso or'⟩⟩

end FarFloer.Sutured

end
