/-
The homology modulo two along the moves that keep the integral homology of some system.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.ModTwo
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismModTwo
import Canon.Lemmas.FloerApplications.Sutured.GenericPathsAnd
import Canon.Lemmas.FloerApplications.Sutured.IsolatedGenerator
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands

/-!
# Invariance modulo two from one integral isomorphism

Where the signed counts reduce to the counts modulo two and the differential squares to zero, the
integral homology determines the one modulo two.  The latter depends on neither the data, the
path nor a system.  So it passes between two diagrams as soon as one system on each gives the
same integral homology.
An isolated generator on one diagram then makes the integral homology of every diagram non-zero.

## Main definitions

* `FarFloer.Sutured.HasReductionModTwo`: reduction and square zero for generic paths.
* `FarFloer.Sutured.HasGroupModTwo`: the homology modulo two of all data.

## Main results

* `FarFloer.Sutured.hasGroupModTwo_iff_of_equiv`: one pair of systems suffices.
* `FarFloer.Sutured.exists_hasGroupModTwo_nontrivial`: the group of an isolated generator.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

variable (γ) in
/-- For every system on an admissible diagram and generic paths the signed counts reduce to the
counts modulo two and the differential squares to zero. -/
abbrev HasReductionModTwo : Prop :=
  ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
    ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
      T.HoldsForGenericPath fun J =>
        (∀ x y : D.Generator, (or.signedCount J.1 x y (D.IsCounted x y) : ZMod 2) =
          diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
            (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)) ∧
        ∀ v, or.signedDifferential J.1 D.IsCounted univ
          (or.signedDifferential J.1 D.IsCounted univ v) = 0

/-- All data on the diagram give the group `G` modulo two for generic paths. -/
def HasGroupModTwo (G : ModuleCat.{0} (ZMod 2)) (D : BalancedDiagram γ) : Prop :=
  ∀ [Nonempty D.Surface] (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)),
    T.HoldsForGenericPath fun J => Nonempty (D.homologyModTwo T J ≃ₗ[ZMod 2] G)

/-- The signed differential reduces to that modulo two. -/
theorem mapRange_linearCombination_counts {D : BalancedDiagram γ} [Nonempty D.Surface]
    (n : D.Generator → D.Generator → ℤ) (m : D.Generator → D.Generator → ZMod 2)
    (h : ∀ x y, (n x y : ZMod 2) = m x y) (v : D.Generator →₀ ℤ) :
    Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))
        (Finsupp.linearCombination ℤ (fun x => ∑ᶠ y, Finsupp.single y (n x y)) v) =
      Finsupp.linearCombination (ZMod 2) (fun x => ∑ᶠ y, Finsupp.single y (m x y))
        (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) v) := by
  have := finite_generator (D := D)
  have : Fintype D.Generator := Fintype.ofFinite _
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x a =>
    ext z
    simp [Finsupp.linearCombination_single, finsum_single_apply, ← h]

/-- **Integral homology determines the homology modulo two of balanced diagrams.** -/
theorem nonempty_homologyModTwo_equiv_of_homology_equiv {D D' : BalancedDiagram γ}
    [Nonempty D.Surface] [Nonempty D'.Surface]
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
    {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)}
    {J : T.Path} {or : T.Orientations} {J' : T'.Path} {or' : T'.Orientations}
    (h : (∀ x y : D.Generator, (or.signedCount J.1 x y (D.IsCounted x y) : ZMod 2) =
        diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
          (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)) ∧
      ∀ v, or.signedDifferential J.1 D.IsCounted univ
        (or.signedDifferential J.1 D.IsCounted univ v) = 0)
    (h' : (∀ x y : D'.Generator, (or'.signedCount J'.1 x y (D'.IsCounted x y) : ZMod 2) =
        diskCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) J'.1
          (x : D'.SymProduct) (y : D'.SymProduct) (D'.IsCounted x y)) ∧
      ∀ v, or'.signedDifferential J'.1 D'.IsCounted univ
        (or'.signedDifferential J'.1 D'.IsCounted univ v) = 0)
    (e : T.homology J or univ ≃+ T'.homology J' or' univ) :
    Nonempty (D.homologyModTwo T J ≃ₗ[ZMod 2] D'.homologyModTwo T' J') := by
  obtain ⟨⟨f⟩, hd⟩ := nonempty_homology_univ_equiv_counts J or h.2
  obtain ⟨⟨f'⟩, hd'⟩ := nonempty_homology_univ_equiv_counts J' or' h'.2
  have := finite_generator (D := D)
  have := finite_generator (D := D')
  exact nonempty_equiv_cyclesModBoundaries_modTwo hd
    (mapRange_linearCombination_counts _ _ h.1) hd'
    (mapRange_linearCombination_counts _ _ h'.1) (f.symm.trans (e.trans f'))

/-- **One pair of systems with the same integral homology identifies the groups modulo two.** -/
theorem hasGroupModTwo_iff_of_equiv (hred : HasReductionModTwo γ) {D D' : BalancedDiagram γ}
    [Nonempty D.Surface] [Nonempty D'.Surface] (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or : T.Orientations}
    {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)} {or' : T'.Orientations}
    (hiso : T'.HoldsForGenericPath fun J' => T.HoldsForGenericPath fun J =>
      Nonempty (T'.homology J' or' univ ≃+ T.homology J or univ))
    (G : ModuleCat.{0} (ZMod 2)) : HasGroupModTwo G D ↔ HasGroupModTwo G D' := by
  obtain ⟨A, hA⟩ := Based.exists_homologyModTwo_group hD
  obtain ⟨A', hA'⟩ := Based.exists_homologyModTwo_group hD'
  have key : Nonempty (A' ≃ₗ[ZMod 2] A) := by
    obtain ⟨J', hJ', hr', ⟨g'⟩⟩ := hiso.exists_and ((hred D' hD' T' or').and (hA' T'))
    obtain ⟨J, ⟨e⟩, hr, ⟨g⟩⟩ := hJ'.exists_and ((hred D hD T or).and (hA T))
    exact (nonempty_homologyModTwo_equiv_of_homology_equiv hr' hr e).map fun f =>
      g'.symm.trans (f.trans g)
  obtain ⟨f⟩ := key
  constructor
  · intro h _ T₁
    obtain ⟨J, ⟨g⟩, ⟨g'⟩⟩ := (h T).exists_and (hA T)
    exact (hA' T₁).mono fun J₁ ⟨a⟩ => ⟨a.trans (f.trans (g'.symm.trans g))⟩
  · intro h _ T₁
    obtain ⟨J, ⟨g⟩, ⟨g'⟩⟩ := (h T').exists_and (hA' T')
    exact (hA T₁).mono fun J₁ ⟨a⟩ => ⟨a.trans (f.symm.trans (g'.symm.trans g))⟩

/-- A diagram with an isolated generator has a group modulo two, which is not zero. -/
theorem exists_hasGroupModTwo_nontrivial {E : BalancedDiagram γ} [Nonempty E.Surface]
    (hE : E.IsAdmissible) {x : E.Generator} (hx : IsIsolatedGenerator E x) :
    ∃ G : ModuleCat.{0} (ZMod 2), Nontrivial G ∧ HasGroupModTwo G E := by
  obtain ⟨G, hG⟩ := Based.exists_homologyModTwo_group hE
  obtain ⟨T⟩ := E.nonempty_surfaceFloerData
  obtain ⟨J, ⟨e⟩, h⟩ := (hG T).exists_and
    (SurfaceFloerData.holdsForGenericPath_of_forall (hx.nontrivial_homologyModTwo T))
  exact ⟨G, e.symm.toEquiv.nontrivial, fun T => hG T⟩

end FarFloer.Sutured

end
