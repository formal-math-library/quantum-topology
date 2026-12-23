/-
A group of the systems of each linked set of generators is the group of every mixed system.
-/
import Canon.Lemmas.FloerApplications.Sutured.LinkedBlocks
import Canon.Sutured.Floer.Proofs.DetectionModTwo
import Canon.Sutured.Floer.Proofs.MovesInduction

/-!
# Mixed systems of orientations

Two generators are linked when a class of Whitney disks joins them.  The complex of a system
splits along the linked sets, and systems may be chosen separately on them.  When every linked
set has a system that agrees there with the given one up to signs of the generators and whose
homology is zero, or the integers, so is that of the given system, as the homology modulo two of
each linked set does not depend on the system.

## Main results

* `FarFloer.Sutured.hasGroup_of_linked`: mixed systems have the group of the systems of the
  linked sets.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- Generators that a class of Whitney disks joins are linked to the same generators. -/
theorem linkedSet_eq {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) :
    {z : D.Generator | Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) z)} =
      {z : D.Generator | Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (y : D.SymProduct) z)} :=
  Set.ext fun z => ⟨fun ⟨ψ⟩ => ⟨(WhitneyPath.classEquiv y.2 z.2).symm
      ((WhitneyPath.classEquiv x.2 y.2 φ).symm.trans (WhitneyPath.classEquiv x.2 z.2 ψ))⟩,
    fun ⟨ψ⟩ => ⟨(WhitneyPath.classEquiv x.2 z.2).symm
      ((WhitneyPath.classEquiv x.2 y.2 φ).trans (WhitneyPath.classEquiv y.2 z.2 ψ))⟩⟩

/-- **Mixed systems have the group of the systems of the linked sets**, for a group that is
trivial or infinite cyclic. -/
theorem hasGroup_of_linked (hred : HasReductionModTwo γ) (hD : D.IsAdmissible) {A : Type}
    [AddCommGroup A] (hA : Subsingleton A ∨ Nonempty (A ≃+ ℤ))
    (h : ∀ [Nonempty D.Surface] (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
      (or : T.Orientations),
      (∃ or₀ : T.Orientations,
        T.HoldsForGenericPath fun J => Nonempty (T.homology J or₀ univ ≃+ A)) ∧
      ∀ x : D.Generator, ∃ or₁ : T.Orientations, T.HoldsForGenericPath fun J =>
        Nonempty (T.homology J or₁ univ ≃+ A) ∧
        ∃ f : D.Generator → ℤˣ, ∀ y z : D.Generator,
          Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : D.SymProduct) y) →
          Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : D.SymProduct) z) →
          or₁.signedCount J.1 y z (D.IsCounted y z) =
            f y * f z * or.signedCount J.1 y z (D.IsCounted y z)) :
    HasGroup A D := by
  classical
  intro _ T or
  obtain ⟨⟨or₀, h₀⟩, hx⟩ := h T or
  choose or₁ h₁ using hx
  have := finite_generator (D := D)
  have : Fintype D.Generator := Fintype.ofFinite _
  have hall : ∀ F : Finset D.Generator, T.HoldsForGenericPath fun J => ∀ x ∈ F,
      (Nonempty (T.homology J (or₁ x) univ ≃+ A) ∧
        ∃ f : D.Generator → ℤˣ, ∀ y z : D.Generator,
          Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : D.SymProduct) y) →
          Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : D.SymProduct) z) →
          (or₁ x).signedCount J.1 y z (D.IsCounted y z) =
            f y * f z * or.signedCount J.1 y z (D.IsCounted y z)) ∧
      (∀ u v : D.Generator, ((or₁ x).signedCount J.1 u v (D.IsCounted u v) : ZMod 2) =
          diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
            (u : D.SymProduct) (v : D.SymProduct) (D.IsCounted u v)) ∧
        ∀ v, (or₁ x).signedDifferential J.1 D.IsCounted univ
          ((or₁ x).signedDifferential J.1 D.IsCounted univ v) = 0 := fun F => by
    induction F using Finset.induction with
    | empty => exact SurfaceFloerData.holdsForGenericPath_of_forall fun _ x hx => by simp at hx
    | insert a F _ ih =>
      refine (((h₁ a).and (hred D hD T (or₁ a))).and ih).mono fun J hJ x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hJ.1
      · exact hJ.2 x hx
  refine (((hred D hD T or).and (h₀.and (hred D hD T or₀))).and (hall Finset.univ)).mono
    fun J ⟨⟨hor, ⟨a₀⟩, hor₀⟩, hJ⟩ => ?_
  let n : T.Orientations → D.Generator → D.Generator → ℤ :=
    fun o' u v => o'.signedCount J.1 u v (D.IsCounted u v)
  let c : D.Generator → Set D.Generator := fun u => {v | Nonempty (WhitneyClass
    (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (u : D.SymProduct) v)}
  have hlift : ∀ o' : T.Orientations,
      (∀ u v : D.Generator, (n o' u v : ZMod 2) =
        diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
          (u : D.SymProduct) (v : D.SymProduct) (D.IsCounted u v)) ∧
        (∀ v, o'.signedDifferential J.1 D.IsCounted univ
          (o'.signedDifferential J.1 D.IsCounted univ v) = 0) →
      IsBlockedLift c (fun u v => diskCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) J.1 (u : D.SymProduct) (v : D.SymProduct) (D.IsCounted u v)) (n o') ∧
      Nonempty (T.homology J o' univ ≃+ CyclesModBoundaries
        (Finsupp.linearCombination ℤ fun u => ∑ᶠ v, Finsupp.single v (n o' u v))) :=
    fun o' ho => by
      obtain ⟨e, hd⟩ := nonempty_homology_univ_equiv_counts J o' ho.2
      refine ⟨⟨fun u v huv => ?_, ho.1, hd⟩, e⟩
      have : IsEmpty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (u : D.SymProduct) v) := ⟨fun φ => huv (linkedSet_eq φ)⟩
      exact finsum_of_isEmpty _
  obtain ⟨hl, ⟨e⟩⟩ := hlift or hor
  obtain ⟨hl₀, ⟨e₀⟩⟩ := hlift or₀ hor₀
  obtain ⟨g⟩ := hl.nonempty_homology_equiv hA ⟨_, hl₀, ⟨e₀.symm.trans a₀⟩⟩ fun x => by
    obtain ⟨⟨⟨a₁⟩, f, hf⟩, hor₁⟩ := hJ x (Finset.mem_univ x)
    obtain ⟨hl₁, ⟨e₁⟩⟩ := hlift (or₁ x) hor₁
    have hself : ∀ y : D.Generator, y ∈ c y := fun y =>
      ⟨(WhitneyPath.classEquiv y.2 y.2).symm (Path.Homotopic.Quotient.refl _)⟩
    exact ⟨_, hl₁, ⟨f, fun y z hy hz => hf y z (show y ∈ c x from hy ▸ hself y)
      (show z ∈ c x from hz ▸ hself z)⟩,
      ⟨e₁.symm.trans a₁⟩⟩
  exact ⟨e.trans g⟩

end FarFloer.Sutured

end
