/-
The detection theorems of sutured Floer homology from their inputs.
-/
import Canon.Bridge.Proofs.Sutured.AdmissibleDiagramExistence
import Canon.Bridge.Proofs.Sutured.NonemptySurface
import Canon.Lemmas.FloerApplications.Sutured.PathIndependence
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands
import Canon.Lemmas.Sutured.GenericPaths
import Canon.Lemmas.Sutured.Orientations.Nonempty

/-!
# Detection of tautness and of products from the inputs

Sutured Floer homology exists once the group of a coherent system does not depend on the generic
path.  It detects tautness once taut gives non-zero homology modulo two, with differential of
square zero and signed counts congruent to the counts modulo two, and not taut gives zero.  The
empty manifold is taut and a product and has the integers.

## Main results

* `FarFloer.Sutured.exists_isSFH`: existence.
* `FarFloer.Sutured.taut_detection_of_inputs`: tautness.
* `FarFloer.Sutured.product_detection_of_inputs`: products.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A balanced diagram with empty surface has homology the integers. -/
theorem nonempty_free_generator_equiv_int (D : BalancedDiagram γ) [IsEmpty D.Surface] :
    Nonempty ((D.Generator →₀ ℤ) ≃+ ℤ) := by
  have hD : D.size = 0 := by
    by_contra h
    exact IsEmpty.false (D.lower ⟨0, Nat.pos_of_ne_zero h⟩ 1)
  obtain ⟨hu⟩ := D.nonempty_unique_generator_of_size_eq_zero hD
  exact ⟨(Finsupp.uniqueLinearEquiv ℤ ℤ (default : D.Generator)).toAddEquiv⟩

/-- The empty sutured manifold is taut and a product. -/
theorem isTaut_and_isProduct_of_isEmpty [IsEmpty M] (γ : SuturedManifold o)
    (hM : Manifold3.IsIrreducible M) : γ.IsTaut ∧ γ.IsProduct := by
  refine ⟨⟨hM, fun x => isEmptyElim x,
      fun d _ _ => isEmptyElim (d ⟨0, Metric.mem_closedBall_self zero_le_one⟩), 0,
      ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0,
        Subsingleton.elim _ _, fun j => j.elim0, by simp⟩, fun _ _ _ _ => Nat.zero_le _⟩,
    Subsingleton.elim _ _, fun x => isEmptyElim x, Homeomorph.empty,
    fun x => isEmptyElim x.1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- **Sutured Floer homology exists** when each system has one group for generic paths. -/
theorem exists_isSFH (hγ : γ.IsBalanced) (hpath : HasPathIndependence γ) :
    ∃ (A : Type) (_ : AddCommGroup A), γ.IsSFH A := by
  obtain ⟨D, hD, -⟩ := hγ.exists_admissibleDiagram
  rcases isEmpty_or_nonempty D.Surface with hS | hS
  · exact ⟨_, inferInstance, D, hD, Or.inl ⟨hS, ⟨AddEquiv.refl (D.Generator →₀ ℤ)⟩⟩⟩
  · obtain ⟨T⟩ := D.nonempty_surfaceFloerData
    obtain ⟨or⟩ := T.nonempty_orientations
    obtain ⟨A, hA, h⟩ := hpath D hD T or
    exact ⟨A, hA, D, hD, Or.inr ⟨hS, T, or, h⟩⟩

/-- A property of the group holds for every sutured Floer homology of a non-empty manifold when
it holds for the homology of each diagram and system at some path among those of any generic
set. -/
theorem forall_isSFH_of_generic (hγ : γ.IsBalanced) [Nonempty M]
    {Q : ∀ (A : Type) [AddCommGroup A], Prop}
    (hQ : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        T.HoldsForGenericPath fun J =>
          ∀ (A : Type) [AddCommGroup A], (T.homology J or univ ≃+ A) → Q A)
    (A : Type) [AddCommGroup A] (hA : γ.IsSFH A) : Q A := by
  obtain ⟨D, hD, ⟨hS, -⟩ | ⟨_, T, or, hA⟩⟩ := hA
  · exact ((D.nonempty_surface hγ).elim fun p => hS.false p).elim
  · obtain ⟨J, ⟨e⟩, h⟩ := hA.exists_and (hQ D hD T or)
    exact h A e

/-- **Detection of tautness from the inputs**: independence of the path; for taut manifolds
homology modulo two that is not zero together with a differential of square zero that reduces to
the one modulo two; for the others zero homology. -/
theorem taut_detection_of_inputs (hγ : γ.IsBalanced) (hM : Manifold3.IsIrreducible M)
    (hpath : HasPathIndependence γ)
    (hred : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        γ.IsTaut → T.HoldsForGenericPath fun J =>
          (∀ x y : D.Generator, (or.signedCount J.1 x y (D.IsCounted x y) : ZMod 2) =
            diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
              (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)) ∧
          (∀ v, or.signedDifferential J.1 D.IsCounted univ
            (or.signedDifferential J.1 D.IsCounted univ v) = 0) ∧
          Nontrivial (D.homologyModTwo T J))
    (hzero : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        ¬ γ.IsTaut → T.HoldsForGenericPath fun J => Subsingleton (T.homology J or univ)) :
    (∃ (A : Type) (_ : AddCommGroup A), γ.IsSFH A) ∧
      ∀ (A : Type) [AddCommGroup A], γ.IsSFH A → (γ.IsTaut ↔ Nontrivial A) := by
  refine ⟨exists_isSFH hγ hpath, fun A _ hA => ?_⟩
  rcases isEmpty_or_nonempty M with hMe | hMne
  · refine iff_of_true (isTaut_and_isProduct_of_isEmpty γ hM).1 ?_
    obtain ⟨D, -, ⟨hS, ⟨e⟩⟩ | ⟨⟨p⟩, -⟩⟩ := hA
    · obtain ⟨f⟩ := nonempty_free_generator_equiv_int D
      exact (e.symm.trans f).toEquiv.nontrivial
    · exact isEmptyElim (D.inclusion p)
  refine ⟨fun ht => forall_isSFH_of_generic hγ (Q := fun A _ => Nontrivial A)
      (fun D _ hD T or => (hred D hD T or ht).mono fun J hJ B _ e => ?_) A hA,
    fun hA' => by_contra fun ht => not_nontrivial_iff_subsingleton.2
      (forall_isSFH_of_generic hγ (Q := fun A _ => Subsingleton A)
        (fun D _ hD T or => (hzero D hD T or ht).mono fun J hJ B _ e =>
          e.toEquiv.subsingleton_congr.1 hJ) A hA) hA'⟩
  have := nontrivial_homology_of_modTwo J or hJ.1 hJ.2.1 hJ.2.2
  exact e.symm.toEquiv.nontrivial

/-- **Detection of products from the inputs**: a product has homology the integers on every
diagram, and for the others no diagram has. -/
theorem product_detection_of_inputs (hγ : γ.IsBalanced) (hM : Manifold3.IsIrreducible M)
    (hpath : HasPathIndependence γ)
    (hint : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        γ.IsProduct → T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ ℤ))
    (hprod : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ ℤ) → γ.IsProduct) :
    (∃ (A : Type) (_ : AddCommGroup A), γ.IsSFH A) ∧
      ∀ (A : Type) [AddCommGroup A], γ.IsSFH A → (Nonempty (A ≃+ ℤ) ↔ γ.IsProduct) := by
  refine ⟨exists_isSFH hγ hpath, fun A _ hA => ?_⟩
  rcases isEmpty_or_nonempty M with hMe | hMne
  · refine iff_of_true ?_ (isTaut_and_isProduct_of_isEmpty γ hM).2
    obtain ⟨D, -, ⟨hS, ⟨e⟩⟩ | ⟨⟨p⟩, -⟩⟩ := hA
    · exact (nonempty_free_generator_equiv_int D).map fun f => e.symm.trans f
    · exact isEmptyElim (D.inclusion p)
  exact ⟨forall_isSFH_of_generic hγ (Q := fun A _ => Nonempty (A ≃+ ℤ) → γ.IsProduct)
      (fun D _ hD T or => (hprod D hD T or).mono fun J hJ B _ e ⟨f⟩ => hJ ⟨e.trans f⟩) A hA,
    forall_isSFH_of_generic hγ (Q := fun A _ => γ.IsProduct → Nonempty (A ≃+ ℤ))
      (fun D _ hD T or => by
        by_cases hp : γ.IsProduct
        · exact (hint D hD T or hp).mono fun J ⟨f⟩ B _ e _ => ⟨e.symm.trans f⟩
        · exact SurfaceFloerData.holdsForGenericPath_of_forall fun J B _ _ h => absurd h hp)
      A hA⟩

end FarFloer.Sutured
