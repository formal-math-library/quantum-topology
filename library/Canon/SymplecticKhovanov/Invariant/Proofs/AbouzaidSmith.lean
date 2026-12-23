/-
Symplectic Khovanov cohomology and Khovanov homology agree in characteristic zero.
-/
import Canon.Lemmas.Supplements.SymplecticKhovanov.CochainCohomology
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Proofs.Reduction
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Assembly
import Canon.SymplecticKhovanov.Invariant.Statements

/-!
# The theorem of Abouzaid and Smith

* `SymplecticKhovanov.abouzaidSmith_khovanov_charZero_proved`.
-/

open scoped Manifold DirectSum ContDiff
open Set Metric EmbeddedKahler Braid Supplements
open HeegaardFloer (CoherentOrientation)

-- In the statement these instances are not found first.
attribute [local instance 0] CommCStarAlgebra.toNormedCommRing TopCat.of.chartedSpace

namespace SymplecticKhovanov

/-- **Abouzaid–Smith: symplectic Khovanov cohomology agrees with Khovanov homology in
characteristic zero.**

Route: as in the proof of Abouzaid and Smith, exact triangles resolve the crossings, the cohomology
of the resolutions is computed with its signs, and discs in a partial compactification are counted
to exclude higher terms.  What they cite or prove first, and the lemmas here:
* Seidel and Smith on the data, their absolute grading and invariance:
  `SeidelSmith.exists_invariantData`, `FurtherNotions.KahlerFloer.existsUnique_hasDegree` and, over
  every field, `SeidelSmith.nonempty_cohomologyOver_equiv`;
* the isomorphism of the symplectic and the combinatorial arc algebra:
  `SeidelSmith.ArcCalculus.Dots.exists_hasCircles`, a basis of labelled circles for each resolution
  on which the dots act as in Khovanov's complex;
* the exact triangle of a half twist, after Abouzaid, Ganatra and Seidel:
  `SymplecticKhovanov.exists_foldedWord` and
  `SymplecticKhovanov.IsResolution.exists_isStateComplex`;
* Seidel's criterion for formality and the discs that meet it: `SymplecticKhovanov.hasWeight` and
  `SymplecticKhovanov.IsWeight.nonempty_gradedCohomology_equiv`;
* Alexander's theorem on closed braids: `Knot.Link.exists_isotopic_braided`;
* diagrams of links and the invariance of Khovanov homology:
  `Diagram.PD.exists_isDiagramOfSphere_link`, `KhovanovB.nonempty_homologyEquiv_of_planarChain`.

Departures: there are no Fukaya categories, bimodules and adjoint functors.  One Lagrangian
submanifold resolves all crossings of the folded closure at once, and its Floer complex is filtered
by the states of the diagram.  In place of the formality of algebras and bimodules a weight
operator, which counts discs with one pole, removes the higher parts of the differential.  Hilbert
schemes of points are not needed. -/
theorem abouzaidSmith_khovanov_charZero_proved {c : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c) :
    (1 ≤ c → ∃ (n : ℕ) (β : BraidGroup n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
      1 ≤ n ∧ IsClosure β L ∧ K.IsotopicB L.toSphere) ∧
    (∃ (P : Diagram.PD) (oP : P.Orientation), P.IsDiagramOfSphere oP K) ∧
    ∀ (n : ℕ) (β : BraidGroup n)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
      1 ≤ n → IsClosure β L → K.IsotopicB L.toSphere →
      (∀ t : Fin (2 * n) → ℝ, StrictMono t → ∑ k, t k = 0 →
        ∃ D : InvariantData n β, D.points = t) ∧
      (∀ D : InvariantData n β,
        HigherBord.IsSubmanifold (4 * n) (fibre n fun k => (D.points k : ℂ)) ∧
        IsCompactExactLagrangian (fibre n fun k => (D.points k : ℂ)) D.lagrangian ∧
        IsSpherePower n D.lagrangian ∧
        (∀ x, ∃! k, D.floer.HasDegree x k) ∧
        ∃ Φ, IsMonodromy (fun s => fibre n (D.loop s)) Φ ∧
          AreHamiltonianIsotopic (fibre n fun k => (D.points k : ℂ))
            ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian)
            (Φ '' D.lagrangian)) ∧
      ∀ (F : Type) [Field F],
        (∀ D : InvariantData n β, (∃ V, D.IsCohomologyOver F V) ∧
          ∀ o : CoherentOrientation ({(D.floer.J ·)} : Set _) (D.floer.ι ⁻¹' D.lagrangian)
              (D.floer.ι ⁻¹' (D.floer.flow 1 ''
                ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian))),
            D.floer.differentialOver F o ∘ₗ D.floer.differentialOver F o = 0) ∧
        (∀ (n' : ℕ) (β' : BraidGroup n')
          (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
          1 ≤ n' → IsClosure β' L' → K.IsotopicB L'.toSphere →
          ∀ (D : InvariantData n β) (D' : InvariantData n' β') (V V' : ℤ → ModuleCat F),
            D.IsCohomologyOver F V → D'.IsCohomologyOver F V' →
              ∀ k, Nonempty (V k ≃ₗ[F] V' k)) ∧
        (CharZero F → ∀ (P : Diagram.PD) (oP : P.Orientation), P.IsDiagramOfSphere oP K →
          ∀ (D : InvariantData n β) (V : ℤ → ModuleCat F), D.IsCohomologyOver F V → ∀ k,
            Nonempty (V k ≃ₗ[F] ⨁ i : ℤ, KhovanovB.homology F P oP i (i - k))) := by
  obtain ⟨hclosure, hdiagram, hdata⟩ := abouzaidSmith_of_words (fun F _ _ n β hn => by
    obtain ⟨w, rfl⟩ : ∃ w : List (Fin (n - 1) × Bool), BraidGroup.mk n (FreeGroup.mk w) = β := by
      obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective β
      exact ⟨x.toWord, by rw [FreeGroup.mk_toWord]; exact hx⟩
    exact ⟨n, w, hn, MarkovEquiv.refl _, exists_cohomologyOver_equiv_homology hn w⟩) K
  refine ⟨hclosure, hdiagram, fun n β L hn hL hKL => ?_⟩
  obtain ⟨hexists, hfibre, hfield⟩ := hdata n β L hn hL hKL
  refine ⟨hexists, hfibre, fun F _ => ?_⟩
  obtain ⟨hcoh, hinv, hkh⟩ := hfield F
  refine ⟨fun D => ?_, fun n' β' L' hn' hL' hKL' D D' V V' hV hV' k => ?_,
    fun h P oP hP D V hV k => ?_⟩
  · obtain ⟨⟨o⟩, hd⟩ := hcoh D
    exact ⟨⟨fun k => .of F (D.cohomologyOver F o k),
      (isCohomologyOver_iff D o).2 fun k => ⟨.refl F _⟩⟩, hd⟩
  · obtain ⟨o⟩ := (hcoh D).1
    have ⟨o', _⟩ := hV'
    obtain ⟨e⟩ := (isCohomologyOver_iff D o).1 hV k
    obtain ⟨e'⟩ := (isCohomologyOver_iff D' o').1 hV' k
    obtain ⟨f⟩ := hinv n' β' L' hn' hL' hKL' D D' o o' k
    exact ⟨e.symm.trans (f.trans e')⟩
  · obtain ⟨o⟩ := (hcoh D).1
    obtain ⟨e⟩ := (isCohomologyOver_iff D o).1 hV k
    obtain ⟨f⟩ := hkh h P oP hP D o k
    exact ⟨e.symm.trans f⟩

end SymplecticKhovanov
