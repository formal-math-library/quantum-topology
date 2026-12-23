/-
The link-splitting spectral sequence of Batson and Seed over a commutative ring: proof.
-/
import Canon.StandardForms.BatsonSeed.Statements
import Canon.Lemmas.Khovanov.BatsonSeedSplitting
import Canon.Lemmas.StandardForms.BatsonSeed.Degeneration
import Canon.Lemmas.StandardForms.BatsonSeed.Pages
import Canon.Lemmas.StandardForms.BatsonSeed.WeightClasses

/-!
# The link-splitting spectral sequence over a commutative ring, proved

The deformed complex is filtered with the Khovanov complex as graded pieces, and for weights with
invertible differences crossings between components of different weights can be changed until the
classes of equal weight are split.
-/

open scoped Manifold DirectSum
open Metric

namespace StandardForms.BatsonSeed

open Diagram FilteredComplex KhovanovB

universe u

/-- **The Batson–Seed link-splitting spectral sequence, standard form**, proved.

Route: the square of the deformed differential is zero
(`KhovanovB.batsonSeedDifferential_comp_self`); the graded pieces and the first page are Khovanov's
(`StandardForms.BatsonSeed.exists_gradedPiece_equiv`,
`StandardForms.BatsonSeed.exists_pageOne_equiv`); invariance of the complex under Reidemeister
moves and changes of signs (`KhovanovB.filteredHomotopyEquiv_batsonSeed`) and of Khovanov homology
(`KhovanovB.nonempty_homologyEquiv_of_planarChain`); a change of a crossing between components
with invertible difference of weights is an isomorphism of complexes
(`StandardForms.BatsonSeed.exists_signs_homotopyEquiv_crossingChange`).  the finite filtration converges
(`StandardForms.BatsonSeed.converges_batsonSeedDifferential`).  Departures from the
published proof: the changes are chosen by layering the classes of equal weight
(`StandardForms.BatsonSeed.exists_change_inverted`); the independence of the homology of the
choice of split union is got from the uniqueness of split unions up to isotopy
(`StandardForms.BatsonSeed.isotopicB_of_classBalls`). -/
theorem batsonSeed_spectralSequence_standard_proved {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (R : Type u) [CommRing R]
    (w : Fin n → R) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e) ∧
      (∀ (D₁ : PD) (o₁ : D₁.Orientation) (D₂ : PD) (o₂ : D₂.Orientation),
        D₁.IsDiagramOfSphere o₁ K → D₂.IsDiagramOfSphere o₂ K →
          ∀ i j, Nonempty (homology R D₁ o₁ i j ≃ₗ[R] homology R D₂ o₂ i j)) ∧
      ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e →
        (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
        ∀ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s →
          Module.Finite R (EnhancedState D → R) ∧
          (let d := batsonSeedDifferential R D s (fun a => w (e a))
           let G := fun p => batsonSeedFiltration R D o (-p)
           let nPos : ℤ := (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card
           let nNeg : ℤ := (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card
           ∃ hd : d ∘ₗ d = 0,
            (∀ p, G (p + 1) ≤ G p) ∧ (∀ p, G p ≤ (G p).comap d) ∧
            (∃ p₀ p₁ : ℤ, (∀ p ≤ p₀, G p = ⊤) ∧ ∀ p ≥ p₁, G p = ⊥) ∧
            (∀ p : ℤ, quantumGrading R D o ((n : ℤ) - 2 * p) ≤ G p ∧
              ∃ φ : (↥(G p) ⧸ (G (p + 1)).submoduleOf (G p)) ≃ₗ[R]
                ↥(quantumGrading R D o ((n : ℤ) - 2 * p)),
              (∀ (x : ↥(G p)) (y : ↥(quantumGrading R D o ((n : ℤ) - 2 * p))),
                (x : EnhancedState D → R) = y → φ (Submodule.Quotient.mk x) = y) ∧
              ∀ x y : ↥(G p), (y : EnhancedState D → R) = d x →
                (φ (Submodule.Quotient.mk y) : EnhancedState D → R) =
                  differential R D (φ (Submodule.Quotient.mk x) : EnhancedState D → R)) ∧
            (∀ p : ℤ, ∃ φ : page d d G G G 1 p ≃ₗ[R]
                ⨁ i : ℤ, homology R D o i ((n : ℤ) - 2 * p),
              ∀ (i : ℤ) (y : ↥(LinearMap.ker (differential R D) ⊓
                  bracketPiece R D (i + nNeg) ((n : ℤ) - 2 * p - nPos + 2 * nNeg))),
                ∃ (hy : (y : EnhancedState D → R) ∈ G p) (hdy : d y ∈ G (p + 1)),
                  φ (pageClass d d G G G 1 p y hy hdy) =
                    DirectSum.lof R ℤ (fun i => homology R D o i ((n : ℤ) - 2 * p)) i
                      (Submodule.Quotient.mk y)) ∧
            Nonempty ((⨁ p : ℤ, page d d G G G 1 p) ≃ₗ[R]
              ⨁ ij : ℤ × ℤ, homology R D o ij.1 ij.2) ∧
            (∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ p : ℤ,
              pageDifferential d d d G G G G hd hd r p = 0 ∧
                Nonempty (page d d G G G r p ≃ₗ[R] pageInfty d d G G G p)) ∧
            Converges d d G G G ∧
            ((∀ a b : Fin n, w a ≠ w b → IsUnit (w a - w b)) →
              (∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                  (o' : D'.Orientation),
                IsSplitUnionOfSublinks K w K' ∧ D'.IsDiagramOfSphere o' K') ∧
              ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                  (o' : D'.Orientation),
                IsSplitUnionOfSublinks K w K' → D'.IsDiagramOfSphere o' K' →
                Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
                  ≃ₗ[R] ⨁ ij : ℤ × ℤ, homology R D' o' ij.1 ij.2))) := by
  refine ⟨PD.exists_isNumberedDiagramOfSphere K,
    fun D₁ o₁ D₂ o₂ h₁ h₂ i j => nonempty_homologyEquiv_of_planarChain R
      (h₁.planarChain h₂ (Knot.Link.Equivalent.refl K)) i j,
    fun D o e hD => ⟨hD.isDiagramOfSphere.isPlanar.exists_signs, fun s hs => ⟨inferInstance, ?_⟩⟩⟩
  intro d G nPos nNeg
  have hplanar := hD.isDiagramOfSphere.isPlanar
  have hd : d ∘ₗ d = 0 := batsonSeedDifferential_comp_self s _ hplanar hs
  have hdec : ∀ p, G (p + 1) ≤ G p := fun p =>
    batsonSeedFiltration_antitone o (le_add_of_nonneg_right zero_le_one)
  have hle : ∀ p, G p ≤ (G p).comap d :=
    batsonSeedDifferential_mem_batsonSeedFiltration o s _ hplanar
  have hG : ∀ p f, f ∈ G p ↔
      ∀ x, f x ≠ 0 → x.quantumDegree o - (Fintype.card D.Component : ℤ) ≤ -2 * p :=
    fun _ _ => mem_batsonSeedFiltration_iff o
  have hd₁ : ∀ q, ∀ f ∈ G q, batsonSeedPerturbation R D s (fun a => w (e a)) f ∈ G (q + 1) :=
    fun q f hf => batsonSeedPerturbation_mem_batsonSeedFiltration o s _ hplanar q hf
  have hj : ∀ p : ℤ, (n : ℤ) - 2 * p = (Fintype.card D.Component : ℤ) - 2 * p := fun p => by
    rw [hD.isDiagramOfSphere.card_component]
  refine ⟨hd, hdec, hle, exists_batsonSeedFiltration_bounds o,
    fun p => ⟨quantumGrading_le_step hG (hj p),
      exists_gradedPiece_equiv hplanar hG (hj p) hd₁⟩,
    fun p => ?_,
    nonempty_directSum_page_one_equiv_homology hplanar o hG hd₁,
    exists_degeneration_page hplanar hs _ hd, converges_batsonSeedDifferential hplanar hs _,
    fun hw => ⟨exists_splitUnionOfSublinks K w, fun K' D' o' hK' hD' =>
      nonempty_homology_equiv_splitUnionOfSublinks hw hD hs hK' hD'⟩⟩
  obtain ⟨φ, hφ⟩ := exists_pageOne_equiv hplanar hG (hj p) hd₁
  refine ⟨φ, fun i y => ?_⟩
  obtain ⟨hy, hdy⟩ := shiftedPiece_inf_ker_le_cycles hG (hj p) hd₁ i y.2
  exact ⟨hy, hdy, hφ i ⟨_, hy, hdy⟩ y rfl⟩

end StandardForms.BatsonSeed
