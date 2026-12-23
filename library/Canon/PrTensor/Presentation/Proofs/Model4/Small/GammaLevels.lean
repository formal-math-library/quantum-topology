import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Levels

/-!
# All levels of a symmetric monoidal complete fold Segal space

If the value at `⟨1⟩` of a symmetric monoidal complete fold Segal space has small classes of
cells, then every level of every value is homotopically small, as the Segal maps compare the value
at `⟨m⟩` with a finite product.

## Main results

* `BraidedDualizability.BrTensModel.Small.IsHoSmall.pi`
* `BraidedDualizability.BrTensModel.Small.isHoSmall_gammaLevel`
-/

universe w v

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace BraidedDualizability.BrTensModel.Small

/-- A product of homotopically small Kan complexes over a small index type is homotopically
small. -/
theorem IsHoSmall.pi {ι : Type} {X : ι → SSet.{v}} [∀ i, SSet.KanComplex (X i)]
    (hX : ∀ i, IsHoSmall.{w} (X i)) : IsHoSmall.{w} (∏ᶜ X) := by
  have := kanComplex_pi X
  refine isHoSmall_iff.2 fun n b => ?_
  choose R hR _ hR' using fun i => isHoSmall_iff.1 (hX i) n (b ≫ Pi.π X i)
  refine exists_small_representatives (S := ∀ i, R i)
    (fun e s => ∀ i, RelHomotopic ∂Δ[n].ι ((s i).1 : Δ[n] ⟶ X i) (e ≫ Pi.π X i)) ?_ ?_
  · intro e he
    choose r hr hre using fun i => hR' i (e ≫ Pi.π X i) (by rw [reassoc_of% he])
    exact ⟨fun i => ⟨r i, hr i⟩, hre⟩
  · intro e e' _ _ s h h'
    choose H H₀ H₁ Hr using fun i => (h i).symm.trans (h' i)
    refine ⟨Pi.lift H, ?_, ?_, ?_⟩
    · refine Pi.hom_ext _ _ fun i => ?_
      simpa using H₀ i
    · refine Pi.hom_ext _ _ fun i => ?_
      simpa using H₁ i
    · refine Pi.hom_ext _ _ fun i => ?_
      simpa using Hr i

/-- If the underlying complete fold Segal space of a symmetric monoidal one has small classes of
cells, all levels of all values are homotopically small. -/
theorem isHoSmall_gammaLevel {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
    (hA : IsSymmetricMonoidalComplete A) (h : HasSmallClasses.{w} (A.obj (1 : ℕ)))
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) : IsHoSmall.{w} ((A.obj m).obj K) := by
  have kA : ∀ m, SSet.KanComplex ((A.obj m).obj K) := fun m => (hA.2 m).2.1 K.unop
  have := kA m
  have : SSet.KanComplex ((A.obj (1 : ℕ)).obj K) := kA _
  have := kanComplex_pi fun _ : Fin (show ℕ from m) => (A.obj (1 : ℕ)).obj K
  exact (isHoSmall_congr (hA.1.2 m K)).2
    (IsHoSmall.pi fun _ => isHoSmall_level (hA.2 _) h K)

end BraidedDualizability.BrTensModel.Small
