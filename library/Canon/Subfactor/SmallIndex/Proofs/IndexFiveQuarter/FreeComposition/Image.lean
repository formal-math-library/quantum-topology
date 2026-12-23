/-
The image of the Fuss–Catalan planar algebra in the planar algebra of a tower, as a subfactor
planar algebra of its own.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.FreeComposition.Restrict
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition.Universality
import Canon.Lemmas.JonesPlanar.TowerFacts

/-!
# The image of the Fuss–Catalan planar algebra

A morphism `Ψ` of the Fuss–Catalan planar algebra into the planar algebra of a Jones tower that
respects adjoints has as image a planar subalgebra, hence a subfactor planar algebra of the same
loop parameter, onto which `Ψ` maps and in which boxes present their labels.

## Main results

* `FarTopology.Subfactor.FreeComposition.exists_image_presentation`
-/

open PlanarAlgebraB TemperleyLiebB

namespace FarTopology.Subfactor.FreeComposition

open _root_.Subfactor

universe u w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {a b : ℝ} {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
  {tr : B →ₗ[ℂ] ℂ}
  {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl}
  {Ψ : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T 0) (T k)}

/-- The image of the Fuss–Catalan planar algebra in the planar algebra of a tower is a subfactor
planar algebra `Φ'` with loop parameter `a b` on star-subalgebras `S k`, onto which `Ψ` maps
compatibly with all tangles. -/
theorem exists_image_presentation (hΦ : IsTowerPlanarAlgebra N M (a * b) T e tr Φ)
    (hM : FussCatalan.IsPlanarMorphism ![(b : ℂ), (a : ℂ)] Φ Ψ)
    (hstar : ∀ k x, Ψ k (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] k x) = star (Ψ k x)) :
    ∃ (S : ∀ k, StarSubalgebra ℂ (relativeCommutant (T 0) (T k)))
      (ι : ∀ k, S k →ₐ[ℂ] S (k + 1))
      (Φ' : Presentation ℂ (fun k => S k) (fun k => S k) ι)
      (g : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] S k),
      Φ'.IsSubfactorPlanarAlgebra ∧ (∀ s, Φ'.loopParameter s = ((a * b : ℝ) : ℂ)) ∧
      (∀ k x, (g k x : relativeCommutant (T 0) (T k)) = Ψ k x) ∧
      (∀ k, Function.Surjective (g k)) ∧
      (∀ k x, Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x) ∧
      ∀ k (W : TangleB (fun j => FussCatalan ℂ ![(b : ℂ), (a : ℂ)] j) false k k),
        g k (FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] W) =
          Φ'.toFun k (MonoidAlgebra.of ℂ _ (TangleB.relabel (fun j => g j) W)) := by
  have hbox : ∀ k x, Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x :=
    fun k x => (hΦ.2.2.1 k x).1
  have htangle : ∀ {k : ℕ} (W : TangleB (fun j => FussCatalan ℂ ![(b : ℂ), (a : ℂ)] j) false k k),
      Ψ k (FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] W) =
        Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.relabel (fun j => Ψ j) W)) := by
    intro k W
    obtain ⟨w, hw, rfl⟩ := W.exists_ofWord
    rw [FussCatalan.tangleMap_ofWord]
    exact hM.2 k w hw
  have hone : ∀ k, Ψ k 1 = 1 := fun k => by
    have := htangle (1 : TangleB (fun j => FussCatalan ℂ ![(b : ℂ), (a : ℂ)] j) false k k)
    rwa [FussCatalan.tangleMap_one, TangleB.relabel_one, Φ.toFun_of_one] at this
  have hmul : ∀ k x y, Ψ k (x * y) = Ψ k x * Ψ k y := fun k x y => by
    have := htangle (TangleB.box x * TangleB.box y)
    rwa [FussCatalan.tangleMap_mul, FussCatalan.tangleMap_box, FussCatalan.tangleMap_box,
      TangleB.relabel_mul, TangleB.relabel_box, TangleB.relabel_box, Φ.toFun_of_mul, hbox,
      hbox] at this
  let S : ∀ k, StarSubalgebra ℂ (relativeCommutant (T 0) (T k)) := fun k =>
    { carrier := Set.range (Ψ k)
      mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, hmul k x y⟩
      one_mem' := ⟨1, hone k⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
      zero_mem' := ⟨0, map_zero _⟩
      algebraMap_mem' := fun r => ⟨r • 1, by
        rw [map_smul, hone, Algebra.algebraMap_eq_smul_one]⟩
      star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨_, hstar k x⟩ }
  let g : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] S k := fun k =>
    LinearMap.codRestrict (S k).toSubalgebra.toSubmodule (Ψ k) fun x => ⟨x, rfl⟩
  have hclosed : ∀ k W, tangleValue Φ S k W ∈ S k := by
    intro k W
    refine ⟨FussCatalan.tangleMap _ (TangleB.relabel (fun j y => (y.2 : ∃ x, Ψ j x = y.1).choose) W),
      ?_⟩
    rw [htangle, TangleB.relabel_relabel, tangleValue]
    exact congrArg (fun f => Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.relabel f W)))
      (funext fun j => funext fun y => (y.2 : ∃ x, Ψ j x = y.1).choose_spec)
  obtain ⟨ι, Φ', -, hres⟩ := exists_restrict Φ hbox S hclosed
  have hsurj : ∀ k, Function.Surjective (g k) := fun k y => by
    obtain ⟨x, hx⟩ := (y.2 : ∃ x, Ψ k x = y.1)
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨S, ι, Φ', g, hres.isSubfactorPlanarAlgebra hΦ.2.1, fun s => ?_, fun k x => rfl, hsurj,
    fun k x => Subtype.ext ?_, fun k W => Subtype.ext ?_⟩
  · rw [hres.loopParameter_eq hΦ.2.1, hΦ.loopParameter_eq hΦ.1.1]
  · rw [hres, tangleValue, TangleB.relabel_box, hbox]
  · rw [hres, tangleValue, TangleB.relabel_relabel]
    exact htangle W

end FarTopology.Subfactor.FreeComposition
