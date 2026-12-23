/-
The mapping class group in lambda lengths.
-/
import Canon.Surface.ExtendedMappingClassGroup
import Canon.Surface.Punctured
import Canon.Teichmuller.Decorated
import Canon.Teichmuller.IdealArc
import Canon.Teichmuller.LambdaLength
import Canon.Teichmuller.PositiveDiffeomorphism
import Canon.Teichmuller.PtolemyComposite

/-!
# Mapping classes in lambda lengths

Lambda lengths are equivariant for the mapping classes, and composites of Ptolemy moves express
the action of the mapping classes in the coordinates of one triangulation.

## Main statements

* `Teichmuller.DecoratedSpace.lambdaLength_mappingClass`: the equivariance and the action.
-/

open Topology

namespace Teichmuller.DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **Equivariance of lambda lengths for mapping classes.**  Write `λ_h c` for the lambda length of `c` at `h`.

* `λ` of an arc depends only on its isotopy class, the action on decorated space only on the
  mapping class of the homeomorphism, and `λ_{m h} (m c) = λ_h c`; equivalently the coordinates of
  `m h` on `m τ` are those of `h` on `τ`.
* Any two ideal triangulations are joined by flips, and the composite `Θ σ τ` of the Ptolemy maps
  along flips from `σ` to `τ` does not depend on the flips: `(τ, y)` is the
  image of `(σ, x)` under some composite exactly when `y = Θ σ τ x`.
* With `ρ τ m f = Θ (m τ) τ (f ∘ m⁻¹)` the coordinates on `τ` of `m h` are `ρ τ m` of those of
  `h`; `ρ τ` is a multiplicative map on the mapping class group, each `ρ τ m` is a real-analytic
  diffeomorphism of `ℝ_{>0}^τ` (`Teichmuller.IsPositiveAnalyticDiffeomorphism`, so `τ` is finite),
  and `ρ` commutes with the maps `Θ`.

Catalogue: qt-thm-w-mapping-class-group-equivariance-of-penner-s-lam
Convention: stated on the extended mapping class group `Homeomorph.MappingClassGroup`, of all homeomorphisms up to isotopy; the source's group of orientation-preserving classes is a subgroup of it.
First proved or stated (we believe): Penner (1987), The decorated Teichmüller space of punctured surfaces. -/
theorem lambdaLength_mappingClass (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) :
    let Pos := {r : ℝ // 0 < r}
    let M := Homeomorph.MappingClassGroup S
    let lam : DecoratedSpace ι → Set S → ℝ := lambdaLength
    (∀ (h : DecoratedSpace ι) (A B : Set S), IsIdealArc ι A →
        IsotopyClass.mk A = IsotopyClass.mk B → lam h A = lam h B) ∧
    (∀ m m' : S ≃ₜ S, Homeomorph.MappingClassGroup.mk m = Homeomorph.MappingClassGroup.mk m' →
        map (ι := ι) m = map m') ∧
    (∀ (m : S ≃ₜ S) (h : DecoratedSpace ι) (A : Set S), IsIdealArc ι A →
        lam (map m h) (m '' A) = lam h A) ∧
    ∃ (Θ : ∀ σ τ : Set (IsotopyClass S), (σ → Pos) → τ → Pos)
      (ρ : ∀ τ : Set (IsotopyClass S), M → (τ → Pos) → τ → Pos),
      (∀ σ τ, IsotopyClass.IsIdealTriangulation σ → IsotopyClass.IsIdealTriangulation τ →
        ∀ (x : σ → Pos) (y : τ → Pos),
          IsotopyClass.IsPtolemyComposite ⟨σ, x⟩ ⟨τ, y⟩ ↔ y = Θ σ τ x) ∧
      ∀ τ, IsotopyClass.IsIdealTriangulation τ →
        (∀ (m : S ≃ₜ S) (f : τ → Pos), ∃ f' : ↥(IsotopyClass.map m '' τ) → Pos,
          (∀ (c : τ) (hc : IsotopyClass.map m c ∈ IsotopyClass.map m '' τ), f' ⟨_, hc⟩ = f c) ∧
            ρ τ (Homeomorph.MappingClassGroup.mk m) f = Θ (IsotopyClass.map m '' τ) τ f') ∧
        (∀ (m : S ≃ₜ S) (h : DecoratedSpace ι) (f f' : τ → Pos),
          (∀ A (hA : IsotopyClass.mk A ∈ τ), IsIdealArc ι A →
            (f ⟨_, hA⟩ : ℝ) = lam h A ∧ (f' ⟨_, hA⟩ : ℝ) = lam (map m h) A) →
            f' = ρ τ (Homeomorph.MappingClassGroup.mk m) f) ∧
        (∀ f, ρ τ 1 f = f) ∧
        (∀ (a b : M) f, ρ τ (a * b) f = ρ τ a (ρ τ b f)) ∧
        (∀ a : M, IsPositiveAnalyticDiffeomorphism (ρ τ a)) ∧
        ∀ σ, IsotopyClass.IsIdealTriangulation σ → ∀ (a : M) (f : τ → Pos),
          ρ σ a (Θ τ σ f) = Θ τ σ (ρ τ a f) :=
  sorry

end Teichmuller.DecoratedSpace
