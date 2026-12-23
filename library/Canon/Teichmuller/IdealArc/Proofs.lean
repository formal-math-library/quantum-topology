/-
Mapping classes in lambda lengths: proof.
-/
import Canon.Lemmas.Surface.MappingClassIsotopy
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.MappingClassAction
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation
import Canon.Teichmuller.IdealArc.Statements

/-!
# Mapping classes in lambda lengths: proof

* `Teichmuller.DecoratedSpace.lambdaLength_mappingClass_proved`.
-/

open Topology

namespace Teichmuller.DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **Equivariance of lambda lengths for mapping classes.**

Route: a homeomorphism permutes the punctures (`Teichmuller.exists_tendsto_puncture`) and carries
signed lengths along (`Teichmuller.DecoratedSpace.signedLength_map_image`), isotopic ones acting
equally.  Penner's coordinates (`Teichmuller.exists_homeomorph_lambdaLength`) and the Ptolemy
relation (`Teichmuller.DecoratedSpace.ptolemy_of_isDiagonalExchange`) make every chain of flips
compute the coordinates of one point
(`Teichmuller.DecoratedSpace.reflTransGen_isPtolemyMove_iff`); such a chain joins any two
triangulations by Whitehead's theorem (`FareySet.IdealTriangulation.exists_reflTransGen_isFlip`).
So `Θ` is the change of coordinates and `ρ` the action read in coordinates; both are rational along
a chain of flips, hence analytic (`Teichmuller.DecoratedSpace.exists_analytic_change`).  On a
mapping class the map is that of any representative (`Homeomorph.MappingClassGroup.mk_eq_mk_iff`).
Departure: Whitehead's theorem is proved by combing one triangulation towards the other, without
the cells of the decorated Teichmüller space.  The hypotheses `n ≥ 1` and `2g - 2 + n > 0` follow
from having a triangulation and are not used. -/
theorem lambdaLength_mappingClass_proved (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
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
          ρ σ a (Θ τ σ f) = Θ τ σ (ρ τ a f) := by
  intro Pos M lam
  refine ⟨fun h A B _ hAB => ?_, fun m m' hm =>
    map_eq_of_isotopicB hS (Homeomorph.MappingClassGroup.mk_eq_mk_iff.1 hm), fun m h A _ => ?_, ?_⟩
  · simp only [lam, lambdaLength, signedLength_eq_of_mk_eq hS h hAB]
  · simp only [lam, lambdaLength, signedLength_map_image hS]
  · have hcoord : HasLambdaCoordinates ι := fun F E T => by
      obtain ⟨hfin, -, -, Φ, hΦ⟩ := Teichmuller.exists_homeomorph_lambdaLength hS T
      refine ⟨hfin, ?_⟩
      convert Φ.bijective using 1
      exact funext fun h => funext fun e => Subtype.ext (hΦ h e).symm
    have hptol : HasPtolemyRelation ι := by
      intro F E _ T T' f₁ f₂ k₁ k₂ hne hex h
      exact ptolemy_of_isDiagonalExchange hS T T' hne hex h
    obtain ⟨Θ, ρ, hΘ, hρ⟩ := exists_changeMap_mappingClassMap hS hcoord hptol
    -- the maps on mapping classes: those of a homeomorphism in the class
    choose rep hrep using Homeomorph.MappingClassGroup.mk_surjective (X := S)
    refine ⟨Θ, fun τ a => ρ τ (rep a), hΘ, fun τ hτ => ?_⟩
    have hmk : ∀ σ, IsotopyClass.IsIdealTriangulation σ → ∀ m : S ≃ₜ S,
        ρ σ (rep (Homeomorph.MappingClassGroup.mk m)) = ρ σ m := fun σ hσ m =>
      (hρ σ hσ).2.2.1 _ _ (Homeomorph.MappingClassGroup.mk_eq_mk_iff.1 (hrep _))
    obtain ⟨h1, h2, -, h4, h5, -, ⟨i, hG⟩, h8⟩ := hρ τ hτ
    refine ⟨fun m f => by simpa [hmk τ hτ m] using h1 m f,
      fun m h f f' hf => (h2 m h f f' hf).trans (congrFun (hmk τ hτ m) f).symm,
      fun f => (congrFun (hmk τ hτ (Homeomorph.refl S)) f).trans (h4 f), fun a b f => ?_,
      fun a => ⟨i, i, ρ τ (rep a).symm,
        fun f => (h5 (rep a).symm (rep a) f).symm.trans (by rw [Homeomorph.self_trans_symm, h4]),
        fun f => (h5 (rep a) (rep a).symm f).symm.trans (by rw [Homeomorph.symm_trans_self, h4]),
        hG (rep a), hG (rep a).symm⟩, fun σ hσ a f => h8 σ hσ (rep a) f⟩
    show ρ τ (rep (a * b)) f = ρ τ (rep a) (ρ τ (rep b) f)
    rw [← h5, ← hmk τ hτ ((rep b).trans (rep a)), Homeomorph.MappingClassGroup.mk_mul, hrep, hrep]

end Teichmuller.DecoratedSpace
