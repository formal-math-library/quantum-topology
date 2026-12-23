import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Model
import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Transport

/-!
# Pants systems of surfaces of finite type

A surface of genus `g` with `p` punctures of negative Euler characteristic carries `g` pairs of
loops meeting once and `2g + p - 3` further loops with partners meeting them twice, the loops
disjoint and each partner missing the other loops, such that the loops and the first partners
bound no disc and the two smoothings of each twice meeting pair are essential and differ.

## Main results

* `Canon.IsPuncturedClosedSurface.exists_pantsSystem`
-/

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

open StandardSurface HandlebodyProfile

/-- **A pants system with partners.** -/
theorem IsPuncturedClosedSurface.exists_pantsSystem {g p : ℕ} {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (hF : IsPuncturedClosedSurface g p F) (o : ManifoldOrientation (𝓡 2) F)
    (h : 3 ≤ 2 * g + p) :
    ∃ c d : Fin g ⊕ Fin (2 * g + p - 3) → SimpleClosedCurve (𝓡 2) F,
      (Pairwise fun i j => Disjoint (c i).range (c j).range) ∧
      (∀ i, ¬(c i).BoundsDisc) ∧ (∀ i, ¬(d (.inl i)).BoundsDisc) ∧
      (∀ i j, i ≠ j → Disjoint (c i).range (d j).range) ∧
      (∀ i, (c (.inl i)).IsTransverse (d (.inl i)) ∧
        ((c (.inl i)).range ∩ (d (.inl i)).range).ncard = 1) ∧
      ∀ i, (c (.inr i)).IsTransverse (d (.inr i)) ∧
        ∃ s₀ s₁ t₀ t₁ : ℝ, s₁ ∈ Ioo s₀ (s₀ + 1) ∧ t₁ ∈ Ioo t₀ (t₀ + 1) ∧
          c (.inr i) s₀ = d (.inr i) t₀ ∧ c (.inr i) s₁ = d (.inr i) t₁ ∧
          (c (.inr i)).range ∩ (d (.inr i)).range = {c (.inr i) s₀, c (.inr i) s₁} ∧
          ((c (.inr i)).IsPositiveSide o Skein.Torus.planeOrientation s₀
              ((d (.inr i)).velocity t₀) ↔
            ¬(c (.inr i)).IsPositiveSide o Skein.Torus.planeOrientation s₁
              ((d (.inr i)).velocity t₁)) ∧
          ∀ y₀ : (univ : Set F),
            let a₁ := segmentValue y₀ (c (.inr i)).toFun s₁ s₀
            let a₂ := segmentValue y₀ (c (.inr i)).toFun (s₀ + 1) s₁
            let b₁ := segmentValue y₀ (d (.inr i)).toFun t₁ t₀
            let b₂ := segmentValue y₀ (d (.inr i)).toFun (t₀ + 1) t₁
            let w := b₂ * a₂⁻¹ * b₁⁻¹ * a₁
            let w' := b₁⁻¹ * a₂⁻¹ * b₂ * a₁
            w ≠ 1 ∧ w' ≠ 1 ∧ ¬IsConj w w' ∧ ¬IsConj w w'⁻¹ := by
  let U : Opens (Surface g) := ⟨(range fun j => rimPoint g true (markAbscissa g p j))ᶜ,
    (finite_range _).isClosed.isOpen_compl⟩
  obtain ⟨c, d, hcU, hdU, hc, hcd, honce, hcv, hdv, htwice⟩ :=
    exists_modelPants h (U := U) rfl
  exact hF.exists_pantsSystem_of_model o U rfl c d hcU hdU hc hcd honce hcv hdv htwice

end Canon

end
