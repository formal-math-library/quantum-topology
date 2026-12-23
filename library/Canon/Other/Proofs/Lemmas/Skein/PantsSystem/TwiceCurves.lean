import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.Section
import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.TwicePairs

/-!
# Pairs of curves of the standard surface meeting twice

Two plane arcs meeting in one point transversely, away from the chosen points of the rim, give
two curves of the standard surface less these points which meet in the two points over it with
opposite signs and pass between them the ends of their arcs.

## Main results

* `Canon.StandardSurface.exists_curves_of_arcs`
-/

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g p : ℕ}

/-- A curve over an arc avoiding the chosen points avoids their points of the rim. -/
theorem preimage_subset_compl_rimPoint {S : Set (ℝ × ℝ)}
    (hS : ∀ j : Fin p, (markAbscissa g p j, rim g (markAbscissa g p j)) ∉ S) {U : Opens (Surface g)}
    (hU : (U : Set (Surface g)) = (range fun j => rimPoint g true (markAbscissa g p j))ᶜ) :
    plane ⁻¹' S ⊆ (U : Set (Surface g)) := by
  rw [hU]
  rintro x hx ⟨j, rfl⟩
  refine hS j ?_
  have hm := markAbscissa_mem (g := g) j
  have hb : |markAbscissa g p j| ≤ 3 * (g : ℝ) + 2 :=
    abs_le.2 ⟨by linarith [hm.1, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)], hm.2.le⟩
  convert (show plane (rimPoint g true (markAbscissa g p j)) ∈ S from hx) using 1
  simp [plane, incl_rimPoint hb]

/-- The curves over two arcs meeting once give curves meeting twice, with opposite signs. -/
theorem exists_curves_of_arcs {U : Opens (Surface g)}
    (hU : (U : Set (Surface g)) = (range fun j => rimPoint g true (markAbscissa g p j))ᶜ)
    {h k : ℝ × ℝ → ℝ} {O O' S T : Set (ℝ × ℝ)} {e e' f f' q : ℝ × ℝ}
    (hS : IsSectionArc g h O S e e') (hT : IsSectionArc g k O' T f f') (hST : S ∩ T = {q})
    (hpos : 0 < planeProfile g q)
    (hind : ∀ v, fderiv ℝ h q v = 0 → fderiv ℝ k q v = 0 → v = 0)
    (hSm : ∀ j : Fin p, (markAbscissa g p j, rim g (markAbscissa g p j)) ∉ S)
    (hTm : ∀ j : Fin p, (markAbscissa g p j, rim g (markAbscissa g p j)) ∉ T) :
    ∃ (γ δ : SimpleClosedCurve (𝓡 2) (Surface g)) (hγ : γ.range ⊆ U) (hδ : δ.range ⊆ U),
      γ.range = plane ⁻¹' S ∧ δ.range = plane ⁻¹' T ∧ γ.IsTransverse δ ∧
      ∃ s₀ s₁ t₀ t₁ : ℝ, s₁ ∈ Ioo s₀ (s₀ + 1) ∧ t₁ ∈ Ioo t₀ (t₀ + 1) ∧
        γ s₀ = δ t₀ ∧ γ s₁ = δ t₁ ∧ γ.range ∩ δ.range = {γ s₀, γ s₁} ∧
        (γ.IsPositiveSide (StandardCollar.orientation g) Skein.Torus.planeOrientation s₀
            (δ.velocity t₀) ↔
          ¬γ.IsPositiveSide (StandardCollar.orientation g) Skein.Torus.planeOrientation s₁
            (δ.velocity t₁)) ∧
        γ.curveIn U hγ s₁ = δ.curveIn U hδ t₁ ∧
        HasGates (γ.curveIn U hγ) s₀ s₁ e e' ∧ HasGates (δ.curveIn U hδ) t₀ t₁ f f' := by
  obtain ⟨γ, hγ, -⟩ := hS.exists_curve
  obtain ⟨δ, hδ, -⟩ := hT.exists_curve
  obtain ⟨htr, s₀, s₁, t₀, t₁, hs, ht, h₀, h₁, hinter, hz₀, hz₁, hsign⟩ :=
    hS.exists_crossing hT hγ hδ hST hpos hind
  have hγU : γ.range ⊆ U := hγ.trans_subset (preimage_subset_compl_rimPoint hSm hU)
  have hδU : δ.range ⊆ U := hδ.trans_subset (preimage_subset_compl_rimPoint hTm hU)
  refine ⟨γ, δ, hγU, hδU, hγ, hδ, htr, s₀, s₁, t₀, t₁, hs, ht, h₀, h₁, hinter,
    hsign _, Subtype.ext h₁, ?_, ?_⟩
  · obtain ⟨u, hu, u', hu', he, hup, hup', hdown⟩ := hS.exists_gates hγ hz₀ hz₁ hs
    exact ⟨u, u', hu, hu', he, fun t ht => ht.elim (hup t) (hup' t), hdown⟩
  · obtain ⟨u, hu, u', hu', he, hup, hup', hdown⟩ :=
      hT.exists_gates hδ (h₀ ▸ hz₀) (h₁ ▸ hz₁) ht
    exact ⟨u, u', hu, hu', he, fun t ht => ht.elim (hup t) (hup' t), hdown⟩

end Canon.StandardSurface

end
