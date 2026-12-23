/-
The prime summands: simplicial volume zero or infinite fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Hyperbolic.VirtualProperties.Assembly.VirtuallyFibred
import Canon.Lemmas.Manifold3.InfiniteBoundaryGroup
import Canon.Lemmas.Manifold3.SeifertVolume.Vanishing
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Irreducible

/-!
# Summands with non-zero simplicial volume

An irreducible manifold bounded by tori that splits into Seifert fibred and hyperbolic pieces has
simplicial volume zero or an infinite fundamental group: a torus in its boundary or in the
splitting makes the group infinite, a closed hyperbolic manifold has an infinite group, and a
Seifert fibred manifold has simplicial volume zero.

## Main results

* `TuraevViro.Superadditive.simplicialVolume_eq_zero_or_infinite`: the alternative.
-/

open Set Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Superadditive

variable {M : Type} [TopologicalSpace M]

/-- A space homeomorphic to one with an infinite fundamental group has one. -/
theorem exists_infinite_of_homeomorph {X : Type} [TopologicalSpace X] (e : X ≃ₜ M) {x : X}
    (h : Infinite (FundamentalGroup X x)) : ∃ y : M, Infinite (FundamentalGroup M y) :=
  ⟨_, (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).toEquiv.infinite_iff.1 h⟩

/-- **The alternative for irreducible manifolds.** -/
theorem simplicialVolume_eq_zero_or_infinite (hdec : Assembly.DecompositionExists)
    (h : Assembly.IsToralManifold M) [ConnectedSpace M] (hirr : Manifold3.IsIrreducible M)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) :
    simplicialVolume μ = 0 ∨ ∃ x : M, Infinite (FundamentalGroup M x) := by
  have := h.compactSpace
  have := h.t2Space
  have := h.manifold.1
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  by_cases hb : (TopManifold.boundary 3 M).Nonempty
  · obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace h.manifold
    let _ := cs
    have : IsManifold (𝓡∂ 3) ∞ M := hcs
    have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
    exact Or.inr ⟨x, h.tori.infinite_fundamentalGroup (Assembly.isOrientableB_of_rOrientation μ)
      hb x⟩
  obtain ⟨S, N, k, -, htor, hN, hpieces⟩ := hdec M h inferInstance hirr
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · obtain ⟨c, -, -, -, hNdef⟩ := hN
    obtain rfl : N = univ := by
      rw [hNdef, compl_univ_iff, image_eq_empty, eq_empty_iff_forall_notMem]
      exact fun p => p.1.2.elim
    have hC : connectedComponentIn (univ : Set M) x = univ := by
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    let e : ↥(connectedComponentIn (univ : Set M) x) ≃ₜ M :=
      (Homeomorph.setCongr hC).trans (Homeomorph.Set.univ M)
    rcases hpieces x (mem_univ x) with ⟨⟨F⟩⟩ | ⟨V, -⟩
    · exact Or.inl ((F.map e).simplicialVolume_eq_zero μ)
    · set C := ↥(connectedComponentIn (univ : Set M) x)
      have hCb : (TopManifold.boundary 3 C)ᶜ = univ := by
        rw [compl_univ_iff, ← preimage_boundary (n := 3) e, not_nonempty_iff_eq_empty.1 hb,
          preimage_empty]
      let φ : ↥(TopManifold.boundary 3 C)ᶜ ≃ₜ M :=
        ((Homeomorph.setCongr hCb).trans (Homeomorph.Set.univ C)).trans e
      have : CompactSpace ↥(TopManifold.boundary 3 C)ᶜ := φ.symm.compactSpace
      exact Or.inr (exists_infinite_of_homeomorph φ (V.infinite_fundamentalGroup (φ.symm x)))
  · obtain ⟨hinj, ⟨eT⟩⟩ := htor y hy
    exact Or.inr ⟨_, Manifold3.Additivity.infinite_fundamentalGroup_of_torus hinj eT
      ⟨y, mem_connectedComponentIn hy⟩⟩

end TuraevViro.Superadditive
