/-
Exact gluing with a cylinder between, as two parts and the prism between them.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.GluedSum
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.GluedPieces

/-!
# Exact gluing as gluing along a prism

Two bordisms with a cylinder glued between them have a triangulation that is made of those of the
two and of the prism over the common end, points included.

## Main results

* `DefectTQFT.FullEndsTriangulation.exists_prismGlued`: the triangulation.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB
open ShortProofs.TuraevViro (IsPrismGlued map_coordinate)
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FullEndsTriangulation

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {Y : BordismB M N} {V : BordismB N P} {X : BordismB M P}
  {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier} {T₂ : TriangulationB P.carrier}
  {i₁ : W.carrier → Y.carrier} {i₂ : (BordismB.cylinder N).carrier → Y.carrier}
  {j₁ : Y.carrier → X.carrier} {j₂ : V.carrier → X.carrier}

/-- **Two bordisms and the prism between them.** -/
theorem exists_prismGlued (hG₁ : BordismB.IsGluing W (BordismB.cylinder N) Y i₁ i₂)
    (hG₂ : BordismB.IsGluing Y V X j₁ j₂) (A : FullEndsTriangulation W T₀ T₁)
    (B : FullEndsTriangulation V T₁ T₂) (h₁ : T₁.IsOfClass (𝓡 m) 1) :
    ∃ (C : FullEndsTriangulation X T₀ T₂) (gA : Fin A.T.numVertices → Fin C.T.numVertices)
      (gR : Fin B.T.numVertices → Fin C.T.numVertices),
      IsPrismGlued (m := m) C.T A.T B.T T₁ A.ι₁ B.ι₀ (j₁ ∘ i₁) j₂ (j₁ ∘ i₂) gA gR ∧
        C.ι₀ = gA ∘ A.ι₀ ∧ C.ι₁ = gR ∘ B.ι₁ := by
  obtain ⟨C, gA, gR, hA, hR, hlt, hcov, h0, h1, hmA, hmR, hmb, hcase, hpA, hpR, hpb⟩ :=
    exists_glued_cylinder hG₁ hG₂ A B h₁
  refine ⟨C, gA, gR, ⟨hA, hR, A.strictMono₁.injective, B.strictMono₀.injective,
    fun x y => hlt y x, hcov,
    fun s => ⟨fun hs => hcase s hs, ?_⟩, fun x hx hy => ?_, fun x hx hy => ?_,
    fun x hx hy => ?_⟩, h0, h1⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [hmA t ht, hmR t ht, hmb t ht]
  · exact hpA ⟨_, hx⟩ ⟨_, hy⟩ fun v => map_coordinate hA.injective x v
  · exact hpR ⟨_, hx⟩ ⟨_, hy⟩ fun v => map_coordinate hR.injective x v
  · refine hpb ⟨_, hx⟩ ⟨_, hy⟩ fun v => map_coordinate (fun u w huw => ?_) x v
    induction u using Fin.addCases <;> induction w using Fin.addCases <;>
      simp only [ShortProofs.TuraevViro.bandVertex, Fin.addCases_left, Fin.addCases_right,
        Function.comp_apply] at huw
    · exact congrArg _ (A.strictMono₁.injective (hA.injective huw))
    · exact absurd huw.symm (hlt _ _).ne
    · exact absurd huw (hlt _ _).ne
    · exact congrArg _ (B.strictMono₀.injective (hR.injective huw))

end DefectTQFT.FullEndsTriangulation
