import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Members of a family that avoid a fixed link

A member of a smooth family of links avoids a link unless one of its points is one of the link's.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace FramedLink.IsSmoothFamily

variable {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}

/-- A member avoids a link unless one of its points is one of the link's. -/
lemma disjoint_member_image (h : IsSmoothFamily Φ) (K : FramedLink I M) {s : ℝ}
    (hne : ∀ i t j u, (Φ i (s, t)).proj ≠ K.curve j u) :
    Disjoint (h.member s).image K.image :=
  Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, t, rfl⟩ := mem_image.1 hx
    obtain ⟨j, u, e⟩ := mem_image.1 hx'
    exact hne i t j u e.symm

end FramedLink.IsSmoothFamily

end Canon
