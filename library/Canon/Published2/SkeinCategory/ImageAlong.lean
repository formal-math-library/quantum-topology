/-
The image of a ribbon diagram under the track of an isotopy of embeddings of surfaces.
-/
import Canon.Lemmas.Links2.SkeinCategory.Track

/-!
# Images of ribbon diagrams under isotopies of embeddings

An isotopy `σ t`, `t ∈ [0, 1]`, of embeddings of a surface `U` into a surface `V` has a track, the
level-preserving embedding `(p, t) ↦ (σ t p, t)` of the thickened surfaces. It carries a coloured
ribbon diagram over `U` from `A` to `B` to a diagram over `V` from the image of `A` under `σ 0` to
the image of `B` under `σ 1`. For vertical ribbons this is the ribbon tangle traced out by the
isotopy.

## Main definitions

* `Published2.SkeinCategory.imageAlong`: the image of a diagram under the track of an isotopy.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set TopologicalSpace
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace Published2.SkeinCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] {U : Opens M} {V : Opens N} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The **image** of the coloured ribbon diagram `S` over the surface `U` under the track of an
isotopy `σ t`, `t ∈ [0, 1]`, of orientation-preserving embeddings of `U` in the surface `V`.

The track is the level-preserving embedding of the thickened surfaces that moves the points at the
height `h` by `σ t`, where `t` is the time of that height: it runs from `0` to `1` and stands still
near the bottom and the top. The image is a diagram of the same coloured ribbon graph, from the
image of the bottom of `S` under `σ 0` to the image of its top under `σ 1`.

For vertical ribbons this is the ribbon tangle traced out by the isotopy, and for an isotopy that
stands still it is the image of `S` under an embedding.

See more: standard textbooks
Convention: the isotopy is a smooth family of maps of the surfaces for all real times, and only the times in `[0, 1]` enter; the time of the height `h` is `0` for `h ≤ 1 / 3` and `1` for `h ≥ 2 / 3`, so that the ribbons stay vertical near their ends. -/
def imageAlong (S : SurfaceDiagram U A B) (σ : ℝ → M → N)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : ℝ × M => σ z.1 z.2)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, σ t p ∈ V) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    SurfaceDiagram V
      (A.map (σ 0) V (hV 0 (left_mem_Icc.2 zero_le_one)) (hinj 0 (left_mem_Icc.2 zero_le_one))
        fun p hp => injective_of_det_pos (hdet 0 (left_mem_Icc.2 zero_le_one) p hp))
      (B.map (σ 1) V (hV 1 (right_mem_Icc.2 zero_le_one)) (hinj 1 (right_mem_Icc.2 zero_le_one))
        fun p hp => injective_of_det_pos (hdet 1 (right_mem_Icc.2 zero_le_one) p hp)) :=
  S.mapAcross _ _ (Θ := isotopyTrack σ)
    (contMDiff_levelMap hσ SkeinCat.traced.contDiff_time contDiff_id)
    ((injOn_isotopyTrack hinj).mono fun _ hq =>
      mem_prod.2 ⟨S.fst_mem_of_mem_support hq, mem_univ _⟩)
    (fun _ _ h1 h2 => ⟨hV _ (SkeinCat.traced.time_mem_Icc _) _ h1, h2⟩)
    (by
      rintro (_ | _) a ha
      · exact ⟨_, ⟨a, ha, rfl⟩, rfl, isotopyTrack_end hσ false a.1⟩
      · exact ⟨_, ⟨a, ha, rfl⟩, rfl, isotopyTrack_end hσ true a.1⟩)
    (by
      rintro (_ | _) a' ⟨a, ha, rfl⟩
      · exact ⟨a, ha, (isotopyTrack_end hσ false a.1).1⟩
      · exact ⟨a, ha, (isotopyTrack_end hσ true a.1).1⟩)
    (fun _ hq => injective_of_det3_pos _
      (det3_isotopyTrack_pos hσ hdet (S.fst_mem_of_mem_support hq)))
    (fun c q hq => det3_isotopyTrack_pos hσ hdet (S.plaque_mem c q hq).1)
    (fun c q hq => by
      rw [show isotopyTrack σ = levelMap σ SkeinCat.traced.time id from rfl,
        spaceMapCLM_levelMap_height differentiableAt_id, deriv_id, one_mul]
      exact S.plaque_upward c q hq)

end Published2.SkeinCategory
