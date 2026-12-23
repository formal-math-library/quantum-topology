import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.BranchSlices
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples

/-!
# Pictures of arcs with monotone height

A picture of smooth arcs in which every arc is framed to the left in the plane of the drawing is
made of branches as soon as the branches cover the same points and have, away from their ends, the
colour and the direction of the arcs through them.

## Main results

* `Canon.Skein.IsBranched.of_arcs`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A picture of arcs framed to the left is made of the branches that cover it with the colours and
directions of the arcs. -/
theorem IsBranched.of_arcs {ι J : Type*} [Finite J] {P : SpacePicture κ Coupon}
    {b : ι → ℝ → TangentBundle (𝓡 3) Space} {x : ι → κ} {β : J → Branch κ}
    (hP : P.ribbons = ⋃ i, RibbonPicture.strandRibbon (b i) (Icc 0 1) (x i))
    (hcont : ∀ j, ContinuousOn (β j).point (Icc (β j).lo (β j).hi))
    (hone : ∀ j, ∀ y ∈ Icc (β j).lo (β j).hi, (β j).point y 1 = y)
    (hcover : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ j, ∃ y ∈ Icc (β j).lo (β j).hi, (β j).point y = (b i t).proj)
    (hpoint : ∀ j, ∀ y ∈ Icc (β j).lo (β j).hi,
      ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, (b i t).proj = (β j).point y)
    (hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ v : Space, HasDerivAt (fun u => (b i u).proj) v t ∧
      coord 2 (b i t) = 0 ∧ 0 < v 0 * coord 1 (b i t) - v 1 * coord 0 (b i t))
    (hdir : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, ∀ y ∈ Ioo (β j).lo (β j).hi,
      (b i t).proj = (β j).point y → ∀ v : Space, HasDerivAt (fun u => (b i u).proj) v t →
        x i = (β j).tip.1 ∧ bif (β j).tip.2 then 0 < v 1 else v 1 < 0) :
    IsBranched P β := by
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin J
  have hd : ∀ d ∈ P.ribbons, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ ∃ v : Space,
      HasDerivAt (fun u => (b i u).proj) v t ∧
        d = (b i t, RibbonExamples.framedPoint (b i t).proj (r • v), x i) := by
    intro d hd
    rw [hP] at hd
    obtain ⟨i, t, ht, r, hr, rfl⟩ := mem_iUnion.1 hd
    obtain ⟨v, hv, -⟩ := hvel i t ht
    refine ⟨i, t, ht, r, hr, v, hv, ?_⟩
    dsimp only [tangentMapWithin]
    rw [RibbonExamples.velocityWithin_eq _ hv ht]
    rfl
  refine ⟨n, ε.symm, fun j => hcont _, fun j y hy => hone _ y hy, ?_, fun d hd' => ?_⟩
  · refine Subset.antisymm ?_ (iUnion_subset fun j => ?_)
    · rintro _ ⟨d, hd', rfl⟩
      obtain ⟨i, t, ht, r, -, v, -, rfl⟩ := hd d hd'
      obtain ⟨j, y, hy, e⟩ := hcover i t ht
      refine mem_iUnion.2 ⟨ε j, y, ?_, ?_⟩
      · simpa using hy
      · simpa using e
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨i, t, ht, e⟩ := hpoint _ y hy
      obtain ⟨v, hv, -⟩ := hvel i t ht
      refine ⟨(b i t, ⟨(b i t).proj,
        (1 : ℝ) • ((tangentMapWithin 𝓘(ℝ) (𝓡 3) (fun u => (b i u).proj) (Icc 0 1)
          ⟨t, (1 : ℝ)⟩).2 : Space)⟩, x i), ?_, e⟩
      rw [hP]
      exact mem_iUnion.2 ⟨i, t, ht, 1, one_pos, rfl⟩
  · obtain ⟨i, t, ht, r, hr, v, hv, rfl⟩ := hd d hd'
    obtain ⟨v', hv', h2, hpos⟩ := hvel i t ht
    obtain rfl := hv'.unique hv
    refine ⟨⟨h2, ?_⟩, fun j y hy e => ?_⟩
    · show 0 < (r • v' : Space) 0 * coord 1 (b i t) - (r • v' : Space) 1 * coord 0 (b i t)
      simp only [PiLp.smul_apply, smul_eq_mul]
      nlinarith
    · obtain ⟨hx, hs⟩ := hdir i t ht (ε.symm j) y hy e v' hv
      refine ⟨hx, ?_⟩
      show bif (β (ε.symm j)).tip.2 then 0 < (r • v' : Space) 1 else (r • v' : Space) 1 < 0
      cases h : (β (ε.symm j)).tip.2 <;> simp [h] at hs ⊢
      · exact mul_neg_of_pos_of_neg hr hs
      · exact mul_pos hr hs

end Canon.Skein
