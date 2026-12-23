import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Pasting homeomorphisms of closed parts

Two homeomorphisms of closed parts that cover a compact space onto parts that cover a Hausdorff
space, agreeing where the parts meet and matching the meetings, give one homeomorphism of the
spaces.

## Main results

* `Canon.exists_homeomorph_paste`
-/

noncomputable section

open Set Function Topology

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphisms of two closed parts that agree on their meeting and match the meetings paste
to a homeomorphism. -/
theorem exists_homeomorph_paste [CompactSpace X] [T2Space Y] {A B : Set X} {A' B' : Set Y}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) (hAB' : A' ∪ B' = univ)
    (e : A ≃ₜ A') (f : B ≃ₜ B')
    (hagree : ∀ (x : X) (ha : x ∈ A) (hb : x ∈ B), (e ⟨x, ha⟩ : Y) = f ⟨x, hb⟩)
    (hmeet : ∀ x : A, (e x : Y) ∈ B' → (x : X) ∈ B) :
    ∃ H : X ≃ₜ Y, (∀ x : A, H x = e x) ∧ ∀ x : B, H x = f x := by
  classical
  let g : X → Y := fun x =>
    if ha : x ∈ A then e ⟨x, ha⟩ else f ⟨x, (hAB.ge (mem_univ x)).resolve_left ha⟩
  have hgA : ∀ x : A, g x = e x := fun x => dif_pos x.2
  have hgB : ∀ x : B, g x = f x := fun x => by
    by_cases ha : (x : X) ∈ A
    · exact (dif_pos ha).trans (hagree x ha x.2)
    · exact dif_neg ha
  have hg : Continuous g := by
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB <;>
      rw [continuousOn_iff_continuous_domRestrict]
    · exact (continuous_subtype_val.comp e.continuous).congr fun x => (hgA x).symm
    · exact (continuous_subtype_val.comp f.continuous).congr fun x => (hgB x).symm
  -- a point sent into the meeting lies in the meeting
  have hback : ∀ (u : A) (v : B), (e u : Y) = f v → (u : X) = v := fun u v huv => by
    have hu := hmeet u (huv ▸ (f v).2)
    have h : f ⟨u, hu⟩ = f v := Subtype.ext ((hagree u u.2 hu).symm.trans huv)
    exact congrArg Subtype.val (f.injective h)
  have hinj : Injective g := fun x y hxy => by
    rcases hAB.ge (mem_univ x) with hx | hx <;> rcases hAB.ge (mem_univ y) with hy | hy
    · rw [hgA ⟨x, hx⟩, hgA ⟨y, hy⟩] at hxy
      exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
    · rw [hgA ⟨x, hx⟩, hgB ⟨y, hy⟩] at hxy
      exact hback _ _ hxy
    · rw [hgB ⟨x, hx⟩, hgA ⟨y, hy⟩] at hxy
      exact (hback _ _ hxy.symm).symm
    · rw [hgB ⟨x, hx⟩, hgB ⟨y, hy⟩] at hxy
      exact congrArg Subtype.val (f.injective (Subtype.ext hxy))
  have hsurj : Surjective g := fun y => by
    rcases hAB'.ge (mem_univ y) with hy | hy
    · obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      exact ⟨x, (hgA x).trans (congrArg Subtype.val hx)⟩
    · obtain ⟨x, hx⟩ := f.surjective ⟨y, hy⟩
      exact ⟨x, (hgB x).trans (congrArg Subtype.val hx)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hg, hgA, hgB⟩

end Canon
