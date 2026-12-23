import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactness.Compact

/-!
# Images of a compact set with the same fibres

Two continuous maps on a compact set with the same fibres have homeomorphic images.

## Main results

* `Canon.exists_homeomorph_image_of_fibres`.
-/

open Set Function

namespace Canon

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [T2Space B] [T2Space C]

/-- Two maps continuous on a compact set which identify the same points of it have homeomorphic
images of it, by a homeomorphism which carries the one value to the other. -/
theorem exists_homeomorph_image_of_fibres {K : Set A} (hK : IsCompact K) {f : A → B} {g : A → C}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (h : ∀ x ∈ K, ∀ y ∈ K, f x = f y ↔ g x = g y) :
    ∃ e : f '' K ≃ₜ g '' K, ∀ x (hx : x ∈ K), (e ⟨f x, mem_image_of_mem f hx⟩ : C) = g x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : CompactSpace (f '' K) := isCompact_iff_compactSpace.1 (hK.image_of_continuousOn hf)
  let f' : K → f '' K := fun x => ⟨f x, mem_image_of_mem f x.2⟩
  let φ : f '' K → g '' K := fun b => ⟨g b.2.choose, mem_image_of_mem g b.2.choose_spec.1⟩
  have hφ : ∀ x (hx : x ∈ K), (φ ⟨f x, mem_image_of_mem f hx⟩ : C) = g x := fun x hx => by
    obtain ⟨hc, he⟩ := (mem_image_of_mem f hx).choose_spec
    exact (h _ hc _ hx).1 he
  have hbij : Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ he
      exact Subtype.ext ((h x hx y hy).2
        ((hφ x hx).symm.trans ((congrArg Subtype.val he).trans (hφ y hy))))
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨f x, mem_image_of_mem f hx⟩, Subtype.ext (hφ x hx)⟩
  have hf' : Continuous f' := (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _
  have hq : Topology.IsQuotientMap f' := hf'.isClosedMap.isQuotientMap hf' (by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩)
  have hcont : Continuous φ := by
    refine hq.continuous_iff.2 (Continuous.congr (f := fun x : K =>
      (⟨g x, mem_image_of_mem g x.2⟩ : g '' K))
      ((continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _) fun x => ?_)
    exact Subtype.ext (hφ x x.2).symm
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij) hcont, hφ⟩

end Canon
