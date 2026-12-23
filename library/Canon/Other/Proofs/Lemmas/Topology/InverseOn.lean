import Mathlib.Topology.Separation.Hausdorff

/-!
# Continuity of inverses on images

An injective map that is continuous on a compact set has an inverse that is continuous on the
image.
-/

open Set Topology

namespace Canon

/-- Where a continuous map of a compact set takes a value once, any right inverse is continuous
within the image. -/
theorem continuousWithinAt_invFunOn {X Y : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {s : Set X} (hs : IsCompact s)
    (hf : ContinuousOn f s) {x : X} (hx : x ∈ s) (huniq : ∀ z ∈ s, f z = f x → z = x) :
    ContinuousWithinAt (Function.invFunOn f s) (f '' s) (f x) := by
  have hinv : Function.invFunOn f s (f x) = x :=
    huniq _ (Function.invFunOn_mem ⟨x, hx, rfl⟩) (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  rw [ContinuousWithinAt, hinv, tendsto_nhds]
  intro V hV hxV
  have hK : IsClosed (f '' (s \ V)) :=
    ((hs.diff hV).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have hxK : f x ∈ (f '' (s \ V))ᶜ := by
    rintro ⟨z, hz, e⟩
    exact hz.2 (huniq z hz.1 e ▸ hxV)
  refine mem_nhdsWithin.2 ⟨_, hK.isOpen_compl, hxK, ?_⟩
  rintro _ ⟨hy, z, hz, rfl⟩
  by_contra hV'
  exact hy ⟨_, ⟨Function.invFunOn_mem ⟨z, hz, rfl⟩, hV'⟩, Function.invFunOn_eq ⟨z, hz, rfl⟩⟩

/-- An injective continuous map of a compact set has a continuous inverse on the image. -/
theorem continuousOn_invFunOn {X Y : Type*} [TopologicalSpace X] [Nonempty X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} {s : Set X} (hs : IsCompact s) (hf : ContinuousOn f s)
    (hinj : InjOn f s) : ContinuousOn (Function.invFunOn f s) (f '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  exact continuousWithinAt_invFunOn hs hf hx fun z hz e => hinj hz hx e

end Canon
