import Canon.Other.Proofs.QuantumInvariant.TensorPlaces

/-!
# Pure tensors with factors in given submodules

The span of the pure tensors whose factor at each place lies in a given submodule, and how
endomorphisms on two places and products of endomorphisms on all places move it.

## Main definitions

* `Canon.placesSpan`: that span.
-/

noncomputable section

open TensorProduct Function

namespace Canon

variable {k W ι : Type*} [CommRing k] [AddCommGroup W] [Module k W]

/-- The span of the pure tensors whose factor at each place lies in the given submodule. -/
def placesSpan (M : ι → Submodule k W) : Submodule k (⨂[k] _ : ι, W) :=
  Submodule.span k (PiTensorProduct.tprod k '' {v | ∀ p, v p ∈ M p})

theorem tprod_mem_placesSpan {M : ι → Submodule k W} {v : ι → W} (h : ∀ p, v p ∈ M p) :
    PiTensorProduct.tprod k v ∈ placesSpan M :=
  Submodule.subset_span ⟨v, h, rfl⟩

/-- A product of endomorphisms whose ranges lie in the submodules lands in the span. -/
theorem map_mem_placesSpan {M : ι → Submodule k W} {q : ι → Module.End k W}
    (h : ∀ p w, q p w ∈ M p) (z : ⨂[k] _ : ι, W) : PiTensorProduct.map q z ∈ placesSpan M := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul, PiTensorProduct.map_tprod]
    exact Submodule.smul_mem _ _ (tprod_mem_placesSpan fun p => h p _)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- A product of endomorphisms one of which kills the submodule at its place kills the span. -/
theorem map_eq_zero_of_mem_placesSpan {M : ι → Submodule k W} {q : ι → Module.End k W} (p : ι)
    (h : ∀ w ∈ M p, q p w = 0) {z : ⨂[k] _ : ι, W} (hz : z ∈ placesSpan M) :
    PiTensorProduct.map q z = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, hv, rfl⟩ := hz
    rw [PiTensorProduct.map_tprod]
    exact MultilinearMap.map_coord_zero _ p (h _ (hv p))
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

/-- An endomorphism of two factors that carries the products of elements of two submodules to
combinations of products of elements of the same two, exchanged, moves the span along with the
exchange of the two places. -/
theorem pairMap_mem_placesSpan [DecidableEq ι] {M : ι → Submodule k W}
    {T : Module.End k (W ⊗[k] W)} {i j : ι} (hij : i ≠ j)
    (hT : ∀ a ∈ M i, ∀ b ∈ M j, T (a ⊗ₜ b) ∈ Submodule.map₂ (TensorProduct.mk k W W) (M j) (M i))
    {z : ⨂[k] _ : ι, W} (hz : z ∈ placesSpan M) :
    pairMap T hij z ∈ placesSpan (M ∘ Equiv.swap i j) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, hv, rfl⟩ := hz
    rw [pairMap_tprod]
    have h := hT _ (hv i) _ (hv j)
    rw [Submodule.map₂_eq_span_image2] at h
    generalize T (v i ⊗ₜ v j) = t at h ⊢
    induction h using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hw
      show insertPair hij v (a ⊗ₜ b) ∈ _
      rw [insertPair_tmul]
      refine tprod_mem_placesSpan fun p => ?_
      rcases eq_or_ne p j with rfl | hj
      · simpa using hb
      rcases eq_or_ne p i with rfl | hi
      · simpa [update_of_ne hij] using ha
      simpa [update_of_ne hj, update_of_ne hi, Equiv.swap_apply_of_ne_of_ne hi hj] using hv p
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

end Canon

end
