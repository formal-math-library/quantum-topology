import Canon.RepresentationTheory.Categorification.KLR.KlrParabolic

noncomputable section

open QuiverHecke TensorProduct

namespace KLR.KlrParabolic.Sanity

open SimpleGraph

/-- The uniqueness of `ι_{ν,ν′}`. -/
theorem parabolicInclusion_subsingleton_row {I : Type*} (G : SimpleGraph I) (k : Type*)
    [CommRing k] (ν ν' μ : I →₀ ℕ) (h : ν + ν' = μ) :
    Subsingleton (G.KlrParabolicInclusion k ν ν' μ h) :=
  parabolicInclusion_subsingleton G k ν ν' μ h

/-- The empty sequence lies in `Seq(0)`. -/
theorem mem_seq_zero {I : Type*} :
    (fun a : Fin (0 : I →₀ ℕ).degree => (a.elim0 : I)) ∈ KLR.seq _ 0 := by
  have : IsEmpty (Fin (0 : I →₀ ℕ).degree) := ⟨fun a => a.elim0⟩
  change Finset.univ.val.map _ = _
  simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, map_zero]

/-- The one-vertex weights: `2i + i = 3i`. -/
theorem single_two_add_one : Finsupp.single (0 : Fin 1) 2 + Finsupp.single 0 1 =
    Finsupp.single 0 3 := by
  rw [← Finsupp.single_add]

end KLR.KlrParabolic.Sanity
