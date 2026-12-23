import Canon.Skein.Stated.Bigon

noncomputable section

namespace BigonEncodingCheck

open Set unitInterval ArcMarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H}

/-- Conversely, for every `n`: a marked surface whose carrier is the model `D(n)` itself, with two
edges, both on the outer circle `‖p‖ = 1`, is the punctured bigon `Bₙ` for any two distinct
labels `e_l ≠ e_r` (the chart is the identity).
See more: costantino-le-stated-skein, Example 4.21 (definition of Bₙ).
Catalogue: qt-def-punctured-bigon. -/
theorem isPuncturedPolygonTwo_of_diskWithHoles {n : ℕ} [ChartedSpace H (diskWithHoles n)]
    (S : ArcMarkedSurface 𝓝 (diskWithHoles n)) (hcard : Nat.card S.Edge = 2)
    (hedge : ∀ a t, ‖((S.edge a t : diskWithHoles n) : ℝ × ℝ)‖ = 1)
    {eL eR : S.Edge} (hne : eL ≠ eR) :
    (S.IsPuncturedPolygon 2 n ∧ eL ≠ eR) :=
  ⟨⟨hcard, Homeomorph.refl _, hedge⟩, hne⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- If `S` is `Bₙ` with edges `e_l, e_r`, then some homeomorphism `h : F ≃ₜ D(n)` sends each of
the two edges onto a closed arc of the outer circle `‖p‖ = 1` (a closed embedding of `[0,1]`),
and the two arcs are disjoint.
See more: costantino-le-stated-skein, Example 4.21 (definition of Bₙ).
Catalogue: qt-def-punctured-bigon. -/
theorem exists_chart_edges_disjoint_arcs (S : ArcMarkedSurface 𝓝 F) {n : ℕ} {eL eR : S.Edge}
    (hB : (S.IsPuncturedPolygon 2 n ∧ eL ≠ eR)) :
    ∃ h : F ≃ₜ diskWithHoles n,
      (∀ t, ‖(h (S.edge eL t) : ℝ × ℝ)‖ = 1) ∧ (∀ t, ‖(h (S.edge eR t) : ℝ × ℝ)‖ = 1) ∧
      Topology.IsClosedEmbedding (fun t => (h (S.edge eL t) : ℝ × ℝ)) ∧
      Topology.IsClosedEmbedding (fun t => (h (S.edge eR t) : ℝ × ℝ)) ∧
      Disjoint (range fun t => (h (S.edge eL t) : ℝ × ℝ))
        (range fun t => (h (S.edge eR t) : ℝ × ℝ)) := by
  obtain ⟨⟨-, h, hh⟩, hne⟩ := hB
  have hinj : ∀ a, Function.Injective fun t => (h (S.edge a t) : ℝ × ℝ) := by
    intro a s t hst
    have h1 : S.edge a s = S.edge a t := h.injective (Subtype.ext hst)
    have h2 := S.injective (a₁ := (a, s)) (a₂ := (a, t)) h1
    exact (Prod.ext_iff.1 h2).2
  have hcont : ∀ a, Continuous fun t => (h (S.edge a t) : ℝ × ℝ) := fun a =>
    continuous_subtype_val.comp (h.continuous.comp (S.edge a).continuous)
  refine ⟨h, hh eL, hh eR, (hcont eL).isClosedEmbedding (hinj eL),
    (hcont eR).isClosedEmbedding (hinj eR), ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have h1 : S.edge eR t = S.edge eL s := h.injective (Subtype.ext ht)
  have h2 := S.injective (a₁ := (eR, t)) (a₂ := (eL, s)) h1
  exact hne (Prod.ext_iff.1 h2).1.symm

end BigonEncodingCheck
