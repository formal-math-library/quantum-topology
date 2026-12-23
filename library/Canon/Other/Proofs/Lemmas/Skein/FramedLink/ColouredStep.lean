import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily

/-!
# Isotopies of coloured framed links

A step of isotopy of framed links whose components carry colours keeps the colours, and it may
reverse only components of one distinguished colour, that of the unoriented components.

## Main results

* `Canon.FramedLink.isColouredStep_of_family`
* `Canon.FramedLink.isColouredStep_of_support_eq`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {κ : Type*}

/-- A smooth family of framed links leads from the link `L` coloured by `f` to `L'` coloured by
`f'` up to a renumbering that keeps the colours and a reversal of components of colour `k₀`. -/
def IsColouredStep (k₀ : κ) (L : FramedLink I M) (f : Fin L.numComponents → κ)
    (L' : FramedLink I M) (f' : Fin L'.numComponents → κ) : Prop :=
  ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (r : Fin L.numComponents → Bool)
    (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M),
    IsSmoothFamily Φ ∧ (∀ i t, Φ i (0, t) = L.band i t) ∧
    (∀ i t, Φ i (1, t) = L'.band (e i) (if r i then -t else t)) ∧
    (∀ i, f' (e i) = f i) ∧ ∀ i, r i = true → f i = k₀

variable {k₀ : κ} {L L' : FramedLink I M} {f : Fin L.numComponents → κ}
  {f' : Fin L'.numComponents → κ}

/-- A coloured step is a step of isotopy. -/
lemma IsColouredStep.isotopyStep (h : IsColouredStep k₀ L f L' f') : L.IsotopyStep L' := by
  obtain ⟨e, r, Φ, hΦ, h0, h1, -, -⟩ := h
  exact ⟨e, r, Φ, hΦ.1, hΦ.2, h0, h1⟩

/-- Coloured steps give isotopic links. -/
lemma IsColouredStep.isIsotopic (h : IsColouredStep k₀ L f L' f') : L.IsIsotopic L' :=
  .rel _ _ h.isotopyStep

/-- A family without renumbering or reversal keeps all colours. -/
lemma isColouredStep_of_family (e : Fin L.numComponents ≃ Fin L'.numComponents)
    {Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M} (hΦ : IsSmoothFamily Φ)
    (h0 : ∀ i t, Φ i (0, t) = L.band i t) (h1 : ∀ i t, Φ i (1, t) = L'.band (e i) t)
    (hf : ∀ i, f' (e i) = f i) : IsColouredStep k₀ L f L' f' :=
  ⟨e, fun _ => false, Φ, hΦ, h0, h1, hf, fun _ h => by simp at h⟩

/-- Coloured links with the same framed points differ by a coloured step when components through
a common point have the same colour and those of other colours than `k₀` run forwards along
components of the other link. -/
lemma isColouredStep_of_support_eq [T2Space M] (h : L.support = L'.support)
    (hf : ∀ i j s t, L.curve i s = L'.curve j t → f i = f' j)
    (hfwd : ∀ i, f i ≠ k₀ → ∃ (j : Fin L'.numComponents) (u : ℝ → ℝ), Continuous u ∧
      u 1 = u 0 + 1 ∧ ∀ t, L'.curve j (u t) = L.curve i t) :
    IsColouredStep k₀ L f L' f' := by
  obtain ⟨e, r, Φ, hΦ, hb, h0, h1, hmem, hr⟩ := exists_forwardFamily_of_support_eq h
  refine ⟨e, r, Φ, ⟨hΦ, hb⟩, h0, h1, fun i => ?_, fun i hi => ?_⟩
  · obtain ⟨j, hj⟩ := exists_component_of_range_subset (L' := L')
      (γ := fun s => (Φ i (s, 0)).proj)
      (((Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I : M → Type _)).comp
        (hΦ i)).continuous.comp (by fun_prop))
      (Set.range_subset_iff.2 fun s => Set.mem_image_of_mem _ (hmem i _))
    obtain ⟨t₀, ht₀⟩ := hj ⟨0, rfl⟩
    obtain ⟨t₁, ht₁⟩ := hj ⟨1, rfl⟩
    obtain rfl : j = e i :=
      (L'.isFramedLinkBand.injective _ _ t₁ _ (ht₁.trans (congrArg (·.proj) (h1 i 0)))).1
    exact (hf i _ 0 t₀ ((congrArg (·.proj) (h0 i 0)).symm.trans ht₀.symm)).symm
  · by_contra hne
    obtain ⟨j, u, hu, h1', hu'⟩ := hfwd i hne
    exact Bool.false_ne_true ((hr i j u hu h1' hu').symm.trans hi)

end Canon.FramedLink

end
