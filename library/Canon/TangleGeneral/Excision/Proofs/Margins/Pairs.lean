import Canon.TangleGeneral.Excision.Proofs.Margins.Base

/-!
# Conditions on pairs of points with box margins

A condition on the pairs of points of a member which is read in any box around them and is open
along the families, also on the diagonal, has box margins: over a compact part of a family the
pairs over one parameter form a compact set.  So do injectivity of maps which are locally
injective, and the uniqueness of marked points.

## Main results

* `TangleGeneral.Excision.CutModel.hasBoxMargin_forall_pair`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N}

/-- **Margins of conditions on pairs.** A condition read in boxes on pairs of points and open
along the families at every pair has box margins. -/
theorem hasBoxMargin_forall_pair
    (Q : ∀ {K : Fin N → ℕ},
      M.Member K → Canon.Bordism.Ambient N → Canon.Bordism.Ambient N → Prop)
    (hregrid : ∀ {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K),
      ∀ e ∈ timesInside lo hi, ∀ e' ∈ timesInside lo hi,
        Q (M.regrid lo hi μ) e e' ↔ Q μ e e')
    (hopen : ∀ {K : Fin N → ℕ} {l : ℕ} (v : (M.level K) _⦋l⦌) (x : Canon.TopologicalSimplex l),
      ∀ e ∈ (M.base (v.1 x)).part 0, ∀ e' ∈ (M.base (v.1 x)).part 0, Q (v.1 x) e e' →
        ∀ᶠ p in 𝓝 ((e, e'), x), p.1.1 ∈ (M.base (v.1 p.2)).part 0 →
          p.1.2 ∈ (M.base (v.1 p.2)).part 0 → Q (v.1 p.2) p.1.1 p.1.2) :
    M.HasBoxMargin fun μ ↦ ∀ e ∈ (M.base μ).part 0, ∀ e' ∈ (M.base μ).part 0, Q μ e e' := by
  intro K K' l v x C hC hCv lo hi hQ hCin
  let pairs : Set ((Canon.Bordism.Ambient N × Canon.Bordism.Ambient N) ×
      Canon.TopologicalSimplex l) := {p | (p.1.1, p.2) ∈ C ∧ (p.1.2, p.2) ∈ C}
  have hpairs : IsCompact pairs :=
    (((hC.image continuous_fst).prod (hC.image continuous_fst)).prod
      (hC.image continuous_snd)).of_isClosed_subset
      ((hC.isClosed.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
        (hC.isClosed.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      fun p hp ↦ ⟨⟨⟨_, hp.1, rfl⟩, ⟨_, hp.2, rfl⟩⟩, ⟨_, hp.1, rfl⟩⟩
  refine (CobordismLow.Tower.eventually_forall_fibre continuous_snd hpairs
    (Q := fun p ↦ Q (v.1 p.2) p.1.1 p.1.2) fun p hp hpx ↦ ?_).mono
      fun s hs {K''} lo' hi' hsub e he e' he' ↦ ?_
  · obtain ⟨⟨e, e'⟩, y⟩ := p
    obtain rfl : y = x := hpx
    have hin := hCin (e, y) hp.1 rfl
    have hin' := hCin (e', y) hp.2 rfl
    have h := hQ e (by rw [M.base_regrid]; exact ⟨hCv _ hp.1, hin⟩) e'
      (by rw [M.base_regrid]; exact ⟨hCv _ hp.2, hin'⟩)
    rw [hregrid lo hi _ e hin e' hin'] at h
    exact (hopen v y e (hCv _ hp.1) e' (hCv _ hp.2) h).mono fun q hq hqC ↦
      hq (hCv _ hqC.1) (hCv _ hqC.2)
  · rw [M.base_regrid] at he he'
    rw [hregrid lo' hi' _ e he.2 e' he'.2]
    exact hs ((e, e'), s) ⟨hsub e he.1 he.2, hsub e' he'.1 he'.2⟩ rfl

end TangleGeneral.Excision.CutModel
