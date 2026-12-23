import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsGraph
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Avoid
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Criterion
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel

/-!
# Finiteness of the skein module from two graph models

The criterion for finiteness, applied to two thickened graphs whose sizes are measured by their
numbers of states. When the second graph has no larger genus than the first, the numbers of
states grow at the same rate, so finiteness follows from the spanning of the second thickening by
its states, the probes of the first and the motion of compact sets off the first graph into the
second thickening.
-/

noncomputable section

open Set Function Submodule
open scoped Manifold ContDiff

namespace Canon.Skein.GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- The open thickening, as an open subset. -/
def regionOpens (Γ : GraphModel o) : TopologicalSpace.Opens M :=
  ⟨Γ.region, Γ.isOpen_region⟩

/-- The spine lies in the open thickening. -/
theorem spine_subset_region (Γ : GraphModel o) : Γ.spine ⊆ Γ.region := by
  have hball : ∀ v q, ‖q‖ < 3 → Γ.ball v q ∈ Γ.region := fun v q hq =>
    .inl (mem_iUnion.2 ⟨v, q, mem_ball_zero_iff.2 hq, rfl⟩)
  have htube : ∀ e t, |t| < 2 → Γ.tube e !₂[t, 0, 0] ∈ Γ.region := fun e t ht =>
    .inr (mem_iUnion.2 ⟨e, _, by simpa [openSlab] using ht, rfl⟩)
  intro x hx
  rcases hx with (hx | hx) | hx
  · obtain ⟨v, hx⟩ := mem_iUnion.1 hx
    rw [mem_singleton_iff] at hx
    exact hx ▸ hball v 0 (by simp)
  · obtain ⟨⟨e, s⟩, r, ⟨hr0, hr⟩, rfl⟩ := mem_iUnion.1 hx
    rcases hr.lt_or_eq with hr | rfl
    · refine hball _ _ ?_
      have : ‖radialVector (Γ.angle (e, s))‖ = 1 := by
        simp [radialVector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      rw [norm_smul, this, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]
      exact hr
    · have hs : endSign s * endSign s = 1 := by cases s <;> norm_num [endSign]
      have hs' : |endSign s| = 1 := by cases s <;> norm_num [endSign]
      have hp : !₂[endSign s, 0, 0] ∈ closedSlab := by simp [closedSlab, hs']
      have := Γ.tube_eq_ball e s _ hp (by simp [hs]; norm_num)
      have hport : portMap Γ.width (Γ.angle (e, s)) s !₂[endSign s, 0, 0] =
          (3 : ℝ) • radialVector (Γ.angle (e, s)) := by
        simp [portMap, hs]; norm_num
      rw [hport] at this
      simp only [← this]
      exact htube e _ (by rw [hs']; norm_num)
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact htube e t (lt_of_le_of_lt (abs_le.2 ht) one_lt_two)

/-- The open thickening lies in the closed one. -/
theorem region_subset_closedRegion (Γ : GraphModel o) : Γ.region ⊆ Γ.closedRegion := by
  refine union_subset_union (iUnion_mono fun v => image_mono Metric.ball_subset_closedBall)
    (iUnion_mono fun e => image_mono fun p hp => ?_)
  exact ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

open Classical in
/-- The number of states of the graph at a level. -/
def stateNumber (Γ : GraphModel o) (N : ℕ) : ℕ :=
  TL.chebyshevColours.stateCount Γ.endPoint N

/-- There is at least one state. -/
theorem one_le_stateNumber (Γ : GraphModel o) (N : ℕ) : 1 ≤ Γ.stateNumber N := by
  classical
  exact TL.chebyshevColours.one_le_stateCount Γ.endPoint N

/-- More levels give more states. -/
theorem stateNumber_mono (Γ : GraphModel o) : Monotone Γ.stateNumber := fun a b h => by
  classical
  exact TL.chebyshevColours.stateCount_mono Γ.endPoint h

/-- The states of a connected graph of no larger genus grow no faster. -/
theorem exists_frequently_stateNumber_le (Γ₁ Γ₂ : GraphModel o) (h₁ : Γ₁.IsConnectedGraph)
    (h₂ : Γ₂.IsConnectedGraph) (hg : Γ₂.genus ≤ Γ₁.genus) (c k : ℕ) :
    ∃ C, ∀ n, ∃ m ≥ n, Γ₂.stateNumber (c * (k * (m + 1) + 1)) ≤ C * Γ₁.stateNumber m := by
  classical
  have := h₁.1
  have := h₂.1
  obtain ⟨C, hC⟩ := TL.chebyshevColours.exists_frequently_stateCount_le Γ₁.endPoint Γ₂.endPoint
    h₁.2 h₂.2 (by simp only [genus] at hg; omega) (c * (2 * k + 1))
  refine ⟨C, fun n => ?_⟩
  obtain ⟨m, hm, hmC⟩ := hC n
  refine ⟨m, hm, (Γ₂.stateNumber_mono ?_).trans hmC⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left c (by nlinarith)

/-- The states span the links of bounded variation: finitely many functions and, for each level,
a finite family of at most as many links as there are states at a fixed multiple of the level,
in a fixed compact set and of linearly bounded variation, which spans all links of that
variation. -/
def HasStateSpanning (Γ : GraphModel o) {K : Type*} [Field K] (A : Kˣ) : Prop :=
  ∃ (k : ℕ) (φ : Fin k → M → ℝ) (c : ℕ) (Q : Set M) (S : ℕ → Set (FramedLink I Γ.regionOpens)),
    (∀ j, ContMDiff I 𝓘(ℝ) ∞ (φ j)) ∧ IsCompact Q ∧ Q ⊆ Γ.region ∧
    (∀ N, (S N).Finite ∧ (S N).ncard ≤ Γ.stateNumber (c * (N + 1))) ∧
    (∀ N, ∀ L ∈ S N, (pieceLink L).image ⊆ Q) ∧
    (∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ h →
      ∃ C : ℕ, ∀ N, ∀ L ∈ S N, (pieceLink L).variation h ≤ C * (N + 1)) ∧
    ∀ N : ℕ, ∀ L : FramedLink I Γ.regionOpens, (∀ j, (pieceLink L).variation (φ j) ≤ N) →
      SkeinModule.mk (o.restrict Γ.regionOpens) K A L ∈
        span K (SkeinModule.mk (o.restrict Γ.regionOpens) K A '' S N)

/-- The states are told apart: probes in a fixed compact set off the graph, of linearly bounded
variation, tell apart as many combinations near the graph as there are states. -/
def HasStateProbes (Γ : GraphModel o) {K : Type*} [Field K] (A : Kˣ) : Prop :=
  ∃ (Q : Set M) (P : ℕ → Set (FramedLink I Γ.regionOpens)),
    IsCompact Q ∧ Disjoint Q Γ.spine ∧
    HasProbes o Γ.regionOpens Γ.spine Q A P Γ.stateNumber ∧
    ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ h →
      ∃ C : ℕ, ∀ N, ∀ L ∈ P N, (pieceLink L).variation h ≤ C * (N + 1)

variable [T2Space M]

/-- Two graph models of which the second has no larger genus, with compact sets off the first
graph movable into the second thickening, make the skein module finite-dimensional, given that
states span and are told apart. -/
theorem finite_skeinModule (hE : Module.finrank ℝ E = 3) {K : Type*} [Field K] {A : Kˣ}
    (Γ₁ Γ₂ : GraphModel o) (hd : Disjoint Γ₁.closedRegion Γ₂.closedRegion)
    (h₁ : Γ₁.IsConnectedGraph) (h₂ : Γ₂.IsConnectedGraph) (hg : Γ₂.genus ≤ Γ₁.genus)
    (hcarry : ∀ C, IsCompact C → Disjoint C Γ₁.spine → ∃ g : ℝ → M → M,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => g p.1 p.2) ∧ (∀ s, Injective (g s)) ∧
      (∀ s p, Injective (mfderiv I I (g s) p)) ∧ g 0 = id ∧
      (∀ s, g s '' Γ₁.spine = Γ₁.spine) ∧ g 1 '' C ⊆ Γ₂.region)
    (hspan : Γ₂.HasStateSpanning A) (hprobe : Γ₁.HasStateProbes A) :
    Module.Finite K (SkeinModule o K A) := by
  obtain ⟨k, φ, c, Q₂, S, hφ, hQ₂, hQ₂U, hS, hSQ, hSvar, hSspan⟩ := hspan
  obtain ⟨Q₁, P, hQ₁, hQ₁G, hP, hPvar⟩ := hprobe
  refine finite_of_probes (U₁ := Γ₁.regionOpens) (U₂ := Γ₂.regionOpens)
    (hd.mono Γ₁.region_subset_closedRegion Γ₂.region_subset_closedRegion) Γ₁.spine_subset_region
    (Γ₁.span_mk_disjoint_spine hE K A) hcarry hQ₁ hQ₁G hQ₂ hQ₂U hP hPvar hφ (fun N => (hS N).1)
    (D₂ := fun N => Γ₂.stateNumber (c * (N + 1))) (fun N => (hS N).2) hSQ hSvar hSspan
    Γ₁.one_le_stateNumber fun j => exists_frequently_stateNumber_le Γ₁ Γ₂ h₁ h₂ hg c j

end Canon.Skein.GraphModel
