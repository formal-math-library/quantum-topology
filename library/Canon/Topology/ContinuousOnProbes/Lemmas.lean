import Canon.Topology.ContinuousOnProbes
import Mathlib.Topology.Connected.PathConnected

universe u v w

namespace Topology

variable {α : Type u} {β : Type v} {γ : Type w}
  [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

/-- The definition read with the probe applied pointwise, the form in which a structure field
states it. -/
theorem continuousOnProbes_iff (f : α → β) :
    ContinuousOnProbes f ↔ ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (p : C(K, α)), Continuous fun t ↦ f (p t) :=
  Iff.rfl

/-- Plain continuity implies continuity on compact Hausdorff probes. -/
theorem _root_.Continuous.continuousOnProbes {f : α → β} (hf : Continuous f) :
    ContinuousOnProbes f :=
  fun _ _ _ _ p ↦ hf.comp p.continuous

/-- On a compactly generated domain, continuity on compact Hausdorff probes is plain
continuity. -/
theorem ContinuousOnProbes.continuous [CompactlyGeneratedSpace α] {f : α → β}
    (hf : ContinuousOnProbes f) : Continuous f :=
  continuous_from_compactlyGeneratedSpace f fun K _ _ _ g hg ↦ hf K ⟨g, hg⟩

/-- On a compactly generated domain the two notions agree. -/
theorem continuousOnProbes_iff_continuous [CompactlyGeneratedSpace α] {f : α → β} :
    ContinuousOnProbes f ↔ Continuous f :=
  ⟨ContinuousOnProbes.continuous, Continuous.continuousOnProbes⟩

/-- On a Hausdorff, weakly locally compact domain (in particular a locally compact Hausdorff
one) the two notions agree. -/
theorem continuousOnProbes_iff_continuous_of_locallyCompact [WeaklyLocallyCompactSpace α]
    [T2Space α] {f : α → β} : ContinuousOnProbes f ↔ Continuous f :=
  continuousOnProbes_iff_continuous

/-- On a sequential domain (for instance a metrizable one) the two notions agree. -/
theorem continuousOnProbes_iff_continuous_of_sequential [SequentialSpace α] {f : α → β} :
    ContinuousOnProbes f ↔ Continuous f :=
  continuousOnProbes_iff_continuous

/-- Continuity on probes is continuity out of the compactly generated refinement of the
topology of `α`, Mathlib's `TopologicalSpace.compactlyGenerated` at the universe of `α`. -/
theorem continuousOnProbes_iff_continuous_compactlyGenerated {f : α → β} :
    ContinuousOnProbes f ↔
      @Continuous α β (TopologicalSpace.compactlyGenerated.{u} α) _ f := by
  constructor
  · intro hf
    exact continuous_from_compactlyGenerated f fun S g ↦ hf S g
  · intro hf K _ _ _ p
    let S : CompHaus.{u} := CompHaus.of K
    let F : (Σ (i : (S : CompHaus.{u}) × C(S, α)), i.fst) → α := fun x ↦ x.1.2 x.2
    have h1 : @Continuous _ α _ (TopologicalSpace.compactlyGenerated.{u} α) F :=
      continuous_coinduced_rng
    have h2 := continuous_sigmaMk (σ := fun i : (S : CompHaus.{u}) × C(S, α) ↦ i.fst)
      (i := ⟨S, p⟩)
    have h3 := @Continuous.comp _ _ α _ _ (TopologicalSpace.compactlyGenerated.{u} α) _ F h1 h2
    exact @Continuous.comp _ α β _ (TopologicalSpace.compactlyGenerated.{u} α) _ _ f hf h3

/-- Precomposition with a continuous map keeps continuity on probes. -/
theorem ContinuousOnProbes.comp_continuous {δ : Type u} [TopologicalSpace δ] {f : α → β}
    {g : δ → α} (hf : ContinuousOnProbes f) (hg : Continuous g) : ContinuousOnProbes (f ∘ g) :=
  fun K _ _ _ p ↦ hf K ⟨g ∘ p, hg.comp p.continuous⟩

/-- Postcomposition with a continuous map keeps continuity on probes. -/
theorem ContinuousOnProbes.continuous_comp {f : α → β} {g : β → γ} (hf : ContinuousOnProbes f)
    (hg : Continuous g) : ContinuousOnProbes (g ∘ f) :=
  fun K _ _ _ p ↦ hg.comp (hf K p)

/-- Two maps continuous on probes give a pair map continuous on probes. -/
theorem ContinuousOnProbes.prodMk {f : α → β} {g : α → γ} (hf : ContinuousOnProbes f)
    (hg : ContinuousOnProbes g) : ContinuousOnProbes fun a ↦ (f a, g a) :=
  fun K _ _ _ p ↦ (hf K p).prodMk (hg K p)

/-- A map continuous on probes with values in a subtype stays so when corestricted. -/
theorem ContinuousOnProbes.subtype_mk {P : β → Prop} {f : α → β} (hf : ContinuousOnProbes f)
    (h : ∀ a, P (f a)) : ContinuousOnProbes fun a ↦ (⟨f a, h a⟩ : Subtype P) :=
  fun K _ _ _ p ↦ (hf K p).subtype_mk _

/-- A map continuous on compact Hausdorff probes is continuous along every path: the unit interval
is such a probe (lifted to the universe of the domain). -/
theorem ContinuousOnProbes.comp_path {f : α → β} (hf : ContinuousOnProbes f) {x y : α}
    (q : Path x y) : Continuous fun t ↦ f (q t) := by
  let p : C(ULift.{u} unitInterval, α) :=
    ⟨fun t ↦ q t.down, q.continuous.comp continuous_uliftDown⟩
  exact (hf (ULift.{u} unitInterval) p).comp continuous_uliftUp

/-- A map continuous on compact Hausdorff probes sends joined points to joined points. -/
theorem ContinuousOnProbes.joined {f : α → β} (hf : ContinuousOnProbes f) {x y : α}
    (h : Joined x y) : Joined (f x) (f y) :=
  let q := h.somePath
  ⟨⟨⟨fun t ↦ f (q t), hf.comp_path q⟩, by simp, by simp⟩⟩

end Topology
