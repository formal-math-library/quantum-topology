import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Card

/-!
# Components above small levels

A function on a compact locally path connected space has finitely many components where it is
positive, and above small levels it can be increased along connected sets. Then above every small
level it has as many components as where it is positive.

## Main results

* `Canon.eventually_ncard_superlevel_components`
-/

open Set Filter Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]
  {u : X → ℝ}

/-- Above small levels there are as many components as where the function is positive, if it
increases along connected sets from each point of small positive value. -/
theorem eventually_ncard_superlevel_components (hu : Continuous u)
    (hfin : (connectedComponentIn {x | 0 < u x} '' {x | 0 < u x}).Finite) {ε : ℝ} (hε : 0 < ε)
    (hinc : ∀ x, 0 < u x → u x < ε →
      ∃ t, IsPreconnected t ∧ x ∈ t ∧ (∀ z ∈ t, u x ≤ u z) ∧ ∃ z ∈ t, u x < u z) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (connectedComponentIn {x | δ ≤ u x} '' {x | δ ≤ u x}).Finite ∧
      (connectedComponentIn {x | δ ≤ u x} '' {x | δ ≤ u x}).ncard =
        (connectedComponentIn {x | 0 < u x} '' {x | 0 < u x}).ncard := by
  set M := {x | 0 < u x}
  have hMo : IsOpen M := isOpen_lt continuous_const hu
  rcases isEmpty_or_nonempty X with _ | _
  · exact .of_forall fun δ => by simp [Set.eq_empty_of_isEmpty]
  choose! p hpM hp using fun C (hC : C ∈ connectedComponentIn M '' M) => hC
  obtain ⟨ε₁, hε₁, hε₁ε, hpε⟩ :
      ∃ ε₁ > 0, ε₁ ≤ ε ∧ ∀ C ∈ connectedComponentIn M '' M, ε₁ ≤ u (p C) := by
    have h : ∀ᶠ e in 𝓝[>] (0 : ℝ),
        e ≤ ε ∧ ∀ C ∈ connectedComponentIn M '' M, e ≤ u (p C) :=
      Eventually.filter_mono nhdsWithin_le_nhds <| (eventually_le_nhds hε).and
        ((eventually_all_finite hfin).2 fun C hC => eventually_le_nhds (hpM C hC))
    obtain ⟨e, he, he'⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨e, he', he.1, he.2⟩
  -- the part above `ε₁` is joined to the points chosen
  obtain ⟨δ₀, hδ₀, hjoin⟩ : ∃ δ₀ > (0 : ℝ), ∀ δ ≤ δ₀, ∀ x, ε₁ ≤ u x →
      p (connectedComponentIn M x) ∈ connectedComponentIn {y | δ ≤ u y} x := by
    have hC : IsCompact {x | ε₁ ≤ u x} := (isClosed_le continuous_const hu).isCompact
    refine hC.induction_on (p := fun s => ∃ δ₀ > (0 : ℝ), ∀ δ ≤ δ₀, ∀ x ∈ s,
      p (connectedComponentIn M x) ∈ connectedComponentIn {y | δ ≤ u y} x)
      ⟨1, one_pos, fun δ _ x hx => absurd hx (notMem_empty x)⟩
      (fun s t hst ⟨a, ha, h⟩ => ⟨a, ha, fun δ hδ x hx => h δ hδ x (hst hx)⟩)
      (fun s t ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ => ⟨min a b, lt_min ha hb, fun δ hδ x hx => hx.elim
        (h1 δ (hδ.trans (min_le_left _ _)) x) (h2 δ (hδ.trans (min_le_right _ _)) x)⟩)
      fun y hy => ?_
    have hyM : y ∈ M := hε₁.trans_le hy
    have hC := mem_image_of_mem (connectedComponentIn M) hyM
    obtain ⟨γ, hγ⟩ := ((hMo.connectedComponentIn).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hyM)).joinedIn _ (mem_connectedComponentIn hyM)
      (p (connectedComponentIn M y))
      ((hp _ hC).subset (mem_connectedComponentIn (hpM _ hC)))
    obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (hu.comp γ.continuous).continuousOn
    set m := u (γ q)
    have hm : 0 < m := (connectedComponentIn_subset M y (hγ q) : γ q ∈ M)
    have hy' : {z | m / 2 < u z} ∈ 𝓝 y :=
      (isOpen_lt continuous_const hu).mem_nhds (lt_of_lt_of_le (half_lt_self hm)
        ((hq (mem_univ (0 : unitInterval))).trans_eq (congrArg u γ.source)))
    obtain ⟨V, ⟨hVy, hV⟩, hVsub⟩ := (path_connected_basis y).mem_iff.1 hy'
    refine ⟨V, mem_nhdsWithin_of_mem_nhds hVy, m / 2, half_pos hm, fun δ hδ x hx => ?_⟩
    have hVM : V ⊆ M := fun z hz => (half_pos hm).trans (hVsub hz)
    rw [connectedComponentIn_eq (hV.isConnected.isPreconnected.subset_connectedComponentIn
      (mem_of_mem_nhds hVy) hVM hx) |>.symm]
    refine ((isPreconnected_range γ.continuous).union y γ.source_mem_range (mem_of_mem_nhds hVy)
      hV.isConnected.isPreconnected).subset_connectedComponentIn (.inr hx)
      (union_subset (range_subset_iff.2 fun r => ?_) fun z hz => ?_) (.inl γ.target_mem_range)
    · exact hδ.trans ((half_le_self hm.le).trans (hq (mem_univ r)))
    · exact hδ.trans (hVsub hz).le
  filter_upwards [Ioc_mem_nhdsGT (lt_min hε₁ hδ₀)] with δ hδ
  set C := {x | δ ≤ u x}
  have hCM : C ⊆ M := fun x hx => hδ.1.trans_le hx
  -- each component reaches the points chosen
  have hreach : ∀ x ∈ C,
      p (connectedComponentIn M x) ∈ connectedComponentIn C x := by
    intro x hx
    have hD : IsCompact (connectedComponentIn C x) := by
      rw [connectedComponentIn_eq_image hx]
      have hCc : IsClosed C := isClosed_le continuous_const hu
      exact (hCc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent).isCompact
    obtain ⟨y, hy, hmax⟩ := hD.exists_isMaxOn ⟨x, mem_connectedComponentIn hx⟩ hu.continuousOn
    have hyC : δ ≤ u y := connectedComponentIn_subset C x hy
    have hy1 : ε₁ ≤ u y := by
      by_contra! hlt
      obtain ⟨t, ht, hyt, hge, z, hz, hgt⟩ := hinc y (hδ.1.trans_le hyC) (hlt.trans_le hε₁ε)
      refine hgt.not_ge (hmax ?_)
      rw [connectedComponentIn_eq hy]
      exact ht.subset_connectedComponentIn hyt (fun w hw => hyC.trans (hge w hw)) hz
    rw [connectedComponentIn_eq hy,
      connectedComponentIn_eq (connectedComponentIn_mono x hCM hy)]
    exact hjoin δ (hδ.2.trans (min_le_right _ _)) y hy1
  set T := connectedComponentIn C '' C
  set S := connectedComponentIn M '' M
  let back : Set X → Set X := fun K => connectedComponentIn C (p K)
  have hbij : BijOn back S T := by
    refine ⟨fun K hK => mem_image_of_mem _
      ((hδ.2.trans (min_le_left _ _)).trans (hpε K hK)), fun K hK K' hK' h => ?_, ?_⟩
    · have hKC : p K ∈ C := (hδ.2.trans (min_le_left _ _)).trans (hpε K hK)
      have hm : p K ∈ connectedComponentIn C (p K') :=
        (show connectedComponentIn C (p K) = connectedComponentIn C (p K') from h).subset
          (mem_connectedComponentIn hKC)
      rw [← hp K hK, ← hp K' hK']
      exact (connectedComponentIn_eq (connectedComponentIn_mono _ hCM hm)).symm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨connectedComponentIn M x, mem_image_of_mem _ (hCM hx),
        (connectedComponentIn_eq (hreach x hx)).symm⟩
  refine ⟨hbij.image_eq ▸ hfin.image _, ?_⟩
  rw [← hbij.image_eq, hbij.injOn.ncard_image]

end Canon
