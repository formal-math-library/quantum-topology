import Canon.Topology.Algebra.HuberRing.PowerBoundedSubring
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Algebra.OpenSubgroup

noncomputable section

namespace PowerBoundedSubringBooleanSequences

open Filter Topology

/-- Every element of `ℕ → ZMod 2` is idempotent (a Boolean ring).

See more: scholze-torsion-locally-symmetric, p. 11, footnote 2.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem isIdempotentElem_boolSeq (x : ℕ → ZMod 2) : IsIdempotentElem x := by
  have h : ∀ a : ZMod 2, a * a = a := by decide
  exact funext fun i => h (x i)

/-- `ℕ → ZMod 2` with the product topology is non-archimedean: a neighbourhood of `0`
contains a set `{f | ∀ i ∈ s, f i = 0}` with `s` finite, an open additive subgroup.

See more: scholze-torsion-locally-symmetric, p. 11, footnote 2.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem nonarchimedeanRing_boolSeq : NonarchimedeanRing (ℕ → ZMod 2) :=
  { is_nonarchimedean := fun U hU => by
      rw [nhds_pi, Filter.mem_pi] at hU
      obtain ⟨s, hs, t, ht, hst⟩ := hU
      refine ⟨{ carrier := s.pi fun _ => {0}
                add_mem' := fun {a b} ha hb i hi => ?_
                zero_mem' := fun i _ => rfl
                neg_mem' := fun {a} ha i hi => ?_
                isOpen' := isOpen_set_pi hs fun _ _ => isOpen_discrete _ }, ?_⟩
      · show a i + b i = 0
        rw [ha i hi, hb i hi, add_zero]
      · show -a i = 0
        rw [ha i hi, neg_zero]
      · intro f hf
        apply hst
        intro i hi
        have h0 : (0 : ZMod 2) ∈ t i := mem_of_mem_nhds (ht i)
        rw [hf i hi]
        exact h0 }

/-- `ℕ → ZMod 2` with the product topology is not a Huber ring: it has no ring of definition.

See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 2.2.1.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem not_isHuberRing_boolSeq : ¬ IsHuberRing (ℕ → ZMod 2) := by
  intro h
  obtain ⟨A₀, hA₀, I, -, hI⟩ := h.exists_isRingOfDefinition
  obtain ⟨hopen, hbasis⟩ := isAdic_iff.mp hI
  have hsub : ∀ s ∈ 𝓝 (0 : A₀), (I : Set A₀) ⊆ s := by
    intro s hs a ha
    obtain ⟨n, hn⟩ := hbasis s hs
    apply hn
    rcases n with _ | n
    · rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    · have ha' : IsIdempotentElem a :=
        Subtype.ext (isIdempotentElem_boolSeq (a : ℕ → ZMod 2))
      rw [← ha'.pow_succ_eq n]
      exact Ideal.pow_mem_pow ha _
  have hIo : IsOpen (Subtype.val '' (I : Set A₀)) :=
    hA₀.isOpenMap_subtype_val _ (by simpa using hopen 1)
  have hmem : Subtype.val '' (I : Set A₀) ∈ 𝓝 (0 : ℕ → ZMod 2) :=
    hIo.mem_nhds ⟨0, I.zero_mem, rfl⟩
  have htend : Tendsto (fun j : ℕ => (fun k : ℕ => if k = j then (1 : ZMod 2) else 0)) atTop
      (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with j hj
    show (0 : ℕ → ZMod 2) i = if i = j then (1 : ZMod 2) else 0
    rw [if_neg (ne_of_lt hj)]
    rfl
  obtain ⟨j, a, ha, hja⟩ := (htend.eventually hmem).exists
  have hcont : Continuous fun g : A₀ => (g : ℕ → ZMod 2) j :=
    (continuous_apply j : Continuous fun p : ℕ → ZMod 2 => p j).comp continuous_subtype_val
  have hW : {g : A₀ | (g : ℕ → ZMod 2) j = 0} ∈ 𝓝 (0 : A₀) := by
    refine IsOpen.mem_nhds ?_ rfl
    exact (isOpen_discrete {(0 : ZMod 2)}).preimage hcont
  have h0 : (a : ℕ → ZMod 2) j = 0 := hsub _ hW ha
  rw [hja] at h0
  dsimp only at h0
  rw [if_pos rfl] at h0
  exact absurd h0 (by decide)

/-- `powerBoundedSubring` is formed at `ℕ → ZMod 2` with the product topology, a non-archimedean
ring that is not a Huber ring (`not_isHuberRing_boolSeq`), outside the source's regime, and there
it is the whole ring: the powers of an idempotent `x` are `1` and `x`, and `U ∩ (· * x)⁻¹' U`
serves for a neighbourhood `U` of `0`.
See more: scholze-torsion-locally-symmetric, p. 11, footnote 2.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem exists_nonarchimedeanRing_powerBoundedSubring_boolSeq_eq_top :
    ∃ _ : NonarchimedeanRing (ℕ → ZMod 2), powerBoundedSubring (ℕ → ZMod 2) = ⊤ := by
  refine ⟨nonarchimedeanRing_boolSeq, eq_top_iff.mpr fun x _ => ?_⟩
  show IsPowerBounded x
  intro U hU
  have hx : (· * x) ⁻¹' U ∈ 𝓝 (0 : ℕ → ZMod 2) := by
    have h := (continuous_mul_const x).tendsto 0
    rw [zero_mul] at h
    exact h hU
  refine ⟨U ∩ (· * x) ⁻¹' U, inter_mem hU hx, ?_⟩
  rintro v ⟨hvU, hvx⟩ _ ⟨n, rfl⟩
  dsimp only
  rcases n with _ | n
  · rwa [pow_zero, mul_one]
  · rw [(isIdempotentElem_boolSeq x).pow_succ_eq n]
    exact hvx

/-- The source's hypothesis fails at that same ring: `ℕ → ZMod 2` is not a Huber ring, so not an
affinoid algebra of a cover of a rigid-analytic variety; yet it is non-archimedean and
`powerBoundedSubring` is formed there.
See more: scholze-torsion-locally-symmetric, p. 11, footnote 2.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem nonarchimedeanRing_and_not_isHuberRing_boolSeq :
    NonarchimedeanRing (ℕ → ZMod 2) ∧ ¬ IsHuberRing (ℕ → ZMod 2) :=
  ⟨nonarchimedeanRing_boolSeq, not_isHuberRing_boolSeq⟩

/-- In a Huber ring, `0` has a basis of neighbourhoods that are additive subgroups, the
images in `A` of the powers `Iⁿ` of an ideal of definition `I` of a ring of definition `A₀`.

See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 2.2.1.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem exists_addSubgroup_nhds_subset {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsHuberRing A] :
    ∀ U ∈ 𝓝 (0 : A), ∃ G : AddSubgroup A, (G : Set A) ∈ 𝓝 (0 : A) ∧ (G : Set A) ⊆ U := by
  obtain ⟨A₀, hA₀, I, -, hI⟩ := IsHuberRing.exists_isRingOfDefinition (A := A)
  obtain ⟨hopen, hbasis⟩ := isAdic_iff.mp hI
  intro U hU
  have hU' : Subtype.val ⁻¹' U ∈ 𝓝 (0 : A₀) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨n, hn⟩ := hbasis _ hU'
  refine ⟨(I ^ n).toAddSubgroup.map A₀.subtype.toAddMonoidHom, ?_, ?_⟩
  · rw [AddSubgroup.coe_map]
    exact (hA₀.isOpenMap_subtype_val _ (hopen n)).mem_nhds ⟨0, (I ^ n).zero_mem, rfl⟩
  · rw [AddSubgroup.coe_map]
    rintro _ ⟨a, ha, rfl⟩
    exact hn ha

/-- The printed case: a Huber ring, in particular an affinoid algebra of the source, is
non-archimedean, so `powerBoundedSubring A` is formed at every such `A`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 2.2.8.
Catalogue: nt-not-ring-of-power-bounded-elements. -/
theorem nonarchimedeanRing_of_isHuberRing {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsHuberRing A] : NonarchimedeanRing A :=
  { toIsTopologicalRing := inferInstance
    is_nonarchimedean := fun U hU => by
      obtain ⟨G, hG0, hGU⟩ := exists_addSubgroup_nhds_subset U hU
      exact ⟨⟨G, AddSubgroup.isOpen_of_mem_nhds G hG0⟩, hGU⟩ }

end PowerBoundedSubringBooleanSequences
