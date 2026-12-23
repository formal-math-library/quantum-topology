import Mathlib.Topology.Covering.Basic
import Mathlib.Data.Countable.Small
import Mathlib.Topology.Bases

/-!
# Coverings of Hausdorff and of second countable spaces

A covering of a Hausdorff space is Hausdorff, and a connected covering of a second countable space
is second countable (Poincaré and Volterra): each
sheet meets countably many others, so countably many of them are linked to a given one, and these
cover. A second countable T₀ space is small.
-/

open Set Topology TopologicalSpace

namespace Canon

universe u v

variable {X : Type u} {M : Type v} [TopologicalSpace X] [TopologicalSpace M]

/-- The total space of a covering of a Hausdorff space is Hausdorff. -/
theorem t2Space_of_isCoveringMap [T2Space M] {p : X → M} (hp : IsCoveringMap p) : T2Space X :=
  ⟨fun a b h ↦ (em (p a = p b)).elim (hp.isSeparatedMap a b · h)
    fun hne ↦ separated_by_continuous hp.continuous hne⟩

/-- A connected covering of a second countable space is second countable. -/
theorem secondCountableTopology_of_isCoveringMap [SecondCountableTopology M] [PreconnectedSpace X]
    {p : X → M} (hp : IsCoveringMap p) : SecondCountableTopology X := by
  classical
  choose hd U hmU hUo hpU H hH using hp
  obtain ⟨J, hJc, hJ⟩ := TopologicalSpace.countable_cover_nhds fun m ↦ (hUo m).mem_nhds (hmU m)
  let ι := Σ m : J, p ⁻¹' {(m : M)}
  let g : ∀ a : ι, U a.1 → X := fun a u ↦ (H a.1).symm (u, a.2)
  have hg : ∀ a, IsOpenEmbedding (g a) := fun a ↦ by
    have := hd (a.1 : M)
    have hslice : IsOpenEmbedding fun u : U a.1 ↦ ((u, a.2) : U a.1 × p ⁻¹' {(a.1 : M)}) :=
      ⟨isEmbedding_prodMkLeft a.2, by
        rw [show range (fun u : U a.1 ↦ ((u, a.2) : U a.1 × p ⁻¹' {(a.1 : M)})) = univ ×ˢ {a.2} from
          Set.ext fun q ↦ ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨trivial, rfl⟩, fun hq ↦
            ⟨q.1, Prod.ext rfl hq.2.symm⟩⟩]
        exact isOpen_univ.prod (isOpen_discrete _)⟩
    exact (hpU _).isOpenEmbedding_subtypeVal.comp
      ((H a.1).symm.isOpenEmbedding.comp hslice)
  have hcover : ∀ z : X, ∃ a, z ∈ range (g a) := fun z ↦ by
    obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 (hJ.symm ▸ mem_univ (p z))
    refine ⟨⟨⟨m, hm⟩, (H m ⟨z, hzm⟩).2⟩, (H m ⟨z, hzm⟩).1, ?_⟩
    show ((H m).symm ((H m ⟨z, hzm⟩).1, (H m ⟨z, hzm⟩).2) : X) = z
    rw [Prod.mk.eta, Homeomorph.symm_apply_apply]
  have hsc : ∀ a, SecondCountableTopology (range (g a)) := fun a ↦
    (hg a).isEmbedding.toHomeomorph.symm.secondCountableTopology
  have hmeet : ∀ a, {b : ι | (range (g a) ∩ range (g b)).Nonempty}.Countable := fun a ↦ by
    have := hsc a
    have : Countable J := hJc.to_subtype
    have hm : ∀ m : J, {i : p ⁻¹' {(m : M)} |
        (range (g a) ∩ range (g (⟨m, i⟩ : ι))).Nonempty}.Countable := fun m ↦ by
      refine Set.PairwiseDisjoint.countable_of_isOpen
        (s := fun i ↦ (Subtype.val ⁻¹' range (g (⟨m, i⟩ : ι)) : Set (range (g a)))) ?_
        (fun i _ ↦ (hg ⟨m, i⟩).isOpen_range.preimage continuous_subtype_val) ?_
      · intro i _ j _ hij
        refine disjoint_left.2 fun z ↦ ?_
        rintro ⟨u, hu⟩ ⟨u', hu'⟩
        have := (H m).symm.injective (Subtype.ext (hu.trans hu'.symm) :
          (H m).symm (u, i) = (H m).symm (u', j))
        exact hij (congrArg Prod.snd this)
      · rintro i ⟨z, hza, hzi⟩
        exact ⟨⟨z, hza⟩, hzi⟩
    refine (countable_iUnion fun m : J ↦ (hm m).image fun i ↦ (⟨m, i⟩ : ι)).mono ?_
    rintro ⟨m, i⟩ hb
    exact mem_iUnion.2 ⟨m, i, hb, rfl⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨z₀⟩⟩
  · infer_instance
  obtain ⟨a₀, ha₀⟩ := hcover z₀
  let R : ℕ → Set ι := fun n ↦ Nat.rec {a₀}
    (fun _ s ↦ ⋃ a ∈ s, {b | (range (g a) ∩ range (g b)).Nonempty}) n
  have hR : ∀ n, (R n).Countable := fun n ↦ by
    induction n with
    | zero => exact countable_singleton _
    | succ n ih => exact ih.biUnion fun a _ ↦ hmeet a
  have : Countable (⋃ n, R n : Set ι) := (countable_iUnion hR).to_subtype
  set W := ⋃ a : (⋃ n, R n : Set ι), range (g a.1)
  have hW : IsClopen W := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun z hz ↦ ?_),
      isOpen_iUnion fun a ↦ (hg a.1).isOpen_range⟩
    obtain ⟨b, hb⟩ := hcover z
    refine ⟨range (g b), fun y hy hyW ↦ hz ?_, (hg b).isOpen_range, hb⟩
    obtain ⟨a, hya⟩ := mem_iUnion.1 hyW
    obtain ⟨n, hn⟩ := mem_iUnion.1 a.2
    exact mem_iUnion.2 ⟨⟨b, mem_iUnion.2 ⟨n + 1, mem_biUnion hn ⟨y, hya, hy⟩⟩⟩, hb⟩
  have := fun a : (⋃ n, R n : Set ι) ↦ hsc a.1
  refine secondCountableTopology_of_countable_cover (fun a : (⋃ n, R n : Set ι) ↦
    (hg a.1).isOpen_range) ((isClopen_iff.1 hW).resolve_left ?_)
  exact Nonempty.ne_empty ⟨z₀, mem_iUnion.2 ⟨⟨a₀, mem_iUnion.2 ⟨0, rfl⟩⟩, ha₀⟩⟩

/-- A second countable T₀ space is small in the lowest universe. -/
theorem small_of_secondCountableTopology [SecondCountableTopology X] [T0Space X] :
    Small.{0} X := by
  have := (countable_countableBasis X).to_subtype
  have : Small.{0} (countableBasis X) := Countable.toSmall _
  refine small_of_injective (β := Set (countableBasis X))
    (f := fun x ↦ {B | x ∈ (B : Set X)}) fun x y h ↦ ?_
  refine ((isBasis_countableBasis X).inseparable_iff.2 fun B hB ↦ ?_).eq
  exact Set.ext_iff.1 h ⟨B, hB⟩

end Canon
