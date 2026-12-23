import Canon.Topology.Homotopy.WellPointed
import Mathlib.Analysis.Real.Cardinality

namespace ContinuousMap.NDRPair.WideningProbe

open Topology unitInterval

/-- A type synonym of `α`, to carry the cocountable topology.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.20.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-neighborhood-deformation-retract-pair. -/
def Cocountable (α : Type*) := α

/-- The cocountable topology: a set is open if it is empty or has countable complement.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.20.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-neighborhood-deformation-retract-pair. -/
@[instance_reducible]
def Cocountable.topologicalSpace (α : Type*) : TopologicalSpace (Cocountable α) where
  IsOpen s := s.Nonempty → sᶜ.Countable
  isOpen_univ _ := by
    rw [Set.compl_univ]
    exact Set.countable_empty
  isOpen_inter s t := by
    rintro hs ht ⟨x, hxs, hxt⟩
    rw [Set.compl_inter]
    exact (hs ⟨x, hxs⟩).union (ht ⟨x, hxt⟩)
  isOpen_sUnion := by
    rintro s h ⟨x, t, hts, hzt⟩
    rw [Set.compl_sUnion]
    exact Set.Countable.mono (Set.sInter_subset_of_mem (Set.mem_image_of_mem _ hts))
      (h t hts ⟨x, hzt⟩)

attribute [local instance] Cocountable.topologicalSpace

namespace Cocountable

variable {α : Type*}

/-- The identity equivalence from `α` to `Cocountable α`.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.20.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-neighborhood-deformation-retract-pair. -/
def of : α ≃ Cocountable α := Equiv.refl α

/-- The open sets of the cocountable topology.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.20.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-neighborhood-deformation-retract-pair. -/
theorem isOpen_iff {s : Set (Cocountable α)} : IsOpen s ↔ s.Nonempty → sᶜ.Countable := Iff.rfl

/-- The closed sets of the cocountable topology are the whole space and the countable
sets.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.20.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-neighborhood-deformation-retract-pair. -/
theorem isClosed_iff {s : Set (Cocountable α)} : IsClosed s ↔ s = Set.univ ∨ s.Countable := by
  simp only [← isOpen_compl_iff, isOpen_iff, compl_compl, imp_iff_not_or,
    Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff]

/-- A countable subset `C` of a compact set is finite (the open sets `Cᶜ ∪ F`, `F`
finite, form a directed cover).


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.20.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-neighborhood-deformation-retract-pair. -/
theorem finite_of_countable_subset_isCompact {K C : Set (Cocountable α)} (hK : IsCompact K)
    (hC : C.Countable) (hCK : C ⊆ K) : C.Finite := by
  classical
  obtain ⟨F, hF⟩ := hK.elim_directed_cover (fun F : Finset (Cocountable α) => Cᶜ ∪ ↑F)
    (fun F => isOpen_iff.2 fun _ => hC.mono (by
      intro x
      simp only [Set.compl_union, compl_compl, Set.mem_inter_iff, Set.mem_compl_iff,
        Finset.mem_coe]
      tauto))
    (fun x _ => Set.mem_iUnion.2 ⟨{x}, Or.inr (Finset.mem_singleton_self x)⟩)
    (fun F G => ⟨F ∪ G, by
      intro x
      simp only [Set.mem_union, Set.mem_compl_iff, Finset.mem_coe, Finset.coe_union]
      tauto, by
      intro x
      simp only [Set.mem_union, Set.mem_compl_iff, Finset.mem_coe, Finset.coe_union]
      tauto⟩)
  refine F.finite_toSet.subset fun x hx => ?_
  rcases hF (hCK hx) with h | h
  · exact absurd hx h
  · exact h

/-- Compact subsets of the cocountable topology are finite.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.20.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-neighborhood-deformation-retract-pair. -/
theorem finite_of_isCompact {K : Set (Cocountable α)} (hK : IsCompact K) : K.Finite := by
  by_contra h
  let f : ℕ → Cocountable α := fun n => (Set.Infinite.natEmbedding K h n : Cocountable α)
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Set.Infinite.natEmbedding K h).injective
  exact Set.infinite_range_of_injective hf <| finite_of_countable_subset_isCompact hK
    (Set.countable_range f) (by rintro _ ⟨n, rfl⟩; exact Subtype.prop _)

end Cocountable

/-- The cocountable line is not compactly generated: `[0, ∞)` meets the image of every
compact Hausdorff probe in a finite, hence closed, set, and it is neither countable nor everything,
so it is not closed.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.20.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-neighborhood-deformation-retract-pair. -/
theorem not_compactlyGeneratedSpace_cocountable :
    ¬ CompactlyGeneratedSpace (Cocountable ℝ) := by
  intro h
  have hc : IsClosed (Cocountable.of '' Set.Ici (0 : ℝ)) :=
    UCompactlyGeneratedSpace.isClosed fun S g => by
      have hg : g ⁻¹' (Cocountable.of '' Set.Ici (0 : ℝ)) =
          g ⁻¹' (Cocountable.of '' Set.Ici (0 : ℝ) ∩ Set.range g) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_range, exists_apply_eq_apply,
          and_true]
      rw [hg]
      exact (Cocountable.isClosed_iff.2 (Or.inr
        ((Cocountable.finite_of_isCompact (isCompact_range g.continuous)).subset
          Set.inter_subset_right).countable)).preimage g.continuous
  rcases Cocountable.isClosed_iff.1 hc with hu | hc
  · have : Cocountable.of (-1 : ℝ) ∈ Cocountable.of '' Set.Ici (0 : ℝ) := hu ▸ Set.mem_univ _
    obtain ⟨x, hx, hx'⟩ := this
    linarith [Set.mem_Ici.1 hx, Cocountable.of.injective hx']
  · apply Cardinal.not_countable_real
    have h1 : (Set.Ici (0 : ℝ)).Countable := by
      simpa only [Equiv.symm_image_image] using hc.image Cocountable.of.symm
    have h2 : (Set.Iic (0 : ℝ)).Countable := by
      have := h1.image Neg.neg
      simpa only [Set.image_neg_eq_neg, Set.neg_Ici, neg_zero] using this
    simpa only [Set.Ici_union_Iic] using h1.union h2

/-- For every space `Y`, the representation of `(Y × I, Y × {0})` as an NDR pair with
`u(y, s) = s` and `h(t, (y, s)) = (y, (1 - t) s)`.


Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.20.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-neighborhood-deformation-retract-pair. -/
noncomputable def prodIntervalNDR (Y : Type*) [TopologicalSpace Y] :
    ContinuousMap.NDRPair {p : Y × I | p.2 = 0} where
  u := ContinuousMap.snd
  h := ⟨fun p ↦ (p.2.1, ⟨(1 - (p.1 : ℝ)) * p.2.2, mul_nonneg (sub_nonneg.2 p.1.2.2) p.2.2.2.1,
      mul_le_one₀ (by linarith [p.1.2.1]) p.2.2.2.1 p.2.2.2.2⟩),
    (continuous_snd.fst).prodMk
      ((by fun_prop : Continuous fun p : I × (Y × I) ↦ (1 - (p.1 : ℝ)) * p.2.2).subtype_mk _)⟩
  preimage_u_zero := rfl
  h_zero x := Prod.ext rfl (Subtype.ext (by
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, one_mul]))
  h_of_mem t a ha := by
    refine Prod.ext rfl (Subtype.ext ?_)
    have ha' : ((a.2 : I) : ℝ) = 0 := congrArg Subtype.val (show a.2 = 0 from ha)
    simp only [ContinuousMap.coe_mk, ha', mul_zero]
  h_one_mem x _ := Subtype.ext (by
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, Set.Icc.coe_zero])

/-- The probe. `X = ℝ_cc × I` (the cocountable line times the interval) and `A = ℝ_cc × {0}`:
`(X, A)` is an NDR pair in the sense of `ContinuousMap.NDRPair` (with `u(x, s) = s`,
`h(t, (x, s)) = (x, (1 - t) s)`); `A` is neither empty nor all of `X`; and `X` is not compactly
generated, the standing assumption of a standard definition.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.20.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-neighborhood-deformation-retract-pair. -/
theorem cocountable_prod_interval :
    Nonempty (ContinuousMap.NDRPair {p : Cocountable ℝ × I | p.2 = 0}) ∧
      (Cocountable.of (0 : ℝ), (0 : I)) ∈ {p : Cocountable ℝ × I | p.2 = 0} ∧
      (Cocountable.of (0 : ℝ), (1 : I)) ∉ {p : Cocountable ℝ × I | p.2 = 0} ∧
      ¬ CompactlyGeneratedSpace (Cocountable ℝ × I) := by
  refine ⟨⟨prodIntervalNDR _⟩, rfl, fun h => one_ne_zero (α := I) h, fun h => ?_⟩
  have hq : IsQuotientMap (Prod.fst : Cocountable ℝ × I → Cocountable ℝ) := isQuotientMap_fst
  exact not_compactlyGeneratedSpace_cocountable
    (compactlyGeneratedSpace_of_coinduced (X := Cocountable ℝ × I) hq.continuous hq.eq_coinduced)

/-- The standard case: `X = I × I` is compactly generated, and `(I × I, I × {0})` is an NDR pair
by the same representation.

Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 6.20.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-neighborhood-deformation-retract-pair. -/
theorem interval_prod_interval :
    Nonempty (ContinuousMap.NDRPair {p : I × I | p.2 = 0}) ∧ CompactlyGeneratedSpace (I × I) :=
  ⟨⟨prodIntervalNDR I⟩, inferInstance⟩

end ContinuousMap.NDRPair.WideningProbe
