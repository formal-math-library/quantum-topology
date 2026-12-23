import Canon.Published2.OrderComplex
import Canon.Published2.ReducedEuler
import Canon.Topology.PiecewiseLinear.Shadow.StateSum
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Tests for the reduced Euler characteristic

It is the Euler characteristic of the realisation minus one.  The Möbius function of a partially
ordered set is the reduced Euler characteristic of the order complex of the open interval.
-/

namespace Published2.ReducedEulerTests

open OrderComplex

/-- The reduced Euler characteristic of a finite complex is its Euler characteristic minus one. -/
theorem reducedEulerChar_eq_eulerChar_sub_one {V : Type*} [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) :
    reducedEulerChar K = (Geometry.SimplicialComplex.onFinsupp K).eulerChar - 1 := by
  have h0 : (∅ : Finset V) ∉ K.faces := fun h => (K.isRelLowerSet_faces h).1.ne_empty rfl
  have hinj : Function.Injective fun v : V => Finsupp.single v (1 : ℝ) :=
    Finsupp.single_left_injective one_ne_zero
  rw [reducedEulerChar, finsum_mem_insert _ h0 hK, Geometry.SimplicialComplex.eulerChar,
    finsum_set_coe_eq_finsum_mem (Geometry.SimplicialComplex.onFinsupp K).faces
      (f := fun s => (-1 : ℤ) ^ (s.card + 1))]
  change _ = ∑ᶠ s ∈ Finset.image (fun v : V => Finsupp.single v (1 : ℝ)) '' K.faces,
    (-1 : ℤ) ^ (s.card + 1) - 1
  rw [finsum_mem_image (Finset.image_injective hinj).injOn]
  simp_rw [Finset.card_image_of_injective _ hinj]
  rw [Finset.card_empty]
  ring

/-- Example.  The reduced Euler characteristic of the `0`-sphere, a pair of points, is one. -/
theorem reducedEulerChar_pair (K : PreAbstractSimplicialComplex Bool)
    (hK : K.faces = {{false}, {true}}) : reducedEulerChar K = 1 := by
  rw [reducedEulerChar, hK, finsum_mem_insert _ (by decide) (by simp),
    finsum_mem_insert _ (by decide) (by simp), finsum_mem_singleton]
  rfl

section Hall

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] {x y : P}

open Classical in
/-- The chains in an open interval, the empty one included. -/
noncomputable def chains (x y : P) : Finset (Finset P) :=
  (Finset.Ioo x y).powerset.filter fun C => IsChain (· ≤ ·) (C : Set P)

/-- The reduced Euler characteristic of the order complex is the signed count of the chains. -/
theorem reducedEulerChar_orderComplex (x y : P) :
    reducedEulerChar (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex =
      ∑ C ∈ chains x y, (-1) ^ (C.card + 1) := by
  classical
  have h : (chains x y : Set (Finset P)) = Finset.map (Function.Embedding.subtype _) ''
      insert ∅ (orderComplex (Set.Ioo x y)).faces := by
    ext C
    constructor
    · intro hC
      obtain ⟨hC1, hC2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hC)
      have hm : ∀ w ∈ C, w ∈ Set.Ioo x y := fun w hw =>
        Finset.mem_Ioo.1 (Finset.mem_powerset.1 hC1 hw)
      refine ⟨C.subtype (· ∈ Set.Ioo x y), ?_, Finset.subtype_map_of_mem hm⟩
      rcases (C.subtype (· ∈ Set.Ioo x y)).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun a ha b hb hab => hC2 (Finset.mem_subtype.1 ha)
          (Finset.mem_subtype.1 hb) fun h => hab (Subtype.ext h)⟩
    · rintro ⟨s, hs, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun w hw => ?_, ?_⟩
      · obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hw
        exact Finset.mem_Ioo.2 w.2
      · have hs' : IsChain (· ≤ ·) (s : Set (Set.Ioo x y)) :=
          hs.elim (fun h => by simp [h]) fun h => h.2
        rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact hs' ha hb fun h => hab (h ▸ rfl)
  rw [← finsum_mem_coe_finset, h, finsum_mem_image (Finset.map_injective _).injOn]
  simp_rw [Finset.card_map]
  rfl

/-- The signed count of the chains, sorted by their greatest elements. -/
theorem sum_chains (x y : P) : ∑ C ∈ chains x y, (-1 : ℤ) ^ (C.card + 1) =
    -1 - ∑ z ∈ Finset.Ioo x y, ∑ C ∈ chains x z, (-1) ^ (C.card + 1) := by
  classical
  have h0 : ∅ ∈ chains x y := Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩
  have hlt {z : P} {C : Finset P} (hC : C ∈ chains x z) {w : P} (hw : w ∈ C) : x < w ∧ w < z :=
    Finset.mem_Ioo.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hC).1 hw)
  rw [← Finset.add_sum_erase _ _ h0, Finset.sum_sigma', sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine (Finset.sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨z, C⟩ hp
    obtain ⟨hz, hC⟩ := Finset.mem_sigma.1 hp
    refine Finset.mem_erase.2 ⟨Finset.insert_ne_empty _ _, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
    · refine Finset.mem_powerset.2 (Finset.insert_subset hz fun w hw => ?_)
      exact Finset.mem_Ioo.2 ⟨(hlt hC hw).1, (hlt hC hw).2.trans (Finset.mem_Ioo.1 hz).2⟩
    · rw [Finset.coe_insert]
      exact (Finset.mem_filter.1 hC).2.insert fun w hw _ => Or.inr (hlt hC hw).2.le
  · rintro ⟨z, C⟩ hp ⟨z', C'⟩ hp' h
    have hC := (Finset.mem_sigma.1 hp).2
    have hC' := (Finset.mem_sigma.1 hp').2
    obtain rfl : z = z' := by
      by_contra hne
      have h1 := (Finset.mem_insert.1 (h.le (Finset.mem_insert_self z C))).resolve_left hne
      have h2 := (Finset.mem_insert.1 (h.ge (Finset.mem_insert_self z' C'))).resolve_left
        (Ne.symm hne)
      exact lt_asymm (hlt hC' h1).2 (hlt hC h2).2
    have h' := congrArg (Finset.erase · z) h
    dsimp only at h'
    rw [Finset.erase_insert fun h => (hlt hC h).2.false,
      Finset.erase_insert fun h => (hlt hC' h).2.false] at h'
    exact congrArg (Sigma.mk z) h'
  · intro C hC
    obtain ⟨hne, hC⟩ := Finset.mem_erase.1 hC
    obtain ⟨hC1, hC2⟩ := Finset.mem_filter.1 hC
    obtain ⟨z, hz⟩ := C.exists_maximal (Finset.nonempty_iff_ne_empty.2 hne)
    refine ⟨⟨z, C.erase z⟩, Finset.mem_sigma.2 ⟨Finset.mem_powerset.1 hC1 hz.1,
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun w hw => ?_, ?_⟩⟩, Finset.insert_erase hz.1⟩
    · obtain ⟨hwz, hw⟩ := Finset.mem_erase.1 hw
      refine Finset.mem_Ioo.2 ⟨(hlt hC hw).1, lt_of_le_of_ne ?_ hwz⟩
      exact (hC2 hw hz.1 hwz).elim id fun h => hz.2 hw h
    · exact hC2.mono (Finset.coe_subset.2 (Finset.erase_subset z C))
  · rintro ⟨z, C⟩ hp
    have hC := (Finset.mem_sigma.1 hp).2
    rw [Finset.card_insert_of_notMem fun h => (hlt hC h).2.false, pow_succ _ (C.card + 1),
      mul_neg_one]

/-- **Philip Hall's theorem**: the Möbius function is the reduced Euler characteristic of the order
complex of the open interval. -/
theorem mu_eq_reducedEulerChar [DecidableEq P] (h : x < y) :
    IncidenceAlgebra.mu ℤ x y =
      reducedEulerChar (orderComplex (Set.Ioo x y)).toPreAbstractSimplicialComplex := by
  rw [reducedEulerChar_orderComplex]
  induction hn : (Finset.Ioo x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne h.ne, ← Finset.Ioo_insert_left h,
      Finset.sum_insert Finset.left_notMem_Ioo, IncidenceAlgebra.mu_self, sum_chains, neg_add',
      Finset.sum_congr rfl fun z hz => ?_]
    obtain ⟨hz1, hz2⟩ := Finset.mem_Ioo.1 hz
    refine ih _ ?_ hz1 rfl
    rw [← hn]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (Finset.Ioo_subset_Ioo_right hz2.le)).2 ⟨z, hz, Finset.right_notMem_Ioo⟩)

end Hall

end Published2.ReducedEulerTests
