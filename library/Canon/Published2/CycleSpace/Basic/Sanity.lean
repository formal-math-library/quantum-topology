/-
Tests of the cycle space of a multigraph.
-/
import Canon.Published2.CycleSpace.Basic
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.IncMatrix

/-!
# Tests of the cycle space

The cycle space consists of the even sets of edges, and for a simple graph it is the kernel of
Mathlib's incidence matrix.  The three pairs of edges in the graph with two vertices and three edges
are a cycle double cover.  The members of a cycle double cover add up to zero, and a graph with a
single edge has none.
-/

namespace Published2.CycleSpace.BasicSanity

open Graph

variable {α β : Type*} {G : Graph α β}

/-- Property. The elements of the cycle space are the even sets of edges. -/
theorem mem_cycleSpace_iff (x : β →₀ ZMod 2) : x ∈ cycleSpace G ↔ IsEven G x.support := by
  classical
  rw [cycleSpace, Submodule.mem_inf, Finsupp.mem_supported, IsEven, LinearMap.mem_ker,
    funext_iff]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  have h1 (e : β) (he : e ∈ x.support) : x e = 1 :=
    Fin.eq_one_of_ne_zero _ (Finsupp.mem_support_iff.1 he)
  have h2 : {e | e ∈ x.support ∧ G.IsNonloopAt e v} =
      (x.support.filter fun e => G.IsNonloopAt e v : Finset β) := by
    ext e
    simp
  rw [h2, Set.ncard_coe_finset, ← ZMod.natCast_eq_zero_iff_even, Finset.card_filter,
    Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.zero_apply, Nat.cast_sum]
  refine Eq.congr (Finset.sum_congr rfl fun e he => ?_) rfl
  rw [h1 e he]
  simp

/-- A combination of edges modulo two is the sum of the edges that occur in it. -/
theorem indicator_support (x : β →₀ ZMod 2) :
    (Finsupp.indicator x.support fun _ _ => (1 : ZMod 2)) = x := by
  classical
  ext e
  rw [Finsupp.indicator_apply]
  split_ifs with he
  · exact (Fin.eq_one_of_ne_zero _ (Finsupp.mem_support_iff.1 he)).symm
  · exact (Finsupp.notMem_support_iff.1 he).symm

/-- The sum of the edges in a set. -/
theorem support_indicator (F : Finset β) :
    (Finsupp.indicator F fun _ _ => (1 : ZMod 2)).support = F := by
  classical
  ext e
  simp [Finsupp.indicator_apply]

/-- Property. The symmetric difference of two even sets is even. -/
theorem IsEven.symmDiff [DecidableEq β] {F F' : Finset β} (h : IsEven G F) (h' : IsEven G F') :
    IsEven G (symmDiff F F') := by
  rw [← support_indicator F, ← mem_cycleSpace_iff] at h
  rw [← support_indicator F', ← mem_cycleSpace_iff] at h'
  have h2 := (mem_cycleSpace_iff _).1 ((cycleSpace G).add_mem h h')
  convert h2 using 1
  ext e
  rw [Finset.mem_symmDiff, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.indicator_apply,
    Finsupp.indicator_apply]
  by_cases h1 : e ∈ F <;> by_cases h2 : e ∈ F' <;> simp [h1, h2]
  decide

/-- Link. For a simple graph the cycle space is the kernel of Mathlib's incidence matrix modulo
two. -/
theorem mem_cycleSpace_ofSimpleGraph_iff [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    [DecidableRel H.Adj] (x : Sym2 α →₀ ZMod 2) (hx : (x.support : Set (Sym2 α)) ⊆ H.edgeSet) :
    x ∈ cycleSpace (ofSimpleGraph H) ↔ (H.incMatrix (ZMod 2)).mulVec x = 0 := by
  classical
  have hi (v : α) (e : Sym2 α) : (ofSimpleGraph H).IsNonloopAt e v ↔ e ∈ H.incidenceSet v := by
    constructor
    · rintro ⟨y, -, rfl, he⟩
      exact ⟨he, Sym2.mem_mk_left v y⟩
    · rintro ⟨he, y, rfl⟩
      exact ⟨y, (H.ne_of_adj he).symm, rfl, he⟩
  rw [cycleSpace, Submodule.mem_inf, Finsupp.mem_supported, and_iff_right (by exact hx),
    LinearMap.mem_ker, funext_iff, funext_iff]
  refine forall_congr' fun v => Eq.congr ?_ rfl
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
    Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [SimpleGraph.incMatrix_apply', Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [hi]

/-- Example. In the graph with two vertices and any number of edges between them a set of edges is
even if and only if it has an even number of elements. -/
theorem isEven_banana_iff {u v : α} (h : u ≠ v) (F : Finset β) :
    IsEven (banana u v Set.univ) F ↔ Even F.card := by
  rw [IsEven, and_iff_right (by simp)]
  constructor
  · intro h1
    have h2 := h1 u
    have h3 : {e | e ∈ F ∧ (banana u v (Set.univ : Set β)).IsNonloopAt e u} = F := by
      ext e
      simp [h]
    rwa [h3, Set.ncard_coe_finset] at h2
  · intro h1 w
    by_cases hw : w = u ∨ w = v
    · have h3 : {e | e ∈ F ∧ (banana u v (Set.univ : Set β)).IsNonloopAt e w} = F := by
        ext e
        simp [h, hw]
      rwa [h3, Set.ncard_coe_finset]
    · have h3 : {e | e ∈ F ∧ (banana u v (Set.univ : Set β)).IsNonloopAt e w} = ∅ := by
        ext e
        simp [hw]
      rw [h3, Set.ncard_empty]
      exact Even.zero

/-- Example. Every set of loops is even. -/
theorem isEven_bouquet (v : α) (F : Finset β) : IsEven (bouquet v Set.univ) F := by
  refine ⟨by simp, fun w => ?_⟩
  simp only [not_isNonloopAt_bouquet, and_false, Set.ofPred_false, Set.ncard_empty]
  exact Even.zero

/-- Example. The three pairs of edges in the graph with two vertices and three edges are a cycle
double cover. -/
theorem isCycleDoubleCover_theta {u v : α} (h : u ≠ v) :
    IsCycleDoubleCover (banana u v (Set.univ : Set (Fin 3))) fun i => {i}ᶜ where
  isEven i := by
    rw [isEven_banana_iff h]
    decide +revert
  ncard_eq_two e _ := by
    have h1 : {i | e ∈ ({i}ᶜ : Finset (Fin 3))} = ({e}ᶜ : Finset (Fin 3)) := by
      ext i
      simp [eq_comm]
    rw [h1, Set.ncard_coe_finset, Finset.card_compl]
    rfl

/-- Example. On the torus made from a square the sides of the square are two loops, and there is a
single face.  Its boundary has both loops, and taken twice it is a cycle double cover. -/
theorem isCycleDoubleCover_bouquet (v : α) :
    IsCycleDoubleCover (bouquet v (Set.univ : Set (Fin 2))) fun _ : Fin 2 => Finset.univ where
  isEven _ := isEven_bouquet v _
  ncard_eq_two e _ := by simp [Set.ncard_univ]

/-- Property. The members of a cycle double cover add up to zero modulo two. -/
theorem IsCycleDoubleCover.sum_eq_zero {ι : Type*} [Fintype ι] {B : ι → Finset β}
    (h : IsCycleDoubleCover G B) : ∑ i, Finsupp.indicator (B i) (fun _ _ => (1 : ZMod 2)) = 0 := by
  classical
  ext e
  rw [Finsupp.finsetSum_apply, Finsupp.zero_apply]
  by_cases he : e ∈ E(G)
  · have h2 : (Finset.univ.filter (e ∈ B ·)).card = 2 := by
      rw [← h.ncard_eq_two e he, ← Set.ncard_coe_finset]
      simp
    simp only [Finsupp.indicator_apply, dite_eq_ite, Finset.sum_boole, h2]
    decide
  · exact Finset.sum_eq_zero fun i _ => (Finsupp.indicator_apply _ _ _).trans
      (dif_neg fun hi => he ((h.isEven i).1 hi))

/-- Non-example. A graph with one edge between two vertices has no cycle double cover. -/
theorem not_isCycleDoubleCover_edge {u v : α} (h : u ≠ v) {ι : Type*} (B : ι → Finset Unit) :
    ¬ IsCycleDoubleCover (banana u v Set.univ) B := by
  intro hB
  obtain ⟨i, hi⟩ : {i | () ∈ B i}.Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [hB.ncard_eq_two () trivial]
    exact two_ne_zero
  have h1 := (isEven_banana_iff h _).1 (hB.isEven i)
  rw [(by decide : ∀ F : Finset Unit, () ∈ F → F.card = 1) _ hi] at h1
  exact absurd h1 (by decide)

/-- Non-example. A loop taken once is not a cycle double cover. -/
theorem not_isCycleDoubleCover_loop (v : α) :
    ¬ IsCycleDoubleCover (bouquet v (Set.univ : Set Unit)) fun _ : Unit => Finset.univ := by
  intro h
  have h1 := h.ncard_eq_two () trivial
  simp [Set.ncard_univ] at h1

end Published2.CycleSpace.BasicSanity
