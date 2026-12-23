import Canon.ToricCode.RandomBond
import Canon.ToricCode.NoisyMemory.Sanity
import Canon.Lemmas.ToricCode.Trail
import Canon.Lemmas.ToricCode.Chain
import Canon.Lemmas.ToricCode.Peierls
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Cycles of the square torus and the trails inside them

Crossing exchanges the lattice with its dual, a cycle bounds exactly when both of its crossing
numbers vanish, and a nontrivial cycle holds a long closed trail. These facts serve the tests of
the random-bond Ising model.
-/

namespace ToricCode

namespace RandomBondSanity

open CombinatorialMapB NoisyMemorySanity
open scoped Classical

variable {L : ℕ} [NeZero L]

/-- The lower or left end of an edge. -/
def endA (e : ZMod L × ZMod L × Fin 2) : ZMod L × ZMod L :=
  (e.1, e.2.1)

/-- The upper or right end of an edge. -/
def endB (e : ZMod L × ZMod L × Fin 2) : ZMod L × ZMod L :=
  if e.2.2 = 0 then (e.1 + 1, e.2.1) else (e.1, e.2.1 + 1)

/-! ### The crossing map between the lattice and its dual -/

/-- The chain of the edges that cross the edges of `z`, moved to the lattice by the point
reflection. -/
def crossChain (z : EdgeChain L) : EdgeChain L :=
  fun e => z (-e.1, -e.2.1, e.2.2.rev)

omit [NeZero L] in
/-- Crossing twice gives back the chain. -/
theorem crossChain_crossChain (z : EdgeChain L) : crossChain (crossChain z) = z := by
  funext e
  simp [crossChain]

omit [NeZero L] in
/-- Crossing is additive. -/
theorem crossChain_add (z w : EdgeChain L) :
    crossChain (z + w) = crossChain z + crossChain w :=
  rfl

/-- The boundary of a crossing chain is the coboundary of the chain. -/
theorem boundary_crossChain (z : EdgeChain L) (v : ZMod L × ZMod L) :
    (squareTorus L).boundary (crossChain z) v = (squareTorus L).dual.boundary z (-v) := by
  rw [boundary_apply, dual_boundary_apply, faceVec_dotProduct]
  simp [starVec, crossChain, add_dotProduct, single_dotProduct, Prod.fst_neg, Prod.snd_neg,
    show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl, sub_eq_add_neg]
  ring_nf

/-- The coboundary of a crossing chain is the boundary of the chain. -/
theorem dual_boundary_crossChain (z : EdgeChain L) (f : ZMod L × ZMod L) :
    (squareTorus L).dual.boundary (crossChain z) f = (squareTorus L).boundary z (-f) := by
  have h := boundary_crossChain (crossChain z) (-f)
  rw [crossChain_crossChain, neg_neg] at h
  exact h.symm

omit [NeZero L] in
/-- Crossing takes the star of a vertex to the boundary of the opposite face. -/
theorem crossChain_starVec (s : ZMod L × ZMod L) :
    crossChain (starVec L s) = faceVec L (-s) := by
  funext e
  obtain ⟨x, y, d⟩ := e
  obtain ⟨s₁, s₂⟩ := s
  revert d
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · show starVec L (s₁, s₂) (-x, -y, 1) = _
    rw [starVec_apply_one, faceVec_apply_zero]
    simp only [Prod.neg_mk, Prod.mk.injEq, neg_eq_iff_eq_neg, neg_add_eq_iff_eq_add]
    grind
  · show starVec L (s₁, s₂) (-x, -y, 0) = _
    rw [starVec_apply_zero, faceVec_apply_one]
    simp only [Prod.neg_mk, Prod.mk.injEq, neg_eq_iff_eq_neg, neg_add_eq_iff_eq_add]
    grind

/-- Crossing takes coboundaries to boundaries and back. -/
theorem crossChain_mem_boundaries_iff (z : EdgeChain L) :
    crossChain z ∈ (squareTorus L).boundaries ↔ z ∈ (squareTorus L).dual.boundaries := by
  rw [boundaries_squareTorus, dual_boundaries_squareTorus]
  have key : ∀ (S T : (ZMod L × ZMod L) → EdgeChain L),
      (∀ s, crossChain (S s) = T (-s)) → ∀ w, w ∈ Submodule.span (ZMod 2) (Set.range S) →
        crossChain w ∈ Submodule.span (ZMod 2) (Set.range T) := by
    intro S T hST w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      rw [hST]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      rw [crossChain_add]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [show crossChain (c • a) = c • crossChain a from rfl]
      exact Submodule.smul_mem _ c ha
  refine ⟨fun h => ?_, key _ _ crossChain_starVec z⟩
  have := key (faceVec L) (starVec L) (fun s => by
    rw [← neg_neg s, ← crossChain_starVec, crossChain_crossChain, neg_neg]) _ h
  rwa [crossChain_crossChain] at this

/-! ### Cycles and their classes -/

/-- The crossing number of a chain with the dual loop through the horizontal edges of column
`0`. -/
def windH (z : EdgeChain L) : ZMod 2 :=
  loopH 0 ⬝ᵥ z

/-- The crossing number of a chain with the dual loop through the vertical edges of row `0`. -/
def windV (z : EdgeChain L) : ZMod 2 :=
  loopV 0 ⬝ᵥ z

/-- Crossing numbers are additive. -/
theorem wind_add (z w : EdgeChain L) :
    windH (z + w) = windH z + windH w ∧ windV (z + w) = windV z + windV w :=
  ⟨dotProduct_add _ _ _, dotProduct_add _ _ _⟩

/-- The dual loops have no coboundary. -/
theorem dual_boundary_loop :
    (squareTorus L).dual.boundary (loopH 0) = 0 ∧
      (squareTorus L).dual.boundary (loopV 0) = 0 :=
  ⟨funext fun f => (dual_boundary_apply L _ f).trans
      ((isCocycle_iff_faceVec_dotProduct L _).1 (isCocycle_loopH 0) f),
    funext fun f => (dual_boundary_apply L _ f).trans
      ((isCocycle_iff_faceVec_dotProduct L _).1 (isCocycle_loopV 0) f)⟩

/-- The coboundary of a chain of vertices is a sum of stars. -/
theorem coboundary_mem (f : ZMod L × ZMod L → ZMod 2) :
    coboundary f ∈ (squareTorus L).dual.boundaries := by
  rw [dual_boundaries_squareTorus]
  let φ : (ZMod L × ZMod L → ZMod 2) →+ EdgeChain L :=
    AddMonoidHom.mk' coboundary coboundary_add
  show φ f ∈ _
  rw [← Finset.univ_sum_single f, map_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (f s) with h | h <;> rw [h]
  · rw [Pi.single_zero, map_zero]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨s, starVec_eq_coboundary L s⟩

/-- A chain bounds exactly when it is a cycle with both crossing numbers zero. -/
theorem mem_boundaries_iff (z : EdgeChain L) :
    z ∈ (squareTorus L).boundaries ↔
      (squareTorus L).boundary z = 0 ∧ windH z = 0 ∧ windV z = 0 := by
  constructor
  · intro h
    refine ⟨funext fun v => ?_, ?_, ?_⟩
    · rw [boundary_apply, dotProduct_comm, Pi.zero_apply]
      exact dotProduct_eq_zero L h (by
        rw [dual_boundaries_squareTorus]
        exact Submodule.subset_span ⟨v, rfl⟩)
    · rw [windH, dotProduct_comm]
      exact dotProduct_eq_zero_of_cocycle L h dual_boundary_loop.1
    · rw [windV, dotProduct_comm]
      exact dotProduct_eq_zero_of_cocycle L h dual_boundary_loop.2
  · rintro ⟨hz, hH, hV⟩
    have hc : IsCocycle (crossChain z) :=
      (isCocycle_iff_faceVec_dotProduct L _).2 fun f => by
        rw [← dual_boundary_apply, dual_boundary_crossChain, hz]
        rfl
    obtain ⟨f, hf⟩ := hc.exists_eq_coboundary
      (by
        rw [← hV, windV, rowSum, dotProduct, Fintype.sum_prod_type]
        simp only [loopV, crossChain, Fintype.sum_prod_type, Fin.sum_univ_two, ite_mul, one_mul,
          zero_mul, and_true, (by decide : ¬(0 : Fin 2) = 1), and_false, if_false, zero_add,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_zero]
        exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => rfl)
      (by
        rw [← hH, windH, colSum, dotProduct]
        simp only [loopH, crossChain, Fintype.sum_prod_type, Fin.sum_univ_two, ite_mul, one_mul,
          zero_mul, and_true, (by decide : ¬(1 : Fin 2) = 0), and_false, if_false, add_zero,
          neg_zero]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact Fintype.sum_equiv (Equiv.neg _) _ _ fun y => rfl)
    rw [← crossChain_crossChain z, crossChain_mem_boundaries_iff, hf]
    exact coboundary_mem f

/-- The straight cycle with the given crossing numbers. -/
def straightCycle (k : ZMod 2 × ZMod 2) : EdgeChain L :=
  k.1 • horizontalCycle L + k.2 • verticalCycle L

/-- The straight cycles are cycles with the crossing numbers `(1, 0)` and `(0, 1)`. -/
theorem horizontal_verticalCycle :
    ((squareTorus L).boundary (horizontalCycle L) = 0 ∧ windH (horizontalCycle L) = 1 ∧
        windV (horizontalCycle L) = 0) ∧
      ((squareTorus L).boundary (verticalCycle L) = 0 ∧ windH (verticalCycle L) = 0 ∧
        windV (verticalCycle L) = 1) := by
  refine ⟨⟨funext fun s => ?_, ?_, ?_⟩, funext fun s => ?_, ?_, ?_⟩
  · simp [boundary_apply, starVec, horizontalCycle, add_dotProduct, single_dotProduct,
      Prod.ext_iff]
    exact ZModModule.add_self _
  · simp [windH, loopH, horizontalCycle, dotProduct, Fintype.sum_prod_type]
  · simp [windV, loopV, horizontalCycle, dotProduct, Fintype.sum_prod_type]
  · simp [boundary_apply, starVec, verticalCycle, add_dotProduct, single_dotProduct]
    exact ZModModule.add_self _
  · simp [windH, loopH, verticalCycle, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp [windV, loopV, verticalCycle, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- A straight cycle is a cycle with the crossing numbers that it is named by. -/
theorem straightCycle_spec (k : ZMod 2 × ZMod 2) :
    (squareTorus L).boundary (straightCycle k) = 0 ∧
      windH (straightCycle (L := L) k) = k.1 ∧ windV (straightCycle (L := L) k) = k.2 := by
  obtain ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := horizontal_verticalCycle (L := L)
  simp only [windH, windV] at a₂ a₃ b₂ b₃
  simp [straightCycle, windH, windV, map_add, map_smul, a₁, b₁, dotProduct_add, dotProduct_smul,
    a₂, a₃, b₂, b₃]

/-- Two cycles differ by a boundary exactly when their crossing numbers agree. -/
theorem add_mem_boundaries_iff {z w : EdgeChain L} (hz : (squareTorus L).boundary z = 0)
    (hw : (squareTorus L).boundary w = 0) :
    z + w ∈ (squareTorus L).boundaries ↔ windH z = windH w ∧ windV z = windV w := by
  simp only [mem_boundaries_iff, map_add, hz, hw, add_zero, (wind_add z w).1, (wind_add z w).2,
    CharTwo.add_eq_zero, true_and]

/-- A nontrivial straight cycle does not bound. -/
theorem straightCycle_notMem {k : ZMod 2 × ZMod 2} (hk : k ≠ 0) :
    straightCycle k ∉ (squareTorus L).boundaries := by
  intro h
  obtain ⟨-, h₁, h₂⟩ := (mem_boundaries_iff _).1 h
  exact hk (Prod.ext ((straightCycle_spec (L := L) k).2.1.symm.trans h₁)
    ((straightCycle_spec (L := L) k).2.2.symm.trans h₂))

/-! ### Closed trails inside nontrivial cycles -/

open EdgeTrail (IsWalk IsCycle chain support chainWeight)

/-- The boundary of the multigraph of the lattice is the boundary of the square torus. -/
theorem edgeTrail_boundary_eq (z : EdgeChain L) :
    EdgeTrail.boundary endA endB z = (squareTorus L).boundary z := by
  funext v
  rw [boundary_apply, EdgeTrail.boundary, dotProduct]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨x, y, d⟩ := e
  revert d
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [starVec_apply_zero]
    simp [endA, endB]
    grind
  · rw [starVec_apply_one]
    simp [endA, endB]
    grind

/-- An edge set is a cycle of the multigraph when its chain has no boundary. -/
theorem isCycle_iff (S : Finset (ZMod L × ZMod L × Fin 2)) :
    IsCycle endA endB S ↔ (squareTorus L).boundary (chain S) = 0 := by
  rw [EdgeTrail.isCycle_iff_boundary_eq_zero, funext_iff, ← edgeTrail_boundary_eq]
  rfl

/-- Each vertex lies on at most four edges. -/
theorem card_edges_at_le (v : ZMod L × ZMod L) :
    (Finset.univ.filter fun e : ZMod L × ZMod L × Fin 2 => endA e = v ∨ endB e = v).card ≤ 4 := by
  refine le_trans (Finset.card_le_card (t := {(v.1, v.2, 0), (v.1, v.2, 1), (v.1 - 1, v.2, 0),
    (v.1, v.2 - 1, 1)}) ?_) Finset.card_le_four
  rintro ⟨x, y, d⟩ he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  revert he
  revert d
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
  · intro he
    simp only [endA, endB, if_true, (by decide : ¬(1 : Fin 2) = 0), if_false, Prod.ext_iff] at he
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, eq_sub_iff_add_eq]
    tauto

/-- The support of a sum of chains is the symmetric difference of the supports. -/
theorem support_add_eq (x y : EdgeChain L) :
    support (x + y) = symmDiff (support x) (support y) := by
  rw [← EdgeTrail.support_chain (symmDiff (support x) (support y)), EdgeTrail.chain_symmDiff,
    EdgeTrail.chain_support, EdgeTrail.chain_support]

/-- A cycle that does not bound has at least `L` edges. -/
theorem le_card_support {z : EdgeChain L} (hz : (squareTorus L).boundary z = 0)
    (hnot : z ∉ (squareTorus L).boundaries) : L ≤ (support z).card := by
  by_contra hlt
  push Not at hlt
  have hc : IsCocycle (crossChain z) :=
    (isCocycle_iff_faceVec_dotProduct L _).2 fun f => by
      rw [← dual_boundary_apply, dual_boundary_crossChain, hz]
      rfl
  obtain ⟨f, hf⟩ := hc.exists_eq_coboundary_of_card_lt
    ((support z).image fun e => (-e.1, -e.2.1, e.2.2.rev))
    (lt_of_le_of_lt Finset.card_image_le hlt) fun e he => by
      by_contra hne
      refine he (Finset.mem_image.2 ⟨(-e.1, -e.2.1, e.2.2.rev), ?_, by simp⟩)
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (crossChain z e) with h | h
      · exact absurd h hne
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  refine hnot ?_
  rw [← crossChain_crossChain z, crossChain_mem_boundaries_iff, hf]
  exact coboundary_mem f

/-- A cycle that does not bound contains a closed trail of at least `L` edges. -/
theorem exists_long_trail {z : EdgeChain L} (hz : (squareTorus L).boundary z = 0)
    (hnot : z ∉ (squareTorus L).boundaries) :
    ∃ v, ∃ l : List (ZMod L × ZMod L × Fin 2), IsWalk endA endB v l v ∧ l.Nodup ∧
      L ≤ l.length ∧ l.toFinset ⊆ support z := by
  obtain ⟨u, hu, hu'⟩ : ∃ u : EdgeChain L, u ⬝ᵥ z = 1 ∧
      ∀ y ∈ (squareTorus L).boundaries, u ⬝ᵥ y = 0 := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (windH z) with h | h
    · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (windV z) with h' | h'
      · exact absurd ((mem_boundaries_iff z).2 ⟨hz, h, h'⟩) hnot
      · exact ⟨_, h', fun y hy => ((mem_boundaries_iff y).1 hy).2.2⟩
    · exact ⟨_, h, fun y hy => ((mem_boundaries_iff y).1 hy).2.1⟩
  have hcyc : IsCycle endA endB (support z) := by
    rw [isCycle_iff, EdgeTrail.chain_support, hz]
  have hsum : ∀ S : Finset (ZMod L × ZMod L × Fin 2), ∑ e ∈ S, u e = u ⬝ᵥ chain S := fun S => by
    rw [EdgeTrail.sum_eq_sum_chain_mul, dotProduct_comm]
    rfl
  obtain ⟨v, l, hw, hl, hsub, hodd⟩ := hcyc.exists_odd_closed_trail u
    (by rw [hsum, EdgeTrail.chain_support, hu])
  refine ⟨v, l, hw, hl, ?_, hsub⟩
  rw [← List.toFinset_card_of_nodup hl, ← EdgeTrail.support_chain l.toFinset]
  refine le_card_support ((isCycle_iff _).1 (hw.isCycle hl)) fun hb => ?_
  rw [hsum, hu' _ hb] at hodd
  exact zero_ne_one hodd

/-- A chain of independent errors has the weight of its set of edges. -/
theorem bernoulliWeight_eq_chainWeight (p : ℝ) (e : EdgeChain L) :
    bernoulliWeight p e = chainWeight p (support e) := by
  rw [bernoulliWeight, chainWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    mul_comm]
  congr 3 <;> ext i <;> rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (e i) with h | h <;>
    simp [EdgeTrail.support, h]

/-- The Peierls bound at an error probability of at most `1/256`. -/
theorem sum_chainWeight_le {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1 / 256)
    (P : Finset (Finset (ZMod L × ZMod L × Fin 2)))
    (hP : ∀ E ∈ P, ∃ v, ∃ l : List (ZMod L × ZMod L × Fin 2), IsWalk endA endB v l v ∧
      l.Nodup ∧ L ≤ l.length ∧ l.toFinset.card ≤ 2 * (l.toFinset ∩ E).card) :
    ∑ E ∈ P, chainWeight p E ≤ 2 * (L : ℝ) ^ 2 * (1 / 2) ^ L := by
  have hs : Real.sqrt p ≤ 1 / 16 :=
    (Real.sqrt_le_sqrt h₁).trans_eq ((Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
      (by norm_num))
  have h := EdgeTrail.sum_chainWeight_le_of_trail (D := 4) h₀ (by linarith) card_edges_at_le
    (by push_cast; linarith) P hP
  refine h.trans ?_
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  calc ((L : ℝ) * L) * ((2 * 4 * Real.sqrt p) ^ L / (1 - 2 * 4 * Real.sqrt p))
      ≤ ((L : ℝ) * L) * ((1 / 2) ^ L / (1 / 2)) := by
        gcongr
        · linarith
        · linarith
    _ = 2 * (L : ℝ) ^ 2 * (1 / 2) ^ L := by ring

omit [NeZero L] in
/-- The cycle of vertical edges crosses the dual loop of horizontal edges. -/
theorem crossChain_loopH : crossChain (loopH (0 : ZMod L)) = verticalCycle L := by
  funext e
  obtain ⟨x, y, d⟩ := e
  revert d
  exact Fin.forall_fin_two.mpr ⟨by simp [crossChain, loopH, verticalCycle],
    by simp [crossChain, loopH, verticalCycle]⟩

set_option maxHeartbeats 1600000 in
/-- If no cycle vanishing on `K` crosses the first dual loop oddly, the edges crossing `K` contain
a nontrivial cycle. -/
theorem exists_cycle_of_forall {K : Finset (ZMod L × ZMod L × Fin 2)}
    (hK : ∀ z : EdgeChain L, (squareTorus L).boundary z = 0 → (∀ e ∈ K, z e = 0) →
      windH z = 0) :
    ∃ y : EdgeChain L, (squareTorus L).boundary y = 0 ∧ y ∉ (squareTorus L).boundaries ∧
      support y ⊆ K.image fun e => (-e.1, -e.2.1, e.2.2.rev) := by
  let φ : EdgeChain L →ₗ[ZMod 2] ZMod 2 :=
    { toFun := windH
      map_add' := fun a b => (wind_add a b).1
      map_smul' := fun c a => dotProduct_smul c _ a }
  let F : (ZMod L × ZMod L) ⊕ K → (EdgeChain L →ₗ[ZMod 2] ZMod 2) :=
    Sum.elim (fun v => (LinearMap.proj v).comp (squareTorus L).boundary)
      fun e => LinearMap.proj e.1
  have hker : ⨅ i, LinearMap.ker (F i) ≤ LinearMap.ker φ := fun z hz => by
    rw [Submodule.mem_iInf] at hz
    exact hK z (funext fun v => hz (Sum.inl v)) fun e he => hz (Sum.inr ⟨e, he⟩)
  obtain ⟨a, ha⟩ : ∃ a : (ZMod L × ZMod L) ⊕ K → ZMod 2, ∑ i, a i • F i = φ := by
    have hm := mem_span_of_iInf_ker_le_ker (𝕜 := ZMod 2) (E := EdgeChain L) (L := F) (K := φ) hker
    exact Submodule.mem_span_range_iff_exists_fun _ |>.1 hm
  set w : EdgeChain L := loopH 0 + ∑ v, a (Sum.inl v) • starVec L v with hw
  have hsum : ∑ v, a (Sum.inl v) • starVec L v ∈ (squareTorus L).dual.boundaries := by
    rw [dual_boundaries_squareTorus]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  have hB := crossChain_mem_boundaries_iff (∑ v, a (Sum.inl v) • starVec L v)
  have hsum' := hB.2 hsum
  refine ⟨crossChain w, ?_, fun h => ?_, fun e he => ?_⟩
  · rw [hw, crossChain_add, map_add, ((mem_boundaries_iff _).1 hsum').1, add_zero,
      crossChain_loopH]
    exact horizontal_verticalCycle.2.1
  · rw [hw, crossChain_add, Submodule.add_mem_iff_left _ hsum', crossChain_loopH] at h
    exact one_ne_zero ((horizontal_verticalCycle (L := L)).2.2.2.symm.trans
      ((mem_boundaries_iff _).1 h).2.2)
  · refine Finset.mem_image.2 ⟨(-e.1, -e.2.1, e.2.2.rev), ?_, by simp⟩
    by_contra hnK
    have h := LinearMap.congr_fun ha (Pi.single (-e.1, -e.2.1, e.2.2.rev) 1)
    let x : EdgeChain L := Pi.single (-e.1, -e.2.1, e.2.2.rev) 1
    replace h : (∑ v, a (Sum.inl v) * F (Sum.inl v) x) + ∑ i, a (Sum.inr i) * F (Sum.inr i) x =
        φ x := by
      rw [← Fintype.sum_sum_type (fun i => a i * F i x)]
      exact (map_sum ((⟨⟨fun f => f x, rfl⟩, fun _ _ => rfl⟩ :
        (EdgeChain L →ₗ[ZMod 2] ZMod 2) →+ ZMod 2)) (fun i => a i • F i) Finset.univ).symm.trans h
    have hz0 : ∀ i : K, F (Sum.inr i) (Pi.single (-e.1, -e.2.1, e.2.2.rev) 1) = 0 := fun i => by
      show (Pi.single (-e.1, -e.2.1, e.2.2.rev) 1 : EdgeChain L) i.1 = 0
      exact Pi.single_eq_of_ne (fun hi => hnK (by rw [← hi]; exact i.2)) _
    simp only [x, hz0, mul_zero, Finset.sum_const_zero, add_zero] at h
    have hval : w (-e.1, -e.2.1, e.2.2.rev) = 1 := (Finset.mem_filter.1 he).2
    rw [hw, Pi.add_apply, Finset.sum_apply] at hval
    simp only [Pi.smul_apply, smul_eq_mul] at hval
    have hstar : ∀ v, F (Sum.inl v) (Pi.single (-e.1, -e.2.1, e.2.2.rev) 1) =
        starVec L v (-e.1, -e.2.1, e.2.2.rev) := fun v =>
      (boundary_apply L _ v).trans (by rw [dotProduct_single, mul_one])
    simp only [hstar] at h
    rw [h, show φ (Pi.single (-e.1, -e.2.1, e.2.2.rev) 1) = loopH 0 (-e.1, -e.2.1, e.2.2.rev) from
      (dotProduct_single _ _ _).trans (mul_one _), ZModModule.add_self] at hval
    exact zero_ne_one hval

end RandomBondSanity

end ToricCode
