import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Acyclic
import Canon.Lemmas.GroupTheory.CayleyGraph
import Canon.Published2.Graph.InvolutionTree
import Canon.RingTheory.ClusterAlgebra.ExchangePattern

/-!
# Tests of the Cayley graph of a free product of groups of order two

The graph is a tree, and the edges at each vertex are in bijection with the factors. It is the
regular tree with labelled edges that the library has for exchange patterns.
-/

namespace Published2.Graph.InvolutionTreeSanity

open ClusterAlgebra Monoid.CoprodI

variable {ι : Type*}

/-- The generator of the factor `i`. -/
private abbrev s (i : ι) : Monoid.CoprodI fun _ : ι => Multiplicative (ZMod 2) :=
  of (i := i) (Multiplicative.ofAdd 1)

private theorem ofAdd_one_ne_one : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by
  decide

private theorem eq_one_or (m : Multiplicative (ZMod 2)) : m = 1 ∨ m = .ofAdd 1 :=
  (by decide : ∀ m : ZMod 2, m = 0 ∨ m = 1) m

private theorem s_mul_self (i : ι) : s i * s i = 1 := by
  rw [← map_mul, show (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * .ofAdd 1 = 1 by decide,
    map_one]

private theorem s_inv (i : ι) : (s i)⁻¹ = s i := inv_eq_of_mul_eq_one_left (s_mul_self i)

private theorem s_ne_one (i : ι) : s i ≠ 1 := fun h =>
  ofAdd_one_ne_one (of_injective i (h.trans (map_one _).symm))

private theorem s_injective : Function.Injective (s : ι → _) := by
  classical
  intro i j h
  by_contra hij
  have e := DFunLike.congr_arg (lift fun k => if k = i then MonoidHom.id _ else 1) h
  simp [s, Ne.symm hij] at e

/-- The neighbours of an element are its products with the generators. -/
theorem adj_iff {g h : Monoid.CoprodI fun _ : ι => Multiplicative (ZMod 2)} :
    (involutionTree ι).Adj g h ↔ ∃ i, h = g * s i := by
  rw [involutionTree, SimpleGraph.mulCayley_adj']
  constructor
  · rintro ⟨-, _, ⟨i, rfl⟩, h | h⟩
    · exact ⟨i, h.symm⟩
    · exact ⟨i, by rw [h, mul_assoc, s_mul_self, mul_one]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨fun h => s_ne_one i (left_eq_mul.1 h), s i, ⟨i, rfl⟩, .inl rfl⟩

/-- Multiplication by a generator makes a reduced word longer, or it cancels the first letter. -/
private theorem length_smul [DecidableEq ι] (w : Word fun _ : ι => Multiplicative (ZMod 2))
    (i : ι) : (s i • w).toList.length = w.toList.length + 1 ∨
      w.toList.length = (s i • w).toList.length + 1 ∧ w.fstIdx = some i := by
  obtain ⟨⟨m, w', hw⟩, rfl⟩ := (Word.equivPair i).symm.surjective w
  rw [Word.of_smul_def, Equiv.apply_symm_apply, Word.equivPair_symm]
  have h₁ : (.ofAdd 1 * .ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by decide
  rcases eq_one_or m with rfl | rfl
  · left
    change (Word.rcons (⟨.ofAdd 1 * 1, w', hw⟩ : Word.Pair _ i)).toList.length =
      (Word.rcons (⟨1, w', hw⟩ : Word.Pair _ i)).toList.length + 1
    simp [Word.rcons]
  · right
    change (Word.rcons (⟨.ofAdd 1, w', hw⟩ : Word.Pair _ i)).toList.length =
      (Word.rcons (⟨.ofAdd 1 * .ofAdd 1, w', hw⟩ : Word.Pair _ i)).toList.length + 1 ∧
        (Word.rcons (⟨.ofAdd 1, w', hw⟩ : Word.Pair _ i)).fstIdx = some i
    simp [Word.rcons, h₁]

open scoped Classical in
/-- The length of the reduced word of the inverse. -/
private noncomputable def height (g : Monoid.CoprodI fun _ : ι => Multiplicative (ZMod 2)) : ℕ :=
  (Word.equiv g⁻¹).toList.length

open scoped Classical in
/-- Multiplication by a generator makes an element longer, or it cancels the last letter. -/
private theorem height_mul (g : Monoid.CoprodI fun _ : ι => Multiplicative (ZMod 2)) (i : ι) :
    height (g * s i) = height g + 1 ∨
      height g = height (g * s i) + 1 ∧ (Word.equiv g⁻¹).fstIdx = some i := by
  have e : Word.equiv (g * s i)⁻¹ = s i • Word.equiv g⁻¹ := by
    rw [mul_inv_rev, s_inv]
    exact mul_smul (s i) g⁻¹ (Word.empty (M := fun _ : ι => Multiplicative (ZMod 2)))
  rw [height, height, e]
  exact length_smul _ i

/-- The graph is a tree. -/
theorem isTree : (involutionTree ι).IsTree := by
  refine ⟨SimpleGraph.connected_mulCayley ?_, FurtherTheory.isAcyclic_of_height height ?_ ?_⟩
  · refine eq_top_iff.2 fun g _ => ?_
    induction g using Monoid.CoprodI.induction_left with
    | one => exact one_mem _
    | mul m x hx =>
      refine mul_mem ?_ (hx trivial)
      rcases eq_one_or m with rfl | rfl
      · rw [MonoidHom.map_one]
        exact one_mem _
      · exact Subgroup.subset_closure ⟨_, rfl⟩
  · intro g h hgh
    obtain ⟨i, rfl⟩ := adj_iff.1 hgh
    rcases height_mul g i with h | ⟨h, -⟩ <;> omega
  · intro g h h' hgh hgh' hlt hlt'
    obtain ⟨i, rfl⟩ := adj_iff.1 hgh
    obtain ⟨j, rfl⟩ := adj_iff.1 hgh'
    rcases height_mul g i with h | ⟨-, hi⟩
    · omega
    rcases height_mul g j with h | ⟨-, hj⟩
    · omega
    rw [Option.some_injective _ (hi.symm.trans hj)]

/-- The graph is regular: each vertex has as many neighbours as there are factors. -/
theorem card_neighborSet (g : Monoid.CoprodI fun _ : ι => Multiplicative (ZMod 2)) :
    Nat.card ((involutionTree ι).neighborSet g) = Nat.card ι := by
  have h : (involutionTree ι).neighborSet g = Set.range fun i => g * s i := by
    ext h
    simp [adj_iff, eq_comm]
  rw [h]
  exact Nat.card_range_of_injective ((mul_right_injective g).comp s_injective)

/-- The lists that are the vertices of the regular tree of the library are the reduced words. -/
private def wordEquiv : RegularTree ι ≃ Word fun _ : ι => Multiplicative (ZMod 2) where
  toFun t := ⟨t.1.map fun i => ⟨i, .ofAdd 1⟩, by simp, (List.isChain_map _).2 t.2⟩
  invFun w := ⟨w.toList.map Sigma.fst, (List.isChain_map _).2 w.chain_ne⟩
  left_inv t := Subtype.ext ((List.map_map ..).trans (List.map_id t.1))
  right_inv w := by
    have h (l) (hl : l ∈ w.toList) : (⟨l.1, .ofAdd 1⟩ : Σ _ : ι, Multiplicative (ZMod 2)) = id l :=
      Sigma.ext rfl (heq_of_eq ((eq_one_or l.2).resolve_left (w.ne_one l hl)).symm)
    exact Word.ext ((List.map_map ..).trans ((List.map_congr_left h).trans (List.map_id _)))

private theorem prod_wordEquiv (t : RegularTree ι) :
    (wordEquiv t).prod = (t.1.map s).prod :=
  congrArg List.prod (List.map_map ..)

private theorem prod_wordEquiv_step [DecidableEq ι] (t : RegularTree ι) (i : ι) :
    (wordEquiv (t.step i)).prod = s i * (wordEquiv t).prod := by
  rw [prod_wordEquiv, prod_wordEquiv]
  obtain ⟨_ | ⟨j, w⟩, h⟩ := t
  · simp [RegularTree.step]
  · by_cases hj : j = i
    · simp [RegularTree.step, hj, ← mul_assoc, s_mul_self]
    · simp [RegularTree.step, hj]

/-- The graph is the regular tree that the library has for exchange patterns: a bijection of the
vertices carries the step along the edge with the label `i` to the multiplication by the generator
`i` on the right. -/
theorem exists_equiv_regularTree [DecidableEq ι] :
    ∃ e : RegularTree ι ≃ Monoid.CoprodI fun _ : ι => Multiplicative (ZMod 2),
      (∀ t i, e (t.step i) = e t * s i) ∧
        ∀ t t', (involutionTree ι).Adj (e t) (e t') ↔ ∃ i, t' = t.step i := by
  let e := (wordEquiv (ι := ι)).trans (Word.equiv.symm.trans (Equiv.inv _))
  have h (t : RegularTree ι) (i : ι) : e (t.step i) = e t * s i :=
    (congrArg Inv.inv (prod_wordEquiv_step t i)).trans ((mul_inv_rev ..).trans (by rw [s_inv]; rfl))
  refine ⟨e, h, fun t t' => adj_iff.trans (exists_congr fun i => ?_)⟩
  exact (Eq.congr_right (h t i).symm).trans e.injective.eq_iff

end Published2.Graph.InvolutionTreeSanity
