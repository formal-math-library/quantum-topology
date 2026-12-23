/-
Tests for the right-angled Coxeter group of a graph and its even subgroups.
-/
import Canon.Published2.RightAngledCoxeter
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests for right-angled Coxeter groups

The Coxeter matrices with off-diagonal entries `2` and `∞` are those of graphs; the parities of a
word; the even subgroup for a single colour, for finitely many colours, for a complete graph, where
the group is a product of copies of `ℤ/2`, and for two vertices without an edge, where it is the
infinite dihedral group.
-/

namespace Published2.RightAngledCoxeter.Sanity

variable {V ι : Type*} (G : SimpleGraph V)

/-- Value. The entry at adjacent vertices is `2`. -/
theorem coxeterMatrix_of_adj {v w : V} (h : G.Adj v w) : coxeterMatrix G v w = 2 :=
  (if_neg h.ne).trans (if_pos h)

/-- Value. The entry at distinct vertices that are not adjacent is `∞`. -/
theorem coxeterMatrix_of_not_adj {v w : V} (hne : v ≠ w) (h : ¬ G.Adj v w) :
    coxeterMatrix G v w = 0 :=
  (if_neg hne).trans (if_neg h)

/-- Property. A Coxeter matrix is right-angled, with all entries off the diagonal `2` or `∞`,
exactly when it is that of a graph, and the graph is unique. -/
theorem existsUnique_coxeterMatrix_eq (M : CoxeterMatrix V) :
    (∃! G, coxeterMatrix G = M) ↔ ∀ v w, v ≠ w → M v w = 2 ∨ M v w = 0 := by
  constructor
  · rintro ⟨G, rfl, -⟩ v w h
    by_cases hG : G.Adj v w
    exacts [Or.inl (coxeterMatrix_of_adj G hG), Or.inr (coxeterMatrix_of_not_adj G h hG)]
  · intro hM
    have hadj (v w : V) : (SimpleGraph.fromRel fun v w => M v w = 2).Adj v w ↔
        v ≠ w ∧ M v w = 2 := by
      rw [SimpleGraph.fromRel_adj, M.symmetric w v, or_self]
    refine ⟨SimpleGraph.fromRel fun v w => M v w = 2, CoxeterMatrix.ext (Matrix.ext fun v w => ?_),
      ?_⟩
    · by_cases h : v = w
      · subst h
        exact ((coxeterMatrix _).diagonal v).trans (M.diagonal v).symm
      rcases hM v w h with h2 | h0
      · exact (coxeterMatrix_of_adj _ ((hadj v w).2 ⟨h, h2⟩)).trans h2.symm
      · refine (coxeterMatrix_of_not_adj _ h fun h' => ?_).trans h0.symm
        exact absurd (((hadj v w).1 h').2.symm.trans h0) (by decide)
    · rintro G rfl
      ext v w
      rw [hadj]
      refine ⟨fun h => ⟨h.ne, coxeterMatrix_of_adj G h⟩, fun h => ?_⟩
      by_contra hG
      exact absurd (h.2.symm.trans (coxeterMatrix_of_not_adj G h.1 hG)) (by decide)

section Parity

variable (c : V → ι)

open Classical in
/-- Value. The generator of a vertex has odd parity in its own colour and even parity in the
others. -/
theorem parity_simple (v : V) (k : ι) :
    parity G c ((coxeterMatrix G).toCoxeterSystem.simple v) k =
      Multiplicative.ofAdd (if k = c v then 1 else 0) := by
  rw [parity, CoxeterSystem.lift_apply_simple]
  by_cases h : k = c v
  · subst h
    rw [Pi.mulSingle_eq_same, if_pos rfl]
  · rw [Pi.mulSingle_eq_of_ne h, if_neg h, ofAdd_zero]

open Classical in
/-- Property. The parities of an element are those of the numbers of generators of each colour in
any word for it. -/
theorem parity_wordProd (ω : List V) (k : ι) :
    parity G c ((coxeterMatrix G).toCoxeterSystem.wordProd ω) k =
      Multiplicative.ofAdd (((ω.map c).count k : ℕ) : ZMod 2) := by
  induction ω with
  | nil => simp
  | cons v ω ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, Pi.mul_apply, ih, parity_simple, ← ofAdd_add,
      List.map_cons, List.count_cons, Nat.cast_add, add_comm]
    congr 2
    by_cases h : k = c v
    · simp [h]
    · simp [h, Ne.symm h]

open Classical in
/-- Property. A word is in the even subgroup exactly when every colour occurs an even number of
times. -/
theorem wordProd_mem_evenSubgroup_iff (ω : List V) :
    (coxeterMatrix G).toCoxeterSystem.wordProd ω ∈ evenSubgroup G c ↔
      ∀ k, Even ((ω.map c).count k) := by
  rw [evenSubgroup, MonoidHom.mem_ker, funext_iff]
  refine forall_congr' fun k => ?_
  rw [parity_wordProd, Pi.one_apply, ofAdd_eq_one, ZMod.natCast_eq_zero_iff_even]

/-- Non-example. The generator of a vertex is not in the even subgroup. -/
theorem simple_notMem_evenSubgroup (v : V) :
    (coxeterMatrix G).toCoxeterSystem.simple v ∉ evenSubgroup G c := by
  classical
  rw [← CoxeterSystem.wordProd_singleton, wordProd_mem_evenSubgroup_iff]
  exact fun h => absurd (h (c v)) (by simp)

/-- Link. With a single colour the even subgroup consists of the elements of even length, the kernel
of Mathlib's `CoxeterSystem.lengthParity`. -/
theorem evenSubgroup_const :
    evenSubgroup G (fun _ => ()) = (coxeterMatrix G).toCoxeterSystem.lengthParity.ker := by
  ext w
  let cs := (coxeterMatrix G).toCoxeterSystem
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  have h : cs.lengthParity (cs.wordProd ω) = Multiplicative.ofAdd (ω.length : ZMod 2) := by
    rw [CoxeterSystem.wordProd, map_list_prod, List.map_map, CoxeterSystem.lengthParity_comp_simple,
      List.map_const', List.prod_replicate, ← ofAdd_nsmul, nsmul_one]
  rw [wordProd_mem_evenSubgroup_iff, MonoidHom.mem_ker, h, ofAdd_eq_one,
    ZMod.natCast_eq_zero_iff_even]
  simp

/-- Property. For finitely many colours the even subgroup has finite index. -/
theorem finiteIndex_evenSubgroup [Finite ι] : (evenSubgroup G c).FiniteIndex := by
  have : Finite (Multiplicative (ZMod 2)) := inferInstanceAs (Finite (ZMod 2))
  exact Subgroup.finiteIndex_ker _

end Parity

/-- Example. For a complete graph, every vertex with its own colour, the even subgroup is trivial:
the group is a product of copies of `ℤ/2`. -/
theorem evenSubgroup_top : evenSubgroup (⊤ : SimpleGraph V) id = ⊥ := by
  classical
  let cs := (coxeterMatrix (⊤ : SimpleGraph V)).toCoxeterSystem
  have hcomm (v w : V) : Commute (cs.simple v) (cs.simple w) := by
    by_cases h : v = w
    · rw [h]
    have h2 := cs.simple_mul_simple_pow v w
    rw [coxeterMatrix_of_adj ⊤ h, pow_two] at h2
    exact (eq_inv_of_mul_eq_one_left h2).trans (by rw [mul_inv_rev, cs.inv_simple, cs.inv_simple])
  have key (n : ℕ) : ∀ ω : List V, ω.length ≤ n → (∀ k, Even (ω.count k)) → cs.wordProd ω = 1 := by
    induction n with
    | zero =>
      intro ω hω _
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hω), cs.wordProd_nil]
    | succ n ih =>
      rintro (_ | ⟨v, ω⟩) hω he
      · exact cs.wordProd_nil
      have hv : v ∈ ω := by
        by_contra hv
        exact absurd (he v) (by simp [List.count_eq_zero_of_not_mem hv])
      have hp : cs.wordProd ω = cs.simple v * cs.wordProd (ω.erase v) :=
        ((List.perm_cons_erase hv).map cs.simple).prod_eq' (List.pairwise_map.2
          (List.pairwise_of_forall fun x y => hcomm x y))
      rw [cs.wordProd_cons, hp, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
      refine ih _ ?_ fun k => ?_
      · rw [List.length_erase_of_mem hv]
        simp at hω
        omega
      · have := he k
        rw [List.count_cons] at this
        rw [List.count_erase]
        have hpos : k = v → 0 < ω.count k := fun h => h ▸ List.count_pos_iff.2 hv
        by_cases h : k = v
        · subst h
          simp only [beq_self_eq_true, if_true] at this ⊢
          have := hpos rfl
          grind
        · simpa [h, Ne.symm h] using this
  refine (Subgroup.eq_bot_iff_forall _).2 fun w hw => ?_
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  refine key ω.length ω le_rfl fun k => ?_
  simpa using (wordProd_mem_evenSubgroup_iff _ _ _).1 hw k

/-- Example. For two vertices without an edge the group is the infinite dihedral group: the square
of the product of its generators is an element of the even subgroup other than `1`. -/
theorem sq_mem_evenSubgroup_bot :
    let cs := (coxeterMatrix (⊥ : SimpleGraph Bool)).toCoxeterSystem
    (cs.simple false * cs.simple true) ^ 2 ∈ evenSubgroup ⊥ id ∧
      (cs.simple false * cs.simple true) ^ 2 ≠ 1 := by
  intro cs
  constructor
  · have h : (cs.simple false * cs.simple true) ^ 2 = cs.wordProd [false, true, false, true] := by
      simp [CoxeterSystem.wordProd, pow_two, mul_assoc]
    rw [h, wordProd_mem_evenSubgroup_iff]
    rintro (_ | _) <;> simp
  · intro h
    let f : Bool → DihedralGroup 0 := fun b => DihedralGroup.sr (if b then 1 else 0)
    have hf : (coxeterMatrix (⊥ : SimpleGraph Bool)).IsLiftable f := by
      intro v w
      by_cases hv : v = w
      · subst hv
        rw [CoxeterMatrix.diagonal, pow_one]
        exact DihedralGroup.sr_mul_self _
      · rw [coxeterMatrix_of_not_adj _ hv (by simp), pow_zero]
    have h1 := congrArg (cs.lift ⟨f, hf⟩) h
    rw [map_pow, map_mul, CoxeterSystem.lift_apply_simple, CoxeterSystem.lift_apply_simple,
      map_one] at h1
    exact absurd h1 (by decide)

end Published2.RightAngledCoxeter.Sanity
