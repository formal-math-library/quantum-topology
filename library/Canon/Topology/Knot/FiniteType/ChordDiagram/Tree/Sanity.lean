import Canon.Topology.Knot.FiniteType.ChordDiagram.Tree
import Canon.Lemmas.Topology.Knot.JacobiVertexFree
import Canon.Lemmas.JacobiDiagram.OfGraph

noncomputable section

open JacobiDiagram JacobiSpace JacobiAlgebra

namespace ChordDiagramTreeSanity

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
def cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The strut `T_∅` from the point `0` to the point `1`. -/
abbrev strut : JacobiDiagram (.twist 0) (Fin 2) := basisT (1 : Equiv.Perm (Fin 0))

/-- The tadpole, a vertex with a loop (slots `1`, `2`) and a leg at the point `0`. -/
def tadpole : JacobiDiagram (.twist 0) (Fin 1) where
  ends := {.inner 0 0, .leg 0 0, .inner 0 1, .inner 0 2}
  pair e := if e = .inner 0 0 then .leg 0 0 else if e = .leg 0 0 then .inner 0 0 else
    if e = .inner 0 1 then .inner 0 2 else if e = .inner 0 2 then .inner 0 1 else e
  pair_pair e := by split_ifs <;> simp_all
  pair_eq_self e := by split_ifs <;> simp_all
  inner_mem v k k' h := by
    have hv : v = 0 := by by_contra hv; simp [hv] at h
    subst hv; revert k'; decide

/-- The half-edges of a strut `0 — 1` beside a tadpole with its leg at the point `2`. -/
def strutTadpoleEnds : Finset (JacobiDiagram.HalfEdge (.twist 0) (Fin 3)) :=
  {.leg 0 0, .leg 1 0, .inner 0 0, .leg 2 0, .inner 0 1, .inner 0 2}

/-- A strut `0 — 1` beside a tadpole with its leg at the point `2`. -/
def strutTadpole : JacobiDiagram (.twist 0) (Fin 3) where
  ends := strutTadpoleEnds
  pair e := if e = .leg 0 0 then .leg 1 0 else if e = .leg 1 0 then .leg 0 0 else
    if e = .inner 0 0 then .leg 2 0 else if e = .leg 2 0 then .inner 0 0 else
    if e = .inner 0 1 then .inner 0 2 else if e = .inner 0 2 then .inner 0 1 else e
  pair_pair e := by
    by_cases h : e ∈ strutTadpoleEnds
    · revert e; decide
    · simp only [strutTadpoleEnds, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      simp [h1, h2, h3, h4, h5, h6]
  pair_eq_self e := by
    by_cases h : e ∈ strutTadpoleEnds
    · revert e; decide
    · simp only [h, not_false_eq_true, iff_true]
      simp only [strutTadpoleEnds, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      simp [h1, h2, h3, h4, h5, h6]
  inner_mem v k k' h := by
    have hv : v = 0 := by by_contra hv; simp [strutTadpoleEnds, hv] at h
    subst hv; revert k'; decide

/-- The half-edges of the strut. -/
theorem strut_ends : ∀ e ∈ strut.ends, e = .leg 0 0 ∨ e = .leg 1 1 := by decide

/-- The identity of `S_4` has no descent.
Catalogue: qt-not-descent-number-of-a-permutation. -/
theorem descentCount_one : (1 : Equiv.Perm (Fin 4)).descentCount = 0 := by decide

/-- The reversal `j ↦ 3 - j` of `S_4` has three descents.
Catalogue: qt-not-descent-number-of-a-permutation. -/
theorem descentCount_rev : (Fin.revPerm : Equiv.Perm (Fin 4)).descentCount = 3 := by decide

/-- The word `1 2 0` has one descent (at its second letter).
Catalogue: qt-not-descent-number-of-a-permutation. -/
theorem descentCount_cyc : cyc.descentCount = 1 := by decide

/-- The permutation of `Fin 4` with word `1 3 0 2`; its inverse has the word `2 0 3 1`. -/
def zig : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3

/-- The word of `zig` is `1 3 0 2`, and that of its inverse is `2 0 3 1`. -/
theorem zig_word : (zig 0 = 1 ∧ zig 1 = 3 ∧ zig 2 = 0 ∧ zig 3 = 2) ∧
    (zig⁻¹ 0 = 2 ∧ zig⁻¹ 1 = 0 ∧ zig⁻¹ 2 = 3 ∧ zig⁻¹ 3 = 1) := by decide

/-- The word `1 3 0 2` has one descent (`3 > 0`). Its inverse `2 0 3 1` has two, so the count is
taken along positions and not along values. -/
theorem descentCount_zig : zig.descentCount = 1 ∧ zig⁻¹.descentCount = 2 := by decide

/-- The word `0 2 1 3`, a transposition of neighbours, has exactly one descent. -/
theorem descentCount_swap : (Equiv.swap 1 2 : Equiv.Perm (Fin 4)).descentCount = 1 := by decide

/-- The six elements of `S_3` by descent number: the Eulerian numbers `1, 4, 1`. -/
theorem descentCount_distribution :
    ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter fun τ => τ.descentCount = 0).card = 1 ∧
    ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter fun τ => τ.descentCount = 1).card = 4 ∧
    ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter fun τ => τ.descentCount = 2).card = 1 := by
  decide

/-- There are `k - 1` positions `j` with `j + 1 < k`. -/
theorem card_positions (k : ℕ) :
    (Finset.univ.filter fun j : Fin k => j.1 + 1 < k).card = k - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (Finset.univ.filter fun j : Fin k => j.1 + 1 < k) =
        Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Fin.ext_iff]
      omega
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- The number of ascents of `τ`, the positions `j` with `τ j < τ (j + 1)`. -/
def ascentCount {k : ℕ} (τ : Equiv.Perm (Fin k)) : ℕ :=
  (Finset.univ.filter fun j : Fin k => ∃ h : j.1 + 1 < k, τ j < τ ⟨j.1 + 1, h⟩).card

/-- Every position `j` with `j + 1 < k` is a descent or an ascent, and never both. -/
theorem descentCount_add_ascentCount {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    τ.descentCount + ascentCount τ = k - 1 := by
  unfold Equiv.Perm.descentCount ascentCount
  rw [← card_positions k, ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases lt_trichotomy (τ ⟨j.1 + 1, h⟩) (τ j) with h1 | h1 | h1
      · exact .inl ⟨h, h1⟩
      · have := congrArg Fin.val (τ.injective h1); simp at this
      · exact .inr ⟨h, h1⟩
  · rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    obtain ⟨h, h1⟩ := hj
    obtain ⟨h', h2⟩ := hj'
    exact lt_asymm h1 h2

/-- A permutation of `k ≥ 1` letters has at most `k - 1` descents. -/
theorem descentCount_le {k : ℕ} (τ : Equiv.Perm (Fin k)) : τ.descentCount ≤ k - 1 :=
  (descentCount_add_ascentCount τ) ▸ Nat.le_add_right _ _

/-- Reading a word backwards exchanges its descents and its ascents. -/
theorem descentCount_mul_revPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    (τ * Fin.revPerm).descentCount = ascentCount τ := by
  unfold Equiv.Perm.descentCount ascentCount
  refine Finset.card_bij' (fun j hj => ⟨k - 2 - j.1, by have := j.2; omega⟩)
    (fun j hj => ⟨k - 2 - j.1, by have := j.2; omega⟩) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨h, h1⟩ := hj
    refine ⟨by omega, ?_⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply] at h1
    convert h1 using 2 <;> ext <;> simp [Fin.rev] <;> omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨h, h1⟩ := hj
    refine ⟨by omega, ?_⟩
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply]
    convert h1 using 2 <;> ext <;> simp [Fin.rev] <;> omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨h, -⟩ := hj
    ext; simp only; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨h, -⟩ := hj
    ext; simp only; omega

/-- The descent numbers of a word and of the same word read backwards add up to `k - 1`. -/
theorem descentCount_add_descentCount_mul_revPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    τ.descentCount + (τ * Fin.revPerm).descentCount = k - 1 := by
  rw [descentCount_mul_revPerm, descentCount_add_ascentCount]

/-- The identity is the only permutation without a descent. -/
theorem descentCount_eq_zero_iff {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    τ.descentCount = 0 ↔ τ = 1 := by
  constructor
  · intro h
    unfold Equiv.Perm.descentCount at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    rcases k with _ | k
    · exact Subsingleton.elim _ _
    · have hmono : StrictMono τ := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        have hi := h (Finset.mem_univ i.castSucc)
        have hne : τ i.succ ≠ τ i.castSucc := fun e => by
          have := congrArg Fin.val (τ.injective e); simp at this
        have hi' : ¬ τ i.succ < τ i.castSucc := fun hlt => hi ⟨by simp, hlt⟩
        exact lt_of_le_of_ne (not_lt.1 hi') hne.symm
      exact Equiv.ext fun x => le_antisymm hmono.apply_le hmono.le_apply
  · rintro rfl
    unfold Equiv.Perm.descentCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - ⟨h, hlt⟩
    simp only [Equiv.Perm.coe_one, id_eq, Fin.lt_def] at hlt
    omega

/-- The count in the numbering from `1`: if `τ` is the map of `{1, …, n}` that `σ` gives after the
shift by one, `τ (j + 1) = σ j + 1`, then `r(σ)` is the number of `i` with `1 ≤ i ≤ n - 1` and
`τ i > τ (i + 1)`. -/
theorem descentCount_eq_card_shifted {n : ℕ} (σ : Equiv.Perm (Fin n)) (τ : ℕ → ℕ)
    (hτ : ∀ j : Fin n, τ (j.1 + 1) = (σ j).1 + 1) :
    σ.descentCount = ((Finset.Icc 1 (n - 1)).filter fun i => τ i > τ (i + 1)).card := by
  unfold Equiv.Perm.descentCount
  refine Finset.card_bij' (fun j _ => j.1 + 1) (fun i hi => ⟨i - 1, by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi; omega⟩) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨h, hlt⟩ := hj
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨by omega, ?_⟩
    have h1 := hτ j
    have h2 := hτ ⟨j.1 + 1, h⟩
    rw [h1, h2]
    have := Fin.lt_def.1 hlt
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨h1, h2⟩, hgt⟩ := hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e : i - 1 + 1 = i := by omega
    refine ⟨by omega, ?_⟩
    have h3 := hτ ⟨i - 1, by omega⟩
    have h4 := hτ ⟨i, by omega⟩
    simp only [e] at h3 h4
    rw [h3, h4] at hgt
    simp only [Fin.lt_def, e]
    omega
  · intro j _
    rfl
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    simp only
    omega

/-- The strut on two points is a tree.
Catalogue: qt-def-tree-reduced-part-of-the-jacobi-diagram-space. -/
theorem strut_isTree : strut.IsTree := by
  refine ⟨fun e he e' he' => ?_, by decide⟩
  have h01 : strut.pair (.leg 0 0) = .leg 1 1 := by decide
  have h10 : strut.pair (.leg 1 1) = .leg 0 0 := by decide
  rcases strut_ends e he with rfl | rfl <;> rcases strut_ends e' he' with rfl | rfl
  · exact .refl
  · exact .single (Or.inl h01.symm)
  · exact .single (Or.inl h10.symm)
  · exact .refl

/-- The strut has one leg at each of its two points.
Catalogue: qt-def-tree-reduced-part-of-the-jacobi-diagram-space. -/
theorem strut_isOnPoints : strut.IsOnPoints := by
  intro i
  fin_cases i
  · refine ⟨0, by decide, fun n hn => ?_⟩
    rcases strut_ends _ hn with h | h <;> simp_all
  · refine ⟨1, by decide, fun n hn => ?_⟩
    rcases strut_ends _ hn with h | h <;> simp_all

/-- The tadpole (connected, with a loop) is not a tree.
Catalogue: qt-def-tree-reduced-part-of-the-jacobi-diagram-space. -/
theorem tadpole_not_isTree : ¬tadpole.IsTree := fun h => absurd h.2 (by decide)

/-- A strut beside a tadpole has as many legs as a tree (three legs, one vertex) but is not
connected, so it is not a tree.
Catalogue: qt-def-tree-reduced-part-of-the-jacobi-diagram-space. -/
theorem strutTadpole_not_isTree : ¬strutTadpole.IsTree := by
  rintro ⟨hc, -⟩
  have key : ∀ b, Relation.ReflTransGen (fun a b => b = strutTadpole.pair a ∨
      ∃ v k k', a = .inner v k ∧ b = .inner v k') (.leg 0 0) b →
      b = .leg 0 0 ∨ b = .leg 1 0 := by
    intro b hb
    induction hb with
    | refl => exact .inl rfl
    | tail _ hab ih =>
      rcases ih with rfl | rfl <;> rcases hab with rfl | ⟨v, k, k', h, -⟩ <;>
        first | decide | simp at h
  rcases key _ (hc _ (by decide) (.inner 0 0) (by decide)) with h | h <;> simp at h

/-- `T_τ` for `τ = (1 2 0)`: the legs along the spine are `τ(0) + 1, τ(1) + 1, τ(2) + 1 = 2, 3, 1`.
Catalogue: qt-def-the-basis-diagram-t. -/
theorem basisT_cyc_legs : (basisT cyc).pair (.inner 0 1) = .leg 2 1 ∧
    (basisT cyc).pair (.inner 1 1) = .leg 3 2 ∧ (basisT cyc).pair (.inner 2 1) = .leg 1 3 := by
  decide

/-- `T_1 ∈ A(3)`: the spine runs from the point `0` (slot `0`, west) to the point `2` (slot `2`,
east), the leg `1` below.
Catalogue: qt-def-the-basis-diagram-t. -/
theorem basisT_one_slots : (basisT (1 : Equiv.Perm (Fin 1))).pair (.inner 0 0) = .leg 0 0 ∧
    (basisT (1 : Equiv.Perm (Fin 1))).pair (.inner 0 1) = .leg 1 1 ∧
    (basisT (1 : Equiv.Perm (Fin 1))).pair (.inner 0 2) = .leg 2 2 := by
  decide

/-- `S_1 ∈ A(3)` (`m = 2`): the spine runs from the point `m = 2` to the point `m - 1 = 1`, the
leg `0` below.
Catalogue: qt-def-the-basis-diagram-s-of-a-m-1-tree. -/
theorem basisS_one_slots : (basisS (1 : Equiv.Perm (Fin 1))).pair (.inner 0 0) = .leg 2 0 ∧
    (basisS (1 : Equiv.Perm (Fin 1))).pair (.inner 0 1) = .leg 0 1 ∧
    (basisS (1 : Equiv.Perm (Fin 1))).pair (.inner 0 2) = .leg 1 2 := by
  decide

/-- `S_σ ∈ A(5)` (`m = 4`) for `σ = (1 2 0)`: spine `4 — 1 — 2 — 0 — 3`.
Catalogue: qt-def-the-basis-diagram-s-of-a-m-1-tree. -/
theorem basisS_cyc_legs : (basisS cyc).pair (.inner 0 0) = .leg 4 0 ∧
    (basisS cyc).pair (.inner 0 1) = .leg 1 1 ∧ (basisS cyc).pair (.inner 1 1) = .leg 2 2 ∧
    (basisS cyc).pair (.inner 2 1) = .leg 0 3 ∧ (basisS cyc).pair (.inner 2 2) = .leg 3 4 := by
  decide

/-- The relation whose reflexive-transitive closure is connectivity in `IsTree`. -/
theorem treeRel_symm {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (a b : HalfEdge X Y)
    (h : b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') :
    a = D.pair b ∨ ∃ v k k', b = .inner v k ∧ a = .inner v k' := by
  rcases h with rfl | ⟨v, k, k', rfl, rfl⟩
  · exact .inl (D.pair_pair a).symm
  · exact .inr ⟨v, k', k, rfl, rfl⟩

/-- The reflexive-transitive closure of a symmetric relation is symmetric. -/
theorem reflTransGen_swap_of_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a)
    {a b : α} (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (hr _ _ hbc) ih

/-- Every slot of a spine vertex is joined to the first leg. -/
theorem caterpillar_inner_reach {X : TangleSkeleton} {Y : Type*} [DecidableEq Y] {n : ℕ}
    (f : Fin (n + 2) → Y) (v : ℕ) (hv : v < n) (k : Fin 3) :
    Relation.ReflTransGen (fun a b => b = (caterpillar (X := X) f).pair a ∨
      ∃ v k k', a = .inner v k ∧ b = .inner v k') (.inner v k) (.leg (f 0) 0) := by
  induction v generalizing k with
  | zero =>
    refine .head (Or.inr ⟨0, k, 0, rfl, rfl⟩) (.single (Or.inl ?_))
    simp [caterpillar, caterpillarPair, hv]
  | succ v ih =>
    refine .head (Or.inr ⟨v + 1, k, 0, rfl, rfl⟩) (.head (Or.inl ?_) (ih (by omega) 2))
    simp [caterpillar, caterpillarPair, hv]

/-- Every half-edge of a caterpillar is joined to its first leg. -/
theorem caterpillar_reach {X : TangleSkeleton} {Y : Type*} [DecidableEq Y] {n : ℕ}
    (f : Fin (n + 2) → Y) (e : HalfEdge X Y) (he : e ∈ (caterpillar (X := X) f).ends) :
    Relation.ReflTransGen (fun a b => b = (caterpillar (X := X) f).pair a ∨
      ∃ v k k', a = .inner v k ∧ b = .inner v k') e (.leg (f 0) 0) := by
  simp only [caterpillar, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Finset.mem_univ, and_true] at he
  rcases he with ⟨⟨v, k⟩, hv, rfl⟩ | ⟨p, -, rfl⟩
  · exact caterpillar_inner_reach f v hv k
  · by_cases h0 : p.1 = 0
    · obtain rfl : p = 0 := Fin.ext h0
      exact .refl
    · by_cases h1 : p.1 = n + 1
      · by_cases hn : n = 0
        · subst hn
          refine .single (Or.inl ?_)
          obtain rfl : p = 1 := Fin.ext h1
          simp [caterpillar, caterpillarPair]
        · obtain rfl : p = Fin.last (n + 1) := Fin.ext h1
          refine .head (Or.inl ?_) (caterpillar_inner_reach f (n - 1) (by omega) 2)
          simp [caterpillar, caterpillarPair, hn, Fin.last]
      · refine .head (Or.inl ?_) (caterpillar_inner_reach f (p.1 - 1) (by omega) 1)
        simp [caterpillar, caterpillarPair, h0, h1]

/-- Every caterpillar is a tree: connected, with `n + 2` legs and `n` trivalent vertices.
Catalogue: qt-def-tree-reduced-part-of-the-jacobi-diagram-space. -/
theorem caterpillar_isTree {X : TangleSkeleton} {Y : Type*} [DecidableEq Y] {n : ℕ}
    (f : Fin (n + 2) → Y) : (caterpillar (X := X) f).IsTree := by
  refine ⟨fun e he e' he' => (caterpillar_reach f e he).trans ?_, ?_⟩
  · have h := caterpillar_reach f e' he'
    exact reflTransGen_swap_of_symm (fun a b => treeRel_symm _ a b) h
  · have hi : (caterpillar (X := X) f).ends.filter (·.isInner) =
        (Finset.range n ×ˢ Finset.univ).image (fun x : ℕ × Fin 3 => HalfEdge.inner x.1 x.2) := by
      ext e
      simp only [caterpillar, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨h | ⟨p, -, rfl⟩, hi⟩
        · exact h
        · simp [HalfEdge.isInner] at hi
      · rintro ⟨x, hx, rfl⟩
        exact ⟨.inl ⟨x, hx, rfl⟩, rfl⟩
    have hl : (caterpillar (X := X) f).ends.filter (!·.isInner) =
        Finset.univ.image fun p : Fin (n + 2) => HalfEdge.leg (X := X) (f p) p.1 := by
      ext e
      simp only [caterpillar, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, -, rfl⟩ | h, hi⟩
        · simp [HalfEdge.isInner] at hi
        · exact h
      · rintro ⟨p, hp, rfl⟩
        exact ⟨.inr ⟨p, hp, rfl⟩, rfl⟩
    rw [hi, hl, Finset.card_image_of_injective, Finset.card_image_of_injective]
    · simp
    · rintro ⟨v, k⟩ ⟨w, l⟩ h
      obtain ⟨rfl, rfl⟩ := HalfEdge.inner.inj h
      rfl
    · intro p q h
      exact Fin.ext (HalfEdge.leg.inj h).2

/-- Connectedness is part of being a tree: the tripod `T_1` and the strut beside a tadpole both
have three legs and one trivalent vertex; the tripod is a tree, the diagram with two components is
not.
Catalogue: qt-def-tree-reduced-part-of-the-jacobi-diagram-space. -/
theorem basisT_one_isTree_strutTadpole_not :
    (basisT (1 : Equiv.Perm (Fin 1))).IsTree ∧ ¬strutTadpole.IsTree :=
  ⟨caterpillar_isTree _, strutTadpole_not_isTree⟩

/-- `treeLabels τ` is a bijection of the points. -/
theorem treeLabels_injective {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    Function.Injective (treeLabels τ) := by
  intro p q h
  have hp := p.2
  have hq := q.2
  unfold treeLabels at h
  split_ifs at h with h1 h2 h2
  · exact h
  · have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    have := (τ ⟨q.1 - 1, by omega⟩).2
    omega
  · have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    have := (τ ⟨p.1 - 1, by omega⟩).2
    omega
  · have h' := τ.injective (Fin.castSucc_injective _ (Fin.succ_injective _ h))
    have := congrArg Fin.val h'
    simp only at this
    exact Fin.ext (by omega)

/-- `T_τ` has one leg at each of the `k + 2` points.
Catalogue: qt-def-the-basis-diagram-t. -/
theorem basisT_isOnPoints {k : ℕ} (τ : Equiv.Perm (Fin k)) : (basisT τ).IsOnPoints := by
  intro i
  obtain ⟨p, rfl⟩ := (Finite.injective_iff_surjective.1 (treeLabels_injective τ)) i
  have hmem : ∀ n, HalfEdge.leg (treeLabels τ p) n ∈ (basisT τ).ends ↔ n = p.1 := by
    intro n
    simp only [basisT, caterpillar, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, true_and, reduceCtorEq, and_false, exists_false,
      false_or, HalfEdge.leg.injEq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [treeLabels_injective τ hq]
    · rintro rfl
      exact ⟨p, rfl, rfl⟩
  exact ⟨p.1, (hmem _).2 rfl, fun n hn => (hmem n).1 hn⟩

/-- The renaming of half-edges that permutes the slots of each trivalent vertex `v` by
`π v`, fixing legs and feet. -/
def slotPerm {X : TangleSkeleton} {Y : Type*} (π : ℕ → Equiv.Perm (Fin 3)) :
    Equiv.Perm (HalfEdge X Y) where
  toFun
    | .inner v k => .inner v (π v k)
    | e => e
  invFun
    | .inner v k => .inner v ((π v).symm k)
    | e => e
  left_inv := by rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> simp
  right_inv := by rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> simp

/-- `D` with the slots of each trivalent vertex `v` permuted by `π v`. -/
def slotRelabel {X : TangleSkeleton} {Y : Type*} (π : ℕ → Equiv.Perm (Fin 3))
    (D : JacobiDiagram X Y) : JacobiDiagram X Y where
  ends := D.ends.map (slotPerm π).toEmbedding
  pair e := slotPerm π (D.pair ((slotPerm π).symm e))
  pair_pair e := by simp [D.pair_pair]
  pair_eq_self e := by
    rw [← Equiv.eq_symm_apply, D.pair_eq_self, Finset.mem_map_equiv]
  inner_mem v k k' h := by
    rw [Finset.mem_map_equiv] at h ⊢
    exact D.inner_mem v _ _ h

/-- The slot permutation `τ` at the vertex `v`, the identity at the others. -/
def atVertex (v : ℕ) (τ : Equiv.Perm (Fin 3)) : ℕ → Equiv.Perm (Fin 3) :=
  fun w => if w = v then τ else 1

theorem slotPerm_mul {X : TangleSkeleton} {Y : Type*} (π π' : ℕ → Equiv.Perm (Fin 3)) :
    (slotPerm π * slotPerm π' : Equiv.Perm (HalfEdge X Y)) = slotPerm (fun v => π v * π' v) := by
  ext (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> rfl

theorem slotRelabel_slotRelabel {X : TangleSkeleton} {Y : Type*} (π π' : ℕ → Equiv.Perm (Fin 3))
    (D : JacobiDiagram X Y) :
    slotRelabel π (slotRelabel π' D) = slotRelabel (fun v => π v * π' v) D := by
  have h := slotPerm_mul (X := X) (Y := Y) π π'
  ext e
  · simp only [slotRelabel, Finset.map_map]
    rw [← h]
    rfl
  · simp only [slotRelabel]
    rw [← h]
    rfl

theorem isRelabel_slotRelabel {X : TangleSkeleton} {Y : Type*} (π π' ρ : ℕ → Equiv.Perm (Fin 3))
    (h : ∀ v, ρ v * π v = π' v) (D : JacobiDiagram X Y) :
    IsRelabel (slotPerm ρ) (slotRelabel π D) (slotRelabel π' D) := by
  have hp : (slotPerm ρ * slotPerm π : Equiv.Perm (HalfEdge X Y)) = slotPerm π' := by
    rw [slotPerm_mul]; congr 1; funext v; exact h v
  intro e
  show slotPerm π' (D.pair ((slotPerm π').symm (slotPerm ρ e))) =
    slotPerm ρ (slotPerm π (D.pair ((slotPerm π).symm e)))
  rw [← hp, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  rfl

theorem slotRelabel_one {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    slotRelabel (fun _ => 1) D = D := by
  have h1 : (slotPerm (fun _ => 1) : Equiv.Perm (HalfEdge X Y)) = 1 := by
    ext (⟨w, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> rfl
  ext e
  · simp only [slotRelabel, Finset.mem_map_equiv, h1]
    rfl
  · simp only [slotRelabel, h1]
    rfl

theorem slotPerm_swap12 {X : TangleSkeleton} {Y : Type*} {_ : DecidableEq (HalfEdge X Y)} (v : ℕ)
    (x : HalfEdge X Y) :
    slotPerm (atVertex v (Equiv.swap 1 2)) x = Equiv.swap (HalfEdge.inner v 1) (.inner v 2) x := by
  rw [Equiv.swap_apply_def]
  rcases x with ⟨w, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · by_cases hw : w = v
    · subst hw; fin_cases k <;> simp [slotPerm, atVertex, Equiv.swap_apply_def]
    · simp [slotPerm, atVertex, hw]
  · simp [slotPerm]
  · simp [slotPerm]

/-- Rotating the slots of one vertex is a renaming, so the class does not move. -/
theorem mk_slotRelabel_rotate {X : TangleSkeleton} {Y : Type*} (R : Type*) [CommRing R] (v : ℕ)
    (c : Fin 3) (D : JacobiDiagram X Y) :
    (Submodule.Quotient.mk (Finsupp.single (slotRelabel (atVertex v (Equiv.addRight c)) D) 1) :
      JacobiSpace R X Y) = Submodule.Quotient.mk (Finsupp.single D 1) := by
  have hD : slotRelabel (fun _ => 1) D = D := slotRelabel_one D
  have hiso : IsIso (slotRelabel (fun _ => 1) D) (slotRelabel (atVertex v (Equiv.addRight c)) D) :=
    ⟨slotPerm (atVertex v (Equiv.addRight c)),
      isRelabel_slotRelabel _ _ _ (fun w => mul_one _) D,
      fun w => by
        by_cases hw : w = v
        · exact ⟨w, c, fun k => by simp [slotPerm, atVertex, hw]⟩
        · exact ⟨w, 0, fun k => by simp [slotPerm, atVertex, hw]⟩,
      fun y n => ⟨n, rfl⟩, fun _ t => t, fun _ _ => rfl, fun _ _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩
  rw [hD] at hiso
  have hr : Finsupp.single D (1 : R) - Finsupp.single _ 1 ∈
      Submodule.span R {r | Relator R true r} :=
    Submodule.subset_span (Relator.iso hiso)
  exact ((Submodule.Quotient.eq _).2 hr).symm

/-- Exchanging the slots `0` and `2` of one vertex (a transposition of its three slots)
changes the sign of the class: AS (which exchanges the slots `1` and `2`) after a rotation. -/
theorem mk_slotRelabel_swap02 {X : TangleSkeleton} {Y : Type*} (R : Type*) [CommRing R] (v : ℕ)
    (D : JacobiDiagram X Y) (hv : HalfEdge.inner v 0 ∈ D.ends) :
    (Submodule.Quotient.mk (Finsupp.single (slotRelabel (atVertex v (Equiv.swap 0 2)) D) 1) :
      JacobiSpace R X Y) = -Submodule.Quotient.mk (Finsupp.single D 1) := by
  have hD : slotRelabel (fun _ => 1) D = D := slotRelabel_one D
  have key := isRelabel_slotRelabel (fun _ => 1) (atVertex v (Equiv.swap 1 2))
    (atVertex v (Equiv.swap 1 2)) (fun w => mul_one _) D
  rw [hD] at key
  have has : IsAS D (slotRelabel (atVertex v (Equiv.swap 1 2)) D) := by
    refine ⟨v, hv, fun e => ?_⟩
    convert key e using 2 <;>
      first
      | exact Equiv.ext fun x => (slotPerm_swap12 v x).symm
      | exact (slotPerm_swap12 v _).symm
  have hr : Finsupp.single D (1 : R) + Finsupp.single _ 1 ∈
      Submodule.span R {r | Relator R true r} :=
    Submodule.subset_span (Relator.as rfl has)
  have hr' := (Submodule.Quotient.mk_eq_zero _).2 hr
  rw [Submodule.Quotient.mk_add] at hr'
  rw [← eq_neg_of_add_eq_zero_right hr',
    ← mk_slotRelabel_rotate R v 2 (slotRelabel (atVertex v (Equiv.swap 1 2)) D),
    slotRelabel_slotRelabel]
  congr 3
  funext w
  by_cases hw : w = v
  · simp only [atVertex, hw, if_true]; ext k; fin_cases k <;> rfl
  · simp [atVertex, hw]

/-- The slots `0` and `2` exchanged at the vertices `v < j`, the others fixed. -/
def spineFlip (j : ℕ) : ℕ → Equiv.Perm (Fin 3) :=
  fun v => if v < j then Equiv.swap 0 2 else 1

/-- The induction behind `caterpillar_spineFlip`. -/
theorem mk_caterpillar_spineFlip_le (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    [DecidableEq Y] {n : ℕ} (f : Fin (n + 2) → Y) (j : ℕ) (hj : j ≤ n) :
    (Submodule.Quotient.mk (Finsupp.single (slotRelabel (spineFlip j) (caterpillar (X := X) f)) 1) :
      JacobiSpace R X Y) = (-1) ^ j • Submodule.Quotient.mk (Finsupp.single (caterpillar f) 1) := by
  induction j with
  | zero =>
    have h0 : spineFlip 0 = fun _ => 1 := by funext v; simp [spineFlip]
    rw [h0, slotRelabel_one, pow_zero, one_smul]
  | succ j ih =>
    have hs : spineFlip (j + 1) = fun v => atVertex j (Equiv.swap 0 2) v * spineFlip j v := by
      funext v
      by_cases h1 : v = j
      · simp [spineFlip, atVertex, h1]
      · by_cases h2 : v < j
        · simp [spineFlip, atVertex, h1, h2, show v < j + 1 by omega]
        · simp [spineFlip, atVertex, h1, h2, show ¬v < j + 1 by omega]
    have hmem : HalfEdge.inner j 0 ∈ (slotRelabel (spineFlip j) (caterpillar (X := X) f)).ends := by
      simp only [slotRelabel, Finset.mem_map_equiv]
      show HalfEdge.inner j ((spineFlip j j).symm 0) ∈ _
      rw [show (spineFlip j j).symm 0 = 0 by simp only [spineFlip, lt_irrefl, if_false]; rfl]
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, 0), by simp; omega, rfl⟩)
    rw [hs, ← slotRelabel_slotRelabel, mk_slotRelabel_swap02 R j _ hmem, ih (by omega), pow_succ,
      mul_comm, mul_smul, neg_one_smul]

/-- Exchanging the slots `0` and `2` (west and east) at every spine vertex of a caterpillar with
`n` vertices multiplies its class by `(-1)^n`: the slots `0 → 1 → 2` are read as a cyclic order
through AS (which exchanges the slots `1`, `2`) and renaming (which rotates them).
Catalogue: qt-def-the-basis-diagram-t. -/
theorem caterpillar_spineFlip (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}
    [DecidableEq Y] {n : ℕ} (f : Fin (n + 2) → Y) :
    (Submodule.Quotient.mk (Finsupp.single (slotRelabel (spineFlip n) (caterpillar (X := X) f)) 1) :
      JacobiSpace R X Y) = (-1) ^ n • Submodule.Quotient.mk (Finsupp.single (caterpillar f) 1) :=
  mk_caterpillar_spineFlip_le R f n le_rfl

/-- The half-edges of the tripod `T_1` and of its image under the inversion. -/
def tripodEnds : Finset (HalfEdge (.twist 0) (Fin 3)) :=
  {.inner 0 0, .inner 0 1, .inner 0 2, .leg 0 0, .leg 1 1, .leg 2 2, .leg 0 2, .leg 2 0}

/-- The inversion `0, 1, 2 ↦ 2, 1, 0` of `T_1` is `T_1` with its slots `0`, `2` exchanged,
up to renumbering the legs. -/
theorem isIso_tripod_inversion :
    IsIso (slotRelabel (spineFlip 1) (basisT (1 : Equiv.Perm (Fin 1))))
      (caterpillar (X := .twist 0) ![(2 : Fin 3), 1, 0]) := by
  refine ⟨Equiv.swap (.leg 0 0) (.leg 0 2) * Equiv.swap (.leg 2 2) (.leg 2 0), fun e => ?_,
    fun v => ⟨v, 0, fun k => ?_⟩, fun y n => ?_, fun _ t => t, fun _ _ => ?_,
    fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩
  · by_cases he : e ∈ tripodEnds
    · revert e; decide
    · have hA : ∀ x ∈ (slotRelabel (spineFlip 1) (basisT (1 : Equiv.Perm (Fin 1)))).ends,
          x ∈ tripodEnds := by decide
      have hB : ∀ x ∈ (caterpillar (X := .twist 0) ![(2 : Fin 3), 1, 0]).ends, x ∈ tripodEnds := by
        decide
      have hσ : (Equiv.swap (.leg 0 0) (.leg 0 2) * Equiv.swap (.leg 2 2) (.leg 2 0) :
          Equiv.Perm (HalfEdge (.twist 0) (Fin 3))) e = e := by
        simp only [tripodEnds, Finset.mem_insert, Finset.mem_singleton, not_or] at he
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne he.2.2.2.2.2.1 he.2.2.2.2.2.2.2,
          Equiv.swap_apply_of_ne_of_ne he.2.2.2.1 he.2.2.2.2.2.2.1]
      rw [hσ, ((slotRelabel _ _).pair_eq_self e).2 fun h => he (hA e h),
        ((caterpillar _).pair_eq_self e).2 fun h => he (hB e h), hσ]
  · simp [Equiv.swap_apply_def]
  · by_cases h : (y = 0 ∨ y = 2) ∧ (n = 0 ∨ n = 2)
    · refine ⟨2 - n, ?_⟩
      obtain ⟨hy | hy, hn | hn⟩ := h <;> subst hy hn <;> decide
    · refine ⟨n, ?_⟩
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, HalfEdge.leg.injEq]
      split_ifs <;> simp_all
  · simp [Equiv.swap_apply_def]

/-- Lemma 2.3 at `m = 3`: the inversion `0, 1, 2 ↦ 2, 1, 0` takes `T_3 = ½ T_1` to `(-1)^{3-2} T_3`
(the image of `T_1` is the caterpillar with legs `2, 1, 0`; one vertex changes its orientation).
Holds under a global mirror of the slot convention too; it does not fix the handedness.
Catalogue: qt-def-the-chord-diagram-t-m. -/
theorem circleTree_one_inversion (R : Type*) [Field R] [CharZero R] :
    (1 / 2 : R) • (Submodule.Quotient.mk (Finsupp.single (caterpillar ![(2 : Fin 3), 1, 0]) 1) :
      JacobiSpace R (.twist 0) (Fin 3)) = (-1) ^ (3 - 2) • circleTree R 1 := by
  have hiso : Finsupp.single (slotRelabel (spineFlip 1) (basisT (1 : Equiv.Perm (Fin 1)))) (1 : R) -
      Finsupp.single (caterpillar ![(2 : Fin 3), 1, 0]) 1 ∈
        Submodule.span R {r | Relator R true r} :=
    Submodule.subset_span (Relator.iso isIso_tripod_inversion)
  rw [← (Submodule.Quotient.eq _).2 hiso, basisT, caterpillar_spineFlip, circleTree,
    Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1, basisT, smul_comm]
  have hd : (1 : Equiv.Perm (Fin 1)).descentCount = 0 := by decide
  simp [treeCoeff, hd, one_add_one_eq_two]

variable (R : Type*) [Field R]

/-- `A(0)_tree = 0`: a tree has at least two legs.
Catalogue: qt-def-tree-reduced-part-of-the-jacobi-diagram-space. -/
theorem treePart_zero : treePart R 0 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨D, ⟨-, -, hc⟩, rfl⟩
  exfalso
  have h : D.ends.filter (!·.isInner) = ∅ := by
    refine Finset.filter_false_of_mem fun e _ => ?_
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · simp [HalfEdge.isInner]
    · exact y.elim0
    · exact j.elim (fun i => i.elim0) (fun i => i.elim0)
  rw [h, Finset.card_empty] at hc
  omega

/-- `A(1)_tree = 0`: a diagram with support one point has one leg, a tree at least two.
Catalogue: qt-def-tree-reduced-part-of-the-jacobi-diagram-space. -/
theorem treePart_one : treePart R 1 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨D, ⟨hP, -, hc⟩, rfl⟩
  exfalso
  have hle : (D.ends.filter (!·.isInner)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [Finset.mem_filter] at ha hb
    obtain ⟨n, -, hn⟩ := hP 0
    rcases a with ⟨v, k⟩ | ⟨y, p⟩ | ⟨j, t⟩
    · simp [HalfEdge.isInner] at ha
    · rcases b with ⟨v', k'⟩ | ⟨y', p'⟩ | ⟨j', t'⟩
      · simp [HalfEdge.isInner] at hb
      · obtain rfl := Subsingleton.elim y 0
        obtain rfl := Subsingleton.elim y' 0
        rw [hn p ha.1, hn p' hb.1]
      · exact j'.elim (fun i => i.elim0) (fun i => i.elim0)
    · exact j.elim (fun i => i.elim0) (fun i => i.elim0)
  omega

/-- The strut lies in `A(2)_tree`.
Catalogue: qt-def-tree-reduced-part-of-the-jacobi-diagram-space. -/
theorem strut_mem_treePart :
    (Submodule.Quotient.mk (Finsupp.single strut 1) : JacobiSpace R (.twist 0) (Fin 2)) ∈
      treePart R 2 :=
  Submodule.subset_span
    ⟨strut, (⟨strut_isOnPoints, strut_isTree⟩ : strut.IsOnPoints ∧ strut.IsTree), rfl⟩

/-- `A(2)_tree ≠ 0`: the class of the strut is not zero, since a linear form on `A(2)` takes the
value `1` on it (it counts the diagrams without trivalent vertices). -/
theorem treePart_two_ne_bot : treePart R 2 ≠ ⊥ := fun h => by
  have hmem := strut_mem_treePart R
  rw [h, Submodule.mem_bot] at hmem
  refine JacobiSpace.mk_single_ne_zero_of_vertexFree R (Fin 2) strut (fun e he => ?_) hmem
  rcases strut_ends e he with rfl | rfl <;> rfl

/-- Two struts `0 — 1` and `2 — 3` on four points, a forest with two components. -/
def twoStruts : JacobiDiagram (.twist 0) (Fin 4) where
  ends := {.leg 0 0, .leg 1 0, .leg 2 0, .leg 3 0}
  pair e := if e = .leg 0 0 then .leg 1 0 else if e = .leg 1 0 then .leg 0 0 else
    if e = .leg 2 0 then .leg 3 0 else if e = .leg 3 0 then .leg 2 0 else e
  pair_pair e := by split_ifs <;> simp_all
  pair_eq_self e := by split_ifs <;> simp_all
  inner_mem v k k' h := by simp at h

/-- The two struts have one leg at each of the four points: a diagram with support four points. -/
theorem twoStruts_isOnPoints : twoStruts.IsOnPoints := by
  intro i
  refine ⟨0, ?_, fun n hn => ?_⟩
  · fin_cases i <;> decide
  · simp only [twoStruts, Finset.mem_insert, Finset.mem_singleton, HalfEdge.leg.injEq] at hn
    rcases hn with h | h | h | h <;> exact h.2

/-- The two struts are not a tree: four legs, no trivalent vertex. -/
theorem twoStruts_not_isTree : ¬twoStruts.IsTree := fun h => absurd h.2 (by decide)

/-- A tree with one leg at each of `m ≥ 3` points has a trivalent vertex (it has `m - 2` of
them). -/
theorem exists_inner_of_mem_pointTrees {m : ℕ} (hm : 3 ≤ m)
    {D : JacobiDiagram (.twist 0) (Fin m)} (hD : D ∈ pointTrees m) :
    ∃ v k, HalfEdge.inner v k ∈ D.ends := by
  obtain ⟨hP, -, hc⟩ := hD
  choose n hn _ using hP
  have hle : m ≤ (D.ends.filter (!·.isInner)).card := by
    have hinj : Function.Injective fun i : Fin m =>
        (HalfEdge.leg i (n i) : HalfEdge (.twist 0) (Fin m)) :=
      fun i j hij => (HalfEdge.leg.inj hij).1
    have hsub : (Finset.univ.image fun i : Fin m =>
        (HalfEdge.leg i (n i) : HalfEdge (.twist 0) (Fin m))) ⊆
          D.ends.filter (!·.isInner) := by
      intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      exact Finset.mem_filter.2 ⟨hn i, rfl⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
  have hpos : 0 < (D.ends.filter (·.isInner)).card := by omega
  obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter] at he
  rcases e with ⟨v, k⟩ | ⟨y, p⟩ | ⟨j, t⟩
  · exact ⟨v, k, he.1⟩
  · exact absurd he.2 (by simp [HalfEdge.isInner])
  · exact absurd he.2 (by simp [HalfEdge.isInner])

/-- A diagram with support four points that is not a tree and whose class is not in `A(4)_tree`:
the two struts `0 — 1`, `2 — 3`. A linear form on `A(4)` takes the value `1` on them and `0` on
every tree, a tree on four points having trivalent vertices. -/
theorem mk_twoStruts_notMem_treePart :
    (Submodule.Quotient.mk (Finsupp.single twoStruts 1) : JacobiSpace R (.twist 0) (Fin 4)) ∉
      treePart R 4 := fun hmem => by
  obtain ⟨φ, h1, h0⟩ := JacobiSpace.exists_vertexFree_form R (Fin 4)
  have hle : treePart R 4 ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨v, k, hv⟩ := exists_inner_of_mem_pointTrees (by norm_num) hD
    exact LinearMap.mem_ker.2 (h0 D v k hv)
  have hz := LinearMap.mem_ker.1 (hle hmem)
  rw [h1 twoStruts (by decide)] at hz
  exact one_ne_zero hz

/-- `T_2` is the strut (coefficient `1 / (1 · C(0, 0)) = 1`).
Catalogue: qt-def-the-chord-diagram-t-m. -/
theorem circleTree_zero [CharZero R] :
    circleTree R 0 = Submodule.Quotient.mk (Finsupp.single strut 1) := by
  rw [circleTree, Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1]
  have hd : (1 : Equiv.Perm (Fin 0)).descentCount = 0 := by decide
  simp [treeCoeff, hd]

/-- `T_3 = ½ T_1`, the tripod with half weight (coefficient `1 / (2 · C(1, 0))`).
Catalogue: qt-def-the-chord-diagram-t-m. -/
theorem circleTree_one [CharZero R] : circleTree R 1 =
    (1 / 2 : R) • Submodule.Quotient.mk (Finsupp.single (basisT (1 : Equiv.Perm (Fin 1))) 1) := by
  rw [circleTree, Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1]
  have hd : (1 : Equiv.Perm (Fin 1)).descentCount = 0 := by decide
  simp [treeCoeff, hd, one_add_one_eq_two]

/-- In `T_4` the transposition `τ = (1 0)` (one descent) has coefficient `-1 / (3 · C(2, 1))`.
Catalogue: qt-def-the-chord-diagram-t-m. -/
theorem treeCoeff_swap : treeCoeff (Equiv.swap (0 : Fin 2) 1) = -1 / 6 := by
  have hd : (Equiv.swap (0 : Fin 2) 1).descentCount = 1 := by decide
  rw [treeCoeff, hd]
  norm_num

/-- The transposition of `S_2` has descent number `r(τ) = 1`, and its coefficient in `T_4` is
`(-1)^{r(τ)} / (3 · C(2, r(τ))) = -1 / 6`.
Catalogue: qt-def-the-chord-diagram-t-m. -/
theorem treeCoeff_swap_descentCount : (Equiv.swap (0 : Fin 2) 1).descentCount = 1 ∧
    treeCoeff (Equiv.swap (0 : Fin 2) 1) = -1 / 6 :=
  ⟨by decide, treeCoeff_swap⟩

/-- `T_m ∈ A(m)_tree`: each `T_τ` is a tree with one leg at each point.
Catalogue: qt-def-the-chord-diagram-t-m. -/
theorem circleTree_mem_treePart [CharZero R] (k : ℕ) :
    circleTree R k ∈ treePart R (k + 2) :=
  Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨basisT τ, ⟨basisT_isOnPoints τ, caterpillar_isTree _⟩, rfl⟩)

/-- Adding a branch to the strut `0 — 1` at the leg `1` gives the tripod with the slots `0, 1, 2`
at the points `0, 1, 2`.
Catalogue: qt-con-the-branch-adding-injection-i-a-m-tree-a-m-1-tree. -/
theorem isBranchAddition_strut : strut.IsBranchAddition (caterpillar ![(0 : Fin 3), 1, 2]) :=
  ⟨0, 1, 2, by decide⟩

/-- The tripod with the new leg on the other side (slots `0, 1, 2` at `0, 2, 1`) is not the strut
with a branch added.
Catalogue: qt-con-the-branch-adding-injection-i-a-m-tree-a-m-1-tree. -/
theorem not_isBranchAddition_strut :
    ¬strut.IsBranchAddition (caterpillar ![(0 : Fin 3), 2, 1]) := by
  rintro ⟨v, i, i', -, -, -, -, h, -⟩
  by_cases hv : v < 1
  · obtain rfl : v = 0 := by omega
    have hp : (caterpillar (X := .twist 0) ![(0 : Fin 3), 2, 1]).pair (.inner 0 1) = .leg 2 1 := by
      decide
    rw [hp] at h
    exact absurd (HalfEdge.leg.inj h).1 (by decide)
  · have hp : (caterpillar (X := .twist 0) ![(0 : Fin 3), 2, 1]).pair (.inner v 1) =
        .inner v 1 := by simp [caterpillar, caterpillarPair, hv]
    rw [hp] at h
    simp at h

/-- `i(T_2) = [tripod 0, 1, 2]`, for any map with the defining property of `i`.
Catalogue: qt-con-the-branch-adding-injection-i-a-m-tree-a-m-1-tree. -/
theorem addBranch_strut (f : treePart R 2 →ₗ[R] treePart R 3) (hf : IsAddBranch R 1 f) :
    (f ⟨_, strut_mem_treePart R⟩ : JacobiSpace R (.twist 0) (Fin 3)) =
      Submodule.Quotient.mk (Finsupp.single (caterpillar ![(0 : Fin 3), 1, 2]) 1) :=
  hf _ _ (⟨strut_isOnPoints, strut_isTree⟩ : strut.IsOnPoints ∧ strut.IsTree)
    isBranchAddition_strut

/-- `T^n_m = 0` when `m < 2n`: `n` blocks of at least two points do not fit.
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem circleForest_eq_zero [CharZero R] (n m : ℕ) (h : m < 2 * n) : circleForest R n m = 0 := by
  refine Finset.sum_eq_zero fun P hP => ?_
  obtain ⟨hn, hB⟩ := (Finset.mem_filter.1 hP).2
  have h1 := Finset.card_nsmul_le_sum P.parts Finset.card 2 hB
  rw [P.sum_card_parts, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hn] at h1
  omega

/-- `T^1_3 = T_3 = ½ [tripod 0, 1, 2]`: one block, laid in increasing order.
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem circleForest_one_three [CharZero R] : circleForest R 1 3 = (1 / 2 : R) •
    RingQuot.mkAlgHom R (AlgRel R (Fin 3)) (FreeAlgebra.ι R (basisT (1 : Equiv.Perm (Fin 1)))) := by
  have hu : (Finset.univ : Finset (Fin 3)) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  have hc : (Finset.univ : Finset (Fin 3)).card = 1 + 2 := by simp
  rw [circleForest, Finset.sum_eq_single_of_mem (Finpartition.indiscrete hu)]
  · change (∏ B ∈ {Finset.univ}, _) = _
    rw [Finset.prod_singleton, Finset.sum_eq_single_of_mem 1 (by simp) (fun k _ hk =>
      dif_neg (by simp only [Finset.card_univ, Fintype.card_fin]; omega)), dif_pos hc,
      placedTree, Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1]
    have he : ⇑(Finset.univ.orderEmbOfFin hc) = id := (Finset.orderEmbOfFin_unique hc
      (f := id) (fun _ => Finset.mem_univ _) strictMono_id).symm
    have hd : (1 : Equiv.Perm (Fin 1)).descentCount = 0 := by decide
    rw [he, Function.id_comp]
    simp [treeCoeff, hd, basisT, one_add_one_eq_two]
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [Finpartition.indiscrete]⟩
  · intro P hP hne
    exfalso
    apply hne
    obtain ⟨hn, -⟩ := (Finset.mem_filter.1 hP).2
    obtain ⟨B, hB⟩ := Finset.card_eq_one.1 hn
    have hs := P.sum_card_parts
    rw [hB, Finset.sum_singleton] at hs
    ext1
    rw [hB, Finset.eq_of_subset_of_card_le (Finset.subset_univ B) hs.ge]
    rfl

/-- The only partition of the points into one block is the block of all of them. -/
theorem eq_indiscrete_of_card_parts_eq_one {m : ℕ}
    (hu : (Finset.univ : Finset (Fin (m + 1))) ≠ ⊥)
    {P : Finpartition (Finset.univ : Finset (Fin (m + 1)))} (hn : P.parts.card = 1) :
    P = Finpartition.indiscrete hu := by
  obtain ⟨B, hB⟩ := Finset.card_eq_one.1 hn
  have hs := P.sum_card_parts
  rw [hB, Finset.sum_singleton] at hs
  ext1
  rw [hB, Finset.eq_of_subset_of_card_le (Finset.subset_univ B) hs.ge]
  rfl

/-- `T^1_2 = T_2`, the strut between the two points: one block of two points carries a tree with
no trivalent vertex, with coefficient `1`.
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem circleForest_one_two [CharZero R] : circleForest R 1 2 =
    RingQuot.mkAlgHom R (AlgRel R (Fin 2)) (FreeAlgebra.ι R strut) := by
  have hu : (Finset.univ : Finset (Fin 2)) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  have hc : (Finset.univ : Finset (Fin 2)).card = 0 + 2 := by simp
  rw [circleForest, Finset.sum_eq_single_of_mem (Finpartition.indiscrete hu)]
  · change (∏ B ∈ {Finset.univ}, _) = _
    rw [Finset.prod_singleton, Finset.sum_eq_single_of_mem 0 (by simp) (fun k _ hk =>
      dif_neg (by simp only [Finset.card_univ, Fintype.card_fin]; omega)), dif_pos hc,
      placedTree, Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1]
    have he : ⇑(Finset.univ.orderEmbOfFin hc) = id := (Finset.orderEmbOfFin_unique hc
      (f := id) (fun _ => Finset.mem_univ _) strictMono_id).symm
    have hd : (1 : Equiv.Perm (Fin 0)).descentCount = 0 := by decide
    rw [he, Function.id_comp]
    simp [treeCoeff, hd, basisT]
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [Finpartition.indiscrete]⟩
  · exact fun P hP hne => absurd (eq_indiscrete_of_card_parts_eq_one hu
      (Finset.mem_filter.1 hP).2.1) hne

/-- `T^1_2 ≠ 0`: an algebra map to the ground field takes the value `1` on the strut.
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem circleForest_one_two_ne_zero [CharZero R] : circleForest R 1 2 ≠ 0 := fun h => by
  obtain ⟨φ, h1, -⟩ := JacobiAlgebra.exists_vertexFree_algHom R (Fin 2)
  have h2 := h1 strut fun e he => by rcases strut_ends e he with rfl | rfl <;> rfl
  rw [← circleForest_one_two, h, map_zero] at h2
  exact zero_ne_one h2

/-- A block of two points `a < b` carries the strut between them. -/
theorem blockSum_pair [CharZero R] {m : ℕ} {a b : Fin m} (hab : a < b) :
    (∑ k ∈ Finset.range m, if h : ({a, b} : Finset (Fin m)).card = k + 2 then
      placedTree R (({a, b} : Finset (Fin m)).orderEmbOfFin h) else 0) =
      RingQuot.mkAlgHom R (AlgRel R (Fin m)) (FreeAlgebra.ι R (caterpillar ![a, b])) := by
  have hc : ({a, b} : Finset (Fin m)).card = 0 + 2 := Finset.card_pair hab.ne
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) a.2
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hm) (fun k _ hk =>
    dif_neg (by rw [hc]; omega)), dif_pos hc, placedTree, Fintype.sum_unique,
    Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1]
  have he : ⇑(({a, b} : Finset (Fin m)).orderEmbOfFin hc) = ![a, b] :=
    (Finset.orderEmbOfFin_unique hc (f := ![a, b]) (fun i => by fin_cases i <;> simp)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)).symm
  have hl : ![a, b] ∘ treeLabels (1 : Equiv.Perm (Fin 0)) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  have hd : (1 : Equiv.Perm (Fin 0)).descentCount = 0 := by decide
  rw [he, hl]
  simp [treeCoeff, hd]

/-- The three partitions of four points into two pairs. -/
def pairPartition : Fin 3 → Finpartition (Finset.univ : Finset (Fin 4))
  | 0 => ⟨{{0, 1}, {2, 3}}, by decide, by decide, by decide⟩
  | 1 => ⟨{{0, 2}, {1, 3}}, by decide, by decide, by decide⟩
  | 2 => ⟨{{0, 3}, {1, 2}}, by decide, by decide, by decide⟩

/-- A partition of four points into two blocks of at least two points is one of the
three partitions into two pairs. -/
theorem exists_eq_pairPartition {P : Finpartition (Finset.univ : Finset (Fin 4))}
    (hn : P.parts.card = 2) (hB : ∀ B ∈ P.parts, 2 ≤ B.card) : ∃ i, P = pairPartition i := by
  obtain ⟨A, B, hAB, hP⟩ := Finset.card_eq_two.1 hn
  have hA := hB A (by rw [hP]; simp)
  have hB' := hB B (by rw [hP]; simp)
  have hs := P.sum_card_parts
  rw [hP, Finset.sum_pair hAB, Finset.card_univ, Fintype.card_fin] at hs
  have hdisj : Disjoint A B := P.disjoint (by rw [hP]; simp) (by rw [hP]; simp) hAB
  have hBc : B = Aᶜ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_compl.2 fun hxA =>
      Finset.disjoint_left.1 hdisj hxA hx) ?_
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have key : ∀ A : Finset (Fin 4), A.card = 2 →
      ({A, Aᶜ} : Finset (Finset (Fin 4))) = {{0, 1}, {2, 3}} ∨
        ({A, Aᶜ} : Finset (Finset (Fin 4))) = {{0, 2}, {1, 3}} ∨
          ({A, Aᶜ} : Finset (Finset (Fin 4))) = {{0, 3}, {1, 2}} := by decide
  rw [hBc] at hP
  rcases key A (by omega) with h | h | h
  · exact ⟨0, Finpartition.ext (hP.trans h)⟩
  · exact ⟨1, Finpartition.ext (hP.trans h)⟩
  · exact ⟨2, Finpartition.ext (hP.trans h)⟩

/-- `T^2_4` is the sum, over the three ways to split four points into two pairs, of the product
(the disjoint union) of the struts on the two pairs: the sum runs over the partitions and each
partition contributes the product over its blocks.
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem circleForest_two_four [CharZero R] : circleForest R 2 4 =
    RingQuot.mkAlgHom R (AlgRel R (Fin 4)) (FreeAlgebra.ι R (caterpillar ![0, 1])) *
        RingQuot.mkAlgHom R (AlgRel R (Fin 4)) (FreeAlgebra.ι R (caterpillar ![2, 3])) +
      RingQuot.mkAlgHom R (AlgRel R (Fin 4)) (FreeAlgebra.ι R (caterpillar ![0, 2])) *
        RingQuot.mkAlgHom R (AlgRel R (Fin 4)) (FreeAlgebra.ι R (caterpillar ![1, 3])) +
      RingQuot.mkAlgHom R (AlgRel R (Fin 4)) (FreeAlgebra.ι R (caterpillar ![0, 3])) *
        RingQuot.mkAlgHom R (AlgRel R (Fin 4)) (FreeAlgebra.ι R (caterpillar ![1, 2])) := by
  have hfilter : (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin 4)) =>
      P.parts.card = 2 ∧ ∀ B ∈ P.parts, 2 ≤ B.card) = Finset.univ.image pairPartition := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hn, hB⟩
      obtain ⟨i, rfl⟩ := exists_eq_pairPartition hn hB
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> decide
  have hinj : Function.Injective pairPartition := by decide
  rw [circleForest, hfilter, Finset.sum_image fun i _ j _ h => hinj h, Fin.sum_univ_three]
  have h0 : (pairPartition 0).parts = {{0, 1}, {2, 3}} := rfl
  have h1 : (pairPartition 1).parts = {{0, 2}, {1, 3}} := rfl
  have h2 : (pairPartition 2).parts = {{0, 3}, {1, 2}} := rfl
  rw [h0, h1, h2, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide), blockSum_pair R (a := 0) (b := 1) (by decide),
    blockSum_pair R (a := 2) (b := 3) (by decide), blockSum_pair R (a := 0) (b := 2) (by decide),
    blockSum_pair R (a := 1) (b := 3) (by decide), blockSum_pair R (a := 0) (b := 3) (by decide),
    blockSum_pair R (a := 1) (b := 2) (by decide)]

/-- The caterpillar with the labels `f` is the Jacobi diagram of the comb of Le, Murakami
and Ohtsuki whose legs hang in their order, the leg `l` carrying the label `f l`: the two
parts of the library draw the same tree. -/
theorem caterpillar_eq_ofGraph {Y : Type*} [DecidableEq Y] {k : ℕ} (f : Fin (k + 2) → Y) :
    caterpillar f = ofGraph f (LMO.tree.comb (1 : Equiv.Perm (Fin k))) := by
  have hends : (caterpillar (X := .twist 0) f).ends =
      (ofGraph f (LMO.tree.comb (1 : Equiv.Perm (Fin k)))).ends := by
    ext x
    rw [mem_ends_ofGraph]
    simp only [caterpillar, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, true_and, Prod.exists]
    constructor
    · rintro (⟨v, i, hv, rfl⟩ | ⟨p, rfl⟩)
      · exact ⟨Sum.inl (⟨v, hv⟩, i), rfl⟩
      · exact ⟨Sum.inr p, rfl⟩
    · rintro ⟨⟨v, i⟩ | l, rfl⟩
      · exact Or.inl ⟨v, i, v.2, rfl⟩
      · exact Or.inr ⟨l, rfl⟩
  refine JacobiDiagram.ext hends (funext fun x => ?_)
  by_cases hx : ∃ a, ofGraphHalfEdge k f a = x
  · obtain ⟨a, rfl⟩ := hx
    rw [ofGraph_pair_apply, LMO.comb_pair]
    rcases a with ⟨v, i⟩ | l
    · have hv := v.2
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi with rfl | rfl | rfl
      · change caterpillarPair f (.inner v 0) = _
        rw [LMO.combFun_inl_zero]
        by_cases h0 : (v : ℕ) = 0
        · simp [caterpillarPair, h0, show k ≠ 0 by omega]
        · simp [caterpillarPair, hv, h0]
      · change caterpillarPair f (.inner v 1) = _
        rw [LMO.combFun_inl_one]
        simp only [caterpillarPair, hv, dite_true, Equiv.Perm.coe_one, id_eq, ofGraphHalfEdge_inr,
          Fin.val_succ, Fin.val_castSucc]
        rfl
      · change caterpillarPair f (.inner v 2) = _
        rw [LMO.combFun_inl_two]
        by_cases h2 : (v : ℕ) + 1 < k
        · simp [caterpillarPair, hv, h2, show (v : ℕ) + 1 ≠ k by omega]
        · simp [caterpillarPair, hv, show (v : ℕ) + 1 = k by omega]
          rfl
    · change caterpillarPair f (.leg (f l) l) = _
      rw [LMO.combFun_inr]
      by_cases h0 : l = 0
      · subst h0
        by_cases hk : 0 < k
        · simp [caterpillarPair, hk, show k ≠ 0 by omega]
        · obtain rfl : k = 0 := by omega
          simp [caterpillarPair]
      · by_cases hl' : l = Fin.last (k + 1)
        · subst hl'
          by_cases hk : 0 < k
          · simp [caterpillarPair, hk, show k ≠ 0 by omega]
            rfl
          · obtain rfl : k = 0 := by omega
            simp [caterpillarPair]
        · have h0' : (l : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
          have hl'' : (l : ℕ) ≠ k + 1 := fun h => hl' (Fin.ext h)
          simp [caterpillarPair, h0', hl'', l.2]
          rfl
  · have h1 : x ∉ (ofGraph f (LMO.tree.comb (1 : Equiv.Perm (Fin k)))).ends :=
      fun hm => hx (mem_ends_ofGraph.1 hm)
    rw [((ofGraph f _).pair_eq_self x).2 h1, ((caterpillar f).pair_eq_self x).2 (hends ▸ h1)]

/-- `T_{k+2}` laid on the points `e 0, …, e (k + 1)` is the image of the element `T_{k+2}` of the
space of uni-trivalent graphs, the weighted sum of the combs of Le, Murakami and Ohtsuki, under
the map that reads a graph as a Jacobi diagram with the label `e l` on its leg `l`: the two
definitions of `T_m` in the library give the same element.
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem ofGraphSpace_tree_eq_placedTree [CharZero R] {m : ℕ} (k : ℕ) (e : Fin (k + 2) → Fin m) :
    ofGraphSpace R e (LMO.tree R k) = placedTree R e := by
  rw [LMO.tree, placedTree, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hs : ⇑(τ.viaFintypeEmbedding (LMO.hangEmb k)) = treeLabels τ := by
    funext p
    by_cases hp : p.1 = 0 ∨ p.1 = k + 1
    · rw [treeLabels, dif_pos hp]
      refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ?_
      rcases hp with hp | hp
      · rw [show p = 0 from Fin.ext hp]
        exact LMO.zero_notMem_range_hangEmb k
      · rw [show p = Fin.last (k + 1) from Fin.ext hp]
        exact LMO.last_notMem_range_hangEmb k
    · rw [treeLabels, dif_neg hp]
      have hp' : p = LMO.hangEmb k ⟨p.1 - 1, by have := p.2; omega⟩ := by
        refine Fin.ext ?_
        simp only [LMO.hangEmb_apply, Fin.val_succ, Fin.val_castSucc]
        omega
      conv_lhs => rw [hp']
      rw [Equiv.Perm.viaFintypeEmbedding_apply_image, LMO.hangEmb_apply]
      rfl
  rw [map_smul, Jacobi.Diagram.cls_fin, LMO.comb_eq_relabelLegs, ← Jacobi.Space.relabelLegs_of,
    ofGraphSpace_relabelLegs, ofGraphSpace_of, ← caterpillar_eq_ofGraph, hs, eq_ratCast]
  rfl

/-- `T_{k+2}` laid on the points `e 1, …, e (k + 1), e 0` is `T_{k+2}` laid on the points
`e 0, …, e (k + 1)`: the element does not depend on the point at which the cyclic order of its
legs begins (Le, Murakami and Ohtsuki, Proposition 2.6).
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem placedTree_comp_finRotate [CharZero R] {m : ℕ} (k : ℕ) (e : Fin (k + 2) → Fin m) :
    placedTree R (e ∘ ⇑(finRotate (k + 2))) = placedTree R e := by
  rw [← ofGraphSpace_tree_eq_placedTree, ← ofGraphSpace_tree_eq_placedTree,
    ofGraphSpace_tree_comp_finRotate]

/-- `T_{k+2}` may be laid from any of its points on: moving the start of the placement `j` steps
round the cyclic order gives the same element.
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem placedTree_comp_finRotate_pow [CharZero R] {m : ℕ} (k j : ℕ) (e : Fin (k + 2) → Fin m) :
    placedTree R (e ∘ ⇑(finRotate (k + 2) ^ j)) = placedTree R e := by
  induction j generalizing e with
  | zero => rw [pow_zero, Equiv.Perm.coe_one, Function.comp_id]
  | succ j ih =>
    rw [pow_succ, Equiv.Perm.coe_mul, ← Function.comp_assoc, placedTree_comp_finRotate, ih]

/-- `T^n_m` does not depend on the point of a block at which the cyclic order of the block is
taken to begin: when the increasing enumeration of each block `B` is moved `j B` steps round,
the sum over the ways to divide the points is the same. So the increasing order in which
`circleForest` lays each block stands for every placement that keeps the cyclic order.
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem circleForest_eq_sum_rotated [CharZero R] (n m : ℕ) (j : Finset (Fin m) → ℕ) :
    circleForest R n m =
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
          (fun P => P.parts.card = n ∧ ∀ B ∈ P.parts, 2 ≤ B.card),
        ∏ B ∈ P.parts, ∑ k ∈ Finset.range m,
          if h : B.card = k + 2 then
            placedTree R (⇑(B.orderEmbOfFin h) ∘ ⇑(finRotate (k + 2) ^ j B)) else 0 := by
  refine Finset.sum_congr rfl fun P _ => Finset.prod_congr rfl fun B _ =>
    Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [placedTree_comp_finRotate_pow]
  · rfl

/-- `T^1_m = T_m` laid in increasing order: one block is the only way to divide `m ≥ 2` points
into one part.
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem circleForest_one [CharZero R] (k : ℕ) :
    circleForest R 1 (k + 2) = placedTree R (id : Fin (k + 2) → Fin (k + 2)) := by
  have hu : (Finset.univ : Finset (Fin (k + 2))) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  have hc : (Finset.univ : Finset (Fin (k + 2))).card = k + 2 := by simp
  rw [circleForest, Finset.sum_eq_single_of_mem (Finpartition.indiscrete hu)]
  · change (∏ B ∈ {Finset.univ}, _) = _
    rw [Finset.prod_singleton, Finset.sum_eq_single_of_mem k (by simp) (fun j _ hj =>
      dif_neg (by simp only [Finset.card_univ, Fintype.card_fin]; omega)), dif_pos hc]
    have he : ⇑(Finset.univ.orderEmbOfFin hc) = id := (Finset.orderEmbOfFin_unique hc
      (f := id) (fun _ => Finset.mem_univ _) strictMono_id).symm
    rw [he]
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [Finpartition.indiscrete]⟩
  · exact fun P hP hne => absurd (eq_indiscrete_of_card_parts_eq_one hu
      (Finset.mem_filter.1 hP).2.1) hne

/-- `T^1_m` is `T_m` laid from the point `j` on just as well as from the point `0` on.
Catalogue: qt-def-the-multi-component-diagram-t-n-m. -/
theorem circleForest_one_eq_placedTree_finRotate_pow [CharZero R] (k j : ℕ) :
    circleForest R 1 (k + 2) = placedTree R ⇑(finRotate (k + 2) ^ j) := by
  rw [circleForest_one, ← placedTree_comp_finRotate_pow R k j id, Function.id_comp]

end ChordDiagramTreeSanity
