import Canon.Skein.Cluster.FockGoncharov.ClusterComplex
import Mathlib.Analysis.Real.Sqrt

noncomputable section

open scoped Pointwise Classical

namespace ClusterEnsemble.ClusterComplexSanity

open Seed

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The sign character `χ_k : W →* ℤˣ`, `s_k ↦ −1`, `s_l ↦ 1` (`l ≠ k`). -/
def signChar (s : Seed I) (k : {k // k ∉ s.frozen}) : s.Simplex →* ℤˣ :=
  s.mutationCoxeterMatrix.toCoxeterSystem.lift ⟨fun l => if l = k then -1 else 1, fun i i' => by
    by_cases h : i = i'
    · subst h
      simp only [mutationCoxeterMatrix, Matrix.of_apply, if_true, pow_one]
      split_ifs <;> decide
    · simp [mutationCoxeterMatrix, h]⟩

theorem signChar_simple (s : Seed I) (k l : {k // k ∉ s.frozen}) :
    signChar s k (s.mutationCoxeterMatrix.simple l) = if l = k then -1 else 1 :=
  s.mutationCoxeterMatrix.toCoxeterSystem.lift_apply_simple _ l

theorem mutationAction_simple (s : Seed I) (k : {k // k ∉ s.frozen}) :
    s.mutationAction (s.mutationCoxeterMatrix.simple k) = matrixMutation (k : I) :=
  s.mutationCoxeterMatrix.toCoxeterSystem.lift_apply_simple _ k

theorem simple_inv (s : Seed I) (k : {k // k ∉ s.frozen}) :
    (s.mutationCoxeterMatrix.simple k)⁻¹ = s.mutationCoxeterMatrix.simple k :=
  s.mutationCoxeterMatrix.toCoxeterSystem.inv_simple k

@[simp] theorem vertex_fst (s : Seed I) (w : s.Simplex) (j : I) : (s.vertex w j).1 = j := rfl

/-- The mutation `s_k` does not fix the vertex decorated `k`: `s_k ∉ W_{≠k}`. -/
theorem simple_not_mem (s : Seed I) (k : {k // k ∉ s.frozen}) :
    s.mutationCoxeterMatrix.simple k ∉ s.vertexStabilizer k := fun h => by
  have hle : s.vertexStabilizer k ≤ (signChar s k).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, signChar_simple,
      if_neg fun h => hl (congrArg Subtype.val h)]
  have h' := hle h
  rw [MonoidHom.mem_ker, signChar_simple, if_pos rfl] at h'
  exact absurd h' (by decide)

/-- Gluing: `w` and `w s_k` share exactly their vertices decorated `j ≠ k`. -/
theorem vertex_mul_simple (s : Seed I) (w : s.Simplex) (k : {k // k ∉ s.frozen}) (j : I) :
    s.vertex (w * s.mutationCoxeterMatrix.simple k) j = s.vertex w j ↔ j ≠ k := by
  rw [vertex, vertex, Sigma.mk.inj_iff]
  constructor
  · rintro ⟨-, h⟩ rfl
    have h' := QuotientGroup.eq.1 (eq_of_heq h)
    rw [mul_inv_rev, inv_mul_cancel_right, simple_inv] at h'
    exact simple_not_mem s k h'
  · intro h
    refine ⟨rfl, heq_of_eq (QuotientGroup.eq.2 ?_)⟩
    rw [mul_inv_rev, inv_mul_cancel_right, simple_inv]
    exact Subgroup.subset_closure ⟨k, Ne.symm h, rfl⟩

theorem mem_facet (s : Seed I) (w : s.Simplex) (v : s.Vertex) :
    v ∈ s.facet w ↔ ∃ j, s.vertex w j = v := by
  simp only [facet, Finset.mem_map, Finset.mem_univ, true_and]
  exact Iff.rfl

theorem vertex_mem_facet (s : Seed I) (w w' : s.Simplex) (j : I) :
    s.vertex w j ∈ s.facet w' ↔ s.vertex w' j = s.vertex w j := by
  rw [mem_facet]
  exact ⟨fun ⟨j', h⟩ => by obtain rfl : j' = j := congrArg Sigma.fst h; exact h, fun h => ⟨j, h⟩⟩

theorem erase_facet_inj (s : Seed I) (w : s.Simplex) {a b : I}
    (h : (s.facet w).erase (s.vertex w a) = (s.facet w).erase (s.vertex w b)) : a = b := by
  by_contra hab
  have hm : s.vertex w a ∈ (s.facet w).erase (s.vertex w b) :=
    Finset.mem_erase.2 ⟨fun h' => hab (congrArg Sigma.fst h'), (vertex_mem_facet s w w a).2 rfl⟩
  rw [← h] at hm
  exact (Finset.mem_erase.1 hm).1 rfl

theorem simplex_eq_one (s : Seed I) (h : ∀ k, k ∈ s.frozen) (w : s.Simplex) : w = 1 := by
  have hc := s.mutationCoxeterMatrix.toCoxeterSystem.subgroup_closure_range_simple
  rw [Set.range_eq_empty_iff.2 ⟨fun k => k.2 (h k)⟩, Subgroup.closure_empty] at hc
  have hw : w ∈ (⊥ : Subgroup s.Simplex) := by rw [hc]; exact Subgroup.mem_top w
  exact Subgroup.mem_bot.1 hw

theorem eq_vertex_one (s : Seed I) (h : ∀ k, k ∈ s.frozen) (v : s.Vertex) :
    v = s.vertex 1 v.1 := by
  obtain ⟨j, q⟩ := v
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
  rw [simplex_eq_one s h w]
  rfl

theorem smul_finset_erase {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (F : Finset α) (x : α) :
    τ • F.erase x = (τ • F).erase (τ • x) := by
  ext y
  simp only [Finset.mem_erase, ← Finset.inv_smul_mem_iff, ne_eq, inv_smul_eq_iff]

theorem exchangeMatrixAt_of_fixed (s : Seed I)
    (h : ∀ k : {k // k ∉ s.frozen}, matrixMutation (k : I) s.ε = s.ε) (w : s.Simplex) :
    s.exchangeMatrixAt w = s.ε := by
  rw [exchangeMatrixAt]
  generalize w⁻¹ = u
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_left
    (p := fun u => s.mutationAction u s.ε = s.ε) u (by rw [map_one]; rfl)
    fun u i ih => ?_
  beta_reduce at ih ⊢
  rw [map_mul, Equiv.Perm.mul_apply, ih, CoxeterMatrix.toCoxeterSystem_simple,
    mutationAction_simple, h]

/-- Two frozen vertices, `ε₀₁ = e`, `d = 1`. -/
def frozenPair (e : ℚ) : Seed (Fin 2) where
  frozen := Set.univ
  ε := !![0, e; -e, 0]
  ε_int _ _ h := absurd ⟨trivial, trivial⟩ h
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> simp

theorem frozenPair_frozen (e : ℚ) : ∀ k, k ∈ (frozenPair e).frozen := fun _ => trivial

/-- The swap of the two vertices of the edge `S` of `frozenPair e`. -/
abbrev vswap (e : ℚ) : Equiv.Perm (frozenPair e).Vertex :=
  Equiv.swap ((frozenPair e).vertex 1 0) ((frozenPair e).vertex 1 1)

theorem swap_vertex (e : ℚ) (j : Fin 2) :
    vswap e ((frozenPair e).vertex 1 j) = (frozenPair e).vertex 1 (Equiv.swap 0 1 j) := by
  fin_cases j <;> simp

theorem all_mem_facet (e : ℚ) (v : (frozenPair e).Vertex) : v ∈ (frozenPair e).facet 1 :=
  (mem_facet _ _ _).2 ⟨v.1, (eq_vertex_one _ (frozenPair_frozen e) v).symm⟩

theorem smul_facet (e : ℚ) (τ : Equiv.Perm (frozenPair e).Vertex) :
    τ • (frozenPair e).facet 1 = (frozenPair e).facet 1 := by
  ext x
  rw [← Finset.inv_smul_mem_iff]
  exact iff_of_true (all_mem_facet e _) (all_mem_facet e _)

/-- Linear `A₃`: `ε = [[0,1,0],[-1,0,1],[0,-1,0]]`, nothing frozen. -/
def a3 : Seed (Fin 3) where
  frozen := ∅
  ε := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
  ε_int i j _ := ⟨(!![0, 1, 0; -1, 0, 1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℤ) i j, by
    fin_cases i <;> fin_cases j <;> simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The mutable index `i` of `a3`. -/
def a3k (i : Fin 3) : {k // k ∉ a3.frozen} := ⟨i, fun h => h⟩

/-- `A₁`: one mutable vertex, `ε = 0`. -/
def a1 : Seed (Fin 1) where
  frozen := ∅
  ε := 0
  ε_int _ _ _ := ⟨0, by simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew _ _ := by simp

/-- The mutable index of `a1`. -/
def a1k : {k // k ∉ a1.frozen} := ⟨0, fun h => h⟩

theorem a1_exchangeMatrixAt (w : a1.Simplex) : a1.exchangeMatrixAt w = 0 :=
  exchangeMatrixAt_of_fixed a1 (fun _ => by ext; simp [matrixMutation, a1]) w

/-- A 2-simplex carries a decoration by a 3-element set. -/
theorem decoratedSimplex_nonempty : Nonempty (DecoratedSimplex (Fin 3) (Fin 3)) :=
  ⟨Fintype.equivOfCardEq (by decide)⟩

/-- A 2-simplex has three codimension-one faces, so no decoration by a 2-element set. -/
theorem isEmpty_decoratedSimplex_wrong_dim : IsEmpty (DecoratedSimplex (Fin 2) (Fin 3)) :=
  ⟨fun e => absurd (Fintype.card_congr e) (by decide)⟩

/-- The empty (`(−1)`-)simplex has no codimension-one face: no decoration by a point. -/
theorem isEmpty_decoratedSimplex_empty : IsEmpty (DecoratedSimplex (Fin 1) Empty) :=
  ⟨fun e => absurd (Fintype.card_congr e) (by decide)⟩

/-- All frozen: `S` is a single simplex, every non-empty set of vertices is a face. -/
theorem frozenPair_faces (e : ℚ) (t : Finset (frozenPair e).Vertex) :
    t ∈ (frozenPair e).simplicialComplex.faces ↔ t.Nonempty :=
  ⟨fun ⟨hn, _⟩ => hn, fun h => ⟨h, 1, fun v _ => all_mem_facet e v⟩⟩

/-- The two vertices decorated `k` of `w` and `w s_k` are not joined by an edge of `S`. -/
theorem pair_not_mem_simplicialComplex (s : Seed I) (w : s.Simplex) (k : {k // k ∉ s.frozen}) :
    ({s.vertex w k, s.vertex (w * s.mutationCoxeterMatrix.simple k) k} : Finset s.Vertex) ∉
      s.simplicialComplex.faces := by
  rintro ⟨-, w', hw⟩
  have h1 := (vertex_mem_facet s _ _ _).1 (hw (Finset.mem_insert_self _ _))
  have h2 := (vertex_mem_facet s _ _ _).1
    (hw (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  exact (vertex_mul_simple s w k k).1 (h2.symm.trans h1) rfl

/-- `w` and `w s_k` are adjacent in `Tr`. -/
theorem dualTree_adj_mul_simple (s : Seed I) (w : s.Simplex) (k : {k // k ∉ s.frozen}) :
    s.dualTree.Adj w (w * s.mutationCoxeterMatrix.simple k) := by
  rw [dualTree, SimpleGraph.fromRel_adj]
  refine ⟨fun h => (vertex_mul_simple s w k k).1 (by rw [← h]) rfl, Or.inl ?_⟩
  have hinter : s.facet w ∩ s.facet (w * s.mutationCoxeterMatrix.simple k) =
      (s.facet w).erase (s.vertex w k) := by
    ext v
    rw [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, hv'⟩
      refine ⟨?_, hv⟩
      rintro rfl
      exact (vertex_mul_simple s w k k).1 ((vertex_mem_facet s _ _ _).1 hv') rfl
    · rintro ⟨hne, hv⟩
      refine ⟨hv, ?_⟩
      obtain ⟨j, rfl⟩ := (mem_facet s w v).1 hv
      exact (vertex_mem_facet s _ _ _).2 ((vertex_mul_simple s w k j).2 fun h => hne (by rw [h]))
  rw [hinter, Finset.card_erase_of_mem ((vertex_mem_facet s w w k).2 rfl), facet, Finset.card_map,
    Finset.card_univ]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨k⟩)

/-- The edge `{w, w s_k}` of `Tr` is decorated by `k`. -/
theorem dualTreeLabel_mul_simple (s : Seed I) (w : s.Simplex) (k : {k // k ∉ s.frozen}) :
    s.dualTreeLabel w (w * s.mutationCoxeterMatrix.simple k) = {(k : I)} := by
  ext j
  simp only [dualTreeLabel, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [vertex_mem_facet, vertex_mul_simple, not_not]

/-- The seed across the face `k` of `w`: `ε_{w s_k} = μ_k ε_w` (the direction `k` comes last). -/
theorem exchangeMatrixAt_mul_simple_eq_mutation (s : Seed I) (w : s.Simplex)
    (k : {k // k ∉ s.frozen}) :
    s.exchangeMatrixAt (w * s.mutationCoxeterMatrix.simple k) =
      matrixMutation (k : I) (s.exchangeMatrixAt w) := by
  rw [exchangeMatrixAt, mul_inv_rev, simple_inv, map_mul, Equiv.Perm.mul_apply,
    mutationAction_simple, exchangeMatrixAt]

/-- The edge value: the seed at the initial simplex `1` is `ε` itself. -/
theorem exchangeMatrixAt_one_eq_seed (s : Seed I) : s.exchangeMatrixAt 1 = s.ε := by
  simp only [exchangeMatrixAt, inv_one, map_one, Equiv.Perm.one_apply]

omit [Fintype I] in
/-- The mutation `μ_k` keeps a matrix skew-symmetrizable by positive multipliers `d`. -/
theorem matrixMutation_skew (d : I → ℤ) (hd : ∀ i, 0 < d i) (k : I) (ε : Matrix I I ℚ)
    (h : ∀ a b, ε a b / d b = -(ε b a / d a)) (a b : I) :
    matrixMutation k ε a b / d b = -(matrixMutation k ε b a / d a) := by
  have hd' : ∀ i, (0 : ℚ) < d i := fun i => Int.cast_pos.2 (hd i)
  have key : ∀ i j, ε j i = -(ε i j * d i / d j) := fun i j => by
    have hij := h i j
    have hi := (hd' i).ne'
    have hj := (hd' j).ne'
    field_simp at hij ⊢
    linarith
  show (if a = k ∨ b = k then -ε a b else
      ε a b + (|ε a k| * ε k b + ε a k * |ε k b|) / 2) / d b =
    -((if b = k ∨ a = k then -ε b a else
      ε b a + (|ε b k| * ε k a + ε b k * |ε k a|) / 2) / d a)
  by_cases hab : a = k ∨ b = k
  · rw [if_pos hab, if_pos hab.symm, neg_div, neg_div, h a b]
  · rw [if_neg hab, if_neg fun h' => hab h'.symm, key a k, key k b, key a b, abs_neg, abs_neg,
      abs_div, abs_div, abs_mul, abs_mul, abs_of_pos (hd' a), abs_of_pos (hd' k),
      abs_of_pos (hd' b)]
    have ha := (hd' a).ne'
    have hb := (hd' b).ne'
    have hk := (hd' k).ne'
    field_simp
    ring

/-- At every simplex `ε_w` is again skew-symmetrizable by the multipliers `d` of `s`,
`(ε_w)_ab / d_b = −(ε_w)_ba / d_a`. -/
theorem exchangeMatrixAt_skew (s : Seed I) (w : s.Simplex) (a b : I) :
    s.exchangeMatrixAt w a b / s.d b = -(s.exchangeMatrixAt w b a / s.d a) := by
  rw [exchangeMatrixAt]
  generalize w⁻¹ = u
  revert a b
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_left
    (p := fun u => ∀ a b, s.mutationAction u s.ε a b / s.d b =
      -(s.mutationAction u s.ε b a / s.d a)) u (by rw [map_one]; exact s.skew)
    fun u i ih => ?_
  beta_reduce at ih ⊢
  rw [map_mul, Equiv.Perm.mul_apply, CoxeterMatrix.toCoxeterSystem_simple, mutationAction_simple]
  exact matrixMutation_skew s.d s.d_pos i _ ih

/-- `IsAAssignment` reads the seed's own `ε`: at the initial simplex `1` the exchange relation
across the face `k` has the exponents `[ε_kb]₊`, `[−ε_kb]₊` of `s.ε` itself. -/
theorem isAAssignment_one_exchange (s : Seed I) {K : Type*} [Field K] (A : s.Vertex → K)
    (hA : s.IsAAssignment A) (k : {k // k ∉ s.frozen}) :
    A (s.vertex (s.mutationCoxeterMatrix.simple k) k) * A (s.vertex 1 k) =
      ∏ b, A (s.vertex 1 b) ^ ⌊s.ε k b⌋.toNat + ∏ b, A (s.vertex 1 b) ^ (-⌊s.ε k b⌋).toNat := by
  have h := hA.2 1 k
  rwa [one_mul, exchangeMatrixAt_one_eq_seed] at h

/-- `IsXAssignment` reads the seed's own `ε`: at the initial simplex `1` the X-mutation across the
face `k` has the exponent `−ε_ak` of `s.ε` itself. -/
theorem isXAssignment_one_mutation (s : Seed I) {K : Type*} [Field K] (X : s.Simplex → I → K)
    (hX : s.IsXAssignment X) (k : {k // k ∉ s.frozen}) (a : I) :
    X (s.mutationCoxeterMatrix.simple k) a = if a = k then (X 1 k)⁻¹ else
      X 1 a * (1 + X 1 k ^ (-⌊s.ε a k⌋.sign)) ^ (-⌊s.ε a k⌋) := by
  have h := hX.2 1 k a
  rwa [one_mul, exchangeMatrixAt_one_eq_seed] at h

/-- `clusterFunction` reads the seed's own `ε`: on the initial simplex `1`,
`E(S_1, F_a, F_b) = ε_ab` with `ε = s.ε`. -/
theorem clusterFunction_one_seed (s : Seed I) (a b : I) :
    s.clusterFunction (s.facet 1, (s.facet 1).erase (s.vertex 1 a),
      (s.facet 1).erase (s.vertex 1 b)) (s.ε a b) :=
  ⟨1, a, b, rfl, (congrFun (congrFun (exchangeMatrixAt_one_eq_seed s) a) b).symm⟩

/-- `A₃`: the cluster function on the initial simplex takes the value `ε₀₁ = 1` of the seed. -/
theorem a3_clusterFunction_one :
    a3.clusterFunction (a3.facet 1, (a3.facet 1).erase (a3.vertex 1 0),
      (a3.facet 1).erase (a3.vertex 1 1)) 1 := by
  have h := clusterFunction_one_seed a3 0 1
  have he : a3.ε 0 1 = 1 := by simp [a3]
  rwa [he] at h

/-- `A₃`: the seed at `s_0 s_1` is skew-symmetric (here `d = 1`): `(ε_w)_ab = −(ε_w)_ba`. -/
theorem a3_exchangeMatrixAt_mul_skew (a b : Fin 3) :
    a3.exchangeMatrixAt (a3.mutationCoxeterMatrix.simple (a3k 0) *
      a3.mutationCoxeterMatrix.simple (a3k 1)) a b =
    -a3.exchangeMatrixAt (a3.mutationCoxeterMatrix.simple (a3k 0) *
      a3.mutationCoxeterMatrix.simple (a3k 1)) b a := by
  have h := exchangeMatrixAt_skew a3 (a3.mutationCoxeterMatrix.simple (a3k 0) *
      a3.mutationCoxeterMatrix.simple (a3k 1)) a b
  simpa [a3] using h

/-- `A₃`: the seed at `s_1` has `ε = μ_1 ε = [[0,-1,1],[1,0,-1],[-1,1,0]]`. -/
theorem a3_exchangeMatrixAt_simple :
    a3.exchangeMatrixAt (a3.mutationCoxeterMatrix.simple (a3k 1)) =
      !![0, -1, 1; 1, 0, -1; -1, 1, 0] := by
  rw [exchangeMatrixAt, simple_inv, mutationAction_simple]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matrixMutation, a3, a3k]

/-- `A₃`: the seed at `s_0 s_1` is `μ_1 μ_0 ε = [[0,1,0],[-1,0,-1],[0,1,0]]` (first `μ_0`). -/
theorem a3_exchangeMatrixAt_mul :
    a3.exchangeMatrixAt (a3.mutationCoxeterMatrix.simple (a3k 0) *
      a3.mutationCoxeterMatrix.simple (a3k 1)) = !![0, 1, 0; -1, 0, -1; 0, 1, 0] := by
  rw [exchangeMatrixAt, mul_inv_rev, simple_inv, simple_inv, map_mul, Equiv.Perm.mul_apply,
    mutationAction_simple, mutationAction_simple]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matrixMutation, a3, a3k]

/-- `A₁`: the constant `√2` is an A-coordinate assignment (`A A' = 1 + 1`). -/
theorem a1_isAAssignment_sqrt_two : a1.IsAAssignment (fun _ => Real.sqrt 2) := by
  refine ⟨fun _ => by norm_num, fun w k => ?_⟩
  beta_reduce
  rw [Real.mul_self_sqrt (by norm_num), a1_exchangeMatrixAt]
  norm_num

/-- `A₁`: the constant `1` is not an A-coordinate assignment. -/
theorem a1_not_isAAssignment_one : ¬ a1.IsAAssignment (fun _ => (1 : ℚ)) := by
  rintro ⟨-, h⟩
  have h1 := h 1 a1k
  norm_num at h1

/-- `A₁`: the constant `2` is not an X-coordinate assignment (`X' = X⁻¹` fails). -/
theorem a1_not_isXAssignment_two : ¬ a1.IsXAssignment (fun _ _ => (2 : ℚ)) := by
  rintro ⟨-, h⟩
  have h1 := h 1 a1k 0
  norm_num [a1k] at h1

/-- A simplex is not a codimension-one face of itself. -/
theorem facet_pair_not_mem_faceFlags (s : Seed I) (w : s.Simplex) :
    (s.facet w, s.facet w) ∉ s.faceFlags := by
  rintro ⟨w', j, h⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hm : s.vertex w' j ∈ s.facet w := h1 ▸ (vertex_mem_facet s w' w' j).2 rfl
  rw [h2] at hm
  exact (Finset.mem_erase.1 hm).1 rfl

/-- `E(S, F₀, F₁) = ε₀₁ = e` on the simplex of `frozenPair e`. -/
theorem frozenPair_clusterFunction (e q : ℚ) :
    (frozenPair e).clusterFunction ((frozenPair e).facet 1,
      ((frozenPair e).facet 1).erase ((frozenPair e).vertex 1 0),
      ((frozenPair e).facet 1).erase ((frozenPair e).vertex 1 1)) q ↔ q = e := by
  constructor
  · rintro ⟨w, a, b, ht, rfl⟩
    obtain rfl := simplex_eq_one _ (frozenPair_frozen e) w
    obtain ⟨ha, hb⟩ := Prod.mk.inj (Prod.mk.inj ht).2
    obtain rfl := erase_facet_inj _ _ ha
    obtain rfl := erase_facet_inj _ _ hb
    rw [exchangeMatrixAt, inv_one, map_one]
    simp [frozenPair]
  · rintro rfl
    exact ⟨1, 0, 1, rfl, by rw [exchangeMatrixAt, inv_one, map_one]; simp [frozenPair]⟩

/-- The complex on `Fin 3` with maximal faces `{0, 1}` and `{2}`. -/
def edgePlusPoint : AbstractSimplicialComplex (Fin 3) where
  faces := {t | t.Nonempty ∧ (t ⊆ {0, 1} ∨ t ⊆ {2})}
  isRelLowerSet_faces := fun {_} ⟨hn, h⟩ => ⟨hn, fun _ hu hun => ⟨hun, h.imp hu.trans hu.trans⟩⟩
  singleton_mem v := by fin_cases v <;> simp

/-- Swapping the edge vertex `0` with the isolated vertex `2` is not an automorphism. -/
theorem swap_not_mem_automorphisms : Equiv.swap (0 : Fin 3) 2 ∉ edgePlusPoint.automorphisms := by
  intro h
  have h1 := Set.ext_iff.1 (MulAction.mem_stabilizer_iff.1 h) {1, 2}
  rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.swap_inv, Finset.smul_finset_insert,
    Finset.smul_finset_singleton] at h1
  simp [edgePlusPoint, Equiv.swap_apply_of_ne_of_ne, Finset.insert_subset_iff] at h1

/-- `S` a single simplex: every vertex permutation is an automorphism. -/
theorem frozenPair_mem_automorphisms (e : ℚ) (τ : Equiv.Perm (frozenPair e).Vertex) :
    τ ∈ (frozenPair e).simplicialComplex.automorphisms := by
  refine MulAction.mem_stabilizer_iff.2 (Set.ext fun t => ?_)
  rw [Set.mem_smul_set_iff_inv_smul_mem, frozenPair_faces, frozenPair_faces,
    Finset.smul_finset_nonempty]

/-- The vertex swap of `frozenPair e` changes decorations: it is not in `Aut₀(S)`. -/
theorem frozenPair_swap_not_mem_decorationAut (e : ℚ) : vswap e ∉ (frozenPair e).decorationAut := by
  intro h
  have h' : ∀ v, (vswap e v).1 = v.1 := (Subgroup.mem_inf.1 h).2
  have h0 := h' ((frozenPair e).vertex 1 0)
  rw [swap_vertex] at h0
  simp at h0

/-- The seed on `Fin 2` with `1` frozen. -/
def fz : Seed (Fin 2) where
  frozen := {1}
  ε := !![0, 1; -1, 0]
  ε_int i j _ := ⟨(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j, by
    fin_cases i <;> fin_cases j <;> simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- Swapping a and a mutable index is not in `Per`. -/
theorem fz_swap_not_mem_per : Equiv.swap (0 : Fin 2) 1 ∉ fz.per := by
  intro h
  have h1 := Set.ext_iff.1 (MulAction.mem_stabilizer_iff.1 h) 0
  rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.swap_inv, Equiv.Perm.smul_def,
    Equiv.swap_apply_left] at h1
  simp [fz] at h1

/-- All indices frozen: `Per` is the whole symmetric group. -/
theorem frozenPair_per (e : ℚ) (σ : Equiv.Perm (Fin 2)) : σ ∈ (frozenPair e).per :=
  MulAction.mem_stabilizer_iff.2 (show σ • (Set.univ : Set (Fin 2)) = Set.univ from
    Set.smul_set_univ)

/-- For `e = 0` the vertex swap preserves `E`: it lies in `D`. -/
theorem frozenPair_swap_mem_D : vswap 0 ∈ (frozenPair 0).exchangeStabilizer := by
  refine ⟨frozenPair_mem_automorphisms 0 _, Subgroup.mem_iInf.2 fun q =>
    MulAction.mem_stabilizer_iff.2 ?_⟩
  have key : ∀ t, (frozenPair 0).clusterFunction t q →
      (frozenPair 0).clusterFunction (vswap 0 • t) q := by
    rintro _ ⟨w, a, b, rfl, rfl⟩
    obtain rfl := simplex_eq_one _ (frozenPair_frozen 0) w
    refine ⟨1, Equiv.swap 0 1 a, Equiv.swap 0 1 b, ?_, ?_⟩
    · simp only [Prod.smul_mk, smul_finset_erase, smul_facet, Equiv.Perm.smul_def, swap_vertex]
    · rw [exchangeMatrixAt, inv_one, map_one]
      fin_cases a <;> fin_cases b <;> simp [frozenPair]
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun h => by simpa using key _ h, fun h => by simpa using key _ h⟩

/-- For `e = 1` the vertex swap sends `E = ε₀₁ = 1` to `ε₁₀ = −1`: it is not in `D`. -/
theorem frozenPair_swap_not_mem_D : vswap 1 ∉ (frozenPair 1).exchangeStabilizer := by
  intro h
  have h1 := Set.ext_iff.1 (MulAction.mem_stabilizer_iff.1
    (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 h).2 1)) ((frozenPair 1).facet 1,
      ((frozenPair 1).facet 1).erase ((frozenPair 1).vertex 1 0),
      ((frozenPair 1).facet 1).erase ((frozenPair 1).vertex 1 1))
  have h2 := h1.2 ((frozenPair_clusterFunction 1 1).2 rfl)
  rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.swap_inv] at h2
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, smul_finset_erase, smul_facet, Equiv.Perm.smul_def,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
  obtain ⟨w, a, b, ht, hq⟩ := h2
  obtain rfl := simplex_eq_one _ (frozenPair_frozen 1) w
  obtain ⟨ha, hb⟩ := Prod.mk.inj (Prod.mk.inj ht).2
  obtain rfl := erase_facet_inj _ _ ha
  obtain rfl := erase_facet_inj _ _ hb
  rw [exchangeMatrixAt, inv_one, map_one] at hq
  norm_num [frozenPair] at hq

/-- The generic variables `X_j ∈ Frac ℤ[Fin 2]`. -/
abbrev genVar (j : Fin 2) : FractionRing (MvPolynomial (Fin 2) ℤ) :=
  algebraMap (MvPolynomial (Fin 2) ℤ) _ (MvPolynomial.X j)

theorem genVar_ne_zero (j : Fin 2) : genVar j ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero j)

theorem genVar_injective : Function.Injective genVar :=
  (IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) _).comp MvPolynomial.X_injective

/-- The generic A-coordinates of `frozenPair 0`: `A(v) = X_{v.1}`. -/
theorem genA_spec : (frozenPair 0).IsAAssignment (fun v => genVar v.1) ∧
    ∀ j, genVar ((frozenPair 0).vertex 1 j).1 = algebraMap _ _ (MvPolynomial.X (R := ℤ) j) :=
  ⟨⟨fun _ => genVar_ne_zero _, fun _ k => absurd (frozenPair_frozen 0 k) k.2⟩, fun _ => rfl⟩

/-- The generic X-coordinates of `frozenPair 0`: `X(w, j) = X_j`. -/
theorem genX_spec : (frozenPair 0).IsXAssignment (fun _ j => genVar j) ∧
    ∀ j, genVar j = algebraMap _ _ (MvPolynomial.X (R := ℤ) j) :=
  ⟨⟨fun _ j => genVar_ne_zero j, fun _ k => absurd (frozenPair_frozen 0 k) k.2⟩, fun _ => rfl⟩

/-- The vertex swap lies in `D` but not in `∆_A` (it exchanges `A₀` and `A₁`). -/
theorem frozenPair_swap_not_mem_deltaA :
    vswap 0 ∈ (frozenPair 0).exchangeStabilizer ∧ vswap 0 ∉ (frozenPair 0).coordinateStabilizerA := by
  refine ⟨frozenPair_swap_mem_D, fun h => ?_⟩
  have h1 := MulAction.mem_stabilizer_iff.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1
    (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 h).2 (fun v => genVar v.1)) genA_spec) (genVar 1))
  have h2 := (Set.ext_iff.1 h1 ((frozenPair 0).vertex 1 1)).2 rfl
  rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.swap_inv, Equiv.Perm.smul_def, swap_vertex] at h2
  exact absurd (genVar_injective h2) (by decide)

/-- The vertex swap is not in `∆_X` (it exchanges the X-coordinates of the two faces). -/
theorem frozenPair_swap_not_mem_deltaX : vswap 0 ∉ (frozenPair 0).coordinateStabilizerX := by
  intro h
  have h1 := MulAction.mem_stabilizer_iff.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1
    (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 h).2 (fun _ j => genVar j)) genX_spec) (genVar 1))
  have h2 := (Set.ext_iff.1 h1 ((frozenPair 0).facet 1,
    ((frozenPair 0).facet 1).erase ((frozenPair 0).vertex 1 1))).2 ⟨1, 1, rfl, rfl⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.swap_inv] at h2
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, smul_finset_erase, smul_facet, Equiv.Perm.smul_def,
    Equiv.swap_apply_right] at h2
  obtain ⟨w, j, hp, hq⟩ := h2
  obtain rfl := simplex_eq_one _ (frozenPair_frozen 0) w
  obtain rfl := erase_facet_inj _ _ (Prod.mk.inj hp).2
  exact absurd (genVar_injective hq) (by decide)

/-- `∆ ≠ D`: the vertex swap is in `D` but not in `∆`. -/
theorem frozenPair_swap_not_mem_delta :
    vswap 0 ∈ (frozenPair 0).exchangeStabilizer ∧ vswap 0 ∉ (frozenPair 0).coordinateStabilizer :=
  ⟨frozenPair_swap_mem_D, fun h => frozenPair_swap_not_mem_deltaA.2 (Subgroup.mem_inf.1 h).1⟩

/-- Every element of `∆` of `frozenPair 0` fixes every vertex (`∆` is trivial here). -/
theorem frozenPair_delta_fixes (γ : Equiv.Perm (frozenPair 0).Vertex)
    (hγ : γ ∈ (frozenPair 0).coordinateStabilizer) (v : (frozenPair 0).Vertex) : γ v = v := by
  have h1 := MulAction.mem_stabilizer_iff.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1
    (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hγ).1).2 (fun v => genVar v.1))
      genA_spec) (genVar v.1))
  have h2 := (Set.ext_iff.1 h1 (γ v)).1 (by
    rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def]; simp)
  have h3 : (γ v).1 = v.1 := genVar_injective h2
  calc γ v = (frozenPair 0).vertex 1 (γ v).1 := eq_vertex_one _ (frozenPair_frozen 0) _
    _ = (frozenPair 0).vertex 1 v.1 := by rw [h3]
    _ = v := (eq_vertex_one _ (frozenPair_frozen 0) v).symm

/-- `Γ_A = D/∆_A` is non-trivial for `frozenPair 0`: the class of the swap is not `1`. -/
theorem frozenPair_modularQuotientA_ne :
    (QuotientGroup.mk ⟨vswap 0, frozenPair_swap_mem_D⟩ :
      (frozenPair 0).ModularQuotient (frozenPair 0).coordinateStabilizerA) ≠ QuotientGroup.mk 1 := by
  rw [Ne, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff, Subgroup.mem_subgroupOf]
  exact frozenPair_swap_not_mem_deltaA.2

/-- `∆` trivial: the two vertices stay distinct in `C = S/∆`. -/
theorem frozenPair_clusterComplex_vertices_ne :
    (Quotient.mk'' ((frozenPair 0).vertex 1 0) : MulAction.orbitRel.Quotient
      (frozenPair 0).coordinateStabilizer (frozenPair 0).Vertex) ≠
      Quotient.mk'' ((frozenPair 0).vertex 1 1) := by
  intro h
  obtain ⟨γ, hγ⟩ := Quotient.exact' h
  have hγ' : (γ : Equiv.Perm (frozenPair 0).Vertex) ((frozenPair 0).vertex 1 1) =
      (frozenPair 0).vertex 1 0 := hγ
  rw [frozenPair_delta_fixes _ γ.2] at hγ'
  exact absurd (congrArg Sigma.fst hγ') (by decide)

/-- `C` of `frozenPair 0` has an edge (a face with two vertices). -/
theorem frozenPair_clusterComplex_edge :
    ∃ t ∈ (frozenPair 0).clusterComplex.faces, t.card = 2 := by
  refine ⟨_, ⟨{(frozenPair 0).vertex 1 0, (frozenPair 0).vertex 1 1},
    (frozenPair_faces 0 _).2 (Finset.insert_nonempty _ _), rfl⟩, ?_⟩
  simp only [Finset.image_insert, Finset.image_singleton]
  exact Finset.card_pair frozenPair_clusterComplex_vertices_ne

/-- The fan on `ℕ`: faces the non-empty subsets of the edges `{0, n}`. -/
def fan : PreAbstractSimplicialComplex ℕ where
  faces := {t | t.Nonempty ∧ ∃ n, t ⊆ {0, n}}
  isRelLowerSet_faces := by
    rintro _ ⟨hn, n, h⟩
    exact ⟨hn, fun _ hu hun => ⟨hun, n, hu.trans h⟩⟩

/-- The centre `{0}` of the fan lies in infinitely many faces: not of finite type. -/
theorem fan_zero_not_finiteType : {0} ∉ fan.finiteTypeFaces := by
  rintro ⟨-, hfin⟩
  refine Set.infinite_of_injective_forall_mem (s := {u | u ∈ fan.faces ∧ {0} ⊆ u})
    (f := fun n : ℕ => ({0, n + 1} : Finset ℕ))
    (fun a b h => ?_) (fun n => ⟨⟨Finset.insert_nonempty _ _, n + 1, subset_rfl⟩, by simp⟩) hfin
  have hab : a + 1 ∈ ({0, b + 1} : Finset ℕ) := by
    rw [← show ({0, a + 1} : Finset ℕ) = {0, b + 1} from h]; simp
  simpa using hab

/-- A leaf `{1}` of the fan lies only in `{1}` and `{0, 1}`: of finite type. -/
theorem fan_one_finiteType : {1} ∈ fan.finiteTypeFaces := by
  refine ⟨⟨Finset.singleton_nonempty _, 1, by simp⟩,
    (Finset.finite_toSet ({0, 1} : Finset ℕ).powerset).subset ?_⟩
  rintro u ⟨⟨-, n, hn⟩, h1⟩
  have h1n : 1 ∈ ({0, n} : Finset ℕ) := hn (Finset.singleton_subset_iff.1 h1)
  simp only [Finset.mem_insert, Finset.mem_singleton, one_ne_zero, false_or] at h1n
  subst h1n
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 hn)

/-- `C^*` of `frozenPair 0` (`G = ∆`): the edge of `C = S/∆` is of finite type, so `C^*` is not
`∅`, while the empty set is not a face, so `C^*` is not the set of all finsets.
Catalogue: qt-def-reduced-cluster-complex. -/
theorem frozenPair_reducedClusterComplex :
    (Finset.image Quotient.mk'' {(frozenPair 0).vertex 1 0, (frozenPair 0).vertex 1 1} :
        Finset (MulAction.orbitRel.Quotient (frozenPair 0).coordinateStabilizer
          (frozenPair 0).Vertex)) ∈
      (frozenPair 0).reducedClusterComplex (frozenPair 0).coordinateStabilizer ∧
    ∅ ∉ (frozenPair 0).reducedClusterComplex (frozenPair 0).coordinateStabilizer := by
  have hV : Finite (frozenPair 0).Vertex :=
    Finite.of_surjective (fun j : Fin 2 => (frozenPair 0).vertex 1 j)
      fun v => ⟨v.1, (eq_vertex_one _ (frozenPair_frozen 0) v).symm⟩
  have hF : Finite (Finset (MulAction.orbitRel.Quotient (frozenPair 0).coordinateStabilizer
      (frozenPair 0).Vertex)) :=
    Finite.of_injective _ Finset.coe_injective
  refine ⟨⟨⟨_, (frozenPair_faces 0 _).2 (Finset.insert_nonempty _ _), rfl⟩, Set.toFinite _⟩, ?_⟩
  rintro ⟨⟨t, ht, he⟩, -⟩
  exact ((frozenPair_faces 0 t).1 ht).ne_empty (Finset.image_eq_empty.1 he)

end ClusterEnsemble.ClusterComplexSanity
