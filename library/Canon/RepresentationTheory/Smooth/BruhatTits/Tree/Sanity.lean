import Canon.RepresentationTheory.Smooth.BruhatTits.Tree
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

noncomputable section

open Matrix

namespace BruhatTits.TreeSanity

section General

variable {O : Type*} [CommRing O] {F : Type*} [Field F] [Algebra O F] [IsFractionRing O F]

/-- The matrix of `diag(a, 1)`. -/
lemma coe_diagUnit (a : Fˣ) :
    ((diagUnit a : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = diagonal ![(a : F), 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `diag(a b, 1) = diag(a, 1) diag(b, 1)`. -/
lemma diagUnit_mul (a b : Fˣ) : diagUnit (a * b) = diagUnit a * diagUnit b := by
  ext i j
  rw [Units.val_mul, coe_diagUnit, coe_diagUnit, coe_diagUnit, diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp

/-- `diag(1, 1) = 1`. -/
lemma diagUnit_one : diagUnit (1 : Fˣ) = 1 := by
  ext i j
  rw [coe_diagUnit, Units.val_one]
  fin_cases i <;> fin_cases j <;> simp

variable (F) in
/-- `v_{j+k} = diag(ϖ^j, 1) v_k`. -/
lemma apartmentVertex_add (ϖ : O) (hϖ : Irreducible ϖ) (j k : ℤ) :
    apartmentVertex F ϖ hϖ (j + k) = diagUnit (Units.mk0 (algebraMap O F ϖ)
      ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hϖ.ne_zero) ^ j) •
      apartmentVertex F ϖ hϖ k := by
  rw [apartmentVertex, apartmentVertex, smul_smul, ← diagUnit_mul, ← zpow_add]

variable (F) in
/-- `v_0` is the base vertex. -/
lemma apartmentVertex_zero (ϖ : O) (hϖ : Irreducible ϖ) :
    apartmentVertex F ϖ hϖ 0 = treeBase O F := by
  rw [apartmentVertex, zpow_zero, diagUnit_one, one_smul]

omit [IsFractionRing O F] in
/-- `g v_0 = v_0` exactly when `g ∈ KZ`. -/
lemma smul_treeBase_eq_iff (g : GL (Fin 2) F) :
    g • treeBase O F = treeBase O F ↔ g ∈ treeVertexStabilizer O F := by
  change (QuotientGroup.mk (g * 1) : TreeVertex O F) = QuotientGroup.mk 1 ↔ _
  rw [QuotientGroup.eq, mul_one, mul_one, inv_mem_iff]

omit [IsFractionRing O F] in
/-- The centre `Z` of `GL_2(F)` acts trivially on the vertices: `z x = x` for every scalar matrix
`z` and every vertex `x` (the vertex set is `G/KZ`, not `G/K`).
Catalogue: nt-con-bruhat-tits-tree. -/
theorem scalar_smul_treeVertex (c : Fˣ) (x : TreeVertex O F) :
    GeneralLinearGroup.scalar (Fin 2) c • x = x := by
  refine QuotientGroup.induction_on x fun b => ?_
  change (QuotientGroup.mk (GeneralLinearGroup.scalar (Fin 2) c * b) : TreeVertex O F) =
    QuotientGroup.mk b
  rw [QuotientGroup.eq, GeneralLinearGroup.scalar_commute, _root_.mul_inv_rev, inv_mul_cancel_right]
  refine Subgroup.mem_sup_right (Subgroup.inv_mem _ ?_)
  rw [GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨c, rfl⟩

omit [IsFractionRing O F] in
/-- `K = GL_2(O)` fixes the base vertex: `k v_0 = v_0` for every `k ∈ GL_2(O)` (in particular for
`diag(u, 1)` with `u ∈ O^×`, and for `diag(u, u⁻¹)`).
Catalogue: nt-con-bruhat-tits-tree. -/
theorem integral_smul_treeBase (k : GL (Fin 2) O) :
    GeneralLinearGroup.map (algebraMap O F) k • treeBase O F = treeBase O F :=
  (smul_treeBase_eq_iff _).mpr (Subgroup.mem_sup_left ⟨k, rfl⟩)

/-- Left multiplication by `g` preserves adjacency. -/
lemma tree_adj_smul (g : GL (Fin 2) F) {x y : TreeVertex O F} (h : (tree O F).Adj x y) :
    (tree O F).Adj (g • x) (g • y) := by
  rw [tree, SimpleGraph.fromRel_adj] at h ⊢
  obtain ⟨hne, h⟩ := h
  refine ⟨fun e => hne ((smul_left_cancel_iff g).mp e), ?_⟩
  rcases h with ⟨g', ϖ, hϖ, rfl, rfl⟩ | ⟨g', ϖ, hϖ, rfl, rfl⟩
  · exact Or.inl ⟨g * g', ϖ, hϖ, (mul_smul _ _ _).symm, (mul_smul _ _ _).symm⟩
  · exact Or.inr ⟨g * g', ϖ, hϖ, (mul_smul _ _ _).symm, (mul_smul _ _ _).symm⟩

/-- Left multiplication by `g` as a graph homomorphism of the tree. -/
def smulHom (g : GL (Fin 2) F) : tree O F →g tree O F :=
  ⟨(g • ·), tree_adj_smul g⟩

lemma smulHom_apply (g : GL (Fin 2) F) (x : TreeVertex O F) : smulHom g x = g • x :=
  rfl

/-- Translating does not increase the distance between reachable vertices. -/
lemma dist_smul_le (g : GL (Fin 2) F) {x y : TreeVertex O F} (h : (tree O F).Reachable x y) :
    (tree O F).dist (g • x) (g • y) ≤ (tree O F).dist x y := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  exact (SimpleGraph.dist_le (w.map (smulHom g))).trans_eq
    (by rw [SimpleGraph.Walk.length_map, hw])

/-- The metric is `G`-invariant: `d(g x, g y) = d(x, y)` for all `g ∈ GL_2(F)`.
Catalogue: nt-def-metric-on-the-bruhat-tits-tree. -/
theorem treeDist_smul (g : GL (Fin 2) F) (x y : TreeVertex O F) :
    treeDist O F (g • x) (g • y) = treeDist O F x y := by
  unfold treeDist
  by_cases h : (tree O F).Reachable x y
  · refine le_antisymm (dist_smul_le g h) ?_
    simpa only [smulHom_apply, inv_smul_smul] using dist_smul_le g⁻¹ (h.map (smulHom g))
  · have h' : ¬ (tree O F).Reachable (g • x) (g • y) := fun h' =>
      h (by simpa only [smulHom_apply, inv_smul_smul] using h'.map (smulHom g⁻¹))
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h,
      SimpleGraph.dist_eq_zero_of_not_reachable h']

end General

section Padic

variable {p : ℕ} [Fact p.Prime]

set_option hygiene false in
/-- The vertex `v_j` of the tree of `GL_2(ℚ_p)`, for the uniformiser `ϖ = p`. -/
local notation "𝓋" j:max => apartmentVertex ℚ_[p] ((p : ℕ) : ℤ_[p]) PadicInt.irreducible_p j

/-- `g ↦ v(det g)` on `GL_2(ℚ_p)`, written multiplicatively. -/
def detVal : GL (Fin 2) ℚ_[p] →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (GeneralLinearGroup.det g : ℚ_[p]).valuation
  map_one' := by simp [Padic.valuation_one]
  map_mul' g h := by
    rw [map_mul, Units.val_mul, Padic.valuation_mul (Units.ne_zero _) (Units.ne_zero _), ofAdd_add]

/-- Units of `ℤ_p` have valuation `0`. -/
lemma valuation_units (u : ℤ_[p]ˣ) : ((u : ℤ_[p]) : ℚ_[p]).valuation = 0 := by
  have h3 : ((u : ℤ_[p]) : ℚ_[p]) * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 := by
    rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
  have h4 := congrArg Padic.valuation h3
  rw [Padic.valuation_mul (left_ne_zero_of_mul_eq_one h3) (right_ne_zero_of_mul_eq_one h3),
    Padic.valuation_one] at h4
  have := PadicInt.valuation_coe_nonneg (x := (u : ℤ_[p]))
  have := PadicInt.valuation_coe_nonneg (x := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
  omega

/-- Every uniformiser of `ℤ_p` has valuation `1`. -/
lemma valuation_irreducible {ϖ : ℤ_[p]} (hϖ : Irreducible ϖ) : (ϖ : ℚ_[p]).valuation = 1 := by
  obtain ⟨u, rfl⟩ :=
    IsDiscreteValuationRing.associated_of_irreducible (R := ℤ_[p]) PadicInt.irreducible_p hϖ
  have hp : ((p : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr (NeZero.ne _)
  rw [PadicInt.coe_mul, Padic.valuation_mul hp (PadicInt.coe_ne_zero.mpr u.ne_zero),
    valuation_units, PadicInt.coe_natCast, Padic.valuation_p, add_zero]

/-- `v(det diag(a, 1)) = v(a)`. -/
lemma detVal_diagUnit (a : ℚ_[p]ˣ) :
    Multiplicative.toAdd (detVal (diagUnit a)) = (a : ℚ_[p]).valuation := by
  change ((GeneralLinearGroup.det (diagUnit a) : ℚ_[p])).valuation = _
  rw [GeneralLinearGroup.val_det_apply, coe_diagUnit, det_diagonal, Fin.prod_univ_two]
  simp

/-- An element of `KZ` is `k · c` with `k ∈ GL_2(ℤ_p)`, `c` scalar; so
`v(det) = 2 v(c)` and its `(1,1)` entry lies in `ℤ_p · c`. -/
lemma exists_of_mem_stabilizer {x : GL (Fin 2) ℚ_[p]}
    (hx : x ∈ treeVertexStabilizer ℤ_[p] ℚ_[p]) :
    ∃ c : ℚ_[p]ˣ, ∃ t : ℤ_[p], Multiplicative.toAdd (detVal x) = 2 * (c : ℚ_[p]).valuation ∧
      (x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 = (t : ℚ_[p]) * c := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  obtain ⟨k, rfl⟩ := MonoidHom.mem_range.mp hy
  rw [GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨c, rfl⟩ := hz
  refine ⟨c, k 1 1, ?_, ?_⟩
  · have hk : Multiplicative.toAdd (detVal (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) k))
        = 0 := by
      change (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (k : Matrix (Fin 2) (Fin 2) ℤ_[p])).det).valuation
        = 0
      have := valuation_units (GeneralLinearGroup.det k)
      rw [GeneralLinearGroup.val_det_apply] at this
      rwa [← RingHom.map_det, PadicInt.algebraMap_apply]
    have hc : Multiplicative.toAdd (detVal (GeneralLinearGroup.scalar (Fin 2) c))
        = 2 * (c : ℚ_[p]).valuation := by
      change ((GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) c) :
        ℚ_[p])).valuation = _
      rw [GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_pow_eq_pow_val,
        Padic.valuation_pow]
      norm_num
    rw [map_mul, toAdd_mul, hk, hc, zero_add]
  · simp [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mul_diagonal,
      PadicInt.algebraMap_apply]

/-- `diag(a, 1) ∉ KZ` when `v(a) > 0`. -/
lemma diagUnit_not_mem (a : ℚ_[p]ˣ) (ha : 0 < (a : ℚ_[p]).valuation) :
    diagUnit a ∉ treeVertexStabilizer ℤ_[p] ℚ_[p] := by
  intro hx
  obtain ⟨c, t, hdet, ht⟩ := exists_of_mem_stabilizer hx
  rw [detVal_diagUnit] at hdet
  rw [coe_diagUnit] at ht
  have htc : (t : ℚ_[p]) * c = 1 := by simpa using ht.symm
  have hv := congrArg Padic.valuation htc
  rw [Padic.valuation_mul (left_ne_zero_of_mul_eq_one htc) (Units.ne_zero c),
    Padic.valuation_one] at hv
  have := PadicInt.valuation_coe_nonneg (x := t)
  omega

/-- The parity of `v(det g)`, a function of the vertex `g KZ`. -/
def parity : TreeVertex ℤ_[p] ℚ_[p] → ℤ :=
  Quotient.lift (fun g => Multiplicative.toAdd (detVal g) % 2) fun a b hab => by
    obtain ⟨c, -, hc, -⟩ := exists_of_mem_stabilizer (QuotientGroup.leftRel_apply.mp hab)
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv] at hc
    omega

lemma parity_smul (g : GL (Fin 2) ℚ_[p]) (x : TreeVertex ℤ_[p] ℚ_[p]) :
    parity (g • x) = (Multiplicative.toAdd (detVal g) + parity x) % 2 := by
  refine QuotientGroup.induction_on x fun b => ?_
  change Multiplicative.toAdd (detVal (g * b)) % 2 =
    (Multiplicative.toAdd (detVal g) + Multiplicative.toAdd (detVal b) % 2) % 2
  rw [map_mul, toAdd_mul]
  omega

/-- `v_j` has parity `j`, for every uniformiser. -/
lemma parity_apartmentVertex {ϖ : ℤ_[p]} (hϖ : Irreducible ϖ) (j : ℤ) :
    parity (apartmentVertex ℚ_[p] ϖ hϖ j) = j % 2 := by
  rw [apartmentVertex, parity_smul, detVal_diagUnit, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    Padic.valuation_zpow, PadicInt.algebraMap_apply, valuation_irreducible hϖ, mul_one]
  change (j + Multiplicative.toAdd (detVal 1) % 2) % 2 = j % 2
  rw [map_one, toAdd_one]
  omega

/-- The vertex `v_1` is the coset `diag(p, 1) KZ`: it is represented by the matrix `!![p, 0; 0, 1]`,
the source's `diag(π^j, 1)` at `j = 1` (not `diag(p, p⁻¹)`, and not `diag(p², 1)`).
Catalogue: nt-con-bruhat-tits-tree. -/
theorem apartmentVertex_one_eq_mk : ∃ g : GL (Fin 2) ℚ_[p],
    (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![(p : ℚ_[p]), 0; 0, 1] ∧
      (𝓋 1) = (QuotientGroup.mk g : TreeVertex ℤ_[p] ℚ_[p]) := by
  refine ⟨diagUnit (Units.mk0 (algebraMap ℤ_[p] ℚ_[p] p) ((map_ne_zero_iff _
    (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr PadicInt.irreducible_p.ne_zero) ^ (1 : ℤ)),
    ?_, ?_⟩
  · have h : ((diagUnit (Units.mk0 (algebraMap ℤ_[p] ℚ_[p] p) ((map_ne_zero_iff _
        (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr PadicInt.irreducible_p.ne_zero) ^ (1 : ℤ)) :
        GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
        diagonal ![((Units.mk0 (algebraMap ℤ_[p] ℚ_[p] p) ((map_ne_zero_iff _
          (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr PadicInt.irreducible_p.ne_zero) ^ (1 : ℤ) :
          ℚ_[p]ˣ) : ℚ_[p]), 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [apartmentVertex, treeBase, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- Successive vertices of the standard apartment are joined by an edge: `v_j ~ v_{j+1}` (in
particular `v_0 ≠ v_1`).
Catalogue: nt-con-bruhat-tits-tree. -/
theorem tree_adj_succ (j : ℤ) : (tree ℤ_[p] ℚ_[p]).Adj (𝓋 j) (𝓋 (j + 1)) := by
  rw [tree, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg parity h
    rw [parity_apartmentVertex, parity_apartmentVertex] at this
    omega
  · have h0 := apartmentVertex_add ℚ_[p] ((p : ℕ) : ℤ_[p]) PadicInt.irreducible_p j 0
    have h1 := apartmentVertex_add ℚ_[p] ((p : ℕ) : ℤ_[p]) PadicInt.irreducible_p j 1
    rw [add_zero] at h0
    exact Or.inl ⟨_, _, _, h0, h1⟩

/-- Non-instance: `v_0` and `v_2` are not joined by an edge (the lattice classes are nested, but
`ϖ L_0 ⊄ L_2`).
Catalogue: nt-con-bruhat-tits-tree. -/
theorem not_tree_adj_zero_two : ¬ (tree ℤ_[p] ℚ_[p]).Adj (𝓋 0) (𝓋 2) := by
  rw [tree, SimpleGraph.fromRel_adj]
  rintro ⟨-, ⟨g, ϖ, hϖ, h0, h2⟩ | ⟨g, ϖ, hϖ, h2, h0⟩⟩
  all_goals
    have e0 := congrArg parity h0
    have e2 := congrArg parity h2
    simp only [parity_smul, parity_apartmentVertex] at e0 e2
    omega

/-- `v_0 ≠ v_2`. -/
lemma apartmentVertex_zero_ne_two : (𝓋 0) ≠ 𝓋 2 := by
  have h2 := apartmentVertex_add ℚ_[p] ((p : ℕ) : ℤ_[p]) PadicInt.irreducible_p 2 0
  rw [add_zero, apartmentVertex_zero] at h2
  intro e
  rw [apartmentVertex_zero, h2] at e
  refine diagUnit_not_mem _ ?_ ((smul_treeBase_eq_iff _).mp e.symm)
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, Padic.valuation_zpow, PadicInt.algebraMap_apply,
    PadicInt.coe_natCast, Padic.valuation_p]
  norm_num

/-- Neighbouring vertices are at distance one, `d(v_0, v_1) = 1`.
Catalogue: nt-def-metric-on-the-bruhat-tits-tree. -/
theorem treeDist_zero_one : treeDist ℤ_[p] ℚ_[p] (𝓋 0) (𝓋 1) = 1 := by
  have h := tree_adj_succ (p := p) 0
  rw [zero_add] at h
  exact SimpleGraph.dist_eq_one_iff_adj.mpr h

/-- `d(v_m, v_n) = |m - n|` in its first case beyond an edge: `d(v_0, v_2) = 2`.
Catalogue: nt-def-metric-on-the-bruhat-tits-tree. -/
theorem treeDist_zero_two : treeDist ℤ_[p] ℚ_[p] (𝓋 0) (𝓋 2) = 2 := by
  have h01 := tree_adj_succ (p := p) 0
  have h12 := tree_adj_succ (p := p) 1
  rw [zero_add] at h01
  rw [show (1 : ℤ) + 1 = 2 by norm_num] at h12
  have w : (tree ℤ_[p] ℚ_[p]).Walk (𝓋 0) (𝓋 2) := .cons h01 (.cons h12 .nil)
  have hle : (tree ℤ_[p] ℚ_[p]).dist (𝓋 0) (𝓋 2) ≤ 2 := 
    SimpleGraph.dist_le (.cons h01 (.cons h12 .nil))
  have hlt := SimpleGraph.Reachable.one_lt_dist_of_ne_of_not_adj ⟨w⟩
    apartmentVertex_zero_ne_two not_tree_adj_zero_two
  unfold treeDist
  omega

end Padic

end BruhatTits.TreeSanity
