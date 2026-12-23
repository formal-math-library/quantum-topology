import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.GLTwo
import Canon.NumberTheory.Automorphic.FunctionField.GLn
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

noncomputable section

open Matrix MeasureTheory

namespace BruhatTits.GLTwoSanity

section General

variable {O : Type*} [CommRing O] {F : Type*} [Field F] [Algebra O F]

/-- The matrix of `diag(a, 1)`. -/
lemma coe_diagUnit (a : Fˣ) :
    ((diagUnit a : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = diagonal ![(a : F), 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `diag(a b, 1) = diag(a, 1) diag(b, 1)`. -/
lemma diagUnit_mul (a b : Fˣ) : diagUnit (a * b) = diagUnit a * diagUnit b := by
  ext i j
  rw [Units.val_mul, coe_diagUnit, coe_diagUnit, coe_diagUnit, diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp

variable (F) in
/-- The homomorphism `(Fˣ)² → GL_2(F)` whose range is `A`. -/
def diagHom : (Fin 2 → Fˣ) →* GL (Fin 2) F :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) F).toMonoidHom).comp
    (MulEquiv.piUnits (ι := Fin 2) (M := fun _ => F)).symm.toMonoidHom

lemma coe_diagHom (d : Fin 2 → Fˣ) :
    ((diagHom F d : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = diagonal fun i => (d i : F) :=
  rfl

/-- The elements of `A` are the `diag(d₀, d₁)`. -/
lemma mem_diagonalTorus {a : GL (Fin 2) F} : a ∈ diagonalTorus F ↔ ∃ d, diagHom F d = a :=
  Iff.rfl

/-- `g v₀ = v₀` exactly when `g ∈ KZ`. -/
lemma smul_treeBase_eq_iff (g : GL (Fin 2) F) :
    g • treeBase O F = treeBase O F ↔ g ∈ treeVertexStabilizer O F := by
  change (QuotientGroup.mk (g * 1) : TreeVertex O F) = QuotientGroup.mk 1 ↔ _
  rw [QuotientGroup.eq, mul_one, mul_one, inv_mem_iff]

/-- The centre fixes every vertex. -/
lemma center_smul {z : GL (Fin 2) F} (hz : z ∈ Subgroup.center (GL (Fin 2) F))
    (x : TreeVertex O F) : z • x = x := by
  refine QuotientGroup.induction_on x fun b => ?_
  change (QuotientGroup.mk (z * b) : TreeVertex O F) = QuotientGroup.mk b
  rw [QuotientGroup.eq, _root_.mul_inv_rev, mul_assoc,
    ← Subgroup.mem_center_iff.mp (inv_mem hz) b, inv_mul_cancel_left]
  exact Subgroup.mem_sup_right (inv_mem hz)

variable [IsFractionRing O F]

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

/-- The metric is `G`-invariant. -/
lemma treeDist_smul (g : GL (Fin 2) F) (x y : TreeVertex O F) :
    treeDist O F (g • x) (g • y) = treeDist O F x y := by
  unfold treeDist
  by_cases h : (tree O F).Reachable x y
  · refine le_antisymm (dist_smul_le g h) ?_
    simpa only [smulHom_apply, inv_smul_smul] using dist_smul_le g⁻¹ (h.map (smulHom g))
  · have h' : ¬ (tree O F).Reachable (g • x) (g • y) := fun h' =>
      h (by simpa only [smulHom_apply, inv_smul_smul] using h'.map (smulHom g⁻¹))
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h,
      SimpleGraph.dist_eq_zero_of_not_reachable h']

/-- `A` does not increase `d`. -/
lemma distToApartment_smul_le {a : GL (Fin 2) F} (ha : a ∈ diagonalTorus F)
    (v : TreeVertex O F) : distToApartment O F (a • v) ≤ distToApartment O F v := by
  unfold distToApartment
  refine le_ciInf fun b => ?_
  refine (ciInf_le' _ ⟨a * b, mul_mem ha b.2⟩).trans_eq ?_
  change treeDist O F (a • v) ((a * b) • treeBase O F) = _
  rw [mul_smul, treeDist_smul]

/-- `d` is `A`-invariant. -/
lemma distToApartment_smul {a : GL (Fin 2) F} (ha : a ∈ diagonalTorus F) (v : TreeVertex O F) :
    distToApartment O F (a • v) = distToApartment O F v :=
  le_antisymm (distToApartment_smul_le ha v)
    (by simpa only [inv_smul_smul] using distToApartment_smul_le (inv_mem ha) (a • v))

/-- `d(a v₀) = 0` for `a ∈ A`. -/
lemma distToApartment_smul_treeBase {a : GL (Fin 2) F} (ha : a ∈ diagonalTorus F) :
    distToApartment O F (a • treeBase O F) = 0 := by
  apply Nat.le_zero.mp
  unfold distToApartment
  refine (ciInf_le' _ ⟨a, ha⟩).trans_eq ?_
  change treeDist O F (a • treeBase O F) (a • treeBase O F) = 0
  rw [treeDist, SimpleGraph.dist_self]

end General

section Padic

variable {p : ℕ} [Fact p.Prime]

set_option hygiene false in
local notation "𝔾" => GL (Fin 2) ℚ_[p]
set_option hygiene false in
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℚ_[p]
set_option hygiene false in
local notation "v₀" => treeBase ℤ_[p] ℚ_[p]

/-- The discrete σ-algebra on `GL_2(ℚ_p)`. -/
instance instMeasurableSpaceGL : MeasurableSpace 𝔾 := ⊤

instance : DiscreteMeasurableSpace 𝔾 := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `p` as a unit of `ℚ_p`. -/
def Pu (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (algebraMap ℤ_[p] ℚ_[p] p)
    ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr PadicInt.irreducible_p.ne_zero)

set_option hygiene false in
/-- The vertex `v_j` of the tree of `GL_2(ℚ_p)`, for the uniformiser `ϖ = p`. -/
local notation "𝓋" j:max => apartmentVertex ℚ_[p] ((p : ℕ) : ℤ_[p]) PadicInt.irreducible_p j

lemma coe_Pu : ((Pu p : ℚ_[p]ˣ) : ℚ_[p]) = p := by
  simp [Pu]

/-- `v_j = diag(p^j, 1) v₀`. -/
lemma apartmentVertex_eq (j : ℤ) : (𝓋 j) = diagUnit (Pu p ^ j) • v₀ :=
  rfl

/-- `v₀` is the base vertex. -/
lemma apartmentVertex_zero : (𝓋 0) = v₀ := by
  rw [apartmentVertex_eq, zpow_zero]
  convert one_smul 𝔾 v₀
  ext i j; rw [coe_diagUnit]; fin_cases i <;> fin_cases j <;> simp

/-- `v_{j+k} = diag(p^j, 1) v_k`. -/
lemma apartmentVertex_add (j k : ℤ) : (𝓋 (j + k)) = diagUnit (Pu p ^ j) • 𝓋 k := by
  rw [apartmentVertex_eq, apartmentVertex_eq, smul_smul, ← diagUnit_mul, ← _root_.zpow_add]

/-- `g ↦ v(det g)`. -/
def detVal : 𝔾 →* Multiplicative ℤ where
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

/-- `v(det diag(a, 1)) = v(a)`. -/
lemma detVal_diagUnit (a : ℚ_[p]ˣ) :
    Multiplicative.toAdd (detVal (diagUnit a)) = (a : ℚ_[p]).valuation := by
  change ((GeneralLinearGroup.det (diagUnit a) : ℚ_[p])).valuation = _
  rw [GeneralLinearGroup.val_det_apply, coe_diagUnit, det_diagonal, Fin.prod_univ_two]
  simp

/-- An element of `KZ` is `k · c`, `k ∈ GL_2(ℤ_p)`, `c` scalar: `v(det) = 2 v(c)` and every
entry lies in `ℤ_p · c`. -/
lemma exists_of_mem_stabilizer {x : 𝔾} (hx : x ∈ treeVertexStabilizer ℤ_[p] ℚ_[p]) :
    ∃ c : ℚ_[p]ˣ, Multiplicative.toAdd (detVal x) = 2 * (c : ℚ_[p]).valuation ∧
      ∀ i j, ∃ t : ℤ_[p], (x : 𝕄) i j = (t : ℚ_[p]) * c := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  obtain ⟨k, rfl⟩ := MonoidHom.mem_range.mp hy
  rw [GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨c, rfl⟩ := hz
  refine ⟨c, ?_, fun i j => ⟨k i j, ?_⟩⟩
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

/-- The parity of `v(det g)`, a function of the vertex `g KZ`. -/
def parity : TreeVertex ℤ_[p] ℚ_[p] → ℤ :=
  Quotient.lift (fun g => Multiplicative.toAdd (detVal g) % 2) fun a b hab => by
    obtain ⟨c, hc, -⟩ := exists_of_mem_stabilizer (QuotientGroup.leftRel_apply.mp hab)
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv] at hc
    omega

lemma parity_smul (g : 𝔾) (x : TreeVertex ℤ_[p] ℚ_[p]) :
    parity (g • x) = (Multiplicative.toAdd (detVal g) + parity x) % 2 := by
  refine QuotientGroup.induction_on x fun b => ?_
  change Multiplicative.toAdd (detVal (g * b)) % 2 =
    (Multiplicative.toAdd (detVal g) + Multiplicative.toAdd (detVal b) % 2) % 2
  rw [map_mul, toAdd_mul]
  omega

/-- `v_j` has parity `j`. -/
lemma parity_apartmentVertex (j : ℤ) : parity (𝓋 j) = j % 2 := by
  rw [apartmentVertex_eq, parity_smul, detVal_diagUnit, Units.val_zpow_eq_zpow_val, coe_Pu,
    Padic.valuation_zpow, Padic.valuation_p, mul_one]
  change (j + Multiplicative.toAdd (detVal 1) % 2) % 2 = j % 2
  rw [map_one, toAdd_one]
  omega

/-- `v_j ~ v_{j+1}`. -/
lemma tree_adj_succ (j : ℤ) : (tree ℤ_[p] ℚ_[p]).Adj (𝓋 j) (𝓋 (j + 1)) := by
  rw [tree, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg parity h
    rw [parity_apartmentVertex, parity_apartmentVertex] at this
    omega
  · have h0 := apartmentVertex_add (p := p) j 0
    have h1 := apartmentVertex_add (p := p) j 1
    rw [add_zero] at h0
    exact Or.inl ⟨_, _, _, h0, h1⟩

/-- `d(v₀, v₁) = 1`. -/
lemma treeDist_one_zero : treeDist ℤ_[p] ℚ_[p] (𝓋 1) v₀ = 1 := by
  have h := tree_adj_succ (p := p) 0
  rw [zero_add, apartmentVertex_zero] at h
  exact SimpleGraph.dist_eq_one_iff_adj.mpr h.symm

/-- Every `v_j` is joined to `v₀` by a path. -/
lemma reachable_apartmentVertex (j : ℤ) : (tree ℤ_[p] ℚ_[p]).Reachable v₀ (𝓋 j) := by
  induction j using Int.induction_on with
  | zero => simp only [apartmentVertex_zero, SimpleGraph.Reachable.refl]
  | succ i ih => exact ih.trans (tree_adj_succ i).reachable
  | pred i ih =>
    have h := tree_adj_succ (p := p) (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact ih.trans h.reachable.symm

/-- `diag(U, 1) ∈ GL_2(ℤ_p)` for `U ∈ ℤ_pˣ`. -/
def diagUnitZ (U : ℤ_[p]ˣ) : GL (Fin 2) ℤ_[p] :=
  Units.map (Matrix.diagonalRingHom (Fin 2) ℤ_[p]).toMonoidHom
    ((MulEquiv.piUnits (ι := Fin 2) (M := fun _ => ℤ_[p])).symm ![U, 1])

lemma coe_diagUnitZ (U : ℤ_[p]ˣ) :
    ((diagUnitZ U : GL (Fin 2) ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p]) =
      diagonal ![(U : ℤ_[p]), 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `diag(u, 1) v₀ = v₀` for a unit `u` of `ℤ_p`. -/
lemma diagUnit_smul_of_unit (U : ℤ_[p]ˣ) (a : ℚ_[p]ˣ) (h : (a : ℚ_[p]) = ((U : ℤ_[p]) : ℚ_[p])) :
    diagUnit a • v₀ = v₀ := by
  refine (smul_treeBase_eq_iff _).mpr (Subgroup.mem_sup_left ⟨diagUnitZ U, ?_⟩)
  ext i j
  rw [GeneralLinearGroup.map_apply, coe_diagUnitZ, coe_diagUnit]
  fin_cases i <;> fin_cases j <;> simp [h, PadicInt.algebraMap_apply]

/-- `diag(a, 1) v₀ = v_{v(a)}`. -/
lemma diagUnit_smul_treeBase (a : ℚ_[p]ˣ) : diagUnit a • v₀ = 𝓋 ((a : ℚ_[p]).valuation) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hu : ‖((a * Pu p ^ (-(a : ℚ_[p]).valuation) : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, coe_Pu, norm_mul, norm_zpow, Padic.norm_p,
      Padic.norm_eq_zpow_neg_valuation (Units.ne_zero a), _root_.inv_zpow', neg_neg,
      ← zpow_add₀ hp, neg_add_cancel, zpow_zero]
  have hfix := diagUnit_smul_of_unit (PadicInt.mkUnits hu) _ (PadicInt.mkUnits_eq hu).symm
  have ha : a = Pu p ^ (a : ℚ_[p]).valuation * (a * Pu p ^ (-(a : ℚ_[p]).valuation)) := by
    rw [mul_left_comm, ← _root_.zpow_add, add_neg_cancel, zpow_zero, mul_one]
  conv_lhs => rw [ha]
  rw [diagUnit_mul, mul_smul, hfix, apartmentVertex_eq]

/-- `a v₀ = v_j` for some `j`, for every `a ∈ A`. -/
lemma exists_apartmentVertex {a : 𝔾} (ha : a ∈ diagonalTorus ℚ_[p]) : ∃ j : ℤ, a • v₀ = 𝓋 j := by
  obtain ⟨d, rfl⟩ := mem_diagonalTorus.mp ha
  have h : diagHom ℚ_[p] d =
      GeneralLinearGroup.scalar (Fin 2) (d 1) * diagUnit (d 0 * (d 1)⁻¹) := by
    ext i j
    rw [coe_diagHom, Units.val_mul, GeneralLinearGroup.coe_scalar, coe_diagUnit]
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  have hz : GeneralLinearGroup.scalar (Fin 2) (d 1) ∈ Subgroup.center 𝔾 := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨d 1, rfl⟩
  refine ⟨((d 0 * (d 1)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]).valuation, ?_⟩
  rw [h, mul_smul, center_smul hz, diagUnit_smul_treeBase]

/-- `n = !![1, 1; 0, 1]` in `GL_2(ℤ_p)`. -/
def unipZ (p : ℕ) [Fact p.Prime] : GL (Fin 2) ℤ_[p] :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- Its image `n ∈ K ⊆ GL_2(ℚ_p)`. -/
def unip (p : ℕ) [Fact p.Prime] : 𝔾 :=
  GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (unipZ p)

lemma unip_apply (i j : Fin 2) : (unip p : 𝕄) i j = !![(1 : ℚ_[p]), 1; 0, 1] i j := by
  rw [unip, GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp [unipZ]

/-- `n v₀ = v₀`. -/
lemma unip_smul_treeBase : unip p • v₀ = v₀ :=
  (smul_treeBase_eq_iff _).mpr (Subgroup.mem_sup_left ⟨unipZ p, rfl⟩)

/-- `m = n · diag(p, 1)`, with `m v₀ = n v₁` adjacent to `v₀`. -/
def mElt (p : ℕ) [Fact p.Prime] : 𝔾 := unip p * diagUnit (Pu p)

lemma mElt_smul : mElt p • v₀ = unip p • 𝓋 1 := by
  rw [mElt, mul_smul, apartmentVertex_eq, zpow_one]

/-- `n v₁ ~ v₀`. -/
lemma adj_mElt : (tree ℤ_[p] ℚ_[p]).Adj v₀ (mElt p • v₀) := by
  have h := tree_adj_smul (unip p) (tree_adj_succ 0)
  rwa [zero_add, apartmentVertex_zero, unip_smul_treeBase, ← mElt_smul] at h

/-- `m v₀ ≠ a v₀` for `a ∈ A`. -/
lemma mElt_smul_ne {a : 𝔾} (ha : a ∈ diagonalTorus ℚ_[p]) : a • v₀ ≠ mElt p • v₀ := by
  intro h
  have hmem : a⁻¹ * mElt p ∈ treeVertexStabilizer ℤ_[p] ℚ_[p] := by
    rw [← smul_treeBase_eq_iff, mul_smul, ← h, inv_smul_smul]
  obtain ⟨d, rfl⟩ := mem_diagonalTorus.mp ha
  obtain ⟨c, hdet, ht⟩ := exists_of_mem_stabilizer hmem
  have hx : ∀ i j, (((diagHom ℚ_[p] d)⁻¹ * mElt p : 𝔾) : 𝕄) i j =
      ((d i : ℚ_[p]))⁻¹ * (!![(1 : ℚ_[p]), 1; 0, 1] i j * ![(p : ℚ_[p]), 1] j) := by
    intro i j
    rw [← map_inv (diagHom ℚ_[p]) d, mElt, Units.val_mul, Units.val_mul, coe_diagHom,
      coe_diagUnit, coe_Pu, diagonal_mul, mul_diagonal, unip_apply]
    simp
  obtain ⟨t₀, h₀⟩ := ht 0 1
  obtain ⟨t₁, h₁⟩ := ht 1 1
  have e₀ : ((d 0 : ℚ_[p]))⁻¹ = (t₀ : ℚ_[p]) * c := by simpa [hx] using h₀
  have e₁ : ((d 1 : ℚ_[p]))⁻¹ = (t₁ : ℚ_[p]) * c := by simpa [hx] using h₁
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hdet' : ((GeneralLinearGroup.det ((diagHom ℚ_[p] d)⁻¹ * mElt p) : ℚ_[p]ˣ) : ℚ_[p]) =
      (p : ℚ_[p]) * (((d 0 : ℚ_[p]))⁻¹ * ((d 1 : ℚ_[p]))⁻¹) := by
    rw [GeneralLinearGroup.val_det_apply, det_fin_two, hx, hx, hx, hx]
    simp [mul_comm, mul_assoc]
  have hd : Multiplicative.toAdd (detVal ((diagHom ℚ_[p] d)⁻¹ * mElt p)) =
      1 - (d 0 : ℚ_[p]).valuation - (d 1 : ℚ_[p]).valuation := by
    change ((GeneralLinearGroup.det ((diagHom ℚ_[p] d)⁻¹ * mElt p) : ℚ_[p]ˣ) :
      ℚ_[p]).valuation = _
    rw [hdet', Padic.valuation_mul hp (mul_ne_zero (inv_ne_zero (Units.ne_zero _))
      (inv_ne_zero (Units.ne_zero _))), Padic.valuation_mul (inv_ne_zero (Units.ne_zero _))
      (inv_ne_zero (Units.ne_zero _)), Padic.valuation_inv, Padic.valuation_inv,
      Padic.valuation_p]
    ring
  have ht₀ : (t₀ : ℚ_[p]) ≠ 0 := fun e =>
    inv_ne_zero (Units.ne_zero (d 0)) (by rw [e₀, e, zero_mul])
  have ht₁ : (t₁ : ℚ_[p]) ≠ 0 := fun e =>
    inv_ne_zero (Units.ne_zero (d 1)) (by rw [e₁, e, zero_mul])
  have f₀ := congrArg Padic.valuation e₀
  have f₁ := congrArg Padic.valuation e₁
  rw [Padic.valuation_inv, Padic.valuation_mul ht₀ (Units.ne_zero c)] at f₀
  rw [Padic.valuation_inv, Padic.valuation_mul ht₁ (Units.ne_zero c)] at f₁
  have := PadicInt.valuation_coe_nonneg (x := t₀)
  have := PadicInt.valuation_coe_nonneg (x := t₁)
  omega

/-- `d(m v₀) = 1`. -/
lemma distToApartment_mElt : distToApartment ℤ_[p] ℚ_[p] (mElt p • v₀) = 1 := by
  unfold distToApartment
  refine le_antisymm ((ciInf_le' _ 1).trans_eq ?_) (le_ciInf fun a => ?_)
  · change treeDist ℤ_[p] ℚ_[p] (mElt p • v₀) ((1 : 𝔾) • v₀) = 1
    rw [one_smul, treeDist, SimpleGraph.dist_comm]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr adj_mElt
  · obtain ⟨j, hj⟩ := exists_apartmentVertex a.2
    refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
    rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with h | h
    · exact mElt_smul_ne a.2 h.symm
    · rw [hj] at h
      exact h (adj_mElt.reachable.symm.trans (reachable_apartmentVertex j))

/-- Agreement: `A` contains `diag(a, 1)` for every `a ∈ Fˣ`, so `A v₀` contains the source's
apartment vertices `v_j = diag(ϖ^j, 1) v₀`.
Catalogue: nt-def-distance-d-v-from-a-tree-vertex-to-the-standard-apartment-fo. -/
theorem diagUnit_mem_diagonalTorus {F : Type*} [Field F] (a : Fˣ) :
    diagUnit a ∈ diagonalTorus F :=
  ⟨![a, 1], rfl⟩

/-- Agreement: `A` is the library's diagonal torus `B ∩ B⁻` of `GL_2(F)`
(`Matrix.GeneralLinearGroup.diagonalTorus`, catalogue
rt-con-borel-subgroup-parabolic-subgroups-gl-n).
Catalogue: nt-def-distance-d-v-from-a-tree-vertex-to-the-standard-apartment-fo. -/
theorem diagonalTorus_eq_generalLinearGroup_diagonalTorus (F : Type*) [Field F] :
    diagonalTorus F = Matrix.GeneralLinearGroup.diagonalTorus (Fin 2) F := by
  ext g
  change g ∈ diagonalTorus F ↔ (g : Matrix (Fin 2) (Fin 2) F).BlockTriangular id ∧
    (g : Matrix (Fin 2) (Fin 2) F).BlockTriangular OrderDual.toDual
  constructor
  · rintro ⟨d, rfl⟩
    change (diagonal fun i => (d i : F)).BlockTriangular id ∧
      (diagonal fun i => (d i : F)).BlockTriangular OrderDual.toDual
    exact ⟨blockTriangular_diagonal _, blockTriangular_diagonal _⟩
  · rintro ⟨h₁, h₂⟩
    have h10 : (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := h₁ (by decide)
    have h01 : (g : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := h₂ (by decide)
    have hdet : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
      g.isUnit.map Matrix.detMonoidHom |>.ne_zero
    rw [det_fin_two, h10, h01, mul_zero, sub_zero] at hdet
    have hd : ∀ i, (g : Matrix (Fin 2) (Fin 2) F) i i ≠ 0 := by
      intro i; fin_cases i
      · exact left_ne_zero_of_mul hdet
      · exact right_ne_zero_of_mul hdet
    refine ⟨fun i => Units.mk0 _ (hd i), ?_⟩
    ext i j
    change (diagonal fun i => ((Units.mk0 _ (hd i) : Fˣ) : F)) i j = _
    fin_cases i <;> fin_cases j <;> simp [h10, h01]

/-- Non-instance: the unipotent `!![1, 1; 0, 1]` is not in the diagonal torus `A`.
Catalogue: nt-def-distance-d-v-from-a-tree-vertex-to-the-standard-apartment-fo. -/
theorem unip_not_mem_diagonalTorus : unip p ∉ diagonalTorus ℚ_[p] := by
  intro h
  obtain ⟨d, hd⟩ := mem_diagonalTorus.mp h
  have := congrArg (fun g : 𝔾 => (g : 𝕄) 0 1) hd
  simp [coe_diagHom, unip_apply] at this

/-- The apartment vertex `v₁` is at distance `0` from the standard apartment (it is at
distance `1` from the base vertex `v₀`).
Catalogue: nt-def-distance-d-v-from-a-tree-vertex-to-the-standard-apartment-fo. -/
theorem distToApartment_apartmentVertex_one : distToApartment ℤ_[p] ℚ_[p] (𝓋 1) = 0 := by
  rw [apartmentVertex_eq]
  exact distToApartment_smul_treeBase (diagUnit_mem_diagonalTorus _)

/-- Non-instance: the vertex `n v₁`, `n = !![1, 1; 0, 1]`, adjacent to `v₀` but off the standard
apartment, is at distance exactly `1` from it.
Catalogue: nt-def-distance-d-v-from-a-tree-vertex-to-the-standard-apartment-fo. -/
theorem distToApartment_unip_smul_one : distToApartment ℤ_[p] ℚ_[p] (unip p • 𝓋 1) = 1 := by
  rw [← mElt_smul, distToApartment_mElt]

/-- `diag(p, 1) ∈ G_1` (`d(v₁, v₀) = 1 ≤ 1`; the inequality is not strict).
Catalogue: nt-con-tree-distance-truncation-set-g-d-and-its-characteristic-func. -/
theorem diagUnit_mem_truncationSet_one :
    diagUnit (Pu p) ∈ truncationSet ℤ_[p] ℚ_[p] 1 := by
  change treeDist ℤ_[p] ℚ_[p] (diagUnit (Pu p) • v₀) v₀ ≤ 1
  rw [← zpow_one (Pu p), ← apartmentVertex_eq]
  exact treeDist_one_zero.le

/-- Non-instance: `diag(p, 1) ∉ G_0` (`G_D` is measured by `d(g v₀, v₀)`, not by `d(g v₀)`).
Catalogue: nt-con-tree-distance-truncation-set-g-d-and-its-characteristic-func. -/
theorem diagUnit_not_mem_truncationSet_zero :
    diagUnit (Pu p) ∉ truncationSet ℤ_[p] ℚ_[p] 0 := by
  change ¬ treeDist ℤ_[p] ℚ_[p] (diagUnit (Pu p) • v₀) v₀ ≤ 0
  rw [← zpow_one (Pu p), ← apartmentVertex_eq, treeDist_one_zero]
  omega

/-- Degenerate: `A_G = Z ⊆ G_0`, the centre lies in every `G_D` (it fixes `v₀`).
Catalogue: nt-con-tree-distance-truncation-set-g-d-and-its-characteristic-func. -/
theorem center_subset_truncationSet (D : ℕ) :
    ((Subgroup.center 𝔾 : Subgroup 𝔾) : Set 𝔾) ⊆ truncationSet ℤ_[p] ℚ_[p] D := by
  intro z hz
  change treeDist ℤ_[p] ℚ_[p] (z • v₀) v₀ ≤ D
  rw [center_smul hz, treeDist, SimpleGraph.dist_self]
  exact Nat.zero_le _

/-- `u_1(diag(p, 1)) = 1`.
Catalogue: nt-con-tree-distance-truncation-set-g-d-and-its-characteristic-func. -/
theorem truncationFunction_one_diagUnit :
    truncationFunction ℤ_[p] ℚ_[p] 1 (diagUnit (Pu p)) = 1 := by
  rw [truncationFunction, Set.indicator_of_mem diagUnit_mem_truncationSet_one, Pi.one_apply]

/-- `u_0(diag(p, 1)) = 0`.
Catalogue: nt-con-tree-distance-truncation-set-g-d-and-its-characteristic-func. -/
theorem truncationFunction_zero_diagUnit :
    truncationFunction ℤ_[p] ℚ_[p] 0 (diagUnit (Pu p)) = 0 := by
  rw [truncationFunction, Set.indicator_of_notMem diagUnit_not_mem_truncationSet_zero]

/-- `u_G(h,g;D)` with `dȧ = δ`, the unit mass on the point `A_G/A_G`. -/
lemma weightFactor_center (D : ℕ) (h g : 𝔾) :
    weightFactor ℤ_[p] ℚ_[p] (Subgroup.center 𝔾) (Measure.dirac (QuotientGroup.mk 1)) D h g =
      truncationFunction ℤ_[p] ℚ_[p] D (h⁻¹ * g) := by
  have hc : ∀ a : (Subgroup.center 𝔾 ⧸ (Subgroup.center 𝔾).subgroupOf (Subgroup.center 𝔾)),
      truncationFunction ℤ_[p] ℚ_[p] D (h⁻¹ * (Quotient.out a : Subgroup.center 𝔾) * g) =
      truncationFunction ℤ_[p] ℚ_[p] D (h⁻¹ * g) := by
    intro a
    have hz := (Quotient.out a : Subgroup.center 𝔾).2
    have e : (h⁻¹ * ((Quotient.out a : Subgroup.center 𝔾) : 𝔾) * g) • v₀ = (h⁻¹ * g) • v₀ := by
      simp only [mul_smul, center_smul hz]
    have hmem : h⁻¹ * ((Quotient.out a : Subgroup.center 𝔾) : 𝔾) * g ∈ truncationSet ℤ_[p] ℚ_[p] D ↔
        h⁻¹ * g ∈ truncationSet ℤ_[p] ℚ_[p] D := by
      change treeDist ℤ_[p] ℚ_[p] _ v₀ ≤ D ↔ treeDist ℤ_[p] ℚ_[p] _ v₀ ≤ D
      rw [e]
    unfold truncationFunction
    by_cases hm : h⁻¹ * g ∈ truncationSet ℤ_[p] ℚ_[p] D
    · rw [Set.indicator_of_mem (hmem.mpr hm), Set.indicator_of_mem hm]
      simp only [Pi.one_apply]
    · rw [Set.indicator_of_notMem (mt hmem.mp hm), Set.indicator_of_notMem hm]
  rw [weightFactor, integral_congr_ae (Filter.Eventually.of_forall hc), integral_const]
  simp

/-- `u_G(h,h;0) = 1` for `h = diag(p, 1)`: the integrand is `u_0(h⁻¹ a h) = u_0(a) = 1`
(with `u_0(h a h)` it would be `u_0(diag(p², 1)) = 0`).
Catalogue: nt-con-the-gl2-weight-factor-u-m-h-g-d-and-its-description-via-the. -/
theorem weightFactor_center_self :
    weightFactor ℤ_[p] ℚ_[p] (Subgroup.center 𝔾) (Measure.dirac (QuotientGroup.mk 1)) 0
      (diagUnit (Pu p)) (diagUnit (Pu p)) = 1 := by
  rw [weightFactor_center, inv_mul_cancel, truncationFunction,
    Set.indicator_of_mem (center_subset_truncationSet 0 (Subgroup.one_mem _)), Pi.one_apply]

/-- `u_G(1, diag(p, 1); 0) = 0`, as `d(v₁, v₀) = 1 > 0`.
Catalogue: nt-con-the-gl2-weight-factor-u-m-h-g-d-and-its-description-via-the. -/
theorem weightFactor_center_one_diagUnit :
    weightFactor ℤ_[p] ℚ_[p] (Subgroup.center 𝔾) (Measure.dirac (QuotientGroup.mk 1)) 0 1
      (diagUnit (Pu p)) = 0 := by
  rw [weightFactor_center, inv_one, one_mul, truncationFunction_zero_diagUnit]

/-- The discrete σ-algebra on `A` (the subspace σ-algebra of the discrete one). -/
instance instDiscreteMeasurableSpaceDiagonalTorus : DiscreteMeasurableSpace (diagonalTorus ℚ_[p]) :=
  ⟨fun s => ⟨Subtype.val '' s, MeasurableSpace.measurableSet_top,
    Subtype.val_injective.preimage_image s⟩⟩

/-- `diag(p, 1)` as an element of `A`. -/
def diagP (p : ℕ) [Fact p.Prime] : diagonalTorus ℚ_[p] :=
  ⟨diagUnit (Pu p), diagUnit_mem_diagonalTorus _⟩

/-- `u_A(1, 1; 0) = 0` for `dȧ` the unit mass at the class of `a = diag(p, 1)` in `A/A_G`:
the integrand is `u_0(a) = 0`, as `d(v₁, v₀) = 1 > 0` (without the `a` it would be `u_0(1) = 1`).
Catalogue: nt-con-the-gl2-weight-factor-u-m-h-g-d-and-its-description-via-the. -/
theorem weightFactor_diagonalTorus_dirac_diagP :
    weightFactor ℤ_[p] ℚ_[p] (diagonalTorus ℚ_[p]) (Measure.dirac (QuotientGroup.mk (diagP p)))
      0 1 1 = 0 := by
  rw [weightFactor, integral_dirac]
  obtain ⟨z, hz⟩ : ∃ z : (Subgroup.center 𝔾).subgroupOf (diagonalTorus ℚ_[p]),
      Quotient.out (QuotientGroup.mk (diagP p) : diagonalTorus ℚ_[p] ⧸ _) = diagP p * z :=
    QuotientGroup.mk_out_eq_mul ((Subgroup.center 𝔾).subgroupOf (diagonalTorus ℚ_[p])) (diagP p)
  rw [hz, inv_one, one_mul, mul_one, truncationFunction, Set.indicator_of_notMem]
  change ¬ treeDist ℤ_[p] ℚ_[p] _ v₀ ≤ 0
  rw [Subgroup.coe_mul, mul_smul, center_smul (Subgroup.mem_subgroupOf.mp z.2)]
  change ¬ treeDist ℤ_[p] ℚ_[p] (diagUnit (Pu p) • v₀) v₀ ≤ 0
  rw [← zpow_one (Pu p), ← apartmentVertex_eq, treeDist_one_zero]
  omega

/-- `v_A(n · diag(p, 1)) = 2`: twice the distance `1` of `n v₁` to the apartment (the
source's normalisation `2 d(g)`, not Arthur's `d(g)`).
Catalogue: nt-def-weighted-orbital-integral-5. -/
theorem splitWeightFactor_mElt : splitWeightFactor ℤ_[p] ℚ_[p] (mElt p) = 2 := by
  rw [splitWeightFactor, distToApartment_mElt]

/-- Degenerate: `v_A` vanishes on `A` (the apartment vertices are at distance `0`).
Catalogue: nt-def-weighted-orbital-integral-5. -/
theorem splitWeightFactor_of_mem {a : 𝔾} (ha : a ∈ diagonalTorus ℚ_[p]) :
    splitWeightFactor ℤ_[p] ℚ_[p] a = 0 := by
  rw [splitWeightFactor, distToApartment_smul_treeBase ha]

/-- A representative of the coset `A g` is `b g` with `b ∈ A`. -/
lemma out_eq_mul (g : 𝔾) : ∃ b ∈ diagonalTorus ℚ_[p],
    (Quotient.out (Quotient.mk'' g : Quotient (QuotientGroup.rightRel (diagonalTorus ℚ_[p])))) =
      b * g := by
  have h := Quotient.mk_out' (s₁ := QuotientGroup.rightRel (diagonalTorus ℚ_[p])) g
  rw [QuotientGroup.rightRel_apply] at h
  exact ⟨_, inv_mem h, by group⟩

/-- Degenerate: `WO_X(f) = 0` when `dġ` is the unit mass at the coset `A`, for all `X`, `f`: the
weight `v_A` vanishes on `A`.
Catalogue: nt-def-weighted-orbital-integral-5. -/
theorem weightedOrbitalIntegral_dirac_one (X : 𝕄) (f : 𝕄 → ℂ) :
    weightedOrbitalIntegral ℤ_[p] ℚ_[p] (Measure.dirac (Quotient.mk'' 1)) X f = 0 := by
  rw [weightedOrbitalIntegral, integral_dirac]
  obtain ⟨b, hb, hout⟩ := out_eq_mul (p := p) 1
  rw [hout, mul_one, splitWeightFactor_of_mem hb]
  simp

set_option hygiene false in
/-- The element `X₀ = diag(1, 0) ∈ Lie(A)_reg`. -/
local notation "X₀" => (diagonal ![(1 : ℚ_[p]), 0] : Matrix (Fin 2) (Fin 2) ℚ_[p])

open Classical in
/-- With `dġ` the unit mass at `A m`, `m = n · diag(p, 1)`, and `f` the indicator of
`m⁻¹ X₀ m`, `WO_{X₀}(f) = f(m⁻¹X₀m) · v_A(m) = 2` (conjugation `g⁻¹Xg`, weight `2 d(g v₀)`).
Catalogue: nt-def-weighted-orbital-integral-5. -/
theorem weightedOrbitalIntegral_dirac_mElt :
    weightedOrbitalIntegral ℤ_[p] ℚ_[p] (Measure.dirac (Quotient.mk'' (mElt p))) X₀
      (fun Y => if Y = (((mElt p)⁻¹ : 𝔾) : 𝕄) * X₀ * (mElt p : 𝕄) then 1 else 0) = 2 := by
  rw [weightedOrbitalIntegral, integral_dirac]
  obtain ⟨b, hb, hout⟩ := out_eq_mul (p := p) (mElt p)
  obtain ⟨d, rfl⟩ := mem_diagonalTorus.mp hb
  have hb' : (((diagHom ℚ_[p] d)⁻¹ : 𝔾) : 𝕄) * X₀ * (diagHom ℚ_[p] d : 𝔾) = X₀ := by
    rw [← map_inv (diagHom ℚ_[p]) d, coe_diagHom, coe_diagHom, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp
  have hconj : (((diagHom ℚ_[p] d * mElt p)⁻¹ : 𝔾) : 𝕄) * X₀ *
      ((diagHom ℚ_[p] d * mElt p : 𝔾) : 𝕄) = (((mElt p)⁻¹ : 𝔾) : 𝕄) * X₀ * (mElt p : 𝕄) := by
    calc _ = (((mElt p)⁻¹ : 𝔾) : 𝕄) * ((((diagHom ℚ_[p] d)⁻¹ : 𝔾) : 𝕄) * X₀ *
          (diagHom ℚ_[p] d : 𝔾)) * (mElt p : 𝕄) := by
          simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
      _ = _ := by rw [hb']
  have hw : splitWeightFactor ℤ_[p] ℚ_[p] (diagHom ℚ_[p] d * mElt p) = 2 := by
    rw [splitWeightFactor, mul_smul, distToApartment_smul hb, distToApartment_mElt]
  rw [hout, hconj, hw, if_pos rfl]
  norm_num

/-- For `f₂ ≡ 1` and `dġ` the unit mass at `A m`, `F₂(X₀) = -WO_{X₀}(f₂) = -2` on the split
regular element `X₀ = diag(1, 0)` (the minus sign of (10.4.2)).
Catalogue: nt-con-the-conjugation-invariant-function-f2-associated-to-f2-vanis. -/
theorem invariantOrbitalFunction_X₀
    (dz : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center 𝔾)))) :
    invariantOrbitalFunction ℤ_[p] ℚ_[p] (Measure.dirac (Quotient.mk'' (mElt p))) dz (fun _ => 1) X₀
      = -2 := by
  have hs : ∃ g : 𝔾, ((g : 𝕄) * X₀ * (g⁻¹ : 𝔾)) ∈
      {X : 𝕄 | X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 0 ≠ X 1 1} :=
    ⟨1, by simp⟩
  rw [invariantOrbitalFunction, dif_pos hs, weightedOrbitalIntegral, integral_dirac]
  obtain ⟨b, hb, hout⟩ := out_eq_mul (p := p) (mElt p)
  rw [hout, splitWeightFactor, mul_smul, distToApartment_smul hb, distToApartment_mElt]
  norm_num

set_option hygiene false in
/-- The elliptic element `Yₑ = !![0, p; 1, 0]`, with characteristic polynomial `X² - p`. -/
local notation "Yₑ" => (!![0, (p : ℚ_[p]); 1, 0] : Matrix (Fin 2) (Fin 2) ℚ_[p])

open Classical in
/-- Elliptic branch. For `Yₑ = !![0, p; 1, 0]` (characteristic polynomial `X² - p`,
separable and irreducible over `ℚ_p` as `v(p) = 1` is odd), `dż` the unit mass at the coset `A_G`
and `f₂ = 1_{Yₑ}`: `F₂(Yₑ) = O_{Yₑ}(f₂) = f₂(z⁻¹ Yₑ z) = 1`, `z` central, for every `dġ`.
Catalogue: nt-con-the-conjugation-invariant-function-f2-associated-to-f2-vanis. -/
theorem invariantOrbitalFunction_elliptic
    (dg : Measure (Quotient (QuotientGroup.rightRel (diagonalTorus ℚ_[p])))) :
    invariantOrbitalFunction ℤ_[p] ℚ_[p] dg (Measure.dirac (Quotient.mk'' 1))
      (fun X => if X = Yₑ then 1 else 0) Yₑ = 1 := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hs : ¬ ∃ g : 𝔾, ((g : 𝕄) * Yₑ * (g⁻¹ : 𝔾)) ∈
      {X : 𝕄 | X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 0 ≠ X 1 1} := by
    rintro ⟨g, h01, h10, -⟩
    set X : 𝕄 := (g : 𝕄) * Yₑ * (g⁻¹ : 𝔾)
    have htr : X.trace = 0 := by
      change ((g : 𝕄) * Yₑ * (g⁻¹ : 𝔾)).trace = 0
      rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
        trace_fin_two]
      simp
    have hdet : X.det = -p := by
      change ((g : 𝕄) * Yₑ * (g⁻¹ : 𝔾)).det = -p
      rw [det_mul, det_mul, mul_right_comm, ← det_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, det_one, one_mul, det_fin_two]
      simp
    rw [trace_fin_two] at htr
    rw [det_fin_two, h01, h10, mul_zero, sub_zero] at hdet
    have hsq : X 0 0 * X 0 0 = p := by
      have : X 1 1 = -X 0 0 := by linear_combination htr
      rw [this] at hdet
      linear_combination -hdet
    have h0 : X 0 0 ≠ 0 := fun h => hp (by rw [← hsq, h, mul_zero])
    have := congrArg Padic.valuation hsq
    rw [Padic.valuation_mul h0 h0, Padic.valuation_p] at this
    omega
  have hsep : Polynomial.Separable (Matrix.charpoly Yₑ) := by
    have : Matrix.charpoly Yₑ = Polynomial.X ^ 2 - Polynomial.C (p : ℚ_[p]) := by
      rw [charpoly_fin_two]
      simp [trace_fin_two, det_fin_two]
      ring
    rw [this]
    exact Polynomial.separable_X_pow_sub_C _ (by norm_num) hp
  rw [invariantOrbitalFunction, dif_neg hs, if_pos hsep, integral_dirac]
  set c := Quotient.out (Quotient.mk'' 1 : Quotient (QuotientGroup.rightRel (Subgroup.center 𝔾)))
  have h : c⁻¹ ∈ Subgroup.center 𝔾 := by
    have h := Quotient.mk_out' (s₁ := QuotientGroup.rightRel (Subgroup.center 𝔾)) (1 : 𝔾)
    rwa [QuotientGroup.rightRel_apply, one_mul] at h
  rw [GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨u, hu⟩ := h
  have hc' : c = GeneralLinearGroup.scalar (Fin 2) u⁻¹ := by rw [map_inv, hu, inv_inv]
  have hc : ((c⁻¹ : 𝔾) : 𝕄) * Yₑ * (c : 𝕄) = Yₑ := by
    have e₁ : ((c⁻¹ : 𝔾) : 𝕄) = diagonal fun _ => (u : ℚ_[p]) := by
      rw [← hu, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    have e₂ : (c : 𝕄) = diagonal fun _ => ((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) := by
      rw [hc', GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    rw [e₁, e₂]
    ext i j
    rw [mul_diagonal, diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [mul_comm (u : ℚ_[p])]
  rw [hc, if_pos rfl]

/-- Degenerate: `F₂(0) = 0` for all `f₂` and measures: `0 ∉ 𝔤_rs` (its characteristic polynomial
`X²` is not separable, and it is conjugate to no regular diagonal element).
Catalogue: nt-con-the-conjugation-invariant-function-f2-associated-to-f2-vanis. -/
theorem invariantOrbitalFunction_zero
    (dg : Measure (Quotient (QuotientGroup.rightRel (diagonalTorus ℚ_[p]))))
    (dz : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center 𝔾)))) (f : 𝕄 → ℂ) :
    invariantOrbitalFunction ℤ_[p] ℚ_[p] dg dz f 0 = 0 := by
  have hs : ¬ ∃ g : 𝔾, ((g : 𝕄) * 0 * (g⁻¹ : 𝔾)) ∈
      {X : 𝕄 | X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 0 ≠ X 1 1} := by
    simp
  have hsep : ¬ (0 : 𝕄).charpoly.Separable := by
    rw [charpoly_zero, Fintype.card_fin]
    intro h
    refine Polynomial.not_isUnit_X (IsCoprime.isUnit_of_dvd' h (dvd_pow_self _ two_ne_zero) ?_)
    rw [Polynomial.derivative_X_pow]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by norm_num)) _
  rw [invariantOrbitalFunction, dif_neg hs, if_neg hsep]

end Padic

end BruhatTits.GLTwoSanity
