import Canon.Skein.Cluster.FockGoncharov.ClusterComplex.Normality.Sanity
import Canon.Skein.Cluster.FockGoncharov.FiniteType
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.GroupTheory.GroupAction.Quotient

noncomputable section

open scoped Pointwise Classical
open CategoryTheory

namespace ClusterEnsemble.FiniteTypeSanity

open Seed

variable {I : Type} [Fintype I] [DecidableEq I]

theorem mem_facet (s : Seed I) (w : s.Simplex) (v : s.Vertex) :
    v ∈ s.facet w ↔ ∃ j, s.vertex w j = v := by
  simp only [facet, Finset.mem_map, Finset.mem_univ, true_and]
  exact Iff.rfl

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

/-- All vertices frozen: `S` has finitely many vertices. -/
theorem finite_vertex (s : Seed I) (h : ∀ k, k ∈ s.frozen) : Finite s.Vertex := by
  have : Subsingleton s.Simplex :=
    ⟨fun a b => (simplex_eq_one s h a).trans (simplex_eq_one s h b).symm⟩
  have : ∀ j, Finite (s.Simplex ⧸ s.vertexStabilizer j) := fun _ =>
    Finite.of_surjective _ QuotientGroup.mk_surjective
  infer_instance

/-- All vertices frozen: every `S/G` has finitely many simplices. -/
theorem faces_finite_of_frozen (s : Seed I) (h : ∀ k, k ∈ s.frozen)
    (G : Subgroup (Equiv.Perm s.Vertex)) : (s.quotientComplex G).faces.Finite := by
  have := finite_vertex s h
  have : Finite (MulAction.orbitRel.Quotient G s.Vertex) :=
    Finite.of_surjective (Quotient.mk'' : s.Vertex → MulAction.orbitRel.Quotient G s.Vertex)
      fun q => Quotient.inductionOn' q fun v => ⟨v, rfl⟩
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient G s.Vertex)
  exact Set.toFinite _

/-- The empty set is never a simplex of finite type of `C_⋆` (it is not a simplex). -/
theorem not_isFiniteTypeSimplex_empty (s : Seed I) (l : ComplexLabel) :
    ¬ s.IsFiniteTypeSimplex l ∅ := fun h =>
  Finset.not_nonempty_empty ((s.quotientComplex (s.labelStabilizer l)).isRelLowerSet_faces h.1).1

/-- No mutable vertex: every simplex of every `C_⋆` is of finite type, including the
non-maximal ones. -/
theorem isFiniteTypeSimplex_of_frozen (s : Seed I) (h : ∀ k, k ∈ s.frozen) (l : ComplexLabel)
    (t : Finset (MulAction.orbitRel.Quotient (s.labelStabilizer l) s.Vertex))
    (ht : t ∈ (s.quotientComplex (s.labelStabilizer l)).faces) : s.IsFiniteTypeSimplex l t :=
  ⟨ht, (faces_finite_of_frozen s h _).subset fun _ hu => hu.1⟩

/-- No mutable vertex: the cluster ensemble is of finite type. -/
theorem isFiniteType_of_frozen (s : Seed I) (h : ∀ k, k ∈ s.frozen) : s.IsFiniteType :=
  faces_finite_of_frozen s h _

/-- Finite type: every simplex of `C` is of finite type (`C^* = C`). -/
theorem IsFiniteType.isFiniteTypeSimplex {s : Seed I} (hs : s.IsFiniteType)
    (t : Finset (MulAction.orbitRel.Quotient s.coordinateStabilizer s.Vertex))
    (ht : t ∈ s.clusterComplex.faces) : s.IsFiniteTypeSimplex .plain t :=
  ⟨ht, hs.subset fun _ hu => hu.1⟩

/-- Two frozen vertices, `ε = 0`, `d = 1`. -/
def fp : Seed (Fin 2) where
  frozen := Set.univ
  ε := 0
  ε_int _ _ h := absurd ⟨trivial, trivial⟩ h
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew _ _ := by simp

theorem fp_frozen : ∀ k, k ∈ fp.frozen := fun _ => trivial

/-- The vertex of `S` decorated `0`. -/
abbrev v0 : fp.Vertex := fp.vertex 1 0

/-- The vertex of `S` decorated `1`. -/
abbrev v1 : fp.Vertex := fp.vertex 1 1

/-- The swap of the two vertices of `S`. -/
abbrev vswap : Equiv.Perm fp.Vertex := Equiv.swap v0 v1

theorem v0_ne_v1 : v0 ≠ v1 := fun h => absurd (congrArg Sigma.fst h) (by decide)

theorem fp_vertex_cases (u : fp.Vertex) : u = v0 ∨ u = v1 := by
  rw [eq_vertex_one fp fp_frozen u]
  obtain ⟨j, q⟩ := u
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem swap_vertex (j : Fin 2) : vswap (fp.vertex 1 j) = fp.vertex 1 (Equiv.swap 0 1 j) := by
  fin_cases j <;> simp

theorem all_mem_facet (v : fp.Vertex) : v ∈ fp.facet 1 :=
  (mem_facet _ _ _).2 ⟨v.1, (eq_vertex_one _ fp_frozen v).symm⟩

theorem smul_facet (τ : Equiv.Perm fp.Vertex) : τ • fp.facet 1 = fp.facet 1 := by
  ext x
  rw [← Finset.inv_smul_mem_iff]
  exact iff_of_true (all_mem_facet _) (all_mem_facet _)

theorem fp_faces (t : Finset fp.Vertex) : t ∈ fp.simplicialComplex.faces ↔ t.Nonempty :=
  ⟨fun ⟨hn, _⟩ => hn, fun h => ⟨h, 1, fun v _ => all_mem_facet v⟩⟩

theorem fp_swap_mem_D : vswap ∈ fp.exchangeStabilizer := by
  refine ⟨MulAction.mem_stabilizer_iff.2 (Set.ext fun t => ?_), Subgroup.mem_iInf.2 fun q =>
    MulAction.mem_stabilizer_iff.2 ?_⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem, fp_faces, fp_faces, Finset.smul_finset_nonempty]
  have key : ∀ t, fp.clusterFunction t q → fp.clusterFunction (vswap • t) q := by
    rintro _ ⟨w, a, b, rfl, rfl⟩
    obtain rfl := simplex_eq_one _ fp_frozen w
    refine ⟨1, Equiv.swap 0 1 a, Equiv.swap 0 1 b, ?_, ?_⟩
    · simp only [Prod.smul_mk, smul_finset_erase, smul_facet, Equiv.Perm.smul_def, swap_vertex]
    · rw [exchangeMatrixAt, inv_one, map_one]
      simp [fp]
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun h => by simpa using key _ h, fun h => by simpa using key _ h⟩

/-- The generic variables `X_j ∈ Frac ℤ[Fin 2]`. -/
abbrev genVar (j : Fin 2) : FractionRing (MvPolynomial (Fin 2) ℤ) :=
  algebraMap (MvPolynomial (Fin 2) ℤ) _ (MvPolynomial.X j)

theorem genVar_ne_zero (j : Fin 2) : genVar j ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero j)

theorem genVar_injective : Function.Injective genVar :=
  (IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) _).comp MvPolynomial.X_injective

theorem genA_spec : fp.IsAAssignment (fun v => genVar v.1) ∧
    ∀ j, genVar (fp.vertex 1 j).1 = algebraMap _ _ (MvPolynomial.X (R := ℤ) j) :=
  ⟨⟨fun _ => genVar_ne_zero _, fun _ k => absurd (fp_frozen k) k.2⟩, fun _ => rfl⟩

/-- `∆` of `fp` is trivial. -/
theorem fp_delta_fixes (γ : Equiv.Perm fp.Vertex) (hγ : γ ∈ fp.coordinateStabilizer)
    (v : fp.Vertex) : γ v = v := by
  have h1 := MulAction.mem_stabilizer_iff.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1
    (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hγ).1).2 (fun v => genVar v.1))
      genA_spec) (genVar v.1))
  have h2 := (Set.ext_iff.1 h1 (γ v)).1 (by
    rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def]; simp)
  have h3 : (γ v).1 = v.1 := genVar_injective h2
  calc γ v = fp.vertex 1 (γ v).1 := eq_vertex_one _ fp_frozen _
    _ = fp.vertex 1 v.1 := by rw [h3]
    _ = v := (eq_vertex_one _ fp_frozen v).symm

theorem fp_mk_eq_iff (u v : fp.Vertex) :
    (Quotient.mk'' u : MulAction.orbitRel.Quotient fp.coordinateStabilizer fp.Vertex) =
      Quotient.mk'' v ↔ u = v := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨γ, hγ⟩ := Quotient.exact' h
  rw [← hγ]
  exact fp_delta_fixes _ γ.2 v

instance fp_normal : (fp.coordinateStabilizer.subgroupOf fp.exchangeStabilizer).Normal :=
  ⟨fun n hn g => by
    have : n = 1 := Subtype.ext (Equiv.ext fun v => by
      simpa using fp_delta_fixes _ (Subgroup.mem_subgroupOf.1 hn) v)
    rw [this, mul_one, mul_inv_cancel]
    exact Subgroup.one_mem _⟩

/-- The `B₂` and `G₂` matrices of (43) carry Coxeter numbers `4` and `6`. -/
theorem rankTwoFiniteType_b2_g2 :
    !![(0 : ℚ), 1; -2, 0] ∈ rankTwoFiniteType 4 ∧ -!![(0 : ℚ), 1; -3, 0] ∈ rankTwoFiniteType 6 :=
  ⟨Or.inl rfl, Or.inr rfl⟩

/-- The affine (Kronecker) matrix `[[0, 2], [−2, 0]]` is of no finite type. -/
theorem kronecker_not_mem (h : ℕ) : !![(0 : ℚ), 2; -2, 0] ∉ rankTwoFiniteType h := by
  intro hm
  unfold rankTwoFiniteType at hm
  split at hm <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hm <;>
    (try rcases hm with hm | hm) <;>
    (have h01 := congrFun (congrFun hm 0) 1; norm_num at h01)

/-- One mutable and one frozen vertex. -/
def one : Seed (Fin 2) where
  frozen := {1}
  ε := 0
  ε_int _ _ _ := ⟨0, by simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew _ _ := by simp

/-- `A₁ × A₁` with a frozen vertex: `I = Fin 3`, `I₀ = {2}`, `ε = 0`, `d = 1`. -/
def a1a1 : Seed (Fin 3) where
  frozen := {2}
  ε := 0
  ε_int _ _ _ := ⟨0, by simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew _ _ := by simp

/-- The simple reflection `s_k` of `W` for `a1a1`. -/
abbrev sr (k : {k // k ∉ a1a1.frozen}) : a1a1.Simplex := a1a1.mutationCoxeterMatrix.simple k

/-- The parities of the numbers of `s_0`, `s_1` in a word for `w`. -/
def parity : a1a1.Simplex →* Multiplicative ({k // k ∉ a1a1.frozen} → ZMod 2) :=
  a1a1.mutationCoxeterMatrix.toCoxeterSystem.lift
    ⟨fun k => Multiplicative.ofAdd (Pi.single k 1), fun k l => by
      by_cases h : k = l
      · subst h
        simp only [mutationCoxeterMatrix, Matrix.of_apply, if_true, pow_one, ← ofAdd_add,
          ← Pi.single_add, show (1 : ZMod 2) + 1 = 0 from rfl, Pi.single_zero, ofAdd_zero]
      · simp [mutationCoxeterMatrix, h]⟩

theorem parity_simple (k) : parity (sr k) = Multiplicative.ofAdd (Pi.single k 1) :=
  CoxeterSystem.lift_apply_simple _ _ k

/-- The parity of `w` at the decoration `j` (`0` at the decoration). -/
def par (w : a1a1.Simplex) (j : Fin 3) : ZMod 2 :=
  if h : j ∈ a1a1.frozen then 0 else Multiplicative.toAdd (parity w) ⟨j, h⟩

theorem par_one (j : Fin 3) : par 1 j = 0 := by
  unfold par; split_ifs <;> simp

theorem par_mul_simple (w : a1a1.Simplex) (k : {k // k ∉ a1a1.frozen}) (j : Fin 3) :
    par (w * sr k) j = par w j + if j = k then 1 else 0 := by
  unfold par
  split_ifs with h1 h2 h2
  · exact absurd (h2 ▸ h1) k.2
  · simp
  · simp [map_mul, parity_simple, h2]
  · simp only [map_mul, parity_simple, toAdd_mul, toAdd_ofAdd, Pi.add_apply, add_zero,
      add_eq_left]
    exact Pi.single_eq_of_ne (fun h => h2 (congrArg Subtype.val h)) _

theorem par_eq_of_mem_ker {h : a1a1.Simplex} (hh : h ∈ parity.ker) (w j) :
    par (h * w) j = par w j := by
  unfold par
  rw [map_mul, MonoidHom.mem_ker.1 hh, one_mul]

theorem vertex_mul_simple (w : a1a1.Simplex) (k : {k // k ∉ a1a1.frozen}) {j : Fin 3}
    (h : (k : Fin 3) ≠ j) :
    a1a1.vertex (w * sr k) j = a1a1.vertex w j :=
  have hs : sr k ∈ a1a1.vertexStabilizer j := Subgroup.subset_closure ⟨k, h, rfl⟩
  congrArg (Sigma.mk j) (QuotientGroup.eq.2 (by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact inv_mem hs))

theorem matrixMutation_zero (k : Fin 3) : matrixMutation k (0 : Matrix (Fin 3) (Fin 3) ℚ) = 0 := by
  ext a b
  change (if a = k ∨ b = k then _ else _ : ℚ) = 0
  split_ifs <;> simp

theorem exchangeMatrixAt_a1a1 (w : a1a1.Simplex) : a1a1.exchangeMatrixAt w = 0 := by
  suffices ∀ u, a1a1.mutationAction u 0 = 0 from this _
  intro u
  refine a1a1.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
    (p := fun u => a1a1.mutationAction u 0 = 0) u rfl fun u k hu => ?_
  rw [map_mul, Equiv.Perm.mul_apply]
  have : a1a1.mutationAction (a1a1.mutationCoxeterMatrix.toCoxeterSystem.simple k) =
      matrixMutation (k : Fin 3) := CoxeterSystem.lift_apply_simple _ _ k
  rw [this, matrixMutation_zero, hu]

/-- `F x a = a` or `2 / a` by the parity `x`. -/
def flipA {K : Type*} [Field K] (x : ZMod 2) (a : K) : K := if x = 0 then a else 2 / a

/-- `F x a = a` or `a⁻¹` by the parity `x`. -/
def flipX {K : Type*} [Field K] (x : ZMod 2) (a : K) : K := if x = 0 then a else a⁻¹

theorem zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- `A` on `S` of `a1a1` is determined by its values at `S_1` and the parities. -/
theorem a1a1_A {K : Type*} [Field K] {A : a1a1.Vertex → K} (hA : a1a1.IsAAssignment A)
    (w : a1a1.Simplex) (j : Fin 3) :
    A (a1a1.vertex w j) = flipA (par w j) (A (a1a1.vertex 1 j)) := by
  induction w using a1a1.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
    generalizing j with
  | one => simp [flipA, par_one]
  | mul_simple_right w k ih =>
    rw [show a1a1.mutationCoxeterMatrix.toCoxeterSystem.simple k = sr k from rfl]
    by_cases hj : j = k
    · subst hj
      have hr := hA.2 w k
      simp only [exchangeMatrixAt_a1a1, Matrix.zero_apply, Int.floor_zero, Int.toNat_zero,
        neg_zero, pow_zero, Finset.prod_const_one] at hr
      have h2 : (1 + 1 : K) ≠ 0 := hr ▸ mul_ne_zero (hA.1 _) (hA.1 _)
      have ha := hA.1 (a1a1.vertex 1 k)
      have e : A (a1a1.vertex (w * sr k) k) = (1 + 1) / A (a1a1.vertex w k) :=
        eq_div_of_mul_eq (hA.1 _) hr
      rw [e, ih, par_mul_simple, if_pos rfl]
      rw [one_add_one_eq_two] at h2
      rcases zmod2_cases (par w k) with h | h
      · rw [h, zero_add]
        simp only [flipA, if_true, one_ne_zero, if_false, one_add_one_eq_two]
      · rw [h, show (1 : ZMod 2) + 1 = 0 from rfl]
        simp only [flipA, if_true, one_ne_zero, if_false, one_add_one_eq_two]
        field_simp
    · rw [vertex_mul_simple w k (Ne.symm hj), ih, par_mul_simple, if_neg hj, add_zero]

/-- `X` on `S` of `a1a1` is determined by its values at `S_1` and the parities. -/
theorem a1a1_X {K : Type*} [Field K] {X : a1a1.Simplex → Fin 3 → K} (hX : a1a1.IsXAssignment X)
    (w : a1a1.Simplex) (j : Fin 3) : X w j = flipX (par w j) (X 1 j) := by
  induction w using a1a1.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
    generalizing j with
  | one => simp [flipX, par_one]
  | mul_simple_right w k ih =>
    rw [show a1a1.mutationCoxeterMatrix.toCoxeterSystem.simple k = sr k from rfl]
    have hr := hX.2 w k j
    simp only [exchangeMatrixAt_a1a1, Matrix.zero_apply, Int.floor_zero, Int.sign_zero,
      neg_zero, zpow_zero, mul_one] at hr
    rw [show a1a1.mutationCoxeterMatrix.simple k = sr k from rfl] at hr
    rw [hr, par_mul_simple]
    by_cases hj : j = k
    · subst hj
      rw [if_pos rfl, if_pos rfl, ih]
      rcases zmod2_cases (par w k) with h | h
      · rw [h, zero_add]
        simp only [flipX, if_true, one_ne_zero, if_false]
      · rw [h, show (1 : ZMod 2) + 1 = 0 from rfl]
        simp only [flipX, if_true, one_ne_zero, if_false, inv_inv]
    · rw [if_neg hj, if_neg hj, ih, add_zero]

/-- Left translation of `S` by `h ∈ W`: `vertex w j ↦ vertex (h w) j`. -/
abbrev transl : a1a1.Simplex →* Equiv.Perm a1a1.Vertex := MulAction.toPermHom _ _

theorem transl_vertex (h w : a1a1.Simplex) (j : Fin 3) :
    transl h (a1a1.vertex w j) = a1a1.vertex (h * w) j := rfl

theorem vertex_surj (v : a1a1.Vertex) : ∃ w j, a1a1.vertex w j = v := by
  obtain ⟨j, q⟩ := v
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨w, j, rfl⟩

theorem transl_facet (h w : a1a1.Simplex) : transl h • a1a1.facet w = a1a1.facet (h * w) := by
  ext v
  simp only [Finset.mem_smul_finset, mem_facet]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, rfl⟩

/-- Membership in a stabiliser from invariance under `σ` and `σ⁻¹`. -/
theorem mem_stabilizer_of {X : Type*} [MulAction (Equiv.Perm a1a1.Vertex) X] {P : Set X}
    {σ : Equiv.Perm a1a1.Vertex} (h1 : ∀ x ∈ P, σ • x ∈ P) (h2 : ∀ x ∈ P, σ⁻¹ • x ∈ P) :
    σ ∈ MulAction.stabilizer _ P := by
  refine MulAction.mem_stabilizer_iff.2 (Set.ext fun x => ?_)
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun hx => by simpa only [smul_inv_smul] using h1 _ hx, h2 x⟩

/-- Every left translation lies in `D`. -/
theorem transl_mem_D (h : a1a1.Simplex) : transl h ∈ a1a1.exchangeStabilizer := by
  have key : ∀ g, ∀ t ∈ a1a1.simplicialComplex.faces,
      transl g • t ∈ a1a1.simplicialComplex.faces := by
    rintro g t ⟨hn, w, hw⟩
    exact ⟨hn.smul_finset, g * w, transl_facet g w ▸ Finset.smul_finset_subset_smul_finset hw⟩
  have keyE : ∀ g q, ∀ t ∈ {t | a1a1.clusterFunction t q},
      transl g • t ∈ {t | a1a1.clusterFunction t q} := by
    rintro g q _ ⟨w, a, b, rfl, rfl⟩
    refine ⟨g * w, a, b, ?_, by rw [exchangeMatrixAt_a1a1, exchangeMatrixAt_a1a1]⟩
    simp only [Prod.smul_mk, smul_finset_erase, transl_facet]
    rfl
  refine Subgroup.mem_inf.2 ⟨mem_stabilizer_of (key h) ?_,
    Subgroup.mem_iInf.2 fun q => mem_stabilizer_of (keyE h q) ?_⟩
  · rw [← map_inv]; exact key h⁻¹
  · rw [← map_inv]; exact keyE h⁻¹ q

/-- The left translations by the even elements of `W` lie in `∆`. -/
theorem transl_mem_delta {h : a1a1.Simplex} (hh : h ∈ parity.ker) :
    transl h ∈ a1a1.coordinateStabilizer := by
  have hA : ∀ g ∈ parity.ker, ∀ (A : a1a1.Vertex → FractionRing (MvPolynomial (Fin 3) ℤ)),
      a1a1.IsAAssignment A → ∀ v, A (transl g • v) = A v := by
    intro g hg A hA v
    obtain ⟨w, j, rfl⟩ := vertex_surj v
    rw [Equiv.Perm.smul_def, transl_vertex, a1a1_A hA (g * w) j, a1a1_A hA w j,
      par_eq_of_mem_ker hg]
  have hX : ∀ g ∈ parity.ker, ∀ (X : a1a1.Simplex → Fin 3 → FractionRing (MvPolynomial (Fin 3) ℤ)),
      a1a1.IsXAssignment X → ∀ w j, X (g * w) j = X w j := by
    intro g hg X hX w j
    rw [a1a1_X hX (g * w) j, a1a1_X hX w j, par_eq_of_mem_ker hg]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨transl_mem_D h, ?_⟩,
    Subgroup.mem_inf.2 ⟨transl_mem_D h, ?_⟩⟩
  · refine Subgroup.mem_iInf.2 fun A => Subgroup.mem_iInf.2 fun hA' => Subgroup.mem_iInf.2
      fun q => mem_stabilizer_of ?_ ?_
    · intro x hx
      rw [Set.mem_preimage, hA h hh A hA'.1 x]
      exact hx
    · intro x hx
      rw [Set.mem_preimage, ← map_inv, hA h⁻¹ (inv_mem hh) A hA'.1 x]
      exact hx
  · refine Subgroup.mem_iInf.2 fun X => Subgroup.mem_iInf.2 fun hX' => Subgroup.mem_iInf.2
      fun q => mem_stabilizer_of ?_ ?_
    · rintro _ ⟨w, j, rfl, rfl⟩
      refine ⟨h * w, j, ?_, hX h hh X hX'.1 w j⟩
      simp only [Prod.smul_mk, smul_finset_erase, transl_facet]
      rfl
    · rintro _ ⟨w, j, rfl, rfl⟩
      refine ⟨h⁻¹ * w, j, ?_, hX h⁻¹ (inv_mem hh) X hX'.1 w j⟩
      rw [← map_inv]
      simp only [Prod.smul_mk, smul_finset_erase, transl_facet]
      rfl

/-- `∆` has finitely many orbits on the vertices of `S`: `C` is finite. -/
theorem a1a1_faces_finite : a1a1.clusterComplex.faces.Finite := by
  have hsurj : Function.Surjective fun p : Fin 3 × Set.range parity =>
      (Quotient.mk'' (a1a1.vertex p.2.2.choose p.1) :
        MulAction.orbitRel.Quotient a1a1.coordinateStabilizer a1a1.Vertex) := by
    intro o
    induction o using Quotient.inductionOn' with | h v => ?_
    obtain ⟨w, j, rfl⟩ := vertex_surj v
    refine ⟨(j, ⟨parity w, w, rfl⟩), ?_⟩
    set w' := (⟨parity w, w, rfl⟩ : Set.range parity).2.choose with hw'
    have hpw : parity w' = parity w := (⟨parity w, w, rfl⟩ : Set.range parity).2.choose_spec
    refine Quotient.sound' ⟨⟨transl (w' * w⁻¹), transl_mem_delta (h := w' * w⁻¹) ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hpw, mul_inv_cancel]
    · show transl _ (a1a1.vertex w j) = _
      rw [transl_vertex, inv_mul_cancel_right]
  have : Finite (Set.range parity) := (Set.toFinite _).to_subtype
  have : Finite (MulAction.orbitRel.Quotient a1a1.coordinateStabilizer a1a1.Vertex) :=
    Finite.of_surjective _ hsurj
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient a1a1.coordinateStabilizer a1a1.Vertex)
  exact Set.toFinite _

/-- The seed of type `A₂` without frozen vertices. -/
def typeA2 : Seed (Fin 2) where
  frozen := ∅
  ε := !![0, 1; -1, 0]
  ε_int a b _ := ⟨!![0, 1; -1, 0] a b, by fin_cases a <;> fin_cases b <;> simp⟩
  d := fun _ => 1
  d_pos _ := one_pos
  gcd_d _ := by decide
  skew a b := by fin_cases a <;> fin_cases b <;> norm_num

open ClusterAlgebra Feed

/-- `σ₁₂ μ₁` carries the feed `(p, q)` to the feed `(q, p)`: `i₋ ↦ i₊ ↦ i₋`, and `A₂` to itself. -/
theorem rankTwo_mutate_relabel (p q : ℕ+) :
    ((rankTwo p q).mutate 0).relabel (Equiv.swap 0 1) = rankTwo q p := by
  ext a b
  · fin_cases a <;> fin_cases b <;> simp [rankTwo, Feed.mutate, Feed.relabel]
  · fin_cases a <;> simp [rankTwo, Feed.mutate, Feed.relabel]

/-- The general rank-two tropical map: `(x, y) ↦ (y + q max(0, x), −x)`. -/
theorem tropicalRankTwoMap_apply (R : Type*) [Ring R] [LinearOrder R] (p q : ℕ+)
    (x : Fin 2 → R) :
    tropicalRankTwoMap R p q x = ![x 1 + ((q : ℤ) : R) * max 0 (x 0), -x 0] := by
  have hq : Int.sign ((q : ℕ) : ℤ) = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast q.pos)
  funext j
  fin_cases j <;>
    simp [tropicalRankTwoMap, rankTwoMutation, ClusterTransformation.tropicalXPullback,
      ClusterStep.tropicalXPullback, rankTwo, hq]

/-- FG's `A₂` formula: `μ^t(x, y) = (y + max(0, x), −x)`. -/
theorem tropicalA2Map_apply (R : Type*) [Ring R] [LinearOrder R] (x : Fin 2 → R) :
    tropicalA2Map R x = ![x 1 + max 0 (x 0), -x 0] := by
  simp [tropicalRankTwoMap_apply]

/-- Corollary 2.18: `μ^5 = Id` on the tropical plane. -/
theorem tropicalA2Map_period (x : Fin 2 → ℤ) : (tropicalA2Map ℤ)^[5] x = x := by
  show tropicalA2Map ℤ (tropicalA2Map ℤ (tropicalA2Map ℤ (tropicalA2Map ℤ (tropicalA2Map ℤ x))))
    = x
  simp only [tropicalA2Map_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  funext j
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    omega

/-- `μ^t` moves the boundary ray `k` to the ray `k + 1`. -/
theorem tropicalA2Map_rays (k : Fin 5) : tropicalA2Map ℤ (a2Rays k) = a2Rays (k + 1) := by
  fin_cases k <;> funext j <;> fin_cases j <;> simp [tropicalA2Map_apply, a2Rays]

/-- The sector `0` is the positive quadrant. -/
theorem a2_sector_zero : tropicalSector ℤ a2Rays 0 = {x | 0 ≤ x 0 ∧ 0 ≤ x 1} := by
  ext x
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp [a2Rays, ha, hb]
  · rintro ⟨h0, h1⟩
    refine ⟨x 1, x 0, h1, h0, ?_⟩
    funext j
    fin_cases j <;> simp [a2Rays]

/-- FG's `B₂, G₂` formulas: `μ^t_−(x, y) = (y + max(0, x), −x)`. -/
theorem tropicalMinusMap_apply (c : ℕ+) (x : Fin 2 → ℤ) :
    tropicalMinusMap ℤ c x = ![x 1 + max 0 (x 0), -x 0] := by
  simp [tropicalRankTwoMap_apply]

/-- FG's `B₂, G₂` formulas: `μ^t_+(x, y) = (y + c max(0, x), −x)`. -/
theorem tropicalPlusMap_apply (c : ℕ+) (x : Fin 2 → ℤ) :
    tropicalPlusMap ℤ c x = ![x 1 + (c : ℤ) * max 0 (x 0), -x 0] := by
  simp [tropicalRankTwoMap_apply]

/-- Corollary 2.21, `B₂`: `(μ_+ μ_−)^3 = Id`. -/
theorem b2_period (x : Fin 2 → ℤ) : (tropicalPlusMap ℤ 2 ∘ tropicalMinusMap ℤ 2)^[3] x = x := by
  show tropicalPlusMap ℤ 2 (tropicalMinusMap ℤ 2 (tropicalPlusMap ℤ 2 (tropicalMinusMap ℤ 2
    (tropicalPlusMap ℤ 2 (tropicalMinusMap ℤ 2 x))))) = x
  simp only [tropicalPlusMap_apply, tropicalMinusMap_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one,
    PNat.val_ofNat, Nat.cast_ofNat]
  funext j
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    omega

/-- Corollary 2.21, `G₂`: `(μ_+ μ_−)^4 = Id`. -/
theorem g2_period (x : Fin 2 → ℤ) : (tropicalPlusMap ℤ 3 ∘ tropicalMinusMap ℤ 3)^[4] x = x := by
  show tropicalPlusMap ℤ 3 (tropicalMinusMap ℤ 3 (tropicalPlusMap ℤ 3 (tropicalMinusMap ℤ 3
    (tropicalPlusMap ℤ 3 (tropicalMinusMap ℤ 3 (tropicalPlusMap ℤ 3 (tropicalMinusMap ℤ 3 x)))))))
    = x
  simp only [tropicalPlusMap_apply, tropicalMinusMap_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one,
    PNat.val_ofNat, Nat.cast_ofNat]
  funext j
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    omega

/-- Lemma 2.20, `B₂`: `μ^t_∓` moves the ray `k` of `P_∓` to the ray `k + 1` of `P_±`. -/
theorem b2_rays : (∀ k, tropicalMinusMap ℤ 2 (b2Rays.1 k) = b2Rays.2 (k + 1)) ∧
    ∀ k, tropicalPlusMap ℤ 2 (b2Rays.2 k) = b2Rays.1 (k + 1) := by
  constructor <;> intro k <;> fin_cases k <;> funext j <;> fin_cases j <;>
    simp [tropicalMinusMap_apply, tropicalPlusMap_apply, b2Rays]

/-- Lemma 2.20, `G₂`: `μ^t_∓` moves the ray `k` of `P_∓` to the ray `k + 1` of `P_±`. -/
theorem g2_rays : (∀ k, tropicalMinusMap ℤ 3 (g2Rays.1 k) = g2Rays.2 (k + 1)) ∧
    ∀ k, tropicalPlusMap ℤ 3 (g2Rays.2 k) = g2Rays.1 (k + 1) := by
  constructor <;> intro k <;> fin_cases k <;> funext j <;> fin_cases j <;>
    simp [tropicalMinusMap_apply, tropicalPlusMap_apply, g2Rays]

/-- The `A₁ × A₁` seed: `rankTwoOfNat 0 0` has `ε = 0` and `d = (1, 1)`. -/
theorem rankTwoOfNat_zero :
    (ClusterAlgebra.Feed.rankTwoOfNat 0 0 Iff.rfl).ε = 0 ∧
      (ClusterAlgebra.Feed.rankTwoOfNat 0 0 Iff.rfl).d = ![1, 1] := by
  constructor
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [ClusterAlgebra.Feed.rankTwoOfNat]
  · funext a
    fin_cases a <;> simp [ClusterAlgebra.Feed.rankTwoOfNat]

/-- No `rankTwo p q` has `ε = 0`: its entry `ε₀₁ = p` is positive. -/
theorem rankTwo_eps_ne_zero (p q : ℕ+) : (ClusterAlgebra.Feed.rankTwo p q).ε ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [ClusterAlgebra.Feed.rankTwo] at h01

/-- `rankTwo` is the case `p, q ≥ 1` of `rankTwoOfNat`. -/
theorem rankTwoOfNat_pnat (p q : ℕ+) :
    ClusterAlgebra.Feed.rankTwoOfNat p q
        ⟨fun h => absurd h p.ne_zero, fun h => absurd h q.ne_zero⟩ =
      ClusterAlgebra.Feed.rankTwo p q := by
  have hp : max ((p : ℕ) : ℤ) 1 = p := max_eq_left (by exact_mod_cast p.pos)
  have hq : max ((q : ℕ) : ℤ) 1 = q := max_eq_left (by exact_mod_cast q.pos)
  ext a b
  · fin_cases a <;> fin_cases b <;>
      simp [ClusterAlgebra.Feed.rankTwoOfNat, ClusterAlgebra.Feed.rankTwo]
  · fin_cases a <;> simp [ClusterAlgebra.Feed.rankTwoOfNat, ClusterAlgebra.Feed.rankTwo, hp, hq]

/-- The clause `p = 0 ↔ q = 0` is forced: no feed on `Fin 2` has `ε = [[0, 0], [−1, 0]]`. -/
theorem not_exists_feed_zero_one :
    ¬ ∃ F : ClusterAlgebra.Feed (Fin 2), F.ε = !![0, 0; -1, 0] := by
  rintro ⟨F, hF⟩
  have hs := F.skew 1 0
  have hd := F.d_pos 1
  simp [hF] at hs
  omega

/-- `σ₁₂ μ₁` carries `rankTwoOfNat p q` to `rankTwoOfNat q p`; `A₁ × A₁` to itself. -/
theorem rankTwoOfNat_mutate_relabel (p q : ℕ) (h : p = 0 ↔ q = 0) :
    ((ClusterAlgebra.Feed.rankTwoOfNat p q h).mutate 0).relabel (Equiv.swap 0 1) =
      ClusterAlgebra.Feed.rankTwoOfNat q p h.symm := by
  ext a b
  · fin_cases a <;> fin_cases b <;>
      simp [ClusterAlgebra.Feed.rankTwoOfNat, Feed.mutate, Feed.relabel]
  · fin_cases a <;> simp [ClusterAlgebra.Feed.rankTwoOfNat, Feed.mutate, Feed.relabel]

/-- The rank two tropical map out of `rankTwoOfNat p q`: `(x, y) ↦ (y + q max(0, x), −x)`. -/
theorem tropicalRankTwoOfNatMap_apply (R : Type*) [Ring R] [LinearOrder R] (p q : ℕ)
    (h : p = 0 ↔ q = 0) (x : Fin 2 → R) :
    ClusterAlgebra.Feed.tropicalRankTwoOfNatMap R p q h x =
      ![x 1 + ((q : ℤ) : R) * max 0 (x 0), -x 0] := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    funext j
    fin_cases j <;>
      simp [ClusterAlgebra.Feed.tropicalRankTwoOfNatMap,
        ClusterAlgebra.Feed.rankTwoOfNatMutation, ClusterTransformation.tropicalXPullback,
        ClusterStep.tropicalXPullback, ClusterAlgebra.Feed.rankTwoOfNat]
  · have hs : Int.sign ((q : ℕ) : ℤ) = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hq)
    funext j
    fin_cases j <;>
      simp [ClusterAlgebra.Feed.tropicalRankTwoOfNatMap,
        ClusterAlgebra.Feed.rankTwoOfNatMutation, ClusterTransformation.tropicalXPullback,
        ClusterStep.tropicalXPullback, ClusterAlgebra.Feed.rankTwoOfNat, hs]

/-- FG's `A₁ × A₁` formula: `μ^t(x, y) = (y, −x)`. -/
theorem tropicalA1A1Map_apply (R : Type*) [Ring R] [LinearOrder R] (x : Fin 2 → R) :
    ClusterAlgebra.Feed.tropicalRankTwoOfNatMap R 0 0 Iff.rfl x = ![x 1, -x 0] := by
  simp [tropicalRankTwoOfNatMap_apply]

/-- The closed row: the `A₁ × A₁` map sends `(1, 0)` to `(0, −1)` (every `rankTwo p q` map sends
it to `(q, −1)`, with first coordinate `q ≥ 1`). -/
theorem tropicalRankTwoOfNatMap_a1a1 :
    ClusterAlgebra.Feed.tropicalRankTwoOfNatMap ℤ 0 0 Iff.rfl ![1, 0] = ![0, -1] := by
  funext j
  fin_cases j <;>
    simp [ClusterAlgebra.Feed.tropicalRankTwoOfNatMap,
      ClusterAlgebra.Feed.rankTwoOfNatMutation, ClusterTransformation.tropicalXPullback,
      ClusterStep.tropicalXPullback, ClusterAlgebra.Feed.rankTwoOfNat]

/-- Lemma 2.19: `μ^4 = Id` on the `A₁ × A₁` tropical plane. -/
theorem tropicalA1A1Map_period (x : Fin 2 → ℤ) :
    (ClusterAlgebra.Feed.tropicalRankTwoOfNatMap ℤ 0 0 Iff.rfl)^[4] x = x := by
  show ClusterAlgebra.Feed.tropicalRankTwoOfNatMap ℤ 0 0 Iff.rfl
    (ClusterAlgebra.Feed.tropicalRankTwoOfNatMap ℤ 0 0 Iff.rfl
      (ClusterAlgebra.Feed.tropicalRankTwoOfNatMap ℤ 0 0 Iff.rfl
        (ClusterAlgebra.Feed.tropicalRankTwoOfNatMap ℤ 0 0 Iff.rfl x))) = x
  simp only [tropicalA1A1Map_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_neg]
  funext j
  fin_cases j <;> rfl

/-- Off the finite type regime: at `(2, 2)` (`p q = 4`) the map sends `(1, 0)` to `(2, −1)`. -/
theorem tropicalRankTwoOfNatMap_two_two :
    ClusterAlgebra.Feed.tropicalRankTwoOfNatMap ℤ 2 2 Iff.rfl ![1, 0] = ![2, -1] := by
  rw [tropicalRankTwoOfNatMap_apply]
  funext j
  fin_cases j <;> rfl

end ClusterEnsemble.FiniteTypeSanity

namespace ClusterEnsemble.FiniteTypeSanity

section RankOne

open Seed NormalitySanity

/-- The seed `A₁` has two clusters. -/
theorem a1_simplex_cases (w : a1.Simplex) : w = 1 ∨ w = g1 := by
  refine a1.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_left
    (p := fun w => w = 1 ∨ w = g1) w (.inl rfl) fun w i h => ?_
  obtain rfl : i = a1k := Subtype.ext (Subsingleton.elim _ _)
  rw [CoxeterMatrix.toCoxeterSystem_simple]
  rcases h with rfl | rfl
  · exact .inr (mul_one _)
  · exact .inl g1_mul_self

/-- The cluster complex of `A₁` is finite. -/
theorem a1_isFiniteType : a1.IsFiniteType := by
  have : Finite a1.Simplex := Set.finite_univ_iff.1
    ((Set.toFinite {1, g1}).subset fun w _ => a1_simplex_cases w)
  have : ∀ j, Finite (a1.Simplex ⧸ a1.vertexStabilizer j) := fun _ =>
    Finite.of_surjective _ QuotientGroup.mk_surjective
  have : Finite (MulAction.orbitRel.Quotient a1.coordinateStabilizer a1.Vertex) :=
    Finite.of_surjective (Quotient.mk'' : a1.Vertex → _) Quotient.mk''_surjective
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient a1.coordinateStabilizer a1.Vertex)
  exact Set.toFinite _

/-- The class in `C` of the variable of a cluster of `A₁`. -/
abbrev a1Class (w : a1.Simplex) : MulAction.orbitRel.Quotient a1.coordinateStabilizer a1.Vertex :=
  Quotient.mk'' (a1.vertex w 0)

/-- The variables of the two clusters of `A₁` have different classes in `C`. -/
theorem a1Class_injective : Function.Injective a1Class := by
  have key : a1Class g1 ≠ a1Class 1 := fun h => by
    obtain ⟨σ, hσ⟩ := Quotient.exact' h
    have h1 := ((a1.mem_coordinateStabilizerA_iff σ).1 (Subgroup.mem_inf.1 σ.2).1).2 (a1.vertex 1 0)
    rw [show (σ : Equiv.Perm a1.Vertex) (a1.vertex 1 0) = a1.vertex g1 0 from hσ, a1_genericA_g1,
      a1.genericAAssignment_spec.1.2 0] at h1
    exact two_div_var_ne_var h1
  intro w w' h
  rcases a1_simplex_cases w with rfl | rfl <;> rcases a1_simplex_cases w' with rfl | rfl
  · rfl
  · exact absurd h.symm key
  · exact absurd h key
  · rfl

/-- The exchange of the two clusters of `A₁`, as an element of the cluster modular group. -/
abbrev a1Swap : a1.ModularQuotient a1.coordinateStabilizer := QuotientGroup.mk d1

end RankOne

end ClusterEnsemble.FiniteTypeSanity
