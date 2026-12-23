import Canon.LinearAlgebra.TateVectorSpace.LieAlgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.Matrix

open Topology Filter TensorProduct LaurentSeries WithZero

noncomputable section

namespace RT.Witnesses.LinearAlgebra.TateVectorSpace.LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 2000] HahnSeries.instAlgebra

section Loop

variable (k : Type*) [Field k]

/-- The lattice `tᴰ k[[t]] ⊆ k((t))` of Laurent series with no coefficient below degree `D`. -/
def laurentLattice (D : ℤ) : Submodule k k⸨X⸩ where
  carrier := {f | ∀ n < D, f.coeff n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg n hn => by simp [hf n hn, hg n hn]
  smul_mem' := fun c f hf n hn => by simp [hf n hn]

theorem mem_laurentLattice_iff {D : ℤ} {f : k⸨X⸩} :
    f ∈ laurentLattice k D ↔ Valued.v f ≤ WithZero.exp (-D) :=
  (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).symm

/-- The lattices `tᴰ k[[t]]` form a basis of neighbourhoods of `0` in `k((t))`. -/
theorem hasBasis_laurentLattice :
    (𝓝 (0 : k⸨X⸩)).HasBasis (fun _ : ℤ => True) (fun D => (laurentLattice k D : Set k⸨X⸩)) := by
  refine (Valued.hasBasis_nhds_zero k⸨X⸩ ℤᵐ⁰).to_hasBasis (fun γ _ => ?_) (fun D _ => ?_)
  · have hγ : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
      (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_injective).2 γ.ne_zero
    refine ⟨-WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) + 1, trivial,
      fun f hf => ?_⟩
    rw [SetLike.mem_coe, mem_laurentLattice_iff] at hf
    show Valued.v.restrict f < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding, ← WithZero.exp_log hγ]
    refine hf.trans_lt (WithZero.exp_lt_exp.2 ?_)
    omega
  · let y : k⸨X⸩ := HahnSeries.single D 1
    have hy : Valued.v y = WithZero.exp (-D) := LaurentSeries.valuation_single_zpow k D
    have hy0 : Valued.v.restrict y ≠ 0 := by
      rw [← map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_injective,
        Valuation.embedding_restrict, hy]
      exact WithZero.exp_ne_zero
    refine ⟨Units.mk0 _ hy0, trivial, fun f (hf : Valued.v.restrict f < Valued.v.restrict y) => ?_⟩
    rw [Valuation.restrict_lt_iff, hy] at hf
    exact (mem_laurentLattice_iff k).2 hf.le

open Classical in
/-- `tᴰ k[[t]] ⊆ tᴱ k[[t]] + span {tⁿ | D ≤ n < E}`: the lattices are commensurable. -/
theorem laurentLattice_le_sup_span (D E : ℤ) :
    laurentLattice k D ≤ laurentLattice k E ⊔ Submodule.span k
      ((Finset.Ico D E).image fun n => (HahnSeries.single n 1 : k⸨X⸩) : Set k⸨X⸩) := by
  intro f hf
  let g : k⸨X⸩ := ∑ n ∈ Finset.Ico D E, f.coeff n • HahnSeries.single n 1
  have hg : g ∈ Submodule.span k
      ((Finset.Ico D E).image fun n => (HahnSeries.single n 1 : k⸨X⸩) : Set k⸨X⸩) :=
    Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _
      (Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨n, hn, rfl⟩))
  have hgc : ∀ m, g.coeff m = if m ∈ Finset.Ico D E then f.coeff m else 0 := by
    intro m
    simp only [g, HahnSeries.coeff_sum, HahnSeries.coeff_smul, HahnSeries.coeff_single,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hm
    · rw [Finset.sum_ite_eq]; simp [hm]
    · rw [Finset.sum_ite_eq]; simp [hm]
  refine Submodule.mem_sup.2 ⟨f - g, fun n hn => ?_, g, hg, sub_add_cancel f g⟩
  rw [HahnSeries.coeff_sub, hgc]
  split_ifs with hm
  · exact sub_self _
  · rw [Finset.mem_Ico] at hm
    rw [hf n (by omega), sub_zero]

/-- The lattice `𝔤𝔩₂ ⊗ tᴰ k[[t]] ⊆ 𝔤𝔩₂((t))`: every entry lies in `tᴰ k[[t]]`. -/
def loopLattice (D : ℤ) : Submodule k (Matrix (Fin 2) (Fin 2) k⸨X⸩) where
  carrier := {M | ∀ i j, M i j ∈ laurentLattice k D}
  zero_mem' := fun _ _ => zero_mem _
  add_mem' := fun hM hN i j => add_mem (hM i j) (hN i j)
  smul_mem' := fun c _ hM i j => Submodule.smul_mem _ c (hM i j)

/-- The lattices `𝔤𝔩₂ ⊗ tᴰ k[[t]]` form a basis of neighbourhoods of `0` in `𝔤𝔩₂((t))`. -/
theorem hasBasis_loopLattice :
    (𝓝 (0 : Matrix (Fin 2) (Fin 2) k⸨X⸩)).HasBasis (fun _ : ℤ => True)
      (fun D => (loopLattice k D : Set (Matrix (Fin 2) (Fin 2) k⸨X⸩))) := by
  have h := ((hasBasis_laurentLattice k).pi_self (ι := Fin 2)).pi_self (ι := Fin 2)
  have e : 𝓝 (0 : Matrix (Fin 2) (Fin 2) k⸨X⸩) =
      Filter.pi fun _ : Fin 2 => Filter.pi fun _ : Fin 2 => 𝓝 (0 : k⸨X⸩) := by
    show 𝓝 (0 : Fin 2 → Fin 2 → k⸨X⸩) = _
    rw [nhds_pi]
    congr 1
    funext i
    exact nhds_pi
  rw [e]
  refine h.to_hasBasis (fun ⟨I, J, D⟩ _ => ⟨D, trivial, fun M hM i _ j _ => hM i j⟩)
    (fun D _ => ⟨⟨Set.univ, Set.univ, D⟩, ⟨Set.finite_univ, Set.finite_univ, trivial⟩,
      fun M hM i j => hM i (Set.mem_univ i) j (Set.mem_univ j)⟩)

open Classical in
/-- The lattices `𝔤𝔩₂ ⊗ tᴰ k[[t]]` are pairwise commensurable. -/
theorem loopLattice_le_sup_span (D E : ℤ) :
    loopLattice k D ≤ loopLattice k E ⊔ Submodule.span k
      ((((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.Ico D E).image fun p : (Fin 2 × Fin 2) × ℤ =>
        (Matrix.single p.1.1 p.1.2 (HahnSeries.single p.2 1 : k⸨X⸩))) :
        Set (Matrix (Fin 2) (Fin 2) k⸨X⸩)) := by
  intro M hM
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  let φ : k⸨X⸩ →ₗ[k] Matrix (Fin 2) (Fin 2) k⸨X⸩ := Matrix.singleLinearMap k i j
  have h1 := Submodule.mem_map_of_mem (f := φ) (laurentLattice_le_sup_span k D E (hM i j))
  rw [Submodule.map_sup, Submodule.map_span] at h1
  refine (sup_le_sup (fun N hN => ?_) (Submodule.span_mono ?_) :
    _ ≤ loopLattice k E ⊔ Submodule.span k _) h1
  · obtain ⟨f, hf, rfl⟩ := hN
    intro a b
    simp only [φ, Matrix.singleLinearMap_apply, Matrix.single_apply]
    split_ifs
    · exact hf
    · exact zero_mem _
  · rintro _ ⟨f, hf, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hf ⊢
    obtain ⟨n, hn, rfl⟩ := hf
    exact ⟨((i, j), n), Finset.mem_product.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hn⟩, rfl⟩

instance isLinearTopology_loop : IsLinearTopology k (Matrix (Fin 2) (Fin 2) k⸨X⸩) :=
  IsLinearTopology.mk_of_hasBasis k (hasBasis_loopLattice k)

/-- The loop space `𝔤𝔩₂((t)) = Mat₂(k((t)))` with the `t`-adic topology is a Tate space. -/
instance isTateVectorSpace_loop : IsTateVectorSpace k (Matrix (Fin 2) (Fin 2) k⸨X⸩) where
  exists_hasBasis_commensurable := ⟨Set.range (loopLattice k), by
    refine ⟨(hasBasis_loopLattice k).to_hasBasis (fun D _ => ⟨_, ⟨D, rfl⟩, subset_rfl⟩) ?_, ?_⟩
    · rintro _ ⟨D, rfl⟩
      exact ⟨D, trivial, subset_rfl⟩
    · rintro _ ⟨D, rfl⟩ _ ⟨E, rfl⟩
      exact ⟨_, loopLattice_le_sup_span k D E⟩⟩

/-- The loop algebra `𝔤𝔩₂((t)) = Mat₂(k((t)))`, `t`-adic topology and commutator bracket. -/
instance isTateLieAlgebra_loop : IsTateLieAlgebra k (Matrix (Fin 2) (Fin 2) k⸨X⸩) where
  toIsTateVectorSpace := isTateVectorSpace_loop k
  continuous_bracket := by
    simp only [Ring.lie_def]
    fun_prop

/-- The standard example: the loop algebra `𝔤𝔩₂((t)) = Mat₂(ℚ((t)))` over `ℚ`, with the
`t`-adic topology, is a Tate Lie algebra (non-abelian, neither discrete nor linearly compact). -/
theorem isTateLieAlgebra_gl2_laurentSeries_rat :
    IsTateLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ⸨X⸩) :=
  isTateLieAlgebra_loop ℚ

/-- Non-degeneracy: `𝔤𝔩₂((t))` is not discrete. -/
theorem not_isOpen_singleton_zero_loop :
    ¬ IsOpen ({0} : Set (Matrix (Fin 2) (Fin 2) k⸨X⸩)) := by
  intro h
  obtain ⟨D, -, hD⟩ := (hasBasis_loopLattice k).mem_iff.1 (h.mem_nhds rfl)
  have hmem : (Matrix.single 0 0 (HahnSeries.single D 1) : Matrix (Fin 2) (Fin 2) k⸨X⸩) ∈
      loopLattice k D := fun i j n hn => by
    simp only [Matrix.single_apply]
    split_ifs
    · simp [hn.ne]
    · rfl
  have := congrFun (congrFun (hD hmem) 0) 0
  simp at this

/-- Non-degeneracy: `𝔤𝔩₂((t))` is not abelian. -/
theorem lie_ne_zero_loop :
    ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) k⸨X⸩),
      (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) k⸨X⸩)⁆ ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  rw [Ring.lie_def, Matrix.single_mul_single_same] at this
  simp at this

end Loop

section Enveloping

variable {k : Type*} [Field k] {g : Type*} [LieRing g] [LieAlgebra k g] [TopologicalSpace g]

local notation "𝒰" => UniversalEnvelopingAlgebra k g

/-- The left ideal `U·ι(a)` of `U𝔤` generated by `a ⊆ 𝔤`. -/
abbrev envIdeal (a : Set g) : Submodule 𝒰 𝒰 :=
  Submodule.span 𝒰 (UniversalEnvelopingAlgebra.ι k '' a)

omit [TopologicalSpace g] in
/-- To check `U·ι(a)·b ⊆ M` for a left ideal `M` it suffices to check `ι(x)·b ∈ M`, `x ∈ a`. -/
theorem mul_mem_of_forall_ι {a : Set g} {b : 𝒰} {M : Submodule 𝒰 𝒰}
    (h : ∀ x ∈ a, UniversalEnvelopingAlgebra.ι k x * b ∈ M) :
    ∀ j ∈ envIdeal (k := k) a, j * b ∈ M := by
  intro j hj
  induction hj using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact h x hx
  | zero => rw [zero_mul]; exact M.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact M.add_mem h₁ h₂
  | smul c _ _ h₁ => rw [smul_eq_mul, mul_assoc]; exact M.smul_mem c h₁

/-- For a topological Lie algebra whose open Lie subalgebras form a basis of neighbourhoods of
`0` and whose maps `ad y` are continuous, `U𝔤` is right continuous along `ι : 𝔤 → U𝔤`
(Beilinson–Drinfeld §1.2.6). -/
theorem isRightContinuousAlong_universalEnveloping
    (hsub : ∀ s ∈ 𝓝 (0 : g), ∃ a : LieSubalgebra k g, IsOpen (a : Set g) ∧ (a : Set g) ⊆ s)
    (hcont : ∀ y : g, Continuous fun x : g => ⁅x, y⁆) :
    LieAlgebra.IsRightContinuousAlong k g
      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ 𝒰).toLinearMap := by
  let Q : 𝒰 → Prop := fun b => ∀ c : {a : LieSubalgebra k g // IsOpen (a : Set g)},
    ∃ a' : {a : LieSubalgebra k g // IsOpen (a : Set g)},
      ∀ j ∈ envIdeal (k := k) (a'.1 : Set g), j * b ∈ envIdeal (k := k) (c.1 : Set g)
  suffices hQ : ∀ b, Q b from ⟨fun b c => hQ b c⟩
  intro b
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom k g t = b := Quotient.exists_rep b
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    refine fun c => ⟨c, fun j hj => ?_⟩
    rw [AlgHom.commutes, ← Algebra.commutes]
    exact Submodule.smul_mem _ _ hj
  | ι y =>
    intro c
    have hV : (c.1 : Set g) ∩ (fun x : g => ⁅x, y⁆) ⁻¹' (c.1 : Set g) ∈ 𝓝 (0 : g) :=
      (c.2.inter (c.2.preimage (hcont y))).mem_nhds
        ⟨c.1.zero_mem, by simp only [Set.mem_preimage, zero_lie]; exact c.1.zero_mem⟩
    obtain ⟨a, ha, haV⟩ := hsub _ hV
    refine ⟨⟨a, ha⟩, mul_mem_of_forall_ι fun x hx => ?_⟩
    have hxy : UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y =
        UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x +
          UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ := by
      rw [LieHom.map_lie, Ring.lie_def]; abel
    change UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y ∈ _
    rw [hxy]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, (haV hx).1, rfl⟩))
      (Submodule.subset_span ⟨_, (haV hx).2, rfl⟩)
  | mul t₁ t₂ h₁ h₂ =>
    intro c
    obtain ⟨a₂, ha₂⟩ := h₂ c
    obtain ⟨a₁, ha₁⟩ := h₁ a₂
    refine ⟨a₁, fun j hj => ?_⟩
    rw [map_mul, ← mul_assoc]
    exact ha₂ _ (ha₁ j hj)
  | add t₁ t₂ h₁ h₂ =>
    intro c
    obtain ⟨a₁, ha₁⟩ := h₁ c
    obtain ⟨a₂, ha₂⟩ := h₂ c
    refine ⟨⟨a₁.1 ⊓ a₂.1, by rw [LieSubalgebra.coe_inf]; exact a₁.2.inter a₂.2⟩, fun j hj => ?_⟩
    rw [map_add, mul_add]
    exact add_mem (ha₁ j (Submodule.span_mono (Set.image_mono inf_le_left) hj))
      (ha₂ j (Submodule.span_mono (Set.image_mono inf_le_right) hj))

end Enveloping

section LoopEnveloping

variable (k : Type*) [Field k]

theorem laurentLattice_antitone {D E : ℤ} (h : D ≤ E) : laurentLattice k E ≤ laurentLattice k D :=
  fun _ hf n hn => hf n (lt_of_lt_of_le hn h)

theorem mul_mem_laurentLattice {D E : ℤ} {f f' : k⸨X⸩} (hf : f ∈ laurentLattice k D)
    (hf' : f' ∈ laurentLattice k E) : f * f' ∈ laurentLattice k (D + E) := by
  rw [mem_laurentLattice_iff] at hf hf' ⊢
  rw [map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' hf hf'

/-- The congruence subalgebra `𝔤𝔩₂ ⊗ tᴺ k[[t]] ⊆ 𝔤𝔩₂((t))`, `N ≥ 0`. -/
def loopLieLattice (N : ℕ) : LieSubalgebra k (Matrix (Fin 2) (Fin 2) k⸨X⸩) where
  toSubmodule := loopLattice k N
  lie_mem' {M M'} hM hM' i j := by
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hN : (N : ℤ) ≤ N + N := by omega
    exact sub_mem (sum_mem fun l _ => laurentLattice_antitone k hN
        (mul_mem_laurentLattice k (hM _ _) (hM' _ _)))
      (sum_mem fun l _ => laurentLattice_antitone k hN
        (mul_mem_laurentLattice k (hM' _ _) (hM _ _)))

theorem isOpen_loopLieLattice (N : ℕ) :
    IsOpen (loopLieLattice k N : Set (Matrix (Fin 2) (Fin 2) k⸨X⸩)) :=
  (loopLattice k N).toAddSubgroup.isOpen_of_mem_nhds
    ((hasBasis_loopLattice k).mem_of_mem trivial)

/-- The enveloping algebra `U(𝔤𝔩₂((t)))` is right continuous along `ι`. -/
theorem isRightContinuousAlong_loop :
    LieAlgebra.IsRightContinuousAlong k (Matrix (Fin 2) (Fin 2) k⸨X⸩)
      (UniversalEnvelopingAlgebra.ι k :
        Matrix (Fin 2) (Fin 2) k⸨X⸩ →ₗ⁅k⁆ UniversalEnvelopingAlgebra k _).toLinearMap := by
  refine isRightContinuousAlong_universalEnveloping (fun s hs => ?_) (fun y => ?_)
  · obtain ⟨D, -, hD⟩ := (hasBasis_loopLattice k).mem_iff.1 hs
    refine ⟨loopLieLattice k D.toNat, isOpen_loopLieLattice k _, fun M hM => hD ?_⟩
    exact fun i j => laurentLattice_antitone k (Int.self_le_toNat D) (hM i j)
  · simp only [Ring.lie_def]
    fun_prop

/-- The standard example (Beilinson–Drinfeld §1.2.6, `B = U𝔤`): the enveloping algebra
`U(𝔤𝔩₂((t)))` of the loop algebra `𝔤𝔩₂((t)) = Mat₂(ℚ((t)))` with the `t`-adic topology is right
continuous along `ι : 𝔤𝔩₂((t)) → U(𝔤𝔩₂((t)))`, so `Ū(𝔤𝔩₂((t)))` is an algebra. -/
theorem isRightContinuousAlong_gl2Loop_rat :
    LieAlgebra.IsRightContinuousAlong ℚ (Matrix (Fin 2) (Fin 2) ℚ⸨X⸩)
      (UniversalEnvelopingAlgebra.ι ℚ :
        Matrix (Fin 2) (Fin 2) ℚ⸨X⸩ →ₗ⁅ℚ⁆ UniversalEnvelopingAlgebra ℚ _).toLinearMap :=
  isRightContinuousAlong_loop ℚ

end LoopEnveloping

section HarishChandra

open LaurentPolynomial WithConv

/-- The weights `w = (1, 0)` of the torus `diag(t, 1) ⊆ GL₂`. -/
def torusWeight : Fin 2 → ℤ := ![1, 0]

/-- The coaction of `𝔾ₘ = Spec ℚ[t, t⁻¹]` on `𝔤𝔩₂` by conjugation with `diag(t, 1)`:
`M ↦ ∑ Mᵢⱼ E_ij ⊗ t^(wᵢ - wⱼ)`. -/
def torusCoact : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] ℚ[T;T⁻¹] where
  toFun M := ∑ i, ∑ j, Matrix.single i j (M i j) ⊗ₜ T (torusWeight i - torusWeight j)
  map_add' M N := by
    simp only [Matrix.add_apply, Matrix.single_add, add_tmul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum, ← Matrix.smul_single,
      smul_tmul']

theorem torusCoact_single (i j : Fin 2) (c : ℚ) :
    torusCoact (Matrix.single i j c) =
      Matrix.single i j c ⊗ₜ T (torusWeight i - torusWeight j) := by
  fin_cases i <;> fin_cases j <;>
    simp [torusCoact, Fin.sum_univ_two]

theorem torusCoact_mul_single (i j k l : Fin 2) (a b : ℚ) :
    torusCoact (Matrix.single i j a * Matrix.single k l b) =
      (Matrix.single i j a * Matrix.single k l b) ⊗ₜ
        (T (torusWeight i - torusWeight j) * T (torusWeight k - torusWeight l)) := by
  by_cases h : j = k
  · subst h
    rw [Matrix.single_mul_single_same, torusCoact_single, ← T_add]
    congr 2
    ring
  · rw [Matrix.single_mul_single_of_ne (h := h), map_zero, zero_tmul]

theorem torusCoact_lie_single (i j k l : Fin 2) (a b : ℚ) :
    torusCoact ⁅Matrix.single i j a, Matrix.single k l b⁆ =
      ⁅Matrix.single i j a, Matrix.single k l b⁆ ⊗ₜ
        (T (torusWeight i - torusWeight j) * T (torusWeight k - torusWeight l)) := by
  rw [Ring.lie_def, map_sub, torusCoact_mul_single, torusCoact_mul_single,
    mul_comm (T (torusWeight k - torusWeight l)), ← sub_tmul]

/-- The adjoint coaction of `𝔾ₘ` on `𝔤𝔩₂` through the torus `diag(t, 1)`. -/
def torusComodule : RightComodule ℚ ℚ[T;T⁻¹] (Matrix (Fin 2) (Fin 2) ℚ) where
  coact := torusCoact
  coassoc := LinearMap.ext fun x => by
    rw [Matrix.matrix_eq_sum_single x]
    simp only [LinearMap.comp_apply, map_sum, torusCoact_single, LinearMap.rTensor_tmul,
      comul_T, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
  coact_counit := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, torusCoact, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
      LinearMap.lTensor_tmul, counit_T, LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul,
      LinearMap.id_apply]
    exact (Matrix.matrix_eq_sum_single x).symm

theorem derivation_one (δ : HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹]) :
    (δ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) 1 = 0 := by
  have h1 := δ.2 1 1
  simp only [mul_one, Bialgebra.counit_one, one_mul] at h1
  linear_combination -h1

theorem derivation_T_neg_one (δ : HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹]) :
    (δ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T (-1)) = -(δ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) := by
  have h1 := δ.2 (T 1) (T (-1))
  rw [← T_add, show (1 : ℤ) + -1 = 0 by norm_num, T_zero, derivation_one, counit_T,
    counit_T, one_mul, mul_one] at h1
  linear_combination -h1

theorem lie_apply_T_one (ξ η : HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹]) :
    ((⁅ξ, η⁆ : HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) = 0 := by
  have h := congrArg (fun f : WithConv (ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) => f (T 1))
    (HopfAlgebra.epsDerivations.toConv_lie ξ η)
  simp only [Ring.lie_def] at h
  rw [show ((⁅ξ, η⁆ : HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) =
    toConv ((⁅ξ, η⁆ : HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) from rfl,
    h]
  simp [mul_comm]

/-- The map `ι : Lie 𝔾ₘ → 𝔤𝔩₂`, `δ ↦ δ(t) E₀₀`, the differential of `t ↦ diag(t, 1)`. -/
def torusLie : HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹] →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ :=
  { LinearMap.smulRight
      ((LinearMap.applyₗ (T 1 : ℚ[T;T⁻¹])).comp (HopfAlgebra.epsDerivations ℚ _).subtype)
      (Matrix.single 0 0 1) with
    map_lie' := fun {ξ η} => by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.smulRight_apply,
        LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.applyₗ_apply_apply,
        lie_apply_T_one, zero_smul, smul_lie, lie_smul, lie_self, smul_zero] }

theorem torusLie_apply (δ : HopfAlgebra.epsDerivations ℚ ℚ[T;T⁻¹]) :
    torusLie δ = (δ : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ) (T 1) • Matrix.single 0 0 1 := rfl

/-- The standard example: the Harish-Chandra pair `(𝔤𝔩₂, 𝔾ₘ)`, `𝔾ₘ = Spec ℚ[t, t⁻¹]` acting on
`𝔤𝔩₂(ℚ)` through the torus `diag(t, 1) ⊆ GL₂` (`E₀₁ ↦ E₀₁ ⊗ t`, `E₁₀ ↦ E₁₀ ⊗ t⁻¹`), with
`ι(δ) = δ(t) E₀₀`. -/
def gl2TorusHarishChandraPair :
    LieAlgebra.AlgebraicHarishChandraPair ℚ ℚ[T;T⁻¹] (Matrix (Fin 2) (Fin 2) ℚ) where
  ad := torusComodule
  ad_bracket := TensorProduct.ext' fun x y => by
    rw [Matrix.matrix_eq_sum_single x, Matrix.matrix_eq_sum_single y]
    simp only [LinearMap.comp_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
      LieModuleHom.coe_toLinearMap, LieModule.toModuleHom_apply, torusComodule,
      torusCoact_lie_single,
      TensorProduct.map_tmul, torusCoact_single, LinearEquiv.coe_coe,
      TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mul'_apply]
  ι := torusLie
  bracket_ι δ x := by
    rw [Matrix.matrix_eq_sum_single x]
    simp only [map_sum, lie_sum, torusComodule, torusCoact_single, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, torusLie_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    fin_cases i <;> fin_cases j <;>
      simp [torusWeight, derivation_one, derivation_T_neg_one, Ring.lie_def,
        Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.smul_single,
        mul_comm]

/-- Non-degeneracy: the coaction is not trivial, `E₀₁ ↦ E₀₁ ⊗ t`. -/
theorem gl2TorusHarishChandraPair_coact_single :
    gl2TorusHarishChandraPair.ad.coact (Matrix.single 0 1 1) = Matrix.single 0 1 1 ⊗ₜ T 1 := by
  simp [gl2TorusHarishChandraPair, torusComodule, torusCoact_single, torusWeight]

end HarishChandra

end RT.Witnesses.LinearAlgebra.TateVectorSpace.LieAlgebra
