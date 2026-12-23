import Canon.LinearAlgebra.TateVectorSpace.Basic
import Mathlib.RingTheory.LaurentSeries

universe u

open Topology Filter WithZero LaurentSeries

namespace RT.Witnesses.LinearAlgebra.TateVectorSpace.Basic

variable (k : Type u) [Field k]

/-- The lattice `X^D k[[X]]` of Laurent series with no coefficient below degree `D`. -/
def laurentLattice (D : ℤ) : Submodule k k⸨X⸩ where
  carrier := {f | ∀ n < D, f.coeff n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg n hn => by simp [hf n hn, hg n hn]
  smul_mem' := fun c f hf n hn => by simp [hf n hn]

theorem mem_laurentLattice_iff {D : ℤ} {f : k⸨X⸩} :
    f ∈ laurentLattice k D ↔ Valued.v f ≤ exp (-D) :=
  (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).symm

/-- The lattices `X^D k[[X]]` form a basis of neighbourhoods of `0` in `k((X))`. -/
theorem hasBasis_laurentLattice :
    (𝓝 (0 : k⸨X⸩)).HasBasis (fun _ : ℤ => True) (fun D => (laurentLattice k D : Set k⸨X⸩)) := by
  refine (Valued.hasBasis_nhds_zero k⸨X⸩ ℤᵐ⁰).to_hasBasis (fun γ _ => ?_) (fun D _ => ?_)
  · have hγ : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
      (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_injective).2 γ.ne_zero
    refine ⟨-log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) + 1, trivial, fun f hf => ?_⟩
    rw [SetLike.mem_coe, mem_laurentLattice_iff] at hf
    show Valued.v.restrict f < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding, ← exp_log hγ]
    refine hf.trans_lt (exp_lt_exp.2 ?_)
    omega
  · let y : k⸨X⸩ := HahnSeries.single D 1
    have hy : Valued.v y = exp (-D) := LaurentSeries.valuation_single_zpow k D
    have hy0 : Valued.v.restrict y ≠ 0 := by
      rw [← map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_injective,
        Valuation.embedding_restrict, hy]
      exact exp_ne_zero
    refine ⟨Units.mk0 _ hy0, trivial, fun f (hf : Valued.v.restrict f < Valued.v.restrict y) => ?_⟩
    rw [Valuation.restrict_lt_iff, hy] at hf
    exact (mem_laurentLattice_iff k).2 hf.le

open Classical in
/-- `X^D k[[X]] ⊆ X^E k[[X]] + span {X^n | D ≤ n < E}`: the lattices are commensurable. -/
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

instance isLinearTopology_laurentSeries : IsLinearTopology k k⸨X⸩ :=
  IsLinearTopology.mk_of_hasBasis k (hasBasis_laurentLattice k)

/-- Laurent series `k((X))` with the `X`-adic topology: the coordinate Tate space `k((ℤ, 𝒜))`
for `𝒜` the commensurability class of `ℕ ⊆ ℤ`; neither discrete nor linearly compact. -/
instance isTateVectorSpace_laurentSeries : IsTateVectorSpace k k⸨X⸩ where
  exists_hasBasis_commensurable := ⟨Set.range (laurentLattice k), by
    refine ⟨(hasBasis_laurentLattice k).to_hasBasis (fun D _ => ⟨_, ⟨D, rfl⟩, subset_rfl⟩) ?_,
      ?_⟩
    · rintro _ ⟨D, rfl⟩
      exact ⟨D, trivial, subset_rfl⟩
    · rintro _ ⟨D, rfl⟩ _ ⟨E, rfl⟩
      exact ⟨_, laurentLattice_le_sup_span k D E⟩⟩

/-- Laurent series `ℚ((X))` over the rationals, with the `X`-adic topology, form a Tate space.
Its lattice `k[[X]]` is open but the space is not discrete: see
`not_isOpen_singleton_zero_laurentSeries`. -/
theorem isTateVectorSpace_laurentSeries_rat : IsTateVectorSpace ℚ ℚ⸨X⸩ :=
  isTateVectorSpace_laurentSeries ℚ

/-- Non-degeneracy: `k((X))` is not discrete — `{0}` contains no lattice `X^D k[[X]]`. -/
theorem not_isOpen_singleton_zero_laurentSeries : ¬ IsOpen ({0} : Set k⸨X⸩) := by
  intro h
  obtain ⟨D, -, hD⟩ := (hasBasis_laurentLattice k).mem_iff.1 (h.mem_nhds rfl)
  have hmem : (HahnSeries.single D 1 : k⸨X⸩) ∈ laurentLattice k D := fun n hn => by
    simp [hn.ne]
  have := hD hmem
  simp only [Set.mem_singleton_iff, HahnSeries.single_eq_zero_iff] at this
  exact one_ne_zero this

end RT.Witnesses.LinearAlgebra.TateVectorSpace.Basic
