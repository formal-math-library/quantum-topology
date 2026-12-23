/-
The modes of the ghosts of central charge `-2` at finitely many points, and their
energy-momentum operators.
-/
import Canon.Algebra.Vertex.FreeField.FockSpace
import Canon.Lemmas.ConformalBlock.Sugawara.VectorFields
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold

/-!
# The ghosts of central charge `-2`

The ghosts are a fermion field `b(ξ) dξ = ∑ bₙ ξ ^ (-n - 1) dξ` of weight one and a fermion field
`c(ξ) = ∑ cₙ ξ ^ (-n)` of weight zero, with `bₘ cₙ + cₙ bₘ = δ` for `m + n = 0`.  For points with
labels in `ι` and a coordinate `ξ` at each, the Fock space of all their modes is that of
`FreeFermion`, where `psiStar` gives the modes `bₙ` and `psi` the modes `cₙ`.  A tuple `f` of
Laurent series, as the expansions of a function, acts by the sum of the residues of `f b`, a tuple
`w`, as the expansions of a one-form, by that of the residues of `w c`, and a tuple `ℓ`, as the
expansions of a vector field, by that of the residues of `ℓ T` for the energy-momentum field
`T = -:b ∂c:`.

## Main definitions

* `FurtherNotions.Ghost.Fock`: the Fock space.
* `FurtherNotions.Ghost.functionMode`, `FurtherNotions.Ghost.formMode`: the actions of functions and forms.
* `FurtherNotions.Ghost.virasoro`: the operators `Lₙ = ∑ k :bₙ₋ₖ cₖ:`.
* `FurtherNotions.Ghost.energyMomentum`: the action of vector fields.
-/

noncomputable section

open FreeFermion

namespace FurtherNotions.Ghost

/-- The Fock space of the ghosts at points with labels in `ι`. -/
def Fock (ι : Type*) : Type _ :=
  FockSpace ℂ ι

variable {ι : Type*}

instance : AddCommGroup (Fock ι) :=
  inferInstanceAs (AddCommGroup (FockSpace ℂ ι))

instance : Module ℂ (Fock ι) :=
  inferInstanceAs (Module ℂ (FockSpace ℂ ι))

instance : Module (Clifford ℂ ι) (Fock ι) :=
  inferInstanceAs (Module (Clifford ℂ ι) (FockSpace ℂ ι))

instance : IsScalarTower ℂ (Clifford ℂ ι) (Fock ι) :=
  inferInstanceAs (IsScalarTower ℂ (Clifford ℂ ι) (FockSpace ℂ ι))

variable (ι) in
/-- The vacuum vector of the ghosts. -/
def vacuum : Fock ι :=
  FockSpace.vacuum ℂ ι

/-- The vacuum generates the Fock space. -/
theorem exists_smul_vacuum (v : Fock ι) : ∃ x : Clifford ℂ ι, x • vacuum ι = v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine ⟨x, ?_⟩
  change x • (Submodule.Quotient.mk 1 : FockSpace ℂ ι) = Submodule.Quotient.mk x
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- The vacuum is killed by its annihilators. -/
theorem smul_vacuum_eq_zero {x : Clifford ℂ ι} (hx : x ∈ vacuumAnnihilators ℂ ι) :
    x • vacuum ι = 0 := by
  change x • (Submodule.Quotient.mk 1 : FockSpace ℂ ι) = 0
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)

/-- Elements which from some index on kill the vacuum and anticommute with each generator kill each
vector from some index on. -/
theorem exists_smul_eq_zero {x : ℤ → Clifford ℂ ι} (h₀ : ∀ n, 0 < n → x n • vacuum ι = 0)
    (h : ∀ m, ∃ N : ℤ, ∀ n, N < n →
      x n * CliffordAlgebra.ι _ m = -(CliffordAlgebra.ι _ m * x n)) (v : Fock ι) :
    ∃ N : ℤ, ∀ n, N < n → x n • v = 0 := by
  obtain ⟨y, rfl⟩ := exists_smul_vacuum v
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r =>
    refine ⟨0, fun n hn => ?_⟩
    rw [smul_smul, ← Algebra.commutes, mul_smul, h₀ n hn, smul_zero]
  | add y z ihy ihz =>
    obtain ⟨N, hN⟩ := ihy
    obtain ⟨M, hM⟩ := ihz
    refine ⟨max N M, fun n hn => ?_⟩
    rw [add_smul, smul_add, hN n ((le_max_left _ _).trans_lt hn),
      hM n ((le_max_right _ _).trans_lt hn), add_zero]
  | ι_mul y m ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := h m
    refine ⟨max N M, fun n hn => ?_⟩
    rw [mul_smul, smul_smul, hM n ((le_max_right _ _).trans_lt hn), neg_smul, mul_smul,
      hN n ((le_max_left _ _).trans_lt hn), smul_zero, neg_zero]

/-- Mode coordinates vanish far to the left. -/
theorem exists_apply_neg_eq_zero (y : ι × ℤ →₀ ℂ) (i : ι) :
    ∃ N : ℤ, ∀ n, N < n → y (i, -n) = 0 := by
  obtain ⟨N, hN⟩ := (y.support.image fun p => -p.2).exists_le
  refine ⟨N, fun n hn => not_not.1 fun h => ?_⟩
  exact hn.not_ge (hN n (Finset.mem_image.2 ⟨(i, -n), Finsupp.mem_support_iff.2 h, neg_neg n⟩))

/-- The residue pairing with one mode on the right. -/
theorem residuePairing_single_right (x : ι × ℤ →₀ ℂ) (i : ι) (n : ℤ) :
    residuePairing ℂ ι x (Finsupp.single (i, n) 1) = x (i, -n) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, Finsupp.add_apply]
  | single p a =>
    rw [residuePairing, Finsupp.linearCombination_single, LinearMap.smul_apply,
      Finsupp.lapply_apply, Finsupp.single_apply, Finsupp.single_apply]
    have : (i, n) = (p.1, -p.2) ↔ p = (i, -n) := by
      rw [Prod.ext_iff, Prod.ext_iff]
      constructor <;> rintro ⟨h, h'⟩ <;> simp_all
    simp [this]

/-- The mode `bₙ` at the point `i`. -/
def bMode (i : ι) (n : ℤ) : Module.End ℂ (Fock ι) :=
  Algebra.lsmul ℂ ℂ _ (psiStar ℂ ι i n)

/-- The mode `cₙ` at the point `i`. -/
def cMode (i : ι) (n : ℤ) : Module.End ℂ (Fock ι) :=
  Algebra.lsmul ℂ ℂ _ (psi ℂ ι i n)

/-- Each vector is killed by the modes `bₙ` of high index. -/
theorem exists_bMode_apply_eq_zero (i : ι) (v : Fock ι) : ∃ N : ℤ, ∀ n, N < n → bMode i n v = 0 := by
  refine exists_smul_eq_zero (fun n hn => smul_vacuum_eq_zero (Or.inr ⟨i, n, hn.le, rfl⟩))
    (fun m => ?_) v
  obtain ⟨N, hN⟩ := exists_apply_neg_eq_zero m.1 i
  refine ⟨N, fun n hn => eq_neg_of_add_eq_zero_left ?_⟩
  rw [psiStar, CliffordAlgebra.ι_mul_ι_add_swap]
  have : QuadraticMap.polar (quadraticForm ℂ ι) (0, Finsupp.single (i, n) 1) m = 0 := by
    simp [quadraticForm, LinearMap.BilinMap.polar_toQuadraticMap, residuePairing_single_right,
      hN n hn]
  rw [this, map_zero]

/-- Each vector is killed by the modes `cₙ` of high index. -/
theorem exists_cMode_apply_eq_zero (i : ι) (v : Fock ι) : ∃ N : ℤ, ∀ n, N < n → cMode i n v = 0 := by
  refine exists_smul_eq_zero (fun n hn => smul_vacuum_eq_zero (Or.inl ⟨i, n, hn, rfl⟩))
    (fun m => ?_) v
  obtain ⟨N, hN⟩ := exists_apply_neg_eq_zero m.2 i
  refine ⟨N, fun n hn => eq_neg_of_add_eq_zero_left ?_⟩
  rw [psi, CliffordAlgebra.ι_mul_ι_add_swap]
  have : QuadraticMap.polar (quadraticForm ℂ ι) (Finsupp.single (i, n) 1, 0) m = 0 := by
    simp [quadraticForm, LinearMap.BilinMap.polar_toQuadraticMap, residuePairing,
      Finsupp.linearCombination_single, hN n hn]
  rw [this, map_zero]

/-- The anticommutator of a mode `bₘ` and a mode `cₖ`. -/
theorem bMode_mul_cMode_add [DecidableEq ι] (i j : ι) (m k : ℤ) :
    bMode i m * cMode j k + cMode j k * bMode i m = if i = j ∧ m + k = 0 then 1 else 0 := by
  rw [bMode, cMode, ← map_mul, ← map_mul, ← map_add, psi, psiStar,
    CliffordAlgebra.ι_mul_ι_add_swap]
  have : QuadraticMap.polar (quadraticForm ℂ ι) (0, Finsupp.single (i, m) 1)
      (Finsupp.single (j, k) 1, 0) = if i = j ∧ m + k = 0 then 1 else 0 := by
    simp only [quadraticForm, LinearMap.BilinMap.polar_toQuadraticMap]
    change residuePairing ℂ ι 0 0 + residuePairing ℂ ι (Finsupp.single (j, k) 1)
      (Finsupp.single (i, m) 1) = _
    rw [map_zero, zero_add, residuePairing_single_right, Finsupp.single_apply]
    congr 1
    rw [Prod.ext_iff, eq_iff_iff]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h.symm, by simp at h' ⊢; omega⟩
  rw [this]
  split_ifs <;> simp

/-- The normally ordered product `:bₘ cₖ:` at the point `i`: the factor `bₘ` stands on the right,
with the sign of the exchange, when it kills the vacuum. -/
def orderedPair (i : ι) (m k : ℤ) : Module.End ℂ (Fock ι) :=
  if m < 0 then bMode i m * cMode i k else -(cMode i k * bMode i m)

/-- Of the products `:bₙ₋ₖ cₖ:` only finitely many do not kill a given vector. -/
theorem finite_support_orderedPair (i : ι) (n : ℤ) (v : Fock ι) :
    (Function.support fun k : ℤ => (k : ℂ) • orderedPair i (n - k) k v).Finite := by
  obtain ⟨N, hN⟩ := exists_bMode_apply_eq_zero i v
  obtain ⟨M, hM⟩ := exists_cMode_apply_eq_zero i v
  refine (Set.finite_Icc (n - max N 0) (max M n)).subset fun k hk => ?_
  by_contra h
  refine hk ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  have : orderedPair i (n - k) k v = 0 := by
    rcases h with h | h
    · rw [orderedPair, if_neg (by omega), LinearMap.neg_apply, Module.End.mul_apply,
        hN _ (by omega), map_zero, neg_zero]
    · rw [orderedPair, if_pos (by omega), Module.End.mul_apply, hM _ (by omega), map_zero]
  simp only [this, smul_zero]

/-- The **Virasoro operator** `Lₙ = ∑ k :bₙ₋ₖ cₖ:` of the ghosts at the point `i`, the coefficient
of `ξ ^ (-n - 2)` in the field `-:b ∂c:`. -/
def virasoro (i : ι) (n : ℤ) : Module.End ℂ (Fock ι) where
  toFun v := ∑ᶠ k : ℤ, (k : ℂ) • orderedPair i (n - k) k v
  map_add' v w := by
    rw [← finsum_add_distrib (finite_support_orderedPair i n v)
      (finite_support_orderedPair i n w)]
    simp
  map_smul' a v := by
    rw [RingHom.id_apply, smul_finsum]
    simp [smul_comm a]

/-- Each vector is killed by the operators `Lₙ` of high index. -/
theorem exists_virasoro_apply_eq_zero (i : ι) (v : Fock ι) :
    ∃ N : ℤ, ∀ n, N < n → virasoro i n v = 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_bMode_apply_eq_zero i v
  obtain ⟨M, hM⟩ := exists_cMode_apply_eq_zero i v
  refine ⟨max N 0 + max M 0, fun n hn => finsum_eq_zero_of_forall_eq_zero fun k => ?_⟩
  have : orderedPair i (n - k) k v = 0 := by
    rw [orderedPair]
    split_ifs with h
    · rw [Module.End.mul_apply, hM _ (by omega), map_zero]
    · by_cases hk : N < n - k
      · rw [LinearMap.neg_apply, Module.End.mul_apply, hN _ hk, map_zero, neg_zero]
      · rw [LinearMap.neg_apply, eq_sub_of_add_eq' (bMode_mul_cMode_add i i (n - k) k),
          if_neg (by omega), zero_sub, LinearMap.neg_apply, Module.End.mul_apply,
          hM _ (by omega), map_zero, neg_zero, neg_zero]
  rw [this, smul_zero]

variable [Fintype ι]

/-- A function acts on the Fock space by its expansions `f` at the points: by the sum of the
residues of `f b dξ`. -/
def functionMode (f : ι → LaurentSeries ℂ) : Module.End ℂ (Fock ι) :=
  ∑ i, LaurentSeries.seriesOperator (exists_bMode_apply_eq_zero i) (f i)

/-- A one-form acts on the Fock space by its expansions `w dξ` at the points: by the sum of the
residues of `w c dξ`. -/
def formMode (w : ι → LaurentSeries ℂ) : Module.End ℂ (Fock ι) :=
  ∑ i, LaurentSeries.seriesOperator (exists_cMode_apply_eq_zero i) (HahnSeries.single 1 1 * w i)

/-- The **energy-momentum operator** `T[ℓ]` of the ghosts of central charge `-2`: a vector field acts
on the Fock space by its expansions `ℓ d/dξ` at the points, by the sum of the residues of `ℓ T dξ`
for the field `T = -:b ∂c:`, that is by `∑ aₖ L (k - 1)` for `ℓ = ∑ aₖ ξᵏ`.

See more: standard textbooks
Convention: the ghosts are a pair of fermion fields, `b` of weight one and `c` of weight zero, with `b(z) c(w) ∼ 1 / (z - w)`; one pair of modes for each point, those at different points anticommuting. -/
def energyMomentum (ℓ : ι → LaurentSeries ℂ) : Module.End ℂ (Fock ι) :=
  ∑ i, LaurentSeries.seriesOperator (exists_virasoro_apply_eq_zero i)
    (HahnSeries.single (-1) 1 * ℓ i)

end FurtherNotions.Ghost
