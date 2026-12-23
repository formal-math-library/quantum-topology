import Canon.Algebra.Vertex.Orbifold.ChiralBlock
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Finiteness.Finsupp

noncomputable section

open Complex Orbifold

namespace QT.Witnesses.Algebra.Vertex.Orbifold.ChiralBlock

variable {B : Type*}

/-- The diagonal operator `f ↦ (b ↦ d b * f b)` on `B →₀ ℂ`. -/
def diag (d : B → ℂ) : Module.End ℂ (B →₀ ℂ) where
  toFun f := Finsupp.onFinset f.support (fun b => d b * f b) fun b hb => by
    simpa using right_ne_zero_of_mul hb
  map_add' f g := by ext b; simp [mul_add]
  map_smul' a f := by ext b; simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

@[simp] theorem diag_apply (d : B → ℂ) (f : B →₀ ℂ) (b : B) : diag d f b = d b * f b := by
  simp [diag]

theorem diag_mul (d e : B → ℂ) : diag (d * e) = diag d * diag e :=
  LinearMap.ext fun f => Finsupp.ext fun b => by simp [mul_assoc]

theorem diag_const_one : diag (fun _ : B => (1 : ℂ)) = 1 :=
  LinearMap.ext fun f => Finsupp.ext fun b => by simp

theorem diag_commute (d e : B → ℂ) : Commute (diag d) (diag e) := by
  show diag d * diag e = diag e * diag d
  rw [← diag_mul, ← diag_mul, mul_comm]

theorem diag_mem_supported (d : B → ℂ) {s : Set B} {f : B →₀ ℂ}
    (hf : f ∈ Finsupp.supported ℂ ℂ s) : diag d f ∈ Finsupp.supported ℂ ℂ s := by
  rw [Finsupp.mem_supported'] at hf ⊢
  intro b hb
  simp [hf b hb]

theorem map_diag_supported (d : B → ℂ) (hd : ∀ b, d b ≠ 0) (s : Set B) :
    (Finsupp.supported ℂ ℂ s).map (diag d) = Finsupp.supported ℂ ℂ s := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf => diag_mem_supported d hf)
    fun f hf => ⟨diag (fun b => (d b)⁻¹) f, diag_mem_supported _ hf, ?_⟩
  exact Finsupp.ext fun b => by simp [← mul_assoc, mul_inv_cancel₀ (hd b)]

theorem diag_eigenspace (d : B → ℂ) (μ : ℂ) :
    (diag d).eigenspace μ = Finsupp.supported ℂ ℂ {b | d b = μ} := by
  ext f
  rw [Module.End.mem_eigenspace_iff, Finsupp.mem_supported']
  constructor
  · intro h b hb
    have := DFunLike.congr_fun h b
    simp only [diag_apply, Finsupp.smul_apply, smul_eq_mul] at this
    exact (mul_eq_mul_right_iff.1 this).resolve_left hb
  · intro h
    ext b
    simp only [diag_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hb : d b = μ
    · rw [hb]
    · rw [h b hb, mul_zero, mul_zero]

/-- Chiral sectors with a diagonal basis `B`: the sector of label `i` is spanned by the
basis vectors `b` with `lab b = i`, `L₀` is diagonal with weight `wt b` (finite fibres), and
`g ∈ G` acts on `b` by `χ(g)^{n b}` for a character `χ` (a true representation, fixing every
label; `phase = 1` on every sector). -/
def diagonalSectors {G ι : Type*} [Group G] [Finite ι] (lab : B → ι) (wt : B → ℂ)
    (hwt : ∀ μ, {b | wt b = μ}.Finite) (c : ℂ) (χ : G →* ℂˣ) (n : B → ℕ) :
    ChiralSectors G ι (B →₀ ℂ) where
  sector i := Finsupp.supported ℂ ℂ (lab ⁻¹' {i})
  iSupIndep_sector := by
    rw [iSupIndep_def]
    intro i
    refine (Finsupp.disjoint_supported_supported (t := ⋃ (j) (_ : j ≠ i), lab ⁻¹' {j})
      (Set.disjoint_left.2 fun b hb hb' => ?_)).mono_right
      (iSup₂_le fun j hj => Finsupp.supported_mono fun b hb => Set.mem_iUnion₂.2 ⟨j, hj, hb⟩)
    obtain ⟨j, hj, hb'⟩ := Set.mem_iUnion₂.1 hb'
    exact hj ((Set.mem_singleton_iff.1 hb').symm.trans (Set.mem_singleton_iff.1 hb))
  iSup_sector := by
    rw [← Finsupp.supported_iUnion, ← Finsupp.supported_univ]
    exact congrArg _ (Set.eq_univ_of_forall fun b => Set.mem_iUnion.2 ⟨lab b, rfl⟩)
  L₀ := diag wt
  c := c
  le_comap_L₀ _ _ hf := diag_mem_supported wt hf
  finiteDimensional i μ := by
    rw [diag_eigenspace, ← Finsupp.supported_inter]
    have : Finite ↥(lab ⁻¹' {i} ∩ {b | wt b = μ}) :=
      ((hwt μ).subset Set.inter_subset_right).to_subtype
    exact LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp _).symm
  iSup_eigenspace i := by
    simp_rw [diag_eigenspace, ← Finsupp.supported_inter, ← Finsupp.supported_iUnion]
    congr 1
    ext b
    simp
  perm := 1
  act g := diag fun b => (χ g : ℂ) ^ n b
  phase _ _ _ := 1
  act_one := by simp only [map_one, Units.val_one, one_pow]; exact diag_const_one
  act_mul g h _ v _ := by
    rw [Units.val_one, one_smul, ← Module.End.mul_apply, ← diag_mul]
    refine LinearMap.congr_fun ?_ v
    congr 1
    ext b
    simp [mul_pow]
  map_sector g i := by
    rw [MonoidHom.one_apply, Equiv.Perm.one_apply]
    exact map_diag_supported _ (fun b => pow_ne_zero _ (χ g).ne_zero) _
  commute_L₀ g := diag_commute _ _

/-- The free-fermion Fock basis of the chiral Ising model: `(false, S)` is the
Neveu–Schwarz state with the modes `b_{-(k+1/2)}`, `k ∈ S`, occupied; `(true, S)` is the Ramond
state with the modes `d_{-(k+1)}`, `k ∈ S`, occupied. -/
abbrev IsingBasis := Bool × Finset ℕ

/-- The sector label of a Fock state: `0 = [1]`, `1 = [ε]` (NS, even / odd fermion
number), `2 = [σ]` (Ramond). -/
def isingLabel (b : IsingBasis) : Fin 3 :=
  if b.1 then 2 else if Even b.2.card then 0 else 1

/-- The `L₀`-weight of a Fock state: `Σ_{k ∈ S} (k + 1/2)` (NS) or
`1/16 + Σ_{k ∈ S} (k + 1)` (Ramond). -/
def isingWeightQ (b : IsingBasis) : ℚ :=
  if b.1 then 1 / 16 + ∑ k ∈ b.2, ((k : ℚ) + 1) else ∑ k ∈ b.2, ((k : ℚ) + 1 / 2)

theorem le_isingWeightQ (b : IsingBasis) {k : ℕ} (hk : k ∈ b.2) : (k : ℚ) ≤ isingWeightQ b := by
  unfold isingWeightQ
  split_ifs
  · have := Finset.single_le_sum (f := fun k : ℕ => (k : ℚ) + 1)
      (fun j _ => by positivity) hk
    linarith
  · have := Finset.single_le_sum (f := fun k : ℕ => (k : ℚ) + 1 / 2)
      (fun j _ => by positivity) hk
    linarith

theorem finite_isingWeightQ_le (q : ℚ) : {b : IsingBasis | isingWeightQ b ≤ q}.Finite := by
  refine (Set.finite_univ.prod (Finset.range (⌈q⌉₊ + 1)).powerset.finite_toSet).subset ?_
  rintro ⟨x, S⟩ hb
  refine ⟨Set.mem_univ _, Finset.mem_coe.2 (Finset.mem_powerset.2 fun k hk => ?_)⟩
  have h1 := le_isingWeightQ (x, S) hk
  have h2 : (k : ℚ) ≤ ⌈q⌉₊ := (h1.trans hb).trans (Nat.le_ceil q)
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (by exact_mod_cast h2))

theorem finite_isingWeight (μ : ℂ) : {b : IsingBasis | (isingWeightQ b : ℂ) = μ}.Finite := by
  by_cases h : ∃ b₀ : IsingBasis, (isingWeightQ b₀ : ℂ) = μ
  · obtain ⟨b₀, hb₀⟩ := h
    refine (finite_isingWeightQ_le (isingWeightQ b₀)).subset fun b hb => ?_
    show isingWeightQ b ≤ isingWeightQ b₀
    refine le_of_eq ?_
    exact_mod_cast (hb.trans hb₀.symm : (isingWeightQ b : ℂ) = isingWeightQ b₀)
  · simp only [not_exists] at h
    simp [h]

/-- The chiral sectors `[1]`, `[ε]`, `[σ]` of the Ising model (`c = 1/2`) with its
`ℤ₂ = ℤˣ` spin-flip symmetry, acting by `-1` on `[σ]` and trivially on `[1]`, `[ε]`: the
free-fermion Fock spaces of weights `Σ (k + 1/2)` (NS, split by fermion parity) and
`1/16 + Σ (k + 1)` (Ramond), whose characters are `χ_0`, `χ_{1/2}`, `χ_{1/16}`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.5, p. 85, eq. (5.109) (the general
RCFT orbifold). -/
def ising : ChiralSectors ℤˣ (Fin 3) (IsingBasis →₀ ℂ) :=
  diagonalSectors isingLabel (fun b => (isingWeightQ b : ℂ)) finite_isingWeight (1 / 2)
    (Units.map (Int.castRingHom ℂ).toMonoidHom) fun b => if b.1 then 1 else 0

/-- The Ramond ground state `(true, ∅)` lies in `[σ]` and has `L₀`-weight `1/16`. -/
theorem ising_L₀_sigma :
    ising.L₀ (Finsupp.single (true, ∅) 1) = (1 / 16 : ℂ) • Finsupp.single (true, ∅) 1 ∧
      Finsupp.single (true, (∅ : Finset ℕ)) (1 : ℂ) ∈ ising.sector 2 := by
  refine ⟨Finsupp.ext fun b => ?_, ?_⟩
  · by_cases hb : b = (true, ∅)
    · subst hb
      simp [ising, diagonalSectors, isingWeightQ]
    · simp [ising, diagonalSectors, Ne.symm hb]
  · show _ ∈ Finsupp.supported ℂ ℂ _
    exact Finsupp.single_mem_supported ℂ _ (by simp [isingLabel])

/-- The spin flip acts by `-1` on the Ramond ground state (`[σ]`) and by `1` on the vacuum
(`[1]`): the symmetry is not trivial. -/
theorem ising_act_neg_one :
    ising.act (-1) (Finsupp.single (true, ∅) 1) = -Finsupp.single (true, ∅) 1 ∧
      ising.act (-1) (Finsupp.single (false, ∅) 1) = Finsupp.single (false, ∅) 1 := by
  refine ⟨Finsupp.ext fun b => ?_, Finsupp.ext fun b => ?_⟩
  · by_cases hb : b = (true, ∅)
    · subst hb
      simp [ising, diagonalSectors]
    · simp [ising, diagonalSectors, Ne.symm hb]
  · by_cases hb : b = (false, ∅)
    · subst hb
      simp [ising, diagonalSectors]
    · simp [ising, diagonalSectors, Ne.symm hb]

end QT.Witnesses.Algebra.Vertex.Orbifold.ChiralBlock
