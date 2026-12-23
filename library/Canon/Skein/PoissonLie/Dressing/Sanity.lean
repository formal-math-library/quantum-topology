import Canon.Skein.PoissonLie.Dressing
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

noncomputable section

open scoped MatrixGroups

namespace Subgroup

section General

variable {D : Type*} [Group D]

/-- Factorizability is Mathlib's `IsComplement'`: `Ψ₁` bijective already forces `Ψ₂` bijective.
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem isFactorizable_iff_isComplement' (G Gs : Subgroup D) :
    G.IsExactFactorization Gs ↔ G.IsComplement' Gs :=
  ⟨And.left, fun h => ⟨h, h.symm⟩⟩

/-- In a nontrivial group the pair of trivial subgroups is not factorizable (`Ψ₁` is not onto).
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem not_isFactorizable_bot_bot [Nontrivial D] : ¬ (⊥ : Subgroup D).IsExactFactorization ⊥ := by
  intro h
  obtain ⟨d, hd⟩ := exists_ne (1 : D)
  obtain ⟨⟨a, b⟩, hab⟩ := ((isComplement_iff_bijective _ _).1 h.1).2 d
  have ha : (a : D) = 1 := (mem_bot).1 a.2
  have hb : (b : D) = 1 := (mem_bot).1 b.2
  simp only [ha, hb, mul_one] at hab
  exact hd hab.symm

end General

section Semidirect

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

open SemidirectProduct

/-- In a semidirect product `N ⋊ H` the pair `(H, N)` is factorizable.
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem isFactorizable_range_inr_range_inl :
    (inr : H →* N ⋊[φ] H).range.IsExactFactorization (inl : N →* N ⋊[φ] H).range := by
  refine (isFactorizable_iff_isComplement' _ _).2 (IsComplement'.symm ?_)
  refine (isComplement_iff_bijective _ _).2 ⟨?_, fun x =>
    ⟨(⟨inl x.left, x.left, rfl⟩, ⟨inr x.right, x.right, rfl⟩), inl_left_mul_inr_right x⟩⟩
  rintro ⟨⟨_, n₁, rfl⟩, ⟨_, k₁, rfl⟩⟩ ⟨⟨_, n₂, rfl⟩, ⟨_, k₂, rfl⟩⟩ he
  have hl := congrArg SemidirectProduct.left he
  have hr := congrArg SemidirectProduct.right he
  simp at hl hr
  subst hl hr
  rfl

end Semidirect

end Subgroup

namespace Matrix.SpecialLinearGroup

section Helpers

variable {R : Type*} [CommRing R]

/-- `[[u, x], [0, u⁻¹]] ∈ SL₂`. -/
def upperSL (u : Rˣ) (x : R) : SL(2, R) :=
  ⟨!![(u : R), x; 0, ((u⁻¹ : Rˣ) : R)], by simp [Matrix.det_fin_two_of]⟩

/-- `[[u⁻¹, 0], [y, u]] ∈ SL₂`. -/
def lowerSL (u : Rˣ) (y : R) : SL(2, R) :=
  ⟨!![((u⁻¹ : Rˣ) : R), 0; y, (u : R)], by simp [Matrix.det_fin_two_of]⟩

/-- The diagonal `SL₂^δ ⊂ D(SL₂)`. -/
abbrev diagonalSL (R : Type*) [CommRing R] : Subgroup (SL(2, R) × SL(2, R)) :=
  ((MonoidHom.id _).prod (MonoidHom.id _)).range

end Helpers

/-- The source's definition: `SL₂*` is exactly the set of pairs
`([[λ, x], [0, λ⁻¹]], [[λ⁻¹, 0], [y, λ]])`, `λ` a unit.
Catalogue: qt-def-the-subgroup-sl2-d-sl2. -/
theorem mem_dualSubgroup_iff {R : Type*} [CommRing R] (p : SL(2, R) × SL(2, R)) :
    p ∈ dualSubgroup R ↔ ∃ (u : Rˣ) (x y : R), p = (upperSL u x, lowerSL u y) := by
  constructor
  · rintro ⟨h₁, h₂, h₀⟩
    have d₁ := p.1.det_coe
    have d₂ := p.2.det_coe
    rw [Matrix.det_fin_two, h₁] at d₁
    rw [Matrix.det_fin_two, h₂] at d₂
    have hu : (p.1 : Matrix (Fin 2) (Fin 2) R) 0 0 * (p.1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by
      linear_combination d₁
    have key : (p.1 : Matrix (Fin 2) (Fin 2) R) 1 1 = (p.2 : Matrix (Fin 2) (Fin 2) R) 0 0 := by
      rw [h₀] at hu
      linear_combination (p.2 : Matrix (Fin 2) (Fin 2) R) 0 0 * hu -
        (p.1 : Matrix (Fin 2) (Fin 2) R) 1 1 * d₂
    refine ⟨Units.mkOfMulEqOne _ _ hu, (p.1 : Matrix (Fin 2) (Fin 2) R) 0 1,
      (p.2 : Matrix (Fin 2) (Fin 2) R) 1 0, Prod.ext ?_ ?_⟩
    · refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [upperSL, h₁]
      rfl
    · refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [lowerSL, h₂, h₀]
      exact key.symm
  · rintro ⟨u, x, y, rfl⟩
    show (upperSL u x : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧
      (lowerSL u y : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 ∧
      (upperSL u x : Matrix (Fin 2) (Fin 2) R) 0 0 = (lowerSL u y : Matrix (Fin 2) (Fin 2) R) 1 1
    simp [upperSL, lowerSL]

/-- `SL₂*` meets the diagonal `SL₂^δ` in `{(1, 1), (−1, −1)}` over `ℚ` (so `Ψ₁` is 2:1 there).
Catalogue: qt-def-the-subgroup-sl2-d-sl2. -/
theorem diag_mem_dualSubgroup_iff (g : SL(2, ℚ)) :
    (g, g) ∈ dualSubgroup ℚ ↔ g = 1 ∨ g = -1 := by
  constructor
  · rintro ⟨h₁ : (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0, h₂ : (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0,
      h₀ : (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = (g : Matrix (Fin 2) (Fin 2) ℚ) 1 1⟩
    have d := g.det_coe
    rw [Matrix.det_fin_two, h₁, ← h₀, mul_zero, sub_zero] at d
    rcases mul_self_eq_one_iff.1 d with h | h
    · left
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [h, h₁, h₂, ← h₀]
    · right
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [h, h₁, h₂, ← h₀]
  · rintro (rfl | rfl)
    · exact (dualSubgroup ℚ).one_mem
    · show ((-1 : SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 ∧
        ((-1 : SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 ∧
        ((-1 : SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = ((-1 : SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) 1 1
      simp

/-- A pair of equal diagonal matrices `diag(2, 1/2)` is not in `SL₂*` (the two diagonals must be
opposite).
Catalogue: qt-def-the-subgroup-sl2-d-sl2. -/
theorem diag_two_not_mem_dualSubgroup :
    (upperSL (Units.mk0 (2 : ℚ) two_ne_zero) 0, upperSL (Units.mk0 (2 : ℚ) two_ne_zero) 0) ∉
      dualSubgroup ℚ := by
  rintro ⟨-, -, h⟩
  have h' : (2 : ℚ) = 2⁻¹ := by simpa [upperSL] using h
  norm_num at h'

/-- The diagonal `SL₂^δ` and `SL₂*` are not a factorizable pair in `D(SL₂)`: `Ψ₁` identifies
`((−1, −1), (−1, −1))` with `((1, 1), (1, 1))`.
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem not_isFactorizable_diagonalSL_dualSubgroup :
    ¬ (diagonalSL ℚ).IsExactFactorization (dualSubgroup ℚ) := by
  intro h
  have hm : ((-1 : SL(2, ℚ)), (-1 : SL(2, ℚ))) ∈ dualSubgroup ℚ :=
    (diag_mem_dualSubgroup_iff (-1)).2 (Or.inr rfl)
  have hi := ((Subgroup.isComplement_iff_bijective _ _).1 h.1).1
  have he := @hi (⟨(-1, -1), -1, rfl⟩, ⟨(-1, -1), hm⟩) 1 (by simp)
  have h00 := congrArg (fun q : diagonalSL ℚ × dualSubgroup ℚ =>
    (((q.1 : SL(2, ℚ) × SL(2, ℚ)).1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0)) he
  norm_num at h00

end Matrix.SpecialLinearGroup

namespace Subgroup

/-- In the dihedral group `D₃` the pair `(⊤, ⊤)` is not factorizable: `(g, 1)` and `(1, g)` have
the same product. Catches a factorizability that only asks `D = G G* = G* G`.
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem not_isFactorizable_top_top_dihedral :
    ¬ (⊤ : Subgroup (DihedralGroup 3)).IsExactFactorization ⊤ := by
  intro h
  have hb := isComplement'_top_left.1 h.1
  have hm : (DihedralGroup.sr 0 : DihedralGroup 3) ∈ (⊥ : Subgroup (DihedralGroup 3)) :=
    hb ▸ mem_top _
  simp only [mem_bot] at hm
  exact absurd hm (by decide)

/-- In `D₃` the reflection group `⟨sr 0⟩` and the rotation group `⟨r 1⟩` are a factorizable pair.
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem isFactorizable_zpowers_sr_zpowers_r :
    (zpowers (DihedralGroup.sr 0 : DihedralGroup 3)).IsExactFactorization
      (zpowers (DihedralGroup.r 1)) := by
  have c : (zpowers (DihedralGroup.sr 0 : DihedralGroup 3)).IsComplement'
      (zpowers (DihedralGroup.r 1)) := by
    apply isComplement'_of_coprime
    · rw [Nat.card_zpowers, Nat.card_zpowers, DihedralGroup.orderOf_sr,
        DihedralGroup.orderOf_r_one, DihedralGroup.nat_card]
    · rw [Nat.card_zpowers, Nat.card_zpowers, DihedralGroup.orderOf_sr,
        DihedralGroup.orderOf_r_one]
      decide
  exact ⟨c, c.symm⟩

/-- In `D₃`, `sr 0 · r 1 = sr 1 = r 2 · sr 0`, so `Ψ₂⁻¹ Ψ₁ (sr 0, r 1) = (r 2, sr 0)`: the
`G*`-component is `r 2 = (r 1)⁻¹`, not `r 1`. Catches the swap `(g, h) ↦ (h, g)`, which presumes
that `G` and `G*` commute.
Catalogue: qt-def-dressing-action-2. -/
theorem dressingEquiv_dihedral_sr_r
    (h : (zpowers (DihedralGroup.sr 0 : DihedralGroup 3)).IsExactFactorization
      (zpowers (DihedralGroup.r 1))) :
    ((h.dressingEquiv (⟨DihedralGroup.sr 0, mem_zpowers _⟩,
      ⟨DihedralGroup.r 1, mem_zpowers _⟩)).1 : DihedralGroup 3) = DihedralGroup.r 2 := by
  have hm : (DihedralGroup.r 2 : DihedralGroup 3) ∈ zpowers (DihedralGroup.r 1) :=
    ⟨2, by simp⟩
  rw [(h.dressingEquiv_eq_iff (q := (⟨_, hm⟩, ⟨DihedralGroup.sr 0, mem_zpowers _⟩))).2
    (by simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr]; decide)]

/-- In `D₃` the rotation group `⟨r 1⟩` and the reflection group `⟨sr 0⟩`, in this order, are a
factorizable pair.
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem isFactorizable_zpowers_r_zpowers_sr :
    (zpowers (DihedralGroup.r 1 : DihedralGroup 3)).IsExactFactorization
      (zpowers (DihedralGroup.sr 0)) :=
  ⟨isFactorizable_zpowers_sr_zpowers_r.2, isFactorizable_zpowers_sr_zpowers_r.1⟩

end Subgroup

namespace Matrix.SpecialLinearGroup

/-- Every element of `SL₂*(ℚ)` has an upper triangular first matrix, and the `(0, 0)` entries of
its two matrices are inverse. Catches equal diagonals `[[λ, x], [0, λ⁻¹]], [[λ, 0], [y, λ⁻¹]]` and the transposed convention, lower triangular first.
Catalogue: qt-def-the-subgroup-sl2-d-sl2. -/
theorem dualSubgroup_rat_entries (p : SL(2, ℚ) × SL(2, ℚ)) (hp : p ∈ dualSubgroup ℚ) :
    (p.1 : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 ∧
      (p.1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 * (p.2 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1 := by
  obtain ⟨h₁, h₂, h₀⟩ := hp
  have d := p.2.det_coe
  rw [Matrix.det_fin_two, h₂] at d
  refine ⟨h₁, ?_⟩
  rw [h₀]
  linear_combination d

end Matrix.SpecialLinearGroup

namespace Subgroup

section Diagonal

variable (K : Type*) [Group K]

/-- In `K × K` the diagonal and `K × 1` are a factorizable pair: `(a, b) = (b, b)(b⁻¹ a, 1)`
uniquely.
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem isFactorizable_range_diag_ker_snd :
    ((MonoidHom.id K).prod (MonoidHom.id K)).range.IsExactFactorization (MonoidHom.snd K K).ker := by
  have c : ((MonoidHom.id K).prod (MonoidHom.id K)).range.IsComplement'
      (MonoidHom.snd K K).ker := by
    refine (isComplement_iff_bijective _ _).2 ⟨?_, fun d => ?_⟩
    · rintro ⟨⟨_, a, rfl⟩, ⟨⟨t, t'⟩, ht⟩⟩ ⟨⟨_, b, rfl⟩, ⟨⟨u, u'⟩, hu⟩⟩ he
      have ht' : t' = 1 := ht
      have hu' : u' = 1 := hu
      subst ht' hu'
      have e₁ : a * t = b * u := congrArg Prod.fst he
      have e₂ : a * 1 = b * 1 := congrArg Prod.snd he
      rw [mul_one, mul_one] at e₂
      subst e₂
      rw [mul_left_cancel e₁]
    · exact ⟨(⟨(d.2, d.2), d.2, rfl⟩, ⟨(d.2⁻¹ * d.1, 1), MonoidHom.mem_ker.2 rfl⟩),
        Prod.ext (mul_inv_cancel_left d.2 d.1) (mul_one d.2)⟩
  exact ⟨c, c.symm⟩

/-- In `K × K` the pair `K × 1` and the diagonal, in this order, is factorizable.
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem isFactorizable_ker_snd_range_diag :
    (MonoidHom.snd K K).ker.IsExactFactorization ((MonoidHom.id K).prod (MonoidHom.id K)).range :=
  ⟨(isFactorizable_range_diag_ker_snd K).2, (isFactorizable_range_diag_ker_snd K).1⟩

end Diagonal

/-- In `S₃` the pair `(⊤, ⊤)` is not factorizable: `(g, 1)` and `(1, g)` have the same product.
Catches a factorizability that only asks `D = G G* = G* G`.
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem not_isFactorizable_top_top_perm :
    ¬ (⊤ : Subgroup (Equiv.Perm (Fin 3))).IsExactFactorization ⊤ := by
  intro h
  have hb := isComplement'_top_left.1 h.1
  have hm : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
    hb ▸ mem_top _
  simp only [mem_bot] at hm
  exact absurd hm (by decide)

/-- In `S₃ × S₃` with `G` the diagonal and `G* = S₃ × 1`, `Ψ₂⁻¹ Ψ₁ ((c, c), (s, 1))` is
`((c s c⁻¹, 1), (c, c))` for the rotation `c` and the transposition `s`: the `G*`-component is
`(c s c⁻¹, 1) ≠ (s, 1)`. Catches the swap `(g, h) ↦ (h, g)`.
Catalogue: qt-def-dressing-action-2. -/
theorem dressingEquiv_diag_perm
    (h : ((MonoidHom.id (Equiv.Perm (Fin 3))).prod (MonoidHom.id _)).range.IsExactFactorization
      (MonoidHom.snd (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))).ker) :
    ((h.dressingEquiv (⟨(finRotate 3, finRotate 3), finRotate 3, rfl⟩,
      ⟨(Equiv.swap 0 1, 1), MonoidHom.mem_ker.2 rfl⟩)).1 :
        Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) =
      (finRotate 3 * Equiv.swap 0 1 * (finRotate 3)⁻¹, 1) := by
  rw [(h.dressingEquiv_eq_iff (q := (⟨(finRotate 3 * Equiv.swap 0 1 * (finRotate 3)⁻¹, 1),
    MonoidHom.mem_ker.2 rfl⟩, ⟨(finRotate 3, finRotate 3), finRotate 3, rfl⟩))).2
    (Prod.ext (by simp) (by simp))]

/-- In `S₄` the stabilizer of `3` and the cyclic group of the `4`-cycle `σ` are a factorizable
pair: every permutation is uniquely `g σᵏ` with `g 3 = 3`, and uniquely `σᵏ g`.
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem isFactorizable_stabilizer_zpowers_finRotate :
    (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)).IsExactFactorization
      (zpowers (finRotate 4)) := by
  have c : (zpowers (finRotate 4)).IsComplement'
      (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)) := by
    refine isComplement'_stabilizer (3 : Fin 4) (fun x hx => ?_) (fun g => ?_)
    · obtain ⟨_, k, rfl⟩ := x
      have hx' : (finRotate 4 ^ k) 3 = 3 := hx
      apply Subtype.ext
      show finRotate 4 ^ k = 1
      rw [zpow_eq_zpow_emod k (by decide : finRotate 4 ^ (4 : ℤ) = 1)] at hx' ⊢
      have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
      have h4 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
      generalize k % 4 = r at h0 h4 hx' ⊢
      interval_cases r <;> first | decide | exact absurd hx' (by decide)
    · show ∃ y : zpowers (finRotate 4), (y : Equiv.Perm (Fin 4)) (g 3) = 3
      generalize g 3 = j
      fin_cases j
      · exact ⟨⟨finRotate 4 ^ (3 : ℤ), 3, rfl⟩, by decide⟩
      · exact ⟨⟨finRotate 4 ^ (2 : ℤ), 2, rfl⟩, by decide⟩
      · exact ⟨⟨finRotate 4 ^ (1 : ℤ), 1, rfl⟩, by decide⟩
      · exact ⟨⟨finRotate 4 ^ (0 : ℤ), 0, rfl⟩, by decide⟩
  exact ⟨c.symm, c⟩

/-- In `S₄` the pair `(S₄, ⟨σ⟩)` is not factorizable: both product maps are onto, but `(σ, 1)`
and `(1, σ)` have the same product. Refuses a factorizability that asks only `D = G G* = G* G`.
Catalogue: qt-def-factorizable-poisson-lie-group-2. -/
theorem not_isFactorizable_top_zpowers_finRotate :
    ¬ (⊤ : Subgroup (Equiv.Perm (Fin 4))).IsExactFactorization (zpowers (finRotate 4)) := by
  intro h
  have hb := isComplement'_top_left.1 h.1
  have hm : finRotate 4 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 4))) := hb ▸ mem_zpowers _
  simp only [mem_bot] at hm
  exact absurd hm (by decide)

end Subgroup

/-- For any group `D` and any factorizable pair `(G, G*)`, `dressingEquiv` is Mathlib's
`Equiv.ofBijective` of `Ψ₁ (g, x) = g x`, followed by the inverse of Mathlib's
`Equiv.ofBijective` of `Ψ₂ (x, g) = x g`, whatever witnesses of bijectivity are given.
Catalogue: qt-def-dressing-action-2. -/
theorem Subgroup.IsExactFactorization.dressingEquiv_eq_ofBijective {D : Type*} [Group D]
    {G Gs : Subgroup D} (h : G.IsExactFactorization Gs)
    (h₁ : Function.Bijective fun p : G × Gs => (p.1 : D) * p.2)
    (h₂ : Function.Bijective fun p : Gs × G => (p.1 : D) * p.2) :
    h.dressingEquiv = (Equiv.ofBijective _ h₁).trans (Equiv.ofBijective _ h₂).symm :=
  Equiv.ext fun _ => h.dressingEquiv_eq_iff.2 (Equiv.ofBijective_apply_symm_apply _ h₂ _).symm

end
