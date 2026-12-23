import Canon.GroupTheory.Nilpotent.Filtration
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.SpecificGroups.Quaternion

noncomputable section

namespace QT.Witnesses.GroupTheory.Nilpotent.Filtration

/-- Erasing the last generator, `F_{n+1} → F_n`, `x_n ↦ 1`. -/
def freeErase (n : ℕ) : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun i => if h : (i : ℕ) < n then FreeGroup.of ⟨i, h⟩ else 1

/-- The inclusion `F_n ↪ F_{n+1}` on the first `n` generators. -/
def freeSect (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin (n + 1)) :=
  FreeGroup.map Fin.castSucc

/-- The tower `⋯ → F₂ → F₁ → F₀` of free groups, erasing the last generator, combed by the
inclusions on the first generators: `F_{n+1} = ⟪x_n⟫ ⋊ F_n`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.7, p. 378. -/
def freeGroupCombing : Combing (M := fun n => FreeGroup (Fin n)) freeErase where
  sect := freeSect
  erase_comp_sect n := FreeGroup.ext_hom _ _ fun j => by
    simp [freeErase, freeSect, FreeGroup.map.of, FreeGroup.lift_apply_of]

/-- The factor `F(α) × 1` is free. -/
def prodTopBotEquiv (α β : Type*) :
    FreeGroup α ≃* ((⊤ : Subgroup (FreeGroup α)).prod (⊥ : Subgroup (FreeGroup β))) where
  toFun x := ⟨(x, 1), Subgroup.mem_prod.2 ⟨Subgroup.mem_top _, one_mem _⟩⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext rfl
    (Subgroup.mem_bot.1 (Subgroup.mem_prod.1 p.2).2).symm
  map_mul' _ _ := Subtype.ext <| Prod.ext rfl (mul_one 1).symm

/-- The factor `1 × F(β)` is free. -/
def prodBotTopEquiv (α β : Type*) :
    FreeGroup β ≃* ((⊥ : Subgroup (FreeGroup α)).prod (⊤ : Subgroup (FreeGroup β))) where
  toFun x := ⟨(1, x), Subgroup.mem_prod.2 ⟨one_mem _, Subgroup.mem_top _⟩⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext
    (Subgroup.mem_bot.1 (Subgroup.mem_prod.1 p.2).1).symm rfl
  map_mul' _ _ := Subtype.ext <| Prod.ext (mul_one 1).symm rfl

/-- The two factors `F(α) × 1` (normal) and `1 × F(β)`. -/
def prodFactor (α β : Type*) : Fin 2 → Subgroup (FreeGroup α × FreeGroup β) :=
  ![(⊤ : Subgroup (FreeGroup α)).prod ⊥, (⊥ : Subgroup (FreeGroup α)).prod ⊤]

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem mem_prodFactor_zero {α β : Type*} {x : FreeGroup α × FreeGroup β} :
    x ∈ prodFactor α β 0 ↔ x.2 = 1 := by
  simp [prodFactor, Subgroup.mem_prod]

private theorem mem_prodFactor_one {α β : Type*} {x : FreeGroup α × FreeGroup β} :
    x ∈ prodFactor α β 1 ↔ x.1 = 1 := by
  simp [prodFactor, Subgroup.mem_prod]

/-- `F(α) × F(β)` as the almost-direct product of its free factors `F(α) × 1` and `1 × F(β)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.7.2, p. 380. -/
def prodFreeCombing (α β : Type*) : FreeCombing (FreeGroup α × FreeGroup β) 2 where
  factor := prodFactor α β
  isFreeGroup i := by
    fin_cases i
    · exact IsFreeGroup.ofMulEquiv (prodTopBotEquiv α β)
    · exact IsFreeGroup.ofMulEquiv (prodBotTopEquiv α β)
  iSup_eq_top := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x = (x.1, 1) * (1, x.2) := by simp
    rw [hx]
    exact mul_mem (Subgroup.mem_iSup_of_mem 0 (mem_prodFactor_zero.2 rfl))
      (Subgroup.mem_iSup_of_mem 1 (mem_prodFactor_one.2 rfl))
  conj_mem i j h g hg x hx := by
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp at h
    rw [mem_prodFactor_zero] at hx ⊢
    simp [hx]
  inf_iSup_eq_bot i := by
    rcases fin_two_cases i with rfl | rfl
    · refine eq_bot_iff.2 fun x hx => ?_
      obtain ⟨h0, h1⟩ := Subgroup.mem_inf.1 hx
      have hle : ⨆ (j : Fin 2) (_ : (0 : Fin 2) < j), prodFactor α β j ≤ prodFactor α β 1 :=
        iSup₂_le fun j hj => by rcases fin_two_cases j with rfl | rfl <;> simp at hj ⊢
      have h1' := mem_prodFactor_one.1 (hle h1)
      rw [mem_prodFactor_zero] at h0
      exact Subgroup.mem_bot.2 (Prod.ext h1' h0)
    · refine eq_bot_iff.2 (inf_le_right.trans (iSup₂_le fun j hj => ?_))
      rcases fin_two_cases j with rfl | rfl <;> simp at hj
  almostDirect i j h g hg x hx := by
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp at h
    rw [mem_prodFactor_one] at hg
    rw [mem_prodFactor_zero] at hx
    have : g * x * g⁻¹ * x⁻¹ = 1 := Prod.ext (by simp [hg]) (by simp [hx])
    rw [this]
    exact one_mem _

/-- `F₂ × ℤ = F(Fin 2) × F(Unit)` combed by its free factors `F₂` and `ℤ`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.7.2, p. 380. -/
def combF2xZ : FreeCombing (FreeGroup (Fin 2) × FreeGroup Unit) 2 :=
  prodFreeCombing (Fin 2) Unit

/-- The shifted lower central series `γ_k = lowerCentralSeries (k - 1)` of a group with
`γ₃ = 1` is an N-series. -/
def lcsNSeries (G : Type*) [Group G] (h : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) :
    NSeries G where
  series k := (⊤ : Subgroup G).lowerCentralSeries (k - 1)
  one_eq_top := rfl
  antitone a b hab := Subgroup.lowerCentralSeries_antitone _ (by omega)
  commutator_le p q := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa using Subgroup.commutator_le_right _ _
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simpa using Subgroup.commutator_le_left _ _
    by_cases h11 : p = 1 ∧ q = 1
    · obtain ⟨rfl, rfl⟩ := h11
      exact le_rfl
    have h2 : ⁅(⊤ : Subgroup G).lowerCentralSeries 1, ⊤⁆ = ⊥ := h
    refine le_of_eq_of_le ?_ bot_le
    rw [eq_bot_iff, ← h2]
    rcases Nat.lt_or_ge 1 q with hq2 | hq2
    · rw [Subgroup.commutator_comm]
      exact Subgroup.commutator_mono
        (Subgroup.lowerCentralSeries_antitone _ (by omega)) le_top
    · exact Subgroup.commutator_mono
        (Subgroup.lowerCentralSeries_antitone _ (by omega)) le_top

open scoped commutatorElement in
private theorem q8_commutator_mem_center (g h : QuaternionGroup 2) :
    ⁅g, h⁆ ∈ Subgroup.center (QuaternionGroup 2) := by
  rw [Subgroup.mem_center_iff]
  revert g h
  decide

/-- `γ₃(Q₈) = 1`: `Q₈` has class at most two. -/
theorem q8_lowerCentralSeries_two :
    (⊤ : Subgroup (QuaternionGroup 2)).lowerCentralSeries 2 = ⊥ :=
  Subgroup.lowerCentralSeries_succ_eq_bot _ <| by
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_le.2 fun g _ h _ => q8_commutator_mem_center g h

/-- The lower central series `Q₈ = γ₁ ⊇ γ₂ = {±1} ⊇ γ₃ = 1` of the quaternion group, as an
N-series (the source's case `{Gᵢ} = {γᵢ}`).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.1.3, p. 353. -/
def quaternionNSeries : NSeries (QuaternionGroup 2) :=
  lcsNSeries _ q8_lowerCentralSeries_two

open scoped commutatorElement in
/-- Nondegeneracy: `G₂ = [Q₈, Q₈] ≠ 1` in `quaternionNSeries`. -/
theorem quaternionNSeries_two_ne_bot : quaternionNSeries.series 2 ≠ ⊥ := by
  intro h
  have hm : ⁅QuaternionGroup.a 1, QuaternionGroup.xa 0⁆ ∈ quaternionNSeries.series 2 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [h, Subgroup.mem_bot] at hm
  exact absurd hm (by decide)

end QT.Witnesses.GroupTheory.Nilpotent.Filtration

