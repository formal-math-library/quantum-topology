import Canon.Algebra.Vertex.Orbifold.Basic

noncomputable section

namespace QT.Witnesses.Algebra.Vertex.Orbifold.Basic

open Module

/-- The diagonal operator `x ↦ (a i x i)_i` on `Fin 3 → V`. -/
def diag {V : Type*} [AddCommGroup V] [Module ℚ V] (a : Fin 3 → ℚ) : End ℚ (Fin 3 → V) :=
  LinearMap.pi fun i => a i • LinearMap.proj i

/-- `diag a x i = a i • x i`. -/
theorem diag_apply {V : Type*} [AddCommGroup V] [Module ℚ V] (a : Fin 3 → ℚ) (x : Fin 3 → V)
    (i : Fin 3) : diag a x i = a i • x i := rfl

/-- Diagonal operators commute. -/
theorem commute_diag {V : Type*} [AddCommGroup V] [Module ℚ V] (a b : Fin 3 → ℚ) :
    Commute (diag a : End ℚ (Fin 3 → V)) (diag b) :=
  LinearMap.ext fun x => funext fun i => by
    simp only [Module.End.mul_apply, diag_apply]
    exact smul_comm _ _ _

/-- The coordinate lines of a product are independent. -/
theorem iSupIndep_range_single {ι : Type*} [DecidableEq ι] (φ : ι → Type*)
    [∀ i, AddCommGroup (φ i)] [∀ i, Module ℚ (φ i)] :
    iSupIndep fun i => LinearMap.range (LinearMap.single ℚ φ i) := fun i => by
  have h := LinearMap.disjoint_single_single ℚ φ {i} {j | j ≠ i}
    (Set.disjoint_singleton_left.2 fun h => h rfl)
  simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left, Set.mem_ofPred_eq] using h

/-- A diagonal operator with entries `±1` maps a coordinate line onto itself. -/
theorem map_range_single_diag {V : Type*} [AddCommGroup V] [Module ℚ V] (a : Fin 3 → ℚ)
    (ha : ∀ i, a i * a i = 1) (i : Fin 3) :
    (LinearMap.range (LinearMap.single ℚ (fun _ : Fin 3 => V) i)).map (diag a) =
      LinearMap.range (LinearMap.single ℚ (fun _ : Fin 3 => V) i) := by
  have hc : diag a ∘ₗ LinearMap.single ℚ (fun _ : Fin 3 => V) i =
      LinearMap.single ℚ (fun _ : Fin 3 => V) i ∘ₗ (a i • LinearMap.id) := by
    refine LinearMap.ext fun y => funext fun j => ?_
    by_cases hj : j = i
    · subst hj; simp [diag_apply]
    · simp [diag_apply, Pi.single_eq_of_ne hj]
  rw [← LinearMap.range_comp, hc, LinearMap.range_comp, LinearMap.range_eq_top.2, Submodule.map_top]
  exact fun y => ⟨a i • y, by simp [smul_smul, ha]⟩

/-- The Ising fusion coefficients `N_{ijk}` on `1, σ, ε` (`0, 1, 2`): `N_{ijk} = 1` exactly for
the permutations of `(1,1,1)`, `(1,σ,σ)`, `(1,ε,ε)`, `(σ,σ,ε)`, else `0`. -/
def isingFusion (i j l : Fin 3) : ℕ :=
  if (i = 1 ∧ j = 1 ∧ l ≠ 1) ∨ (i = 1 ∧ l = 1 ∧ j ≠ 1) ∨ (j = 1 ∧ l = 1 ∧ i ≠ 1) ∨
      (i ≠ 1 ∧ j ≠ 1 ∧ l ≠ 1 ∧ (i = 0) = (j = l)) then 1 else 0

/-- `σ × σ = 1 + ε`: the coefficients `N_{σσ1}`, `N_{σσσ}`, `N_{σσε}` are `1, 0, 1`. -/
theorem isingFusion_sigma_sigma :
    isingFusion 1 1 0 = 1 ∧ isingFusion 1 1 1 = 0 ∧ isingFusion 1 1 2 = 1 := by decide

/-- `ε × ε = 1` and `σ × ε = σ`. -/
theorem isingFusion_eps :
    isingFusion 2 2 0 = 1 ∧ isingFusion 2 2 2 = 0 ∧ isingFusion 1 2 1 = 1 ∧
      isingFusion 1 2 0 = 0 := by decide

/-- The conformal weights `h_1 = 0`, `h_σ = 1/16`, `h_ε = 1/2` of the `c = ½` minimal model. -/
def isingWeight : Fin 3 → ℚ := ![0, 1 / 16, 1 / 2]

/-- The Ising fusion coefficients are symmetric in the first two labels. -/
theorem isingFusion_comm : ∀ i j l, isingFusion i j l = isingFusion j i l := by decide +kernel

/-- The Ising fusion coefficients are symmetric in the last two labels. -/
theorem isingFusion_rotate : ∀ i j l, isingFusion i j l = isingFusion j l i := by decide +kernel

/-- `N_{1ii} = 1`. -/
theorem isingFusion_zero_self : ∀ i, isingFusion 0 i i = 1 := by decide +kernel

/-- `N_{1ij} = 0` for `i ≠ j`. -/
theorem isingFusion_zero_of_ne : ∀ i j : Fin 3, j ≠ i → isingFusion 0 i j = 0 := by
  decide +kernel

/-- The Ising fusion product is associative. -/
theorem isingFusion_assoc (i j l m : Fin 3) :
    ∑ᶠ n, isingFusion i j n * isingFusion n l m =
      ∑ᶠ n, isingFusion j l n * isingFusion i n m := by
  simp only [finsum_eq_sum_of_fintype, Fin.sum_univ_three]
  revert i j l m
  decide +kernel

/-- The modes `L_n` (`false`) and `L̄_n` (`true`). On the state `|r, s⟩` of the sector `i` they are
`L_n |r, s⟩ = (h_i + r) |r - n, s⟩` and `L̄_n |r, s⟩ = (h_i + s) |r, s - n⟩`; here they are written
on the coefficients `x i r s` of a formal series of such states. -/
def isingMode : Bool → ℤ → End ℚ (Fin 3 → ℤ → ℤ → ℚ)
  | false, n =>
    { toFun := fun x i r s => (isingWeight i + r + n) * x i (r + n) s
      map_add' := fun x y => funext fun i => funext fun r => funext fun s => by
        simp only [Pi.add_apply]; ring
      map_smul' := fun c x => funext fun i => funext fun r => funext fun s => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  | true, n =>
    { toFun := fun x i r s => (isingWeight i + s + n) * x i r (s + n)
      map_add' := fun x y => funext fun i => funext fun r => funext fun s => by
        simp only [Pi.add_apply]; ring
      map_smul' := fun c x => funext fun i => funext fun r => funext fun s => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

/-- The coefficients of `L_n x`. -/
theorem isingMode_false (n : ℤ) (x : Fin 3 → ℤ → ℤ → ℚ) (i : Fin 3) (r s : ℤ) :
    isingMode false n x i r s = (isingWeight i + r + n) * x i (r + n) s := rfl

/-- The coefficients of `L̄_n x`. -/
theorem isingMode_true (n : ℤ) (x : Fin 3 → ℤ → ℤ → ℚ) (i : Fin 3) (r s : ℤ) :
    isingMode true n x i r s = (isingWeight i + s + n) * x i r (s + n) := rfl

/-- `[L_m, L_n] = (m - n) L_{m+n}`, on both sides. -/
theorem isingMode_mul_sub (b : Bool) (m n : ℤ) :
    isingMode b m * isingMode b n - isingMode b n * isingMode b m =
      ((m - n : ℤ) : ℚ) • isingMode b (m + n) := by
  refine LinearMap.ext fun x => funext fun i => funext fun r => funext fun s => ?_
  cases b
  · have h : r + m + n = r + (m + n) := by ring
    have h' : r + n + m = r + (m + n) := by ring
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, isingMode_false, h, h']
    push_cast
    ring
  · have h : s + m + n = s + (m + n) := by ring
    have h' : s + n + m = s + (m + n) := by ring
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, isingMode_true, h, h']
    push_cast
    ring

/-- Left and right modes commute. -/
theorem commute_isingMode (m n : ℤ) : Commute (isingMode false m) (isingMode true n) :=
  LinearMap.ext fun x => funext fun i => funext fun r => funext fun s => by
    simp only [Module.End.mul_apply, isingMode_false, isingMode_true]; ring

/-- Operators that are scalar on each sector commute with the modes. -/
theorem commute_diag_isingMode (a : Fin 3 → ℚ) (b : Bool) (n : ℤ) :
    Commute (diag a) (isingMode b n) :=
  LinearMap.ext fun x => funext fun i => funext fun r => funext fun s => by
    cases b <;> simp only [Module.End.mul_apply, diag_apply, isingMode_false, isingMode_true,
      Pi.smul_apply, smul_eq_mul] <;> ring

/-- The modes do not mix the labels. -/
theorem isingMode_apply_eq_zero (b : Bool) (n : ℤ) {x : Fin 3 → ℤ → ℤ → ℚ} {j : Fin 3}
    (h : x j = 0) : isingMode b n x j = 0 := by
  refine funext fun r => funext fun s => ?_
  cases b <;> simp [isingMode_false, isingMode_true, h]

/-- A coordinate subspace consists of the families that vanish elsewhere. -/
theorem mem_range_single_iff (i : Fin 3) (x : Fin 3 → ℤ → ℤ → ℚ) :
    x ∈ LinearMap.range (LinearMap.single ℚ (fun _ : Fin 3 => ℤ → ℤ → ℚ) i) ↔
      ∀ j, j ≠ i → x j = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ j hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    refine LinearMap.mem_range.2 ⟨x i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj, h j hj]

/-- The diagonal sectors `H_{ii}`, which contain the state `|h_i, h_i⟩`; `H_{ij} = 0` for
`i ≠ j`. -/
def isingSector (p : Fin 3 × Fin 3) : Submodule ℚ (Fin 3 → ℤ → ℤ → ℚ) :=
  if p.1 = p.2 then LinearMap.range (LinearMap.single ℚ (fun _ : Fin 3 => ℤ → ℤ → ℚ) p.1) else ⊥

/-- The modes keep every sector. -/
theorem isingMode_mem (b : Bool) (n : ℤ) (p : Fin 3 × Fin 3) (x : Fin 3 → ℤ → ℤ → ℚ)
    (hx : x ∈ isingSector p) : isingMode b n x ∈ isingSector p := by
  by_cases hp : p.1 = p.2
  · rw [isingSector, if_pos hp, mem_range_single_iff] at hx ⊢
    exact fun j hj => isingMode_apply_eq_zero b n (hx j hj)
  · rw [isingSector, if_neg hp, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

/-- The state `|h_i, h_i⟩` of the sector `H_{ii}`. -/
def isingPrimary (i j : Fin 3) (r s : ℤ) : ℚ := if j = i ∧ r = 0 ∧ s = 0 then 1 else 0

/-- `|h_i, h_i⟩ ≠ 0`. -/
theorem isingPrimary_ne_zero (i : Fin 3) : isingPrimary i ≠ 0 := fun h => by
  simpa [isingPrimary] using congrFun (congrFun (congrFun h i) 0) 0

/-- `|h_i, h_i⟩` lies in `H_{ii}`. -/
theorem isingPrimary_mem (i : Fin 3) : isingPrimary i ∈ isingSector (i, i) := by
  rw [show isingSector (i, i) =
    LinearMap.range (LinearMap.single ℚ (fun _ : Fin 3 => ℤ → ℤ → ℚ) i) from if_pos rfl,
    mem_range_single_iff]
  exact fun j hj => funext fun r => funext fun s => by simp [isingPrimary, hj]

/-- The diagonal sectors are not zero. -/
theorem isingSector_ne_bot (i : Fin 3) : isingSector (i, i) ≠ ⊥ := fun h => by
  have hm := isingPrimary_mem i
  rw [h, Submodule.mem_bot] at hm
  exact isingPrimary_ne_zero i hm

/-- The modes kill the vacuum. -/
theorem isingMode_vacuum (b : Bool) (n : ℤ) : isingMode b n (isingPrimary 0) = 0 := by
  refine funext fun j => funext fun r => funext fun s => ?_
  cases b
  · rw [isingMode_false, isingPrimary]
    split_ifs with h
    · obtain ⟨rfl, h, -⟩ := h
      have h' : (r : ℚ) + n = 0 := by exact_mod_cast h
      simp [isingWeight, h']
    · simp
  · rw [isingMode_true, isingPrimary]
    split_ifs with h
    · obtain ⟨rfl, -, h⟩ := h
      have h' : (s : ℚ) + n = 0 := by exact_mod_cast h
      simp [isingWeight, h']
    · simp

/-- `h_j + r = 0` for an integer `r` only if `j` is the label `1` and `r = 0`. -/
theorem isingWeight_add_eq_zero {j : Fin 3} {r : ℤ} (h : isingWeight j + r = 0) :
    j = 0 ∧ r = 0 := by
  have h0 : isingWeight 0 = 0 := by simp [isingWeight]
  have h1 : isingWeight 1 = 1 / 16 := by simp [isingWeight]
  have h2 : isingWeight 2 = 1 / 2 := by simp [isingWeight]
  obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
  · rw [h0, zero_add] at h
    exact ⟨rfl, by exact_mod_cast h⟩
  · rw [h1] at h
    have h' : (16 * r + 1 : ℚ) = 0 := by linarith
    have h'' : 16 * r + 1 = 0 := by exact_mod_cast h'
    exact absurd h'' (by omega)
  · rw [h2] at h
    have h' : (2 * r + 1 : ℚ) = 0 := by linarith
    have h'' : 2 * r + 1 = 0 := by exact_mod_cast h'
    exact absurd h'' (by omega)

/-- Only the multiples of the vacuum are killed by `L₀` and `L̄₀`. -/
theorem eq_smul_isingPrimary (x : Fin 3 → ℤ → ℤ → ℚ) (h : ∀ b, isingMode b 0 x = 0) :
    x = x 0 0 0 • isingPrimary 0 := by
  refine funext fun j => funext fun r => funext fun s => ?_
  have hl : (isingWeight j + r) * x j r s = 0 := by
    simpa only [isingMode_false, Int.cast_zero, add_zero, Pi.zero_apply] using
      congrFun (congrFun (congrFun (h false) j) r) s
  have hr : (isingWeight j + s) * x j r s = 0 := by
    simpa only [isingMode_true, Int.cast_zero, add_zero, Pi.zero_apply] using
      congrFun (congrFun (congrFun (h true) j) r) s
  by_cases hc : j = 0 ∧ r = 0 ∧ s = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hc
    simp [isingPrimary]
  · have hx : x j r s = 0 := by
      by_contra hx
      obtain ⟨hj, hr'⟩ := isingWeight_add_eq_zero ((mul_eq_zero.1 hl).resolve_right hx)
      exact hc ⟨hj, hr', (isingWeight_add_eq_zero ((mul_eq_zero.1 hr).resolve_right hx)).2⟩
    simp [isingPrimary, hc, hx]

/-- A theory with the labels `1, σ, ε`, the fusion rules and the weights `h_i` of the critical Ising
model, and `H = ⊕_i H_{ii}`. It is not the Ising model itself: its central charge is `0`, not `½`,
and `L₀` is not bounded below. The primary states of the Ising model alone do not form a
`RationalCFT`, since the Virasoro relations have no nontrivial finite-dimensional representation. -/
def ising : RationalCFT ℚ (Fin 3) (Fin 3 → ℤ → ℤ → ℚ) where
  vacuum := 0
  conj i := i
  conj_vacuum := rfl
  fusion := isingFusion
  fusion_comm := isingFusion_comm
  fusion_rotate := isingFusion_rotate
  fusion_vacuum_conj := isingFusion_zero_self
  fusion_vacuum_of_ne := isingFusion_zero_of_ne
  fusion_assoc := isingFusion_assoc
  centralCharge _ := 0
  virasoro := isingMode
  virasoro_mul_sub b m n := by
    simp only [isingMode_mul_sub, zero_div, zero_mul, ite_self, zero_smul, add_zero]
  commute_virasoro := commute_isingMode
  virasoro_mem := isingMode_mem
  exists_sector_ne_bot i := ⟨⟨i, isingSector_ne_bot i⟩, ⟨i, isingSector_ne_bot i⟩⟩
  vacuumState := isingPrimary 0
  vacuumState_ne_zero := isingPrimary_ne_zero 0
  vacuumState_mem := isingPrimary_mem 0
  virasoro_vacuumState b n _ := isingMode_vacuum b n
  eq_smul_vacuumState x h :=
    ⟨x 0 0 0, eq_smul_isingPrimary x fun b => h b 0 (by norm_num)⟩
  sector := isingSector
  iSupIndep_sector p := by
    by_cases hp : p.1 = p.2
    · refine (iSupIndep_range_single (fun _ : Fin 3 => ℤ → ℤ → ℚ) p.1).mono_right
        (iSup₂_le fun q hq => ?_) |>.mono_left (if_pos hp).le
      by_cases hq' : q.1 = q.2
      · rw [isingSector, if_pos hq']
        exact le_iSup₂_of_le q.1 (fun h => hq (Prod.ext h (hq'.symm.trans (h.trans hp)))) le_rfl
      · rw [isingSector, if_neg hq']; exact bot_le
    · rw [isingSector, if_neg hp]; exact disjoint_bot_left
  iSup_sector := by
    rw [eq_top_iff, ← LinearMap.iSup_range_single ℚ (fun _ : Fin 3 => ℤ → ℤ → ℚ)]
    exact iSup_le fun i => le_iSup_of_le (i, i) (if_pos rfl).ge

/-- The Ising model has three labels, so it is not holomorphic. -/
theorem not_isHolomorphic_ising : ¬ ising.IsHolomorphic := fun h =>
  absurd ((h 1).trans (h 0).symm) (by decide)

/-- `L₀` acts on `|h_σ, h_σ⟩` by `1/16`. -/
theorem ising_L0_sigma :
    ising.virasoro false 0 (isingPrimary 1) = (1 / 16 : ℚ) • isingPrimary 1 := by
  refine funext fun j => funext fun r => funext fun s => ?_
  change isingMode false 0 (isingPrimary 1) j r s = _
  rw [isingMode_false]
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_zero, add_zero, isingPrimary]
  split_ifs with h
  · obtain ⟨rfl, rfl, -⟩ := h
    simp [isingWeight]
  · simp

/-- The `ℤ₂`-charges `(+, -, +)` of `1, σ, ε` under the spin flip `u ∈ ℤˣ`. -/
def flipCharge (u : ℤˣ) (i : Fin 3) : ℚ := if i = 1 then ((u : ℤ) : ℚ) else 1

/-- The charges are `±1`. -/
theorem flipCharge_mul_self (u : ℤˣ) (i : Fin 3) : flipCharge u i * flipCharge u i = 1 := by
  unfold flipCharge
  split_ifs
  · rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  · norm_num

/-- The spin flip on Ising states: `σ ↦ -σ`, `1` and `ε` fixed. -/
def flipRep : Representation ℚ ℤˣ (Fin 3 → ℤ → ℤ → ℚ) where
  toFun u := diag (flipCharge u)
  map_one' := LinearMap.ext fun x => funext fun i => by simp [diag_apply, flipCharge]
  map_mul' a b := LinearMap.ext fun x => funext fun i => funext fun r => funext fun s => by
    simp only [Module.End.mul_apply, diag_apply, flipCharge, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring

/-- The `ℤ₂` spin-flip symmetry `σ ↦ -σ` of the Ising model: it fixes every label (it is inner),
so the fusion rules hold trivially, and it commutes with the modes since it is a scalar on each
sector. -/
def isingFlip : ising.Symmetry ℤˣ where
  ρ := flipRep
  perm := 1
  perm_vacuum _ := rfl
  fusion_perm _ _ _ _ := rfl
  map_sector g i j := by
    change (isingSector (i, j)).map (diag (flipCharge g)) = isingSector (i, j)
    by_cases h : i = j
    · simp only [isingSector, if_pos h]
      exact map_range_single_diag _ (flipCharge_mul_self g) i
    · simp only [isingSector, if_neg h, Submodule.map_bot]
  commute_virasoro g b n := commute_diag_isingMode (flipCharge g) b n

/-- The spin flip is inner: it fixes every label. -/
theorem isInner_isingFlip : isingFlip.IsInner := fun _ => rfl

/-- The spin flip acts nontrivially on states: `σ ↦ -σ`. -/
theorem isingFlip_sigma : isingFlip.ρ (-1) (isingPrimary 1) = -isingPrimary 1 := by
  refine funext fun i => funext fun r => funext fun s => ?_
  change (diag (flipCharge (-1)) : End ℚ (Fin 3 → ℤ → ℤ → ℚ)) (isingPrimary 1) i r s = _
  by_cases h : i = 1
  · subst h; simp [diag_apply, flipCharge]
  · simp [diag_apply, flipCharge, isingPrimary, h]

/-- The `ℤ₂`-charges of the sector states: untwisted `1, σ, ε` have `(+, -, +)`, twisted
`μ, ψ, ψ̄` have `(+, -, -)`. -/
def twistCharge (g u : ℤˣ) (a : Fin 3) : ℚ :=
  if (g = 1 ∧ a = 1) ∨ (g ≠ 1 ∧ a ≠ 0) then ((u : ℤ) : ℚ) else 1

/-- The charges are `±1`. -/
theorem twistCharge_mul_self (g u : ℤˣ) (a : Fin 3) : twistCharge g u a * twistCharge g u a = 1 :=
  by
  unfold twistCharge
  split_ifs
  · rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  · norm_num

/-- The action of `ℤ₂` on `W = H_1 ⊕ H_{-1}`, by the charges in each sector. -/
def twistRep : Representation ℚ ℤˣ (ℤˣ → Fin 3 → ℚ) where
  toFun u := LinearMap.pi fun g => diag (twistCharge g u) ∘ₗ LinearMap.proj g
  map_one' := LinearMap.ext fun x => funext fun g => funext fun a => by
    simp [diag_apply, twistCharge]
  map_mul' u v := LinearMap.ext fun x => funext fun g => funext fun a => by
    simp only [LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
      Function.eval, Module.End.mul_apply, diag_apply, twistCharge]
    split_ifs <;> push_cast <;> ring

/-- The twisted sectors of the `ℤ₂` orbifold of the Ising model: `H_1 = ⟨1, σ, ε⟩` and
`H_{-1} = ⟨μ, ψ, ψ̄⟩` (ground states, weights `(1/16, 1/16)`, `(1/2, 0)`, `(0, 1/2)`), with the
spin flip acting by the charges `(+, -, +)` and `(+, -, -)`. -/
def isingZ2 : Orbifold.TwistedSectors ℚ ℤˣ (ℤˣ → Fin 3 → ℚ) where
  ρ := twistRep
  sector g := LinearMap.range (LinearMap.single ℚ (fun _ : ℤˣ => Fin 3 → ℚ) g)
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_range_single _) (LinearMap.iSup_range_single ℚ _)
  map_sector g h := by
    rw [mul_comm h g, mul_inv_cancel_right, ← LinearMap.range_comp]
    have hc : twistRep h ∘ₗ LinearMap.single ℚ (fun _ : ℤˣ => Fin 3 → ℚ) g =
        LinearMap.single ℚ (fun _ : ℤˣ => Fin 3 → ℚ) g ∘ₗ diag (twistCharge g h) := by
      refine LinearMap.ext fun y => funext fun g' => ?_
      by_cases hg : g' = g
      · subst hg; simp [twistRep]
      · simp [twistRep, Pi.single_eq_of_ne hg]
    rw [hc, LinearMap.range_comp, LinearMap.range_eq_top.2, Submodule.map_top]
    exact fun y => ⟨diag (twistCharge g h) y, funext fun a => by
      simp only [diag_apply, smul_smul, twistCharge_mul_self, one_smul]⟩

/-- The disorder field `μ` (twisted ground state) survives the orbifold projection. -/
theorem mu_mem_hilbertSpace : Pi.single (-1) (Pi.single 0 1) ∈ isingZ2.hilbertSpace :=
  fun u => funext fun g => funext fun a => by
    by_cases hg : g = -1
    · subst hg; by_cases ha : a = 0
      · subst ha; simp [isingZ2, twistRep, diag_apply, twistCharge]
      · simp [isingZ2, twistRep, diag_apply, Pi.single_eq_of_ne ha]
    · simp [isingZ2, twistRep, diag_apply, Pi.single_eq_of_ne hg]

/-- The spin field `σ` (untwisted, odd) is projected out. -/
theorem sigma_not_mem_hilbertSpace : Pi.single 1 (Pi.single 1 1) ∉ isingZ2.hilbertSpace :=
  fun h => by
    have := congrFun (congrFun (h (-1)) 1) 1
    simp [isingZ2, twistRep, diag_apply, twistCharge] at this
    norm_num at this

end QT.Witnesses.Algebra.Vertex.Orbifold.Basic

