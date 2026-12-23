import Canon.RepresentationTheory.Soergel.HodgeTheory.LinearAlgebra
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace LefschetzSanity

section Generic

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Any map is a bijection between two zero subspaces. -/
theorem bijOn_of_eq_bot (f : Module.End ℝ H) {p q : Submodule ℝ H} (hp : p = ⊥) (hq : q = ⊥) :
    Set.BijOn ⇑f (p : Set H) q := by
  rw [hp, hq, Submodule.bot_coe, Set.bijOn_singleton]
  exact map_zero f

/-- `f ^ 0` is a bijection of each graded piece onto itself. -/
theorem bijOn_pow_zero (f : Module.End ℝ H) (𝒢 : ℤ → Submodule ℝ H) {n m : ℤ} (h : n = m) :
    Set.BijOn ⇑(f ^ 0) (𝒢 n : Set H) (𝒢 m) := by
  subst h
  rw [pow_zero]
  exact Set.bijOn_id _

/-- Every submodule of the zero subspace is zero. -/
theorem submodule_eq_bot {p : Submodule ℝ H} (hp : p = ⊥) (q : Submodule ℝ p) : q = ⊥ := by
  rw [eq_bot_iff]
  intro x _
  rw [Submodule.mem_bot]
  exact Subtype.ext ((Submodule.eq_bot_iff p).mp hp _ x.2)

/-- Every quadratic form on a submodule of the zero subspace is positive definite. -/
theorem posDef_of_eq_bot {p : Submodule ℝ H} (hp : p = ⊥) {q : Submodule ℝ p}
    (Q : QuadraticMap ℝ q ℝ) : Q.PosDef := by
  intro x hx
  exfalso
  apply hx
  exact Subtype.ext (Subtype.ext ((Submodule.eq_bot_iff p).mp hp _ x.1.2))

/-- Every bilinear form on the zero subspace is non-degenerate. -/
theorem nondegenerate_of_eq_bot {p : Submodule ℝ H} (hp : p = ⊥)
    (B : LinearMap.BilinForm ℝ p) : B.Nondegenerate :=
  And.intro (fun x _ => Subtype.ext ((Submodule.eq_bot_iff p).mp hp _ x.2))
    (fun y _ => Subtype.ext ((Submodule.eq_bot_iff p).mp hp _ y.2))

/-- An element of a submodule of a submodule is non-zero if its value in `H` is. -/
theorem ne_zero_of_val {p : Submodule ℝ H} {q : Submodule ℝ p} (x : q)
    (h : ((x : p) : H) ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h rfl

/-- The value of the Lefschetz form. -/
theorem lefschetzForm_apply' (B : LinearMap.BilinForm ℝ H) (𝒢 : ℤ → Submodule ℝ H)
    (L : Module.End ℝ H) (i : ℕ) (x y : 𝒢 (-(i : ℤ))) :
    B.lefschetzForm 𝒢 L i x y = B x ((L ^ i) y) := rfl

/-- The value of the signed Lefschetz form on a primitive vector. -/
theorem hodgeRiemann_apply (B : LinearMap.BilinForm ℝ H) (𝒢 : ℤ → Submodule ℝ H)
    (L : Module.End ℝ H) (i : ℕ) (s : ℝ) (x : L.primitiveSubspace 𝒢 i) :
    (s • LinearMap.BilinMap.toQuadraticMap (LinearMap.BilinForm.restrict
      (B.lefschetzForm 𝒢 L i) (L.primitiveSubspace 𝒢 i))) x =
      s * B ((x : 𝒢 (-(i : ℤ))) : H) ((L ^ i) ((x : 𝒢 (-(i : ℤ))) : H)) := rfl

/-- The quadratic form of the `i`-th Lefschetz form takes `x ∈ H^{-i}` to
`B x (L^i x)`. -/
theorem standardSign_apply (B : LinearMap.BilinForm ℝ H) (𝒢 : ℤ → Submodule ℝ H)
    (L : Module.End ℝ H) (i : ℕ) (x : 𝒢 (-(i : ℤ))) :
    LinearMap.BilinMap.toQuadraticMap (B.lefschetzForm 𝒢 L i) x = B x ((L ^ i) x) := rfl

/-- For the zero operator every primitive subspace is the whole of `H^{-i}` (`L^{i+1} = 0`).
Catalogue: rt-def-primitive-subspace-2. -/
theorem primitiveSubspace_zero_eq_top (𝒢 : ℤ → Submodule ℝ H) (i : ℕ) :
    (0 : Module.End ℝ H).primitiveSubspace 𝒢 i = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [Module.End.primitiveSubspace, LinearMap.mem_ker, LinearMap.domRestrict_apply,
    zero_pow (by omega : i + 1 ≠ 0), LinearMap.zero_apply]

/-- The Lefschetz form on `H^0` is the restriction of `⟨-,-⟩`.
Catalogue: rt-def-lefschetz-form-2. -/
theorem lefschetzForm_zero_apply (B : LinearMap.BilinForm ℝ H) (𝒢 : ℤ → Submodule ℝ H)
    (L : Module.End ℝ H) (x y : 𝒢 (-((0 : ℕ) : ℤ))) :
    B.lefschetzForm 𝒢 L 0 x y = B x y := by
  show B (x : H) ((L ^ 0) (y : H)) = B x y
  rw [pow_zero, Module.End.one_apply]

/-- Shifted hard Lefschetz with `d = 0` is hard Lefschetz.
Catalogue: rt-def-shifted-primitive-decomposition. -/
theorem isShiftedHardLefschetz_zero_iff (𝒢 : ℤ → Submodule ℝ H) (L : Module.End ℝ H) :
    L.IsShiftedHardLefschetz 𝒢 0 ↔ L.IsHardLefschetz 𝒢 := by
  simp only [Module.End.IsShiftedHardLefschetz, Module.End.IsHardLefschetz, neg_zero, zero_sub,
    zero_add]

/-- With `d = 0` the shifted primitive space `Q_L^{-i}` is the primitive subspace `P_L^{-i}`.
Catalogue: rt-def-shifted-primitive-decomposition. -/
theorem shiftedPrimitiveSubspace_zero (𝒢 : ℤ → Submodule ℝ H) (L : Module.End ℝ H) (i : ℕ) :
    L.shiftedPrimitiveSubspace 𝒢 0 (-(i : ℤ)) = L.primitiveSubspace 𝒢 i := by
  have h : -(i : ℤ) ≤ -0 := by omega
  have e : (-0 - -(i : ℤ)).toNat = i := by simp
  rw [Module.End.shiftedPrimitiveSubspace, if_pos h, Module.End.primitiveSubspace, e]

/-- Above degree `-d` the shifted primitive spaces vanish: `Q_L^{-d-i} = 0` for `i < 0`.
Catalogue: rt-def-shifted-primitive-decomposition. -/
theorem shiftedPrimitiveSubspace_eq_bot (𝒢 : ℤ → Submodule ℝ H) (L : Module.End ℝ H)
    {d n : ℤ} (h : -d < n) : L.shiftedPrimitiveSubspace 𝒢 d n = ⊥ := by
  rw [Module.End.shiftedPrimitiveSubspace, if_neg (not_le.mpr h)]

/-- For `L` of degree two, the summand `L^j Q_L^{m-2j}` lies in `H^m`.
Catalogue: rt-def-shifted-primitive-decomposition. -/
theorem shiftedPrimitiveSummand_le (𝒢 : ℤ → Submodule ℝ H) (L : Module.End ℝ H)
    (hL : ∀ n : ℤ, ∀ x ∈ 𝒢 n, L x ∈ 𝒢 (n + 2)) (d m : ℤ) (j : ℕ) :
    L.shiftedPrimitiveSummand 𝒢 d m j ≤ 𝒢 m := by
  have key : ∀ (j : ℕ) (n : ℤ), ∀ x ∈ 𝒢 n, (L ^ j) x ∈ 𝒢 (n + 2 * j) := by
    intro j
    induction j with
    | zero => intro n x hx; simpa using hx
    | succ j ih =>
      intro n x hx
      rw [pow_succ', Module.End.mul_apply,
        show n + 2 * ((j + 1 : ℕ) : ℤ) = n + 2 * j + 2 by push_cast; ring]
      exact hL _ _ (ih n x hx)
  rintro _ ⟨y, -, rfl⟩
  simpa using key j (m - 2 * j) y.1 y.2

/-- Degenerate: the zero grading satisfies the Hodge–Riemann relations for every form and every
operator (`j = 0`, `ε = 1`; every primitive subspace is zero).
Catalogue: rt-def-hodge-riemann-bilinear-relations. -/
theorem bot_isHodgeRiemann (B : LinearMap.BilinForm ℝ H) (L : Module.End ℝ H) :
    B.IsHodgeRiemann (fun _ : ℤ => (⊥ : Submodule ℝ H)) L :=
  ⟨fun _ => bijOn_of_eq_bot _ rfl rfl, 0, Or.inl ⟨rfl, fun _ _ => rfl⟩, 1, Or.inl rfl,
    fun _ => ⟨fun _ => posDef_of_eq_bot rfl _, fun _ => submodule_eq_bot rfl _⟩⟩

/-- Degenerate: the zero grading satisfies the Hodge–Riemann relations with the standard sign
for every form and every operator (it has no non-zero degree).
Catalogue: rt-def-hodge-riemann-relations-standard-sign. -/
theorem bot_isHodgeRiemannStandardSign (B : LinearMap.BilinForm ℝ H) (L : Module.End ℝ H) :
    B.IsHodgeRiemannStandardSign (fun _ : ℤ => (⊥ : Submodule ℝ H)) L :=
  ⟨bot_isHodgeRiemann B L, fun _ hne _ => absurd rfl hne⟩

end Generic

/-- The grading of `Fin m → ℝ` with the `k`-th coordinate in degree `deg k`. -/
def gr {m : ℕ} (deg : Fin m → ℤ) (n : ℤ) : Submodule ℝ (Fin m → ℝ) where
  carrier := {x | ∀ k, deg k ≠ n → x k = 0}
  add_mem' := fun ha hb k hk => by simp [ha k hk, hb k hk]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hx k hk => by simp [hx k hk]

/-- Membership in `gr deg n`. -/
theorem mem_gr {m : ℕ} {deg : Fin m → ℤ} {n : ℤ} {x : Fin m → ℝ} :
    x ∈ gr deg n ↔ ∀ k, deg k ≠ n → x k = 0 := Iff.rfl

/-- A degree carrying no coordinate is zero. -/
theorem gr_eq_bot {m : ℕ} {deg : Fin m → ℤ} {n : ℤ} (h : ∀ k, deg k ≠ n) : gr deg n = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  funext k
  exact (mem_gr.mp hx) k (h k)

/-- One coordinate, in degree `-1`. -/
def deg1 : Fin 1 → ℤ := ![-1]

/-- Degrees `(-1, 1)` (the cohomology of `ℙ¹`, shifted). -/
def deg2 : Fin 2 → ℤ := ![-1, 1]

/-- Degrees `(-2, 0, 2, 0)` (the cohomology of `ℙ¹ × ℙ¹`, shifted). -/
def deg4 : Fin 4 → ℤ := ![-2, 0, 2, 0]

/-- `e₀ ↦ e₁ ↦ e₂ ↦ 0`, `e₃ ↦ 0`. -/
def exL : Module.End ℝ (Fin 4 → ℝ) where
  toFun x := ![0, x 0, x 1, 0]
  map_add' x y := by funext k; fin_cases k <;> simp
  map_smul' c x := by funext k; fin_cases k <;> simp

/-- The value of `exL`. -/
theorem exL_apply (x : Fin 4 → ℝ) : exL x = ![0, x 0, x 1, 0] := rfl

/-- `L² x = x₀ e₂`. -/
theorem exL_sq (x : Fin 4 → ℝ) : (exL ^ 2) x = ![0, 0, x 0, 0] := by
  rw [pow_two, Module.End.mul_apply, exL_apply, exL_apply]
  funext k; fin_cases k <;> simp

/-- `L³ = 0`. -/
theorem exL_cube : exL ^ 3 = 0 := by
  apply LinearMap.ext
  intro x
  rw [pow_succ, Module.End.mul_apply, exL_sq, exL_apply, LinearMap.zero_apply]
  funext k; fin_cases k <;> simp

/-- `⟨x, y⟩ = a (x₀y₂ + x₁y₁ + x₂y₀) + c x₃y₃`. -/
def exB (a c : ℝ) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => a * (x 0 * y 2 + x 1 * y 1 + x 2 * y 0) + c * (x 3 * y 3))
    (fun x x' y => by simp only [Pi.add_apply]; ring)
    (fun r x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring)
    (fun r x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The value of `exB`. -/
theorem exB_apply (a c : ℝ) (x y : Fin 4 → ℝ) :
    exB a c x y = a * (x 0 * y 2 + x 1 * y 1 + x 2 * y 0) + c * (x 3 * y 3) := rfl

/-- The third entry of a vector of length four. -/
theorem vec4_two (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl

/-- The fourth entry of a vector of length four. -/
theorem vec4_three (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

/-- `e₀ ∈ H^{-2}`. -/
theorem e0_mem : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ gr deg4 (-((2 : ℕ) : ℤ)) := by
  rw [mem_gr]; intro k hk; fin_cases k <;> simp [deg4] at hk ⊢

/-- The zero graded space is both even and odd.
Catalogue: rt-def-even-odd-graded-vector-space. -/
theorem bot_isEvenGrading_and_isOddGrading :
    DirectSum.IsEvenGrading (fun _ : ℤ => (⊥ : Submodule ℝ (Fin 1 → ℝ))) ∧
      DirectSum.IsOddGrading (fun _ : ℤ => (⊥ : Submodule ℝ (Fin 1 → ℝ))) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- A space in degrees `-1, 1` (the shifted cohomology of `ℙ¹`) is odd.
Catalogue: rt-def-even-odd-graded-vector-space. -/
theorem deg2_isOddGrading : DirectSum.IsOddGrading (gr deg2) := by
  intro n hn
  obtain ⟨r, rfl⟩ := hn
  apply gr_eq_bot
  intro k
  fin_cases k <;> simp [deg2] <;> omega

/-- A space with `H^{-1} ≠ 0` is not even.
Catalogue: rt-def-even-odd-graded-vector-space. -/
theorem deg2_not_isEvenGrading : ¬ DirectSum.IsEvenGrading (gr deg2) := by
  intro h
  have hm : (![1, 0] : Fin 2 → ℝ) ∈ gr deg2 (-1) := by
    rw [mem_gr]; intro k hk; fin_cases k <;> simp [deg2] at hk ⊢
  rw [h (-1) ⟨-1, by norm_num⟩, Submodule.mem_bot] at hm
  simpa using congrFun hm 0

/-- A space in degrees `-2, 0, 2` is even.
Catalogue: rt-def-even-odd-graded-vector-space. -/
theorem deg4_isEvenGrading : DirectSum.IsEvenGrading (gr deg4) := by
  intro n hn
  obtain ⟨r, rfl⟩ := hn
  apply gr_eq_bot
  intro k
  fin_cases k <;> simp [deg4] <;> omega

/-- The Lefschetz operator of `ℙ¹ × ℙ¹` satisfies hard Lefschetz (`L² : H^{-2} ≅ H^2`).
Catalogue: rt-def-hard-lefschetz-theorem. -/
theorem ex_isHardLefschetz : exL.IsHardLefschetz (gr deg4) := by
  intro i
  match i with
  | 0 => exact bijOn_pow_zero _ _ (by simp)
  | 1 =>
    exact bijOn_of_eq_bot _ (gr_eq_bot (by intro k; fin_cases k <;> simp [deg4]))
      (gr_eq_bot (by intro k; fin_cases k <;> simp [deg4]))
  | 2 =>
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · rw [SetLike.mem_coe, mem_gr] at hx ⊢
      intro k hk
      rw [exL_sq]
      fin_cases k <;> simp [deg4] at hk ⊢
    · rw [SetLike.mem_coe, mem_gr] at hx hy
      rw [exL_sq, exL_sq] at hxy
      have h0 : x 0 = y 0 := by simpa using congrFun hxy 2
      have hx1 := hx 1 (by simp [deg4])
      have hx2 := hx 2 (by simp [deg4])
      have hx3 := hx 3 (by simp [deg4])
      have hy1 := hy 1 (by simp [deg4])
      have hy2 := hy 2 (by simp [deg4])
      have hy3 := hy 3 (by simp [deg4])
      funext k; fin_cases k <;> simp [h0, hx1, hx2, hx3, hy1, hy2, hy3]
    · rw [SetLike.mem_coe, mem_gr] at hy
      have hy0 := hy 0 (by simp [deg4])
      have hy1 := hy 1 (by simp [deg4])
      have hy3 := hy 3 (by simp [deg4])
      refine ⟨![y 2, 0, 0, 0], ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_gr]; intro k hk; fin_cases k <;> simp [deg4] at hk ⊢
      · rw [exL_sq]; funext k; fin_cases k <;> simp [hy0, hy1, hy3]
  | i + 3 =>
    exact bijOn_of_eq_bot _ (gr_eq_bot (by intro k; fin_cases k <;> simp [deg4] <;> omega))
      (gr_eq_bot (by intro k; fin_cases k <;> simp [deg4] <;> omega))

/-- A non-zero space in degree `-1` alone, with `L = 0`, fails hard Lefschetz.
Catalogue: rt-def-hard-lefschetz-theorem. -/
theorem deg1_not_isHardLefschetz :
    ¬ (0 : Module.End ℝ (Fin 1 → ℝ)).IsHardLefschetz (gr deg1) := by
  intro h
  have hm : (![1] : Fin 1 → ℝ) ∈ (gr deg1 (-((1 : ℕ) : ℤ)) : Set (Fin 1 → ℝ)) := by
    rw [SetLike.mem_coe, mem_gr]; intro k hk; fin_cases k; simp [deg1] at hk
  have h1 := (h 1).injOn hm (Submodule.zero_mem _) (by simp)
  simpa using congrFun h1 0

/-- The same space satisfies hard Lefschetz shifted by `d = 1`.
Catalogue: rt-def-shifted-primitive-decomposition. -/
theorem deg1_isShiftedHardLefschetz :
    (0 : Module.End ℝ (Fin 1 → ℝ)).IsShiftedHardLefschetz (gr deg1) 1 := by
  intro i
  match i with
  | 0 => exact bijOn_pow_zero _ _ (by simp)
  | i + 1 =>
    exact bijOn_of_eq_bot _ (gr_eq_bot (by intro k; fin_cases k; simp [deg1]; omega))
      (gr_eq_bot (by intro k; fin_cases k; simp [deg1]))

/-- For `ℙ¹ × ℙ¹`, `P^{-2} = H^{-2}` (`L³ = 0`) although `L² ≠ 0` on `H^{-2}`.
Catalogue: rt-def-primitive-subspace-2. -/
theorem ex_primitiveSubspace_two : exL.primitiveSubspace (gr deg4) 2 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [Module.End.primitiveSubspace, LinearMap.mem_ker, LinearMap.domRestrict_apply]
  show (exL ^ 3) (x : Fin 4 → ℝ) = 0
  rw [exL_cube, LinearMap.zero_apply]

/-- For `ℙ¹ × ℙ¹`, `P^0 = ker(L) ∩ H^0` is the line `x₁ = 0` (spanned by `e₃`).
Catalogue: rt-def-primitive-subspace-2. -/
theorem ex_mem_primitiveSubspace_zero (x : gr deg4 (-((0 : ℕ) : ℤ))) :
    x ∈ exL.primitiveSubspace (gr deg4) 0 ↔ (x : Fin 4 → ℝ) 1 = 0 := by
  have hx0 : (x : Fin 4 → ℝ) 0 = 0 := (mem_gr.mp x.2) 0 (by simp [deg4])
  rw [Module.End.primitiveSubspace, LinearMap.mem_ker, LinearMap.domRestrict_apply, zero_add,
    pow_one, exL_apply]
  constructor
  · intro h; simpa using congrFun h 2
  · intro h; funext k; fin_cases k <;> simp [hx0, h]

/-- For `ℙ¹ × ℙ¹`, `(e₀, e₀)_L^{-2} = ⟨e₀, L² e₀⟩ = a`.
Catalogue: rt-def-lefschetz-form-2. -/
theorem ex_lefschetzForm_two (a c : ℝ) :
    (exB a c).lefschetzForm (gr deg4) exL 2 ⟨_, e0_mem⟩ ⟨_, e0_mem⟩ = a := by
  rw [lefschetzForm_apply']
  simp [exB_apply, exL_sq]

/-- `ℙ¹ × ℙ¹` with `⟨-,-⟩ = ±(x₀y₂ + x₁y₁ + x₂y₀ - x₃y₃)` satisfies the Hodge–Riemann
relations (with `ε = ∓1`; the sign alternates between `P^{-2}` and `P^0`).
Catalogue: rt-def-hodge-riemann-bilinear-relations. -/
theorem ex_isHodgeRiemann (a : ℝ) (ha : a = 1 ∨ a = -1) :
    (exB a (-a)).IsHodgeRiemann (gr deg4) exL := by
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  refine ⟨ex_isHardLefschetz, 0, Or.inl ⟨rfl, deg4_isEvenGrading⟩, -a,
    by rcases ha with rfl | rfl <;> norm_num, fun i => ?_⟩
  match i with
  | 0 =>
    refine ⟨fun _ => ?_, fun h => by obtain ⟨r, hr⟩ := h; omega⟩
    rintro ⟨⟨x, hx⟩, hxP⟩ hne
    rw [hodgeRiemann_apply]
    have hx0 : x 0 = 0 := (mem_gr.mp hx) 0 (by simp [deg4])
    have hx2 : x 2 = 0 := (mem_gr.mp hx) 2 (by simp [deg4])
    have hx1 : x 1 = 0 := by simpa [exL_apply] using congrFun (LinearMap.mem_ker.mp hxP) 2
    have hx3 : x 3 ≠ 0 := by
      intro h3
      apply hne
      apply Subtype.ext; apply Subtype.ext
      funext k; fin_cases k <;> simp [hx0, hx1, hx2, h3]
    have h3 : 0 < x 3 * x 3 := mul_self_pos.mpr hx3
    have key : a * a * (x 3 * x 3) = x 3 * x 3 := by rw [ha2, one_mul]
    simp only [exB_apply, pow_zero, Module.End.one_apply, hx0, hx1, hx2]
    norm_num
    nlinarith [key, h3]
  | 1 =>
    exact ⟨fun h => by obtain ⟨r, hr⟩ := h; omega,
      fun _ => submodule_eq_bot (gr_eq_bot (by intro k; fin_cases k <;> simp [deg4])) _⟩
  | 2 =>
    refine ⟨fun _ => ?_, fun h => by obtain ⟨r, hr⟩ := h; omega⟩
    rintro ⟨⟨x, hx⟩, hxP⟩ hne
    rw [hodgeRiemann_apply]
    have hx1 : x 1 = 0 := (mem_gr.mp hx) 1 (by simp [deg4])
    have hx2 : x 2 = 0 := (mem_gr.mp hx) 2 (by simp [deg4])
    have hx3 : x 3 = 0 := (mem_gr.mp hx) 3 (by simp [deg4])
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hne
      apply Subtype.ext; apply Subtype.ext
      funext k; fin_cases k <;> simp [h0, hx1, hx2, hx3]
    have h0 : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    have key : a * a * (x 0 * x 0) = x 0 * x 0 := by rw [ha2, one_mul]
    simp only [exB_apply, exL_sq, hx1, hx2, hx3]
    norm_num [vec4_two, vec4_three]
    nlinarith [key, h0]
  | i + 3 =>
    have hb : gr deg4 (-((i + 3 : ℕ) : ℤ)) = ⊥ :=
      gr_eq_bot (by intro k; fin_cases k <;> simp [deg4] <;> omega)
    exact ⟨fun _ => posDef_of_eq_bot hb _, fun _ => submodule_eq_bot hb _⟩

/-- With `⟨-,-⟩ = x₀y₂ + x₁y₁ + x₂y₀ + x₃y₃` the Lefschetz forms are positive on both `P^{-2}`
and `P^0`, so the alternating sign fails: no Hodge–Riemann relations.
Catalogue: rt-def-hodge-riemann-bilinear-relations. -/
theorem ex_not_isHodgeRiemann : ¬ (exB 1 1).IsHodgeRiemann (gr deg4) exL := by
  rintro ⟨-, j, hj, ε, -, h⟩
  have hj0 : j = 0 := by
    rcases hj with ⟨hj, -⟩ | ⟨-, hodd⟩
    · exact hj
    · exfalso
      have hm : (![0, 1, 0, 0] : Fin 4 → ℝ) ∈ gr deg4 0 := by
        rw [mem_gr]; intro k hk; fin_cases k <;> simp [deg4] at hk ⊢
      rw [hodd 0 ⟨0, by simp⟩, Submodule.mem_bot] at hm
      simpa using congrFun hm 1
  subst hj0
  have e3_mem : (![0, 0, 0, 1] : Fin 4 → ℝ) ∈ gr deg4 (-((0 : ℕ) : ℤ)) := by
    rw [mem_gr]; intro k hk; fin_cases k <;> simp [deg4] at hk ⊢
  have e3_prim : (⟨_, e3_mem⟩ : gr deg4 (-((0 : ℕ) : ℤ))) ∈
      exL.primitiveSubspace (gr deg4) 0 := by
    rw [Module.End.primitiveSubspace, LinearMap.mem_ker, LinearMap.domRestrict_apply, zero_add,
      pow_one, exL_apply]
    funext k; fin_cases k <;> simp
  have e0_prim : (⟨_, e0_mem⟩ : gr deg4 (-((2 : ℕ) : ℤ))) ∈
      exL.primitiveSubspace (gr deg4) 2 := by
    rw [ex_primitiveSubspace_two]; exact Submodule.mem_top
  have h0 := (h 0).1 ⟨0, by simp⟩ ⟨⟨_, e3_mem⟩, e3_prim⟩
    (ne_zero_of_val _ (by intro h'; simpa using congrFun h' 3))
  have h2 := (h 2).1 ⟨-1, by norm_num⟩ ⟨⟨_, e0_mem⟩, e0_prim⟩
    (ne_zero_of_val _ (by intro h'; simpa using congrFun h' 0))
  rw [hodgeRiemann_apply] at h0 h2
  norm_num [exB_apply, exL_sq, vec4_two, vec4_three] at h0 h2
  linarith

/-- Test (Hodge–Riemann forces non-degenerate Lefschetz forms), on `ℙ¹ × ℙ¹`: every
Lefschetz form `(-,-)_L^{-i}` is non-degenerate.
Catalogue: rt-def-hodge-riemann-bilinear-relations. -/
theorem ex_lefschetzForm_nondegenerate (i : ℕ) :
    ((exB 1 (-1)).lefschetzForm (gr deg4) exL i).Nondegenerate := by
  match i with
  | 0 =>
    have e1 : (![0, 1, 0, 0] : Fin 4 → ℝ) ∈ gr deg4 (-((0 : ℕ) : ℤ)) := by
      rw [mem_gr]; intro k hk; fin_cases k <;> simp [deg4] at hk ⊢
    have e3 : (![0, 0, 0, 1] : Fin 4 → ℝ) ∈ gr deg4 (-((0 : ℕ) : ℤ)) := by
      rw [mem_gr]; intro k hk; fin_cases k <;> simp [deg4] at hk ⊢
    have key : ∀ x : gr deg4 (-((0 : ℕ) : ℤ)),
        (x : Fin 4 → ℝ) 1 = 0 → (x : Fin 4 → ℝ) 3 = 0 → x = 0 := by
      intro x h1 h3
      have hx0 := (mem_gr.mp x.2) 0 (by simp [deg4])
      have hx2 := (mem_gr.mp x.2) 2 (by simp [deg4])
      apply Subtype.ext; funext k; fin_cases k <;> simp [h1, h3, hx0, hx2]
    refine And.intro (fun x hx => key x ?_ ?_) (fun x hx => key x ?_ ?_)
    · simpa [lefschetzForm_apply', exB_apply] using hx ⟨_, e1⟩
    · simpa [lefschetzForm_apply', exB_apply] using hx ⟨_, e3⟩
    · simpa [lefschetzForm_apply', exB_apply] using hx ⟨_, e1⟩
    · simpa [lefschetzForm_apply', exB_apply] using hx ⟨_, e3⟩
  | 1 => exact nondegenerate_of_eq_bot (gr_eq_bot (by intro k; fin_cases k <;> simp [deg4])) _
  | 2 =>
    have key : ∀ x : gr deg4 (-((2 : ℕ) : ℤ)), (x : Fin 4 → ℝ) 0 = 0 → x = 0 := by
      intro x h0
      have hx1 := (mem_gr.mp x.2) 1 (by simp [deg4])
      have hx2 := (mem_gr.mp x.2) 2 (by simp [deg4])
      have hx3 := (mem_gr.mp x.2) 3 (by simp [deg4])
      apply Subtype.ext; funext k; fin_cases k <;> simp [h0, hx1, hx2, hx3]
    refine And.intro (fun x hx => key x ?_) (fun x hx => key x ?_)
    · simpa [lefschetzForm_apply', exB_apply, exL_sq] using hx ⟨_, e0_mem⟩
    · simpa [lefschetzForm_apply', exB_apply, exL_sq] using hx ⟨_, e0_mem⟩
  | i + 3 =>
    exact nondegenerate_of_eq_bot
      (gr_eq_bot (by intro k; fin_cases k <;> simp [deg4] <;> omega)) _

/-- `ℙ¹ × ℙ¹` with `⟨-,-⟩ = x₀y₂ + x₁y₁ + x₂y₀ - x₃y₃` satisfies the Hodge–Riemann relations
with the standard sign (`ε = -1`: positive on the lowest degree `H^{-2}`).
Catalogue: rt-def-hodge-riemann-relations-standard-sign. -/
theorem ex_isHodgeRiemannStandardSign :
    (exB 1 (-1)).IsHodgeRiemannStandardSign (gr deg4) exL := by
  refine ⟨ex_isHodgeRiemann 1 (Or.inl rfl), fun i hne hlow => ?_⟩
  match i with
  | 0 =>
    exfalso
    have hm := e0_mem
    rw [hlow (-((2 : ℕ) : ℤ)) (by norm_num), Submodule.mem_bot] at hm
    simpa using congrFun hm 0
  | 1 => exact absurd (gr_eq_bot (by intro k; fin_cases k <;> simp [deg4])) hne
  | 2 =>
    rintro ⟨x, hx⟩ hne'
    rw [standardSign_apply]
    have hx1 : x 1 = 0 := (mem_gr.mp hx) 1 (by simp [deg4])
    have hx2 : x 2 = 0 := (mem_gr.mp hx) 2 (by simp [deg4])
    have hx3 : x 3 = 0 := (mem_gr.mp hx) 3 (by simp [deg4])
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hne'
      apply Subtype.ext
      funext k; fin_cases k <;> simp [h0, hx1, hx2, hx3]
    simp only [exB_apply, exL_sq, hx1, hx2, hx3]
    norm_num [vec4_two, vec4_three]
    exact hx0
  | i + 3 => exact absurd (gr_eq_bot (by intro k; fin_cases k <;> simp [deg4] <;> omega)) hne

/-- With the form negated the Hodge–Riemann relations still hold (`ε = 1`) but not with the
standard sign: the Lefschetz form is negative on the lowest degree `H^{-2}`.
Catalogue: rt-def-hodge-riemann-relations-standard-sign. -/
theorem ex_neg_not_isHodgeRiemannStandardSign :
    (exB (-1) 1).IsHodgeRiemann (gr deg4) exL ∧
      ¬ (exB (-1) 1).IsHodgeRiemannStandardSign (gr deg4) exL := by
  have hHR := ex_isHodgeRiemann (-1) (Or.inr rfl)
  rw [neg_neg] at hHR
  refine ⟨hHR, ?_⟩
  rintro ⟨-, h⟩
  have hne : gr deg4 (-((2 : ℕ) : ℤ)) ≠ ⊥ := by
    intro hb
    have hm := e0_mem
    rw [hb, Submodule.mem_bot] at hm
    simpa using congrFun hm 0
  have hlow : ∀ m : ℤ, m < -((2 : ℕ) : ℤ) → gr deg4 m = ⊥ := by
    intro m hm
    apply gr_eq_bot
    intro k
    fin_cases k <;> simp [deg4] <;> omega
  have hpos := h 2 hne hlow ⟨_, e0_mem⟩
    (by intro h'; simpa using congrFun (congrArg Subtype.val h') 0)
  rw [standardSign_apply] at hpos
  norm_num [exB_apply, exL_sq, vec4_two, vec4_three] at hpos

/-- Without the Hodge–Riemann relations there is no standard sign, even though the Lefschetz
form is positive on the lowest degree.
Catalogue: rt-def-hodge-riemann-relations-standard-sign. -/
theorem ex_not_isHodgeRiemannStandardSign :
    ¬ (exB 1 1).IsHodgeRiemannStandardSign (gr deg4) exL :=
  fun h => ex_not_isHodgeRiemann h.1

end LefschetzSanity
