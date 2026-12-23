import Canon.CategoryTheory.Monoidal.Fusion.Ising.Explicit

noncomputable section

open CategoryTheory MonoidalCategory

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Ising.Explicit

/-- Decidable equality of the Ising labels. -/
instance decEqLabel : DecidableEq IsingLabel
  | .δ a, .δ b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (by cases e; rfl)
  | .X, .X => isTrue rfl
  | .δ _, .X => isFalse fun e => by cases e
  | .X, .δ _ => isFalse fun e => by cases e

/-- The three labels. -/
def code : Fin 3 → IsingLabel := ![.δ 0, .δ 1, .X]

theorem code_surj (a : IsingLabel) : ∃ i, code i = a := by
  rcases a with a | _
  · fin_cases a
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The labels form a finite type. -/
instance fintypeLabel : Fintype IsingLabel :=
  ⟨⟨↑[IsingLabel.δ 0, .δ 1, .X], by decide⟩, fun a => by
    obtain ⟨i, rfl⟩ := code_surj a
    fin_cases i <;> decide⟩

theorem sum_label {M : Type*} [AddCommMonoid M] (f : IsingLabel → M) :
    ∑ q, f q = f (.δ 0) + f (.δ 1) + f .X := by
  change Multiset.sum (Multiset.map f ↑[IsingLabel.δ 0, .δ 1, .X]) = _
  simp [add_assoc]

/-- `ℤ[√2]`, `(a, b) ↦ a + b √2`. -/
abbrev Z2 := ℤ × ℤ

/-- Multiplication in `ℤ[√2]`. -/
def mul2 (x y : Z2) : Z2 := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- `√2 · F^{abc}_d[n, m]` of `isingFSymbol √2`, in `ℤ[√2]`. -/
def G : IsingLabel → IsingLabel → IsingLabel → IsingLabel → IsingLabel → IsingLabel → Z2
  | .X, .X, .X, .X, .δ s, .δ t => if s * t = 1 then (-1, 0) else (1, 0)
  | .X, .δ s, .X, .δ t, .X, .X => if s * t = 1 then (0, -1) else (0, 1)
  | .δ s, .X, .δ t, .X, .X, .X => if s * t = 1 then (0, -1) else (0, 1)
  | a, b, c, d, n, m =>
    if a.fuses b n && n.fuses c d && b.fuses c m && a.fuses m d then (0, 1) else (0, 0)

/-- The pentagon in `ℤ[√2]`, multiplied by `2√2`, at the codes of the labels. -/
theorem pentagon_code : ∀ w x y z p e f g h : Fin 3,
    (code w).fuses (code x) (code f) = true → (code f).fuses (code y) (code e) = true →
    (code e).fuses (code z) (code p) = true → (code y).fuses (code z) (code g) = true →
    (code x).fuses (code g) (code h) = true → (code w).fuses (code h) (code p) = true →
    (List.map (fun q => mul2 (mul2 (G (code w) (code x) (code y) (code e) (code f) q)
        (G (code w) q (code z) (code p) (code e) (code h)))
        (G (code x) (code y) (code z) (code h) q (code g))) [.δ 0, .δ 1, .X]).sum =
      mul2 (0, 1) (mul2 (G (code f) (code y) (code z) (code p) (code e) (code g))
        (G (code w) (code x) (code g) (code p) (code f) (code h))) := by
  decide +kernel

/-- Orthogonality of the rows of each F-block, in `ℤ[√2]` (times `2`). -/
theorem orth_row_code : ∀ a b c d n n' : Fin 3,
    (code a).fuses (code b) (code n) = true → (code n).fuses (code c) (code d) = true →
    (code a).fuses (code b) (code n') = true → (code n').fuses (code c) (code d) = true →
    (List.map (fun m => mul2 (G (code a) (code b) (code c) (code d) (code n) m)
        (G (code a) (code b) (code c) (code d) (code n') m)) [.δ 0, .δ 1, .X]).sum =
      if n = n' then (2, 0) else (0, 0) := by
  decide +kernel

/-- Orthogonality of the columns of each F-block, in `ℤ[√2]` (times `2`). -/
theorem orth_col_code : ∀ a b c d m m' : Fin 3,
    (code b).fuses (code c) (code m) = true → (code a).fuses (code m) (code d) = true →
    (code b).fuses (code c) (code m') = true → (code a).fuses (code m') (code d) = true →
    (List.map (fun n => mul2 (G (code a) (code b) (code c) (code d) n (code m))
        (G (code a) (code b) (code c) (code d) n (code m'))) [.δ 0, .δ 1, .X]).sum =
      if m = m' then (2, 0) else (0, 0) := by
  decide +kernel

/-- The support of the F-symbols lies on admissible labels. -/
theorem support_code : ∀ a b c d n m : Fin 3,
    G (code a) (code b) (code c) (code d) (code n) (code m) ≠ (0, 0) →
    (code a).fuses (code b) (code n) = true ∧ (code n).fuses (code c) (code d) = true ∧
      (code b).fuses (code c) (code m) = true ∧ (code a).fuses (code m) (code d) = true := by
  decide +kernel

theorem code_inj : Function.Injective code := by decide

/-- `√2 ∈ ℂ`. -/
abbrev s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

theorem s2_mul_self : s2 * s2 = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem s2_ne_zero : s2 ≠ 0 := fun h => by
  have := s2_mul_self
  rw [h, zero_mul] at this
  norm_num at this

/-- `ℤ[√2] → ℂ`. -/
def φ (x : Z2) : ℂ := (x.1 : ℂ) + x.2 * s2

theorem φ_add (x y : Z2) : φ (x + y) = φ x + φ y := by
  simp only [φ, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem φ_zero : φ 0 = 0 := by simp [φ]

theorem φ_mul (x y : Z2) : φ (mul2 x y) = φ x * φ y := by
  simp only [φ, mul2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination (-(x.2 : ℂ) * y.2) * s2_mul_self

theorem φ_G (a b c d n m : IsingLabel) :
    φ (G a b c d n m) = s2 * isingFSymbol s2 a b c d n m := by
  rcases a with a | _ <;> rcases b with b | _ <;> rcases c with c | _ <;>
    rcases d with d | _ <;> rcases n with n | _ <;> rcases m with m | _ <;>
    simp only [G, isingFSymbol] <;> split_ifs <;> simp [φ, s2_ne_zero]

/-- The pentagon identity of DGNO's F-symbols at `λ = √2`, at every labelling admissible for the
summands `(((w x) y) z)` (through `f`, `e`) and `(w (x (y z)))` (through `g`, `h`) of `p`:
`Σ_q F^{wxy}_e[f,q] F^{wqz}_p[e,h] F^{xyz}_h[q,g] = F^{fyz}_p[e,g] F^{wxg}_p[f,h]`. -/
theorem isingFSymbol_pentagon (w x y z p e f g h : IsingLabel) (h₁ : w.fuses x f = true)
    (h₂ : f.fuses y e = true) (h₃ : e.fuses z p = true) (h₄ : y.fuses z g = true)
    (h₅ : x.fuses g h = true) (h₆ : w.fuses h p = true) :
    ∑ q, isingFSymbol s2 w x y e f q * isingFSymbol s2 w q z p e h *
        isingFSymbol s2 x y z h q g =
      isingFSymbol s2 f y z p e g * isingFSymbol s2 w x g p f h := by
  obtain ⟨w, rfl⟩ := code_surj w
  obtain ⟨x, rfl⟩ := code_surj x
  obtain ⟨y, rfl⟩ := code_surj y
  obtain ⟨z, rfl⟩ := code_surj z
  obtain ⟨p, rfl⟩ := code_surj p
  obtain ⟨e, rfl⟩ := code_surj e
  obtain ⟨f, rfl⟩ := code_surj f
  obtain ⟨g, rfl⟩ := code_surj g
  obtain ⟨h, rfl⟩ := code_surj h
  have key := congrArg φ (pentagon_code w x y z p e f g h h₁ h₂ h₃ h₄ h₅ h₆)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, φ_add, φ_zero, φ_mul,
    φ_G] at key
  have hφ : φ (0, 1) = s2 := by simp [φ]
  rw [hφ] at key
  rw [sum_label]
  apply mul_left_cancel₀ (pow_ne_zero 3 s2_ne_zero)
  linear_combination key

/-- The rows of each F-block of DGNO's F-symbols at `λ = √2` are orthonormal. -/
theorem isingFSymbol_orth_row (a b c d n n' : IsingLabel) (h₁ : a.fuses b n = true)
    (h₂ : n.fuses c d = true) (h₃ : a.fuses b n' = true) (h₄ : n'.fuses c d = true) :
    ∑ m, isingFSymbol s2 a b c d n m * isingFSymbol s2 a b c d n' m =
      if n = n' then 1 else 0 := by
  obtain ⟨a, rfl⟩ := code_surj a
  obtain ⟨b, rfl⟩ := code_surj b
  obtain ⟨c, rfl⟩ := code_surj c
  obtain ⟨d, rfl⟩ := code_surj d
  obtain ⟨n, rfl⟩ := code_surj n
  obtain ⟨n', rfl⟩ := code_surj n'
  have key := congrArg φ (orth_row_code a b c d n n' h₁ h₂ h₃ h₄)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, φ_add, φ_zero, φ_mul,
    φ_G] at key
  rw [sum_label]
  apply mul_left_cancel₀ (pow_ne_zero 2 s2_ne_zero)
  by_cases hn : n = n'
  · subst hn
    simp only [if_true] at key ⊢
    have h2 : φ (2, 0) = 2 := by simp [φ]
    rw [h2] at key
    linear_combination key - s2_mul_self
  · rw [if_neg hn] at key
    rw [if_neg (fun e => hn (code_inj e))]
    have h0 : φ (0, 0) = 0 := by simp [φ]
    rw [h0] at key
    linear_combination key

/-- The columns of each F-block of DGNO's F-symbols at `λ = √2` are orthonormal. -/
theorem isingFSymbol_orth_col (a b c d m m' : IsingLabel) (h₁ : b.fuses c m = true)
    (h₂ : a.fuses m d = true) (h₃ : b.fuses c m' = true) (h₄ : a.fuses m' d = true) :
    ∑ n, isingFSymbol s2 a b c d n m * isingFSymbol s2 a b c d n m' =
      if m = m' then 1 else 0 := by
  obtain ⟨a, rfl⟩ := code_surj a
  obtain ⟨b, rfl⟩ := code_surj b
  obtain ⟨c, rfl⟩ := code_surj c
  obtain ⟨d, rfl⟩ := code_surj d
  obtain ⟨m, rfl⟩ := code_surj m
  obtain ⟨m', rfl⟩ := code_surj m'
  have key := congrArg φ (orth_col_code a b c d m m' h₁ h₂ h₃ h₄)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, φ_add, φ_zero, φ_mul,
    φ_G] at key
  rw [sum_label]
  apply mul_left_cancel₀ (pow_ne_zero 2 s2_ne_zero)
  by_cases hm : m = m'
  · subst hm
    simp only [if_true] at key ⊢
    have h2 : φ (2, 0) = 2 := by simp [φ]
    rw [h2] at key
    linear_combination key - s2_mul_self
  · rw [if_neg hm] at key
    rw [if_neg (fun e => hm (code_inj e))]
    have h0 : φ (0, 0) = 0 := by simp [φ]
    rw [h0] at key
    linear_combination key

/-- DGNO's F-symbols at `λ = √2` vanish off admissible labels. -/
theorem isingFSymbol_support (a b c d n m : IsingLabel) (hF : isingFSymbol s2 a b c d n m ≠ 0) :
    a.fuses b n = true ∧ n.fuses c d = true ∧ b.fuses c m = true ∧ a.fuses m d = true := by
  obtain ⟨a, rfl⟩ := code_surj a
  obtain ⟨b, rfl⟩ := code_surj b
  obtain ⟨c, rfl⟩ := code_surj c
  obtain ⟨d, rfl⟩ := code_surj d
  obtain ⟨n, rfl⟩ := code_surj n
  obtain ⟨m, rfl⟩ := code_surj m
  refine support_code a b c d n m fun h => hF ?_
  have := φ_G (code a) (code b) (code c) (code d) (code n) (code m)
  rw [h] at this
  have h0 : φ (0, 0) = 0 := by simp [φ]
  rw [h0] at this
  exact (mul_eq_zero.mp this.symm).resolve_left s2_ne_zero

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Ising.Explicit
