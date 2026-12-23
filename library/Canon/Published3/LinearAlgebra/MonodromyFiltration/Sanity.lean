/-
Tests for the monodromy filtration.
-/
import Canon.Published3.LinearAlgebra.MonodromyFiltration
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Tests: the monodromy filtration

* The filtration is increasing, it is zero in small and everything in large indices, `N` lowers it
  by two, and `N ^ i` is an isomorphism from the graded piece of index `i` to that of index `-i`.
* No other filtration has these properties.
* For `N = 0` there is one step, at the index zero.
* For `N ^ 2 = 0` the steps are the image and the kernel of `N`.
-/

namespace Published3.monodromyFiltration.Sanity

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (N : Module.End R V)

theorem le_iff {i : ℤ} {S : Submodule R V} : monodromyFiltration N i ≤ S ↔
    ∀ a b : ℕ, (a : ℤ) - b = i → ∀ y, (N ^ (a + 1)) ((N ^ b) y) = 0 → (N ^ b) y ∈ S := by
  simp only [monodromyFiltration, iSup_le_iff]
  refine forall₃_congr fun a b _ => ⟨fun h y hy => h ⟨hy, y, rfl⟩, fun h => ?_⟩
  rintro _ ⟨hx, y, rfl⟩
  exact h y hx

theorem mem {a b : ℕ} {i : ℤ} (h : (a : ℤ) - b = i) {y : V}
    (hy : (N ^ (a + 1)) ((N ^ b) y) = 0) : (N ^ b) y ∈ monodromyFiltration N i :=
  (le_iff N).1 le_rfl a b h y hy

theorem pow_pow (a b : ℕ) (y : V) : (N ^ a) ((N ^ b) y) = (N ^ (a + b)) y := by
  rw [pow_add, Module.End.mul_apply]

/-- The filtration is increasing. -/
theorem monotone : Monotone (monodromyFiltration N) := monotone_int_of_le_succ fun i => by
  refine (le_iff N).2 fun a b h y hy => mem N (a := a + 1) (by omega) ?_
  rw [pow_succ', Module.End.mul_apply, hy, map_zero]

/-- The endomorphism lowers the filtration by two. -/
theorem map_le (i : ℤ) : (monodromyFiltration N i).map N ≤ monodromyFiltration N (i - 2) := by
  rw [Submodule.map_le_iff_le_comap, le_iff]
  intro a b h y hy
  have hb : N ((N ^ b) y) = (N ^ (b + 1)) y := by rw [pow_succ', Module.End.mul_apply]
  show N ((N ^ b) y) ∈ monodromyFiltration N (i - 2)
  cases a with
  | zero =>
    rw [zero_add, pow_one] at hy
    rw [hy]
    exact zero_mem _
  | succ a =>
    rw [hb]
    refine mem N (a := a) (by omega) ?_
    rw [pow_pow] at hy ⊢
    rw [← hy]
    congr 2
    ring

/-- The power `N ^ i` maps the step of index `i` onto that of index `-i`. -/
theorem map_pow (i : ℕ) :
    (monodromyFiltration N i).map (N ^ i) = monodromyFiltration N (-i) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, le_iff]
    intro a b h y hy
    show (N ^ i) ((N ^ b) y) ∈ monodromyFiltration N (-i)
    obtain rfl : a = b + i := by omega
    rw [pow_pow]
    refine mem N (a := b) (by push_cast; ring) ?_
    rw [pow_pow] at hy ⊢
    rw [← hy]
    congr 2
    ring
  · rw [le_iff]
    intro a b h y hy
    obtain rfl : b = i + a := by omega
    rw [pow_add, Module.End.mul_apply]
    refine Submodule.mem_map_of_mem (mem N (a := i + a) (by push_cast; ring) ?_)
    rw [pow_pow] at hy ⊢
    rw [← hy]
    congr 2
    ring

/-- An element that `N ^ i` sends into the step of index `-i - 1` lies in that of index `i - 1`. -/
theorem mem_of_pow_mem (i : ℕ) {x : V} (h : (N ^ i) x ∈ monodromyFiltration N (-i - 1)) :
    x ∈ monodromyFiltration N (i - 1) := by
  have h₁ : (-i - 1 : ℤ) = -((i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h₁, ← map_pow] at h
  obtain ⟨w, hw, h⟩ := h
  have h₂ : N w ∈ monodromyFiltration N (i - 1) := by
    have := map_le N _ (Submodule.mem_map_of_mem hw)
    rwa [show ((i + 1 : ℕ) : ℤ) - 2 = i - 1 by push_cast; ring] at this
  have h₃ : (N ^ i) (x - N w) = 0 := by
    rw [map_sub, ← h, pow_succ, Module.End.mul_apply, sub_self]
  rw [← sub_add_cancel x (N w)]
  refine add_mem ?_ h₂
  cases i with
  | zero => rw [show x - N w = 0 from h₃]; exact zero_mem _
  | succ a => exact mem N (a := a) (b := 0) (by push_cast; ring) h₃

theorem eq_top {m : ℕ} (h : N ^ (m + 1) = 0) : monodromyFiltration N m = ⊤ :=
  eq_top_iff.2 fun x _ => mem N (a := m) (b := 0) (by simp) (by rw [h]; rfl)

theorem eq_bot {m : ℕ} (h : N ^ (m + 1) = 0) : monodromyFiltration N (-m - 1) = ⊥ := by
  rw [eq_bot_iff, le_iff]
  intro a b hab y _
  obtain ⟨c, rfl⟩ : ∃ c, b = c + (m + 1) := ⟨a, by omega⟩
  rw [pow_add, h, mul_zero]
  rfl

section Unique

variable {N} {F : ℤ → Submodule R V}

/-- In a filtration with these properties, the kernel of `N ^ (m + 1)` lies in the step `m`. -/
theorem mem_of_pow_eq_zero (hF : Monotone F) (htop : ∃ i, F i = ⊤)
    (hinj : ∀ (i : ℕ) (x : V), x ∈ F i → (N ^ i) x ∈ F (-i - 1) → x ∈ F (i - 1)) {m : ℕ} {x : V}
    (hx : (N ^ (m + 1)) x = 0) : x ∈ F m := by
  obtain ⟨i, hi⟩ := htop
  have h₀ : x ∈ F ((m + i.toNat : ℕ) : ℤ) := hF (show i ≤ _ by omega) (hi ▸ Submodule.mem_top)
  generalize i.toNat = n at h₀
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine ih ?_
    have h₁ := hinj (m + (n + 1)) x h₀ (by
      rw [show m + (n + 1) = n + (m + 1) by ring, pow_add, Module.End.mul_apply, hx, map_zero]
      exact zero_mem _)
    rwa [show ((m + (n + 1) : ℕ) : ℤ) - 1 = ((m + n : ℕ) : ℤ) by push_cast; ring] at h₁

theorem pow_mem (hN : ∀ i, (F i).map N ≤ F (i - 2)) (b : ℕ) {i : ℤ} {x : V} (hx : x ∈ F i) :
    (N ^ b) x ∈ F (i - 2 * b) := by
  induction b with
  | zero => simpa using hx
  | succ b ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := hN _ (Submodule.mem_map_of_mem ih)
    rwa [show i - 2 * (b : ℤ) - 2 = i - 2 * ((b + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- The monodromy filtration of a nilpotent endomorphism is the only finite increasing filtration
that the endomorphism lowers by two and whose graded pieces of indices `i` and `-i` it identifies by
its power `i`. -/
theorem unique (hnil : IsNilpotent N) (hF : Monotone F) (htop : ∃ i, F i = ⊤) (hbot : ∃ i, F i = ⊥)
    (hN : ∀ i, (F i).map N ≤ F (i - 2))
    (hsurj : ∀ i : ℕ, F (-i) ≤ (F i).map (N ^ i) ⊔ F (-i - 1))
    (hinj : ∀ (i : ℕ) (x : V), x ∈ F i → (N ^ i) x ∈ F (-i - 1) → x ∈ F (i - 1)) :
    F = monodromyFiltration N := by
  obtain ⟨m, hm⟩ := hnil
  have hm' : N ^ (m + 1) = 0 := by rw [pow_succ, hm, zero_mul]
  have hle : ∀ i, monodromyFiltration N i ≤ F i := by
    intro i
    rw [le_iff]
    intro a b h y hy
    rw [pow_pow, show a + 1 + b = a + b + 1 by ring] at hy
    have := pow_mem hN b (mem_of_pow_eq_zero hF htop hinj hy)
    rwa [show ((a + b : ℕ) : ℤ) - 2 * b = i by omega] at this
  -- an element of the step `j` lies in the step `j` of the other filtration if this holds below
  have hup : ∀ j : ℕ, (∀ l : ℕ, j < l → F (-l) ≤ monodromyFiltration N (-l)) →
      F j ≤ monodromyFiltration N j := by
    intro j hj x hx
    have h₀ : x ∈ monodromyFiltration N ((j + m : ℕ) : ℤ) :=
      monotone N (show (m : ℤ) ≤ _ by omega) (eq_top N hm' ▸ Submodule.mem_top)
    generalize m = n at h₀
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      refine ih ?_
      have h₁ := mem_of_pow_mem N (j + (n + 1)) (x := x) (by
        rw [show (-((j + (n + 1) : ℕ) : ℤ) - 1) = -((j + n + 2 : ℕ) : ℤ) by push_cast; ring]
        exact hj _ (by omega) (hF (by omega) (pow_mem hN (j + (n + 1)) hx)))
      rwa [show ((j + (n + 1) : ℕ) : ℤ) - 1 = ((j + n : ℕ) : ℤ) by push_cast; ring] at h₁
  obtain ⟨c, hc⟩ := hbot
  have hdown : ∀ n j : ℕ, (-c).toNat ≤ j + n → F (-j) ≤ monodromyFiltration N (-j) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      exact (hF (show -(j : ℤ) ≤ c by omega)).trans (hc ▸ bot_le)
    | succ n ih =>
      intro j hj
      refine (hsurj j).trans (sup_le ?_ ?_)
      · rw [← map_pow]
        exact Submodule.map_mono (hup j fun l hl => ih l (by omega))
      · refine le_trans ?_ (monotone N (show -(j : ℤ) - 1 ≤ -j by omega))
        rw [show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring]
        exact ih (j + 1) (by omega)
  funext i
  refine le_antisymm ?_ (hle i)
  rcases Int.eq_nat_or_neg i with ⟨j, rfl | rfl⟩
  · exact hup j fun l _ => hdown (-c).toNat l (by omega)
  · exact hdown (-c).toNat j (by omega)

end Unique

/-- The filtration of the zero map has one step, at the index zero. -/
theorem zero (i : ℤ) : monodromyFiltration (0 : Module.End R V) i = if 0 ≤ i then ⊤ else ⊥ := by
  split_ifs with h
  · exact eq_top_iff.2 ((eq_top 0 (m := 0) (by simp)).ge.trans (monotone 0 h))
  · exact eq_bot_iff.2 ((monotone 0 (show i ≤ -(0 : ℕ) - 1 by simp; omega)).trans
      (eq_bot 0 (m := 0) (by simp)).le)

/-- For `N ^ 2 = 0` the steps of index `-1` and `0` are the image and the kernel. -/
theorem of_sq_eq_zero (h : N ^ 2 = 0) : monodromyFiltration N (-1) = LinearMap.range N ∧
    monodromyFiltration N 0 = LinearMap.ker N ∧ monodromyFiltration N 1 = ⊤ := by
  have h₁ : monodromyFiltration N 1 = ⊤ := eq_top N (m := 1) h
  have h₂ : monodromyFiltration N (-1) = LinearMap.range N := by
    have := map_pow N 1
    rw [pow_one, Nat.cast_one, h₁] at this
    rw [← this, Submodule.map_top]
  refine ⟨h₂, le_antisymm ?_ fun x hx => mem N (a := 0) (b := 0) (by simp) (by simpa using hx), h₁⟩
  rw [le_iff]
  intro a b hab y hy
  obtain rfl : a = b := by omega
  cases a with
  | zero => simpa using hy
  | succ a =>
    show N ((N ^ (a + 1)) y) = 0
    rw [pow_succ', Module.End.mul_apply, ← Module.End.mul_apply, ← sq, h]
    rfl

end Published3.monodromyFiltration.Sanity
