import Canon.Skein.TemperleyLieb.Basic


noncomputable section

open Finset

namespace TemperleyLieb

def loopWeight {R : Type*} [CommRing R] (q : Rˣ) : R := (q : R) + ((q⁻¹ : Rˣ) : R)

def NDiagram.position (n : ℕ) : Fin n ⊕ Fin n → ℕ := Sum.elim (fun i => i) fun j => 2 * n - 1 - j

@[ext]
structure NDiagram (n : ℕ) where
  pair : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  pair_pair : ∀ x, pair (pair x) = x
  pair_ne : ∀ x, pair x ≠ x
  noncrossing : ∀ x y, NDiagram.position n x < NDiagram.position n y →
    NDiagram.position n y < NDiagram.position n (pair x) →
    NDiagram.position n x < NDiagram.position n (pair y) ∧
      NDiagram.position n (pair y) < NDiagram.position n (pair x)

namespace NDiagram

variable {n : ℕ}

def IsThroughLine (d : NDiagram n) (x : Fin n ⊕ Fin n) : Prop :=
  x.isLeft ≠ (d.pair x).isLeft

def ofGenerator (n : ℕ) : Option (Fin (n - 1)) → NDiagram n
  | none =>
    { pair := Sum.swap
      pair_pair := Sum.swap_swap
      pair_ne := by
        rintro (a | a) <;> simp only [Sum.swap_inl, Sum.swap_inr, ne_eq, reduceCtorEq,
          not_false_eq_true]
      noncrossing := by
        rintro (a | a) (b | b) h₁ h₂ <;> have := a.isLt <;> have := b.isLt <;>
          simp only [position, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr]
            at h₁ h₂ ⊢ <;> omega }
  | some i =>
    let f : Fin n ⊕ Fin n → Fin n ⊕ Fin n := Sum.elim
      (fun a => if (a : ℕ) = i then .inl ⟨i + 1, by omega⟩
        else if (a : ℕ) = i + 1 then .inl ⟨i, by omega⟩ else .inr a)
      (fun a => if (a : ℕ) = i then .inr ⟨i + 1, by omega⟩
        else if (a : ℕ) = i + 1 then .inr ⟨i, by omega⟩ else .inl a)
    have key : ∀ x, position n x < 2 * n ∧
        (position n (f x) + position n x = 2 * n - 1 ∧ position n x ≠ i ∧
          position n x ≠ i + 1 ∧ position n (f x) ≠ i ∧ position n (f x) ≠ i + 1 ∨
        position n x = i ∧ position n (f x) = i + 1 ∨ position n x = i + 1 ∧ position n (f x) = i ∨
        position n x + i = 2 * n - 1 ∧ position n (f x) + i + 2 = 2 * n ∨
        position n x + i + 2 = 2 * n ∧ position n (f x) + i = 2 * n - 1) := by
      have := i.isLt
      rintro (a | a) <;> have := a.isLt <;> by_cases h : (a : ℕ) = i <;>
        by_cases h' : (a : ℕ) = i + 1 <;>
        simp only [f, position, Sum.elim_inl, Sum.elim_inr, h, h', ↓reduceIte, Nat.add_eq_left,
          one_ne_zero, and_true, true_or, or_true] <;> omega
    { pair := f
      pair_pair := by
        rintro (a | a) <;> by_cases h : (a : ℕ) = i <;> by_cases h' : (a : ℕ) = i + 1 <;>
          simp only [f, Sum.elim_inl, Sum.elim_inr, h, h', ↓reduceIte, Nat.add_eq_left,
            one_ne_zero, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff]
      pair_ne x h := by have := key x; rw [h] at this; omega
      noncrossing x y h₁ h₂ := by have := key x; have := key y; omega }

def reflect (d : NDiagram n) : NDiagram n where
  pair x := (d.pair x.swap).swap
  pair_pair x := by simp only [Sum.swap_swap, d.pair_pair]
  pair_ne x h := d.pair_ne x.swap (by simpa only [Sum.swap_swap] using congrArg Sum.swap h)
  noncrossing x y h₁ h₂ := by
    have key : ∀ z : Fin n ⊕ Fin n, position n z.swap + position n z = 2 * n - 1 ∧
        position n z < 2 * n := by
      rintro (a | a) <;> have := a.isLt <;>
        simp only [position, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr] <;> omega
    have k₁ := key x; have k₂ := key y; have k₃ := key (d.pair x.swap); have := key (d.pair y.swap)
    have := d.noncrossing (d.pair x.swap) y.swap; rw [d.pair_pair] at this
    have := this (by omega) (by omega); omega

def IsNestedIsland (d : NDiagram n) (i : Fin n) (p : ℕ) : Prop :=
  0 < p ∧ (i : ℕ) + 2 * p ≤ n ∧ (∀ a : Fin n, i ≤ a → (a : ℕ) < i + 2 * p →
    ∃ b : Fin n, i ≤ b ∧ (b : ℕ) < i + 2 * p ∧ d.pair (.inl a) = .inl b) ∧
  (∃ b : Fin n, (b : ℕ) = i + 2 * p - 1 ∧ d.pair (.inl i) = .inl b) ∧
  ∀ a b : Fin n, a < i → (i : ℕ) + 2 * p ≤ b → d.pair (.inl a) ≠ .inl b

def IsNestedIslandOn (d : NDiagram n) (left : Bool) (i : Fin n) (p : ℕ) : Prop :=
  let pt : Fin n → Fin n ⊕ Fin n := fun a => bif left then .inl a else .inr a
  0 < p ∧ (i : ℕ) + 2 * p ≤ n ∧ (∀ a : Fin n, i ≤ a → (a : ℕ) < i + 2 * p →
    ∃ b : Fin n, i ≤ b ∧ (b : ℕ) < i + 2 * p ∧ d.pair (pt a) = pt b) ∧
  (∃ b : Fin n, (b : ℕ) = i + 2 * p - 1 ∧ d.pair (pt i) = pt b) ∧
  ∀ a b : Fin n, a < i → (i : ℕ) + 2 * p ≤ b → d.pair (pt a) ≠ pt b

end NDiagram

def dagger (R : Type*) [CommRing R] (δ : R) (n : ℕ) :
    TemperleyLieb R δ n →ₐ[R] (TemperleyLieb R δ n)ᵐᵒᵖ :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun i => MulOpposite.op (e R δ n i), by
    intro x y h; have := RingQuot.mkAlgHom_rel R h
    rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl⟩ | ⟨i, j, -, rfl, rfl⟩ <;>
      simp only [e, map_mul, map_smul, FreeAlgebra.lift_ι_apply, ← MulOpposite.op_mul,
        ← MulOpposite.op_smul] at this ⊢ <;> first | rw [this] | rw [← mul_assoc, this]⟩

@[ext]
structure HalfDiagram (n : ℕ) where
  pair : Fin n → Fin n
  pair_pair : ∀ i, pair (pair i) = i
  noncrossing : ∀ i j, i < j → j < pair i → i < pair j ∧ pair j < pair i
  defect_exposed : ∀ i j, i < j → j < pair i → pair j ≠ j

def HalfDiagram.defects {n : ℕ} (h : HalfDiagram n) : Finset (Fin n) :=
  univ.filter fun i => h.pair i = i

abbrev LinkState (n p : ℕ) : Type :=
  {h : HalfDiagram n // (univ.filter fun i => i < h.pair i).card = p}

def LinkState.HasSimpleLinkAt {n p : ℕ} (d : LinkState n p) (i : Fin (n - 1)) : Prop :=
  d.1.pair ⟨i, by omega⟩ = ⟨i + 1, by omega⟩

def fullyPaired (n p : ℕ) (hp : 2 * p ≤ n) : LinkState n p :=
  let h : HalfDiagram n :=
    { pair := fun i => ⟨if (i : ℕ) < 2 * p then (if (i : ℕ) % 2 = 0 then i + 1 else i - 1)
        else i, by have := i.isLt; split_ifs <;> omega⟩
      pair_pair := fun i => Fin.ext (by dsimp only; split_ifs <;> omega)
      noncrossing i j h₁ h₂ := by simp only [Fin.lt_def] at h₁ h₂ ⊢; split_ifs at h₂ ⊢ <;> omega
      defect_exposed i j h₁ h₂ h₃ := by
        simp only [Fin.lt_def, Fin.ext_iff] at h₁ h₂ h₃; split_ifs at h₂ h₃ <;> omega }
  ⟨h, by
    have key : (univ.filter fun i => i < h.pair i).card = (range p).card :=
      card_bij (fun i _ => (i : ℕ) / 2)
        (fun i hi => by
          simp only [h, mem_filter, mem_univ, true_and, Fin.lt_def, mem_range] at hi ⊢
          split_ifs at hi <;> omega)
        (fun i₁ hi₁ i₂ hi₂ he => by
          simp only [h, mem_filter, mem_univ, true_and, Fin.lt_def] at hi₁ hi₂; ext
          split_ifs at hi₁ hi₂ <;> omega)
        (fun b hb => by
          rw [mem_range] at hb
          refine ⟨⟨2 * b, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [h, mem_filter, mem_univ, true_and, Fin.lt_def]; split_ifs <;> omega)
    rw [card_range] at key; omega⟩

end TemperleyLieb
