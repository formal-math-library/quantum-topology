import Canon.Other.Proofs.QuantumGroup.RootDatum
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Logic.Relation
import Mathlib.Order.Bounds.Basic

/-!
# Abstract crystals

Crystals in the sense of Kashiwara over a root datum, their isomorphisms, the tensor product and
the restriction to a subset.
-/

noncomputable section

namespace Canon

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X]

/-- An abstract crystal on a set `B` over a root datum: a weight function, functions `ε_i` and
`φ_i` with integer values or `-∞`, and operators `ẽ_i`, `f̃_i` from `B` to `B` with a zero
adjoined, subject to Kashiwara's axioms.



-/
structure Crystal (R : RootDatum D X) (B : Type*) where
  /-- The weight of an element. -/
  wt : B → X
  /-- The function `ε_i`. -/
  eps : I → B → WithBot ℤ
  /-- The function `φ_i`. -/
  phi : I → B → WithBot ℤ
  /-- The raising operator `ẽ_i`. -/
  e : I → B → Option B
  /-- The lowering operator `f̃_i`. -/
  f : I → B → Option B
  phi_eq : ∀ i b, phi i b = eps i b + (R.coroot i (wt b) : WithBot ℤ)
  wt_e : ∀ ⦃i b b'⦄, e i b = some b' → wt b' = wt b + R.root i
  eps_e : ∀ ⦃i b b'⦄, e i b = some b' → eps i b' = eps i b + ((-1 : ℤ) : WithBot ℤ)
  phi_e : ∀ ⦃i b b'⦄, e i b = some b' → phi i b' = phi i b + ((1 : ℤ) : WithBot ℤ)
  wt_f : ∀ ⦃i b b'⦄, f i b = some b' → wt b' = wt b - R.root i
  eps_f : ∀ ⦃i b b'⦄, f i b = some b' → eps i b' = eps i b + ((1 : ℤ) : WithBot ℤ)
  phi_f : ∀ ⦃i b b'⦄, f i b = some b' → phi i b' = phi i b + ((-1 : ℤ) : WithBot ℤ)
  f_eq_some_iff : ∀ i b b', f i b = some b' ↔ e i b' = some b
  e_of_phi_eq_bot : ∀ ⦃i b⦄, phi i b = ⊥ → e i b = none
  f_of_phi_eq_bot : ∀ ⦃i b⦄, phi i b = ⊥ → f i b = none

namespace Crystal

variable {R : RootDatum D X} {B B₁ B₂ : Type*}

/-- The iterate `ẽ_i^k b`, or `none` once it is zero. -/
def ePow (C : Crystal R B) (i : I) : ℕ → B → Option B
  | 0, b => some b
  | k + 1, b => (C.ePow i k b).bind (C.e i)

/-- The iterate `f̃_i^k b`, or `none` once it is zero. -/
def fPow (C : Crystal R B) (i : I) : ℕ → B → Option B
  | 0, b => some b
  | k + 1, b => (C.fPow i k b).bind (C.f i)

/-- The value `f̃_{i₁} ⋯ f̃_{iₖ} b` of the word `i₁, …, iₖ`, or `none` once it is zero.

-/
def fWord (C : Crystal R B) : List I → B → Option B
  | [], b => some b
  | i :: l, b => (C.fWord l b).bind (C.f i)

/-- A crystal is seminormal when `ε_i(b)` and `φ_i(b)` are the greatest numbers of steps that can
be taken from `b` with `ẽ_i` and with `f̃_i` without reaching zero; in particular both are finite.



-/
def IsSeminormal (C : Crystal R B) : Prop :=
  ∀ i b, (∃ n : ℕ, C.eps i b = ((n : ℤ) : WithBot ℤ) ∧
      IsGreatest {k | C.ePow i k b ≠ none} n) ∧
    ∃ n : ℕ, C.phi i b = ((n : ℤ) : WithBot ℤ) ∧ IsGreatest {k | C.fPow i k b ≠ none} n

/-- Every element of the crystal is obtained from `b₀` by a word in the lowering operators.

-/
def IsGeneratedBy (C : Crystal R B) (b₀ : B) : Prop :=
  ∀ b, ∃ l : List I, C.fWord l b₀ = some b

/-- A highest weight crystal of highest weight `μ` with highest weight element `b₀`: `b₀` has
weight `μ`, every raising operator sends it to zero, and the lowering operators generate the
crystal from it.

-/
def IsHighestWeight (C : Crystal R B) (μ : X) (b₀ : B) : Prop :=
  C.wt b₀ = μ ∧ (∀ i, C.e i b₀ = none) ∧ C.IsGeneratedBy b₀

/-- The crystal graph, with an arrow from `b` to `f̃_i b` whenever that is not zero, is connected:
it has a vertex and any two vertices are joined by a path of arrows in either direction.

-/
def IsConnected (C : Crystal R B) : Prop :=
  Nonempty B ∧ ∀ b b', Relation.EqvGen (fun x y => ∃ i, C.f i x = some y) b b'

/-- An isomorphism of crystals: a bijection commuting with the weight, with every `ε_i` and `φ_i`
and with every `ẽ_i` and `f̃_i`, zero going to zero.



-/
structure Iso (C₁ : Crystal R B₁) (C₂ : Crystal R B₂) extends B₁ ≃ B₂ where
  wt_apply : ∀ b, C₂.wt (toEquiv b) = C₁.wt b
  eps_apply : ∀ i b, C₂.eps i (toEquiv b) = C₁.eps i b
  phi_apply : ∀ i b, C₂.phi i (toEquiv b) = C₁.phi i b
  e_apply : ∀ i b, C₂.e i (toEquiv b) = (C₁.e i b).map toEquiv
  f_apply : ∀ i b, C₂.f i (toEquiv b) = (C₁.f i b).map toEquiv

/-- Two partial maps that are inverse to each other stay so on a subset. -/
theorem bind_dite_eq_some_iff {f g : B → Option B} {s : Set B} [DecidablePred (· ∈ s)]
    (h : ∀ b b', f b = some b' ↔ g b' = some b) (b b' : s) :
    (f b).bind (fun x => if hx : x ∈ s then some (⟨x, hx⟩ : s) else none) = some b' ↔
      (g b').bind (fun x => if hx : x ∈ s then some (⟨x, hx⟩ : s) else none) = some b := by
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, hx, hb⟩
    split_ifs at hb
    obtain rfl := Option.some.inj hb
    exact ⟨b, (h b x).1 hx, dif_pos b.2⟩
  · rintro ⟨x, hx, hb⟩
    split_ifs at hb
    obtain rfl := Option.some.inj hb
    exact ⟨b', (h x b').2 hx, dif_pos b'.2⟩

/-- The crystal induced on a subset: weight, `ε_i` and `φ_i` restrict, and an operator gives zero
when its value falls outside the subset.

-/
def restrict (C : Crystal R B) (s : Set B) : Crystal R s := by
  classical
  exact
  { wt := fun b => C.wt b
    eps := fun i b => C.eps i b
    phi := fun i b => C.phi i b
    e := fun i b => (C.e i b).bind fun x => if h : x ∈ s then some ⟨x, h⟩ else none
    f := fun i b => (C.f i b).bind fun x => if h : x ∈ s then some ⟨x, h⟩ else none
    phi_eq := fun i b => C.phi_eq i b
    wt_e := fun i b b' h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at h
      obtain rfl := Option.some.inj h
      exact C.wt_e hx
    eps_e := fun i b b' h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at h
      obtain rfl := Option.some.inj h
      exact C.eps_e hx
    phi_e := fun i b b' h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at h
      obtain rfl := Option.some.inj h
      exact C.phi_e hx
    wt_f := fun i b b' h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at h
      obtain rfl := Option.some.inj h
      exact C.wt_f hx
    eps_f := fun i b b' h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at h
      obtain rfl := Option.some.inj h
      exact C.eps_f hx
    phi_f := fun i b b' h => by
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at h
      obtain rfl := Option.some.inj h
      exact C.phi_f hx
    f_eq_some_iff := fun i => bind_dite_eq_some_iff (C.f_eq_some_iff i)
    e_of_phi_eq_bot := fun i b h => by simp [C.e_of_phi_eq_bot h]
    f_of_phi_eq_bot := fun i b h => by simp [C.f_of_phi_eq_bot h] }

lemma eps_eq_bot_iff (C : Crystal R B) (i : I) (b : B) : C.eps i b = ⊥ ↔ C.phi i b = ⊥ := by
  rw [C.phi_eq]
  induction C.eps i b using WithBot.recBotCoe <;> simp [← WithBot.coe_add]

/-- Where `f̃_i b = b'`, the four values `ε_i(b)`, `φ_i(b)`, `ε_i(b')` and `φ_i(b')` are finite. -/
lemma exists_int_of_f_eq_some (C : Crystal R B) {i : I} {b b' : B} (h : C.f i b = some b') :
    ∃ a : ℤ, C.eps i b = (a : WithBot ℤ) ∧
      C.phi i b = ((a + R.coroot i (C.wt b) : ℤ) : WithBot ℤ) ∧
      C.eps i b' = ((a + 1 : ℤ) : WithBot ℤ) ∧
      C.phi i b' = ((a + R.coroot i (C.wt b) - 1 : ℤ) : WithBot ℤ) := by
  have hne : C.eps i b ≠ ⊥ := fun hb => by
    simp [C.f_of_phi_eq_bot ((C.eps_eq_bot_iff i b).1 hb)] at h
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hne
  refine ⟨a, ha.symm, ?_, ?_, ?_⟩
  · rw [C.phi_eq, ← ha, WithBot.coe_add]
  · rw [C.eps_f h, ← ha, WithBot.coe_add]
  · rw [C.phi_f h, C.phi_eq, ← ha]
    simp [← WithBot.coe_add]
    omega

lemma exists_int_of_e_eq_some (C : Crystal R B) {i : I} {b b' : B} (h : C.e i b = some b') :
    ∃ a : ℤ, C.eps i b = (a : WithBot ℤ) ∧
      C.phi i b = ((a + R.coroot i (C.wt b) : ℤ) : WithBot ℤ) ∧
      C.eps i b' = ((a - 1 : ℤ) : WithBot ℤ) ∧
      C.phi i b' = ((a + R.coroot i (C.wt b) + 1 : ℤ) : WithBot ℤ) := by
  have hne : C.eps i b ≠ ⊥ := fun hb => by
    simp [C.e_of_phi_eq_bot ((C.eps_eq_bot_iff i b).1 hb)] at h
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 hne
  refine ⟨a, ha.symm, ?_, ?_, ?_⟩
  · rw [C.phi_eq, ← ha, WithBot.coe_add]
  · rw [C.eps_e h, ← ha]
    simp [← WithBot.coe_add]
    omega
  · rw [C.phi_e h, C.phi_eq, ← ha]
    norm_cast

/-- The tensor product of two crystals, on pairs `(b₁, b₂)` standing for `b₁ ⊗ b₂`. The operator
`ẽ_i` acts on the first factor when `φ_i(b₁) ≥ ε_i(b₂)` and on the second otherwise, the operator
`f̃_i` on the first when `φ_i(b₁) > ε_i(b₂)` and on the second otherwise.



-/
def tensor (C₁ : Crystal R B₁) (C₂ : Crystal R B₂) : Crystal R (B₁ × B₂) where
  wt b := C₁.wt b.1 + C₂.wt b.2
  eps i b := max (C₁.eps i b.1)
    (C₂.eps i b.2 + ((-R.coroot i (C₁.wt b.1) : ℤ) : WithBot ℤ))
  phi i b := max (C₂.phi i b.2)
    (C₁.phi i b.1 + (R.coroot i (C₂.wt b.2) : WithBot ℤ))
  e i b :=
    if C₂.eps i b.2 ≤ C₁.phi i b.1 then (C₁.e i b.1).map fun x => (x, b.2)
    else (C₂.e i b.2).map fun y => (b.1, y)
  f i b :=
    if C₂.eps i b.2 < C₁.phi i b.1 then (C₁.f i b.1).map fun x => (x, b.2)
    else (C₂.f i b.2).map fun y => (b.1, y)
  phi_eq i b := by
    rw [C₁.phi_eq, C₂.phi_eq]
    induction C₁.eps i b.1 using WithBot.recBotCoe <;>
      induction C₂.eps i b.2 using WithBot.recBotCoe <;>
      simp [map_add, ← WithBot.coe_add, ← WithBot.coe_max, -WithBot.coe_sup, -WithBot.coe_one] <;>
      omega
  wt_e i b b' h := by
    split_ifs at h <;> obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    · simp only [C₁.wt_e hx]; abel
    · simp only [C₂.wt_e hx]; abel
  eps_e i b b' h := by
    split_ifs at h with hc <;> obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    · obtain ⟨a, h₁, h₂, h₃, -⟩ := C₁.exists_int_of_e_eq_some hx
      rw [h₂] at hc
      dsimp only
      rw [h₁, h₃, C₁.wt_e hx]
      revert hc
      induction C₂.eps i b.2 using WithBot.recBotCoe <;>
        simp [map_add, R.coroot_root, D.a_self, ← WithBot.coe_add, ← WithBot.coe_max,
          -WithBot.coe_sup, -WithBot.coe_one] <;> omega
    · obtain ⟨a, h₁, -, h₃, -⟩ := C₂.exists_int_of_e_eq_some hx
      rw [C₁.phi_eq, h₁] at hc
      dsimp only
      rw [h₁, h₃]
      revert hc
      induction C₁.eps i b.1 using WithBot.recBotCoe <;>
        simp [← WithBot.coe_add, ← WithBot.coe_max, -WithBot.coe_sup, -WithBot.coe_one] <;> omega
  phi_e i b b' h := by
    split_ifs at h with hc <;> obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    · obtain ⟨a, -, h₂, -, h₄⟩ := C₁.exists_int_of_e_eq_some hx
      rw [h₂] at hc
      dsimp only
      rw [h₂, h₄, C₂.phi_eq]
      revert hc
      induction C₂.eps i b.2 using WithBot.recBotCoe <;>
        simp [← WithBot.coe_add, ← WithBot.coe_max, -WithBot.coe_sup, -WithBot.coe_one] <;> omega
    · obtain ⟨a, h₁, h₂, -, h₄⟩ := C₂.exists_int_of_e_eq_some hx
      rw [C₁.phi_eq, h₁] at hc
      dsimp only
      rw [h₂, h₄, C₁.phi_eq, C₂.wt_e hx]
      revert hc
      induction C₁.eps i b.1 using WithBot.recBotCoe <;>
        simp [map_add, R.coroot_root, D.a_self, ← WithBot.coe_add, ← WithBot.coe_max,
          -WithBot.coe_sup, -WithBot.coe_one] <;> omega
  wt_f i b b' h := by
    split_ifs at h <;> obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    · simp only [C₁.wt_f hx]; abel
    · simp only [C₂.wt_f hx]; abel
  eps_f i b b' h := by
    split_ifs at h with hc <;> obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    · obtain ⟨a, h₁, h₂, h₃, -⟩ := C₁.exists_int_of_f_eq_some hx
      rw [h₂] at hc
      dsimp only
      rw [h₁, h₃, C₁.wt_f hx]
      revert hc
      induction C₂.eps i b.2 using WithBot.recBotCoe <;>
        simp [map_sub, R.coroot_root, D.a_self, ← WithBot.coe_add, ← WithBot.coe_max,
          -WithBot.coe_sup, -WithBot.coe_one] <;> omega
    · obtain ⟨a, h₁, -, h₃, -⟩ := C₂.exists_int_of_f_eq_some hx
      rw [C₁.phi_eq, h₁] at hc
      dsimp only
      rw [h₁, h₃]
      revert hc
      induction C₁.eps i b.1 using WithBot.recBotCoe <;>
        simp [← WithBot.coe_add, ← WithBot.coe_max, -WithBot.coe_sup, -WithBot.coe_one] <;> omega
  phi_f i b b' h := by
    split_ifs at h with hc <;> obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    · obtain ⟨a, -, h₂, -, h₄⟩ := C₁.exists_int_of_f_eq_some hx
      rw [h₂] at hc
      dsimp only
      rw [h₂, h₄, C₂.phi_eq]
      revert hc
      induction C₂.eps i b.2 using WithBot.recBotCoe <;>
        simp [← WithBot.coe_add, ← WithBot.coe_max, -WithBot.coe_sup, -WithBot.coe_one] <;> omega
    · obtain ⟨a, h₁, h₂, -, h₄⟩ := C₂.exists_int_of_f_eq_some hx
      rw [C₁.phi_eq, h₁] at hc
      dsimp only
      rw [h₂, h₄, C₁.phi_eq, C₂.wt_f hx]
      revert hc
      induction C₁.eps i b.1 using WithBot.recBotCoe <;>
        simp [map_sub, R.coroot_root, D.a_self, ← WithBot.coe_add, ← WithBot.coe_max,
          -WithBot.coe_sup, -WithBot.coe_one] <;> omega
  f_eq_some_iff i b b' := by
    constructor
    · intro h
      split_ifs at h with hc <;> obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      · obtain ⟨a, -, h₂, -, h₄⟩ := C₁.exists_int_of_f_eq_some hx
        rw [h₂] at hc
        rw [if_pos, (C₁.f_eq_some_iff i b.1 x).1 hx, Option.map_some]
        dsimp only
        rw [h₄]
        revert hc
        induction C₂.eps i b.2 using WithBot.recBotCoe <;> simp [-WithBot.coe_add] <;> omega
      · obtain ⟨a, h₁, -, h₃, -⟩ := C₂.exists_int_of_f_eq_some hx
        rw [h₁] at hc
        rw [if_neg, (C₂.f_eq_some_iff i b.2 x).1 hx, Option.map_some]
        dsimp only
        rw [h₃]
        revert hc
        induction C₁.phi i b.1 using WithBot.recBotCoe <;> simp [-WithBot.coe_add] <;> omega
    · intro h
      split_ifs at h with hc <;> obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      · obtain ⟨a, -, h₂, -, h₄⟩ := C₁.exists_int_of_e_eq_some hx
        rw [h₂] at hc
        rw [if_pos, (C₁.f_eq_some_iff i x b'.1).2 hx, Option.map_some]
        dsimp only
        rw [h₄]
        revert hc
        induction C₂.eps i b'.2 using WithBot.recBotCoe <;> simp [-WithBot.coe_add] <;> omega
      · obtain ⟨a, h₁, -, h₃, -⟩ := C₂.exists_int_of_e_eq_some hx
        rw [h₁] at hc
        rw [if_neg, (C₂.f_eq_some_iff i x b'.2).2 hx, Option.map_some]
        dsimp only
        rw [h₃]
        revert hc
        induction C₁.phi i b'.1 using WithBot.recBotCoe <;> simp [-WithBot.coe_add] <;> omega
  e_of_phi_eq_bot i b h := by
    obtain ⟨h₂, h₁⟩ := max_eq_bot.1 h
    rw [WithBot.add_eq_bot, or_iff_left WithBot.coe_ne_bot] at h₁
    rw [if_pos (by simp [(C₂.eps_eq_bot_iff i b.2).2 h₂]), C₁.e_of_phi_eq_bot h₁, Option.map_none]
  f_of_phi_eq_bot i b h := by
    obtain ⟨h₂, h₁⟩ := max_eq_bot.1 h
    rw [WithBot.add_eq_bot, or_iff_left WithBot.coe_ne_bot] at h₁
    rw [if_neg (by simp [h₁]), C₂.f_of_phi_eq_bot h₂, Option.map_none]

end Crystal

end Canon
