/-
The twists along the circles of Wajnryb's configuration on tuples of loops.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.UniversalTuple

/-!
# Circles of the standard surface acting on tuples

The standard surface is the double of a disc with holes.  The twists along the rim of a hole,
along the circle over the gap after a hole, along a circle of the upper sheet round consecutive
holes and along a circle of the lower sheet round the first holes act on tuples of loops and arcs.
With a power of the twisted curve in its place they give the powers of the twists.

## Main definitions

* `Surface.Wajnryb.Circle`: the circles, with `center` and `act`.
* `Surface.Wajnryb.Circle.shift`: the circle one hole further right.

## Main results

* `Surface.Wajnryb.Circle.relation_act`: twists preserve the relation.
* `Surface.Wajnryb.Circle.act_act`, `Surface.Wajnryb.Circle.center_act`: powers compose.
* `Surface.Wajnryb.Circle.act_shift`: the first hole is left alone.
-/

open Canon.CharacterVariety.HandlebodyDensity

namespace Surface.Wajnryb

variable {G H : Type*} [Group G] [Group H]

/-- The circles: the rim of the hole `i`, the circle over the gap after the hole `i`, the circle
of the upper sheet round the holes `i, …, j - 1`, the circle of the lower sheet round the first
`j` holes. -/
inductive Circle
  | rim (i : ℕ)
  | gap (i : ℕ)
  | upper (i j : ℕ)
  | lower (j : ℕ)

namespace Circle

/-- The loop of a circle. -/
def center : Circle → Tuple G → G
  | rim i, P => P.x i
  | gap i, P => (P.s i)⁻¹ * P.s (i + 1)
  | upper i j, P => (prefixProd P.x i)⁻¹ * prefixProd P.x j
  | lower j, P => prefixProd P.y j

/-- The twist with `m` in place of the loop of the circle, in genus `g`. -/
def act (g : ℕ) : Circle → G → Tuple G → Tuple G
  | rim i, m, P => ⟨P.x, fun k => if k = i then P.s k * m else P.s k⟩
  | gap i, m, P => ⟨fun k => if k = i then P.x k * m
      else if k = i + 1 ∧ k < g then m⁻¹ * P.x k else P.x k, P.s⟩
  | upper i j, m, P => ⟨fun k => if i ≤ k ∧ k < j then m⁻¹ * P.x k * m else P.x k,
      fun k => if i ≤ k ∧ k < j then P.s k * m else P.s k⟩
  | lower j, m, P => ⟨P.x, fun k => if k < j then m * P.s k else P.s k⟩

/-- The circle lies on the surface of genus `g`. -/
def Valid (g : ℕ) : Circle → Prop
  | rim i => i < g
  | gap i => i < g
  | upper i j => i ≤ j ∧ j ≤ g
  | lower j => j ≤ g

/-- The circle one hole further right. -/
def shift : Circle → Circle
  | rim i => rim (i + 1)
  | gap i => gap (i + 1)
  | upper i j => upper (i + 1) (j + 1)
  | lower j => lower (j + 1)

/-- Loops of circles commute with homomorphisms. -/
theorem center_map (f : G →* H) (σ : Circle) (P : Tuple G) :
    σ.center (P.map f) = f (σ.center P) := by
  cases σ with
  | rim i => rfl
  | gap i => simp [center, Tuple.map]
  | upper i j => simp [center, map_prefixProd f, Tuple.map]
  | lower j => simp [center, map_prefixProd f, Tuple.y_map]

/-- Twists commute with homomorphisms. -/
theorem act_map (f : G →* H) (g : ℕ) (σ : Circle) (m : G) (P : Tuple G) :
    σ.act g (f m) (P.map f) = (σ.act g m P).map f := by
  cases σ <;> simp only [act, Tuple.map] <;> congr 1 <;> funext k <;>
    simp only [Function.comp_apply] <;> split_ifs <;> simp

/-- Twisting by `1` does nothing. -/
theorem act_one (g : ℕ) (σ : Circle) (P : Tuple G) : σ.act g 1 P = P := by
  cases σ <;> simp only [act] <;> congr 1 <;> funext k <;> simp

/-- Two twists along one circle by commuting elements compose. -/
theorem act_act {a b : G} (h : Commute a b) (g : ℕ) (σ : Circle) (P : Tuple G) :
    σ.act g a (σ.act g b P) = σ.act g (a * b) P := by
  cases σ <;> simp only [act] <;> congr 1 <;> funext k <;> split_ifs <;>
    first
      | rfl
      | omega
      | (group; done)
      | (rw [h.eq]; group)

/-- Twists leave the loops beyond the holes trivial. -/
theorem act_eq_one {g : ℕ} {σ : Circle} (hσ : σ.Valid g) {m : G} {P : Tuple G}
    (hP : ∀ k, g ≤ k → P.x k = 1 ∧ P.s k = 1) {k : ℕ} (hk : g ≤ k) :
    (σ.act g m P).x k = 1 ∧ (σ.act g m P).s k = 1 := by
  obtain ⟨hx, hs⟩ := hP k hk
  cases σ <;> simp only [Valid] at hσ <;> simp only [act] <;> constructor <;>
    first
      | assumption
      | (split_ifs <;> omega)

/-- An upper twist leaves the products of the loops up to its first and from its last hole. -/
theorem prefixProd_upper {g : ℕ} {i j : ℕ} (hij : i ≤ j) {m : G} {P : Tuple G}
    (h : Commute m ((upper i j).center P)) {k : ℕ} (hk : k ≤ i ∨ j ≤ k) :
    prefixProd ((upper i j).act g m P).x k = prefixProd P.x k := by
  have hlow : ∀ k ≤ i, prefixProd ((upper i j).act g m P).x k = prefixProd P.x k := fun k hk =>
    prefixProd_congr fun l hl => by simp [act, show ¬(i ≤ l ∧ l < j) by omega]
  rcases hk with hk | hk
  · exact hlow k hk
  have hmid : ∀ n, i + n ≤ j → prefixProd ((upper i j).act g m P).x (i + n) =
      prefixProd P.x i * m⁻¹ * ((prefixProd P.x i)⁻¹ * prefixProd P.x (i + n)) * m := by
    intro n hn
    induction n with
    | zero => simp [hlow i le_rfl]
    | succ n ih =>
      rw [← add_assoc, prefixProd_succ, prefixProd_succ, ih (by omega)]
      simp [act, show i ≤ i + n ∧ i + n < j by omega, mul_assoc]
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [hmid n le_rfl, mul_assoc (prefixProd P.x i), mul_assoc, mul_assoc,
      show (prefixProd P.x i)⁻¹ * prefixProd P.x (i + n) * m =
        m * ((prefixProd P.x i)⁻¹ * prefixProd P.x (i + n)) from h.eq.symm]
    group
  | succ k hk ih =>
    rw [prefixProd_succ, prefixProd_succ, ih]
    simp [act, show ¬(i ≤ k ∧ k < j) by omega]

/-- An upper twist fixes the loops of the lower sheet. -/
theorem y_upper (g i j : ℕ) (m : G) (P : Tuple G) : ((upper i j).act g m P).y = P.y := by
  funext k
  simp only [Tuple.y, act]
  split_ifs <;> group

/-- A lower twist leaves the products of the lower loops from its last hole on. -/
theorem prefixProd_lower {g j : ℕ} {m : G} {P : Tuple G}
    (h : Commute m ((lower j).center P)) {k : ℕ} (hk : j ≤ k) :
    prefixProd ((lower j).act g m P).y k = prefixProd P.y k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have e : ∀ l < j, ((lower j).act g m P).y l = m * P.y l * m⁻¹ := fun l hl => by
      simp only [Tuple.y, act, if_pos hl]
      group
    rw [prefixProd_congr e, prefixProd_conj, show m * prefixProd P.y j = prefixProd P.y j * m
      from h.eq, mul_inv_cancel_right]
  | succ k hk ih =>
    rw [prefixProd_succ, prefixProd_succ, ih]
    simp [Tuple.y, act, show ¬k < j by omega]

/-- A commuting element does not move the loop of the circle. -/
theorem center_act {g : ℕ} {σ : Circle} (hσ : σ.Valid g) {m : G} {P : Tuple G}
    (h : Commute m (σ.center P)) : σ.center (σ.act g m P) = σ.center P := by
  cases σ with
  | rim i => rfl
  | gap i => rfl
  | upper i j =>
    rw [center, prefixProd_upper hσ.1 h (.inl le_rfl), prefixProd_upper hσ.1 h (.inr le_rfl)]
    rfl
  | lower j => exact prefixProd_lower h le_rfl

/-- Twists by commuting elements preserve the relation. -/
theorem relation_act {g : ℕ} {σ : Circle} (hσ : σ.Valid g) {m : G} {P : Tuple G}
    (hg : P.s g = 1) (h : Commute m (σ.center P)) (hP : P.Relation g) :
    (σ.act g m P).Relation g := by
  cases σ with
  | rim i =>
    refine (prefixProd_congr fun k _ => ?_).trans hP
    simp only [Tuple.y, act]
    split_ifs with hk
    · subst hk
      rw [mul_assoc (P.s k), show m * P.x k = P.x k * m from h.eq]
      group
    · rfl
  | gap i =>
    set Q := (gap i).act g m P
    have hlow : ∀ k ≤ i, prefixProd Q.x k = prefixProd P.x k ∧
        prefixProd Q.y k = prefixProd P.y k := fun k hk =>
      ⟨prefixProd_congr fun l hl => by
          simp [Q, act, show l ≠ i by omega, show ¬(l = i + 1 ∧ l < g) by omega],
        prefixProd_congr fun l hl => by
          simp [Q, Tuple.y, act, show l ≠ i by omega, show ¬(l = i + 1 ∧ l < g) by omega]⟩
    have hone : prefixProd Q.x (i + 1) = prefixProd P.x (i + 1) * m ∧
        prefixProd Q.y (i + 1) = prefixProd P.y (i + 1) * (P.s i * m * (P.s i)⁻¹) := by
      rw [prefixProd_succ, prefixProd_succ, prefixProd_succ, prefixProd_succ,
        (hlow i le_rfl).1, (hlow i le_rfl).2]
      simp [Q, Tuple.y, act, mul_assoc]
    have hcen : m * ((P.s i)⁻¹ * P.s (i + 1)) = (P.s i)⁻¹ * P.s (i + 1) * m := h.eq
    rcases (show i + 1 ≤ g from hσ).eq_or_lt with e | e
    · subst e
      rw [hg, mul_one] at hcen
      rw [Tuple.Relation, hone.1, hone.2, hP, show P.s i * m * (P.s i)⁻¹ =
        P.s i * (m * (P.s i)⁻¹) by group, hcen, ← mul_assoc (P.s i), mul_inv_cancel, one_mul]
    · have hhigh : ∀ k, i + 2 ≤ k → k ≤ g → prefixProd Q.x k = prefixProd P.x k ∧
          prefixProd Q.y k = prefixProd P.y k := fun k hk hkg => by
        induction k, hk using Nat.le_induction with
        | base =>
          have hc' : m * (P.s (i + 1))⁻¹ = ((P.s i)⁻¹ * P.s (i + 1))⁻¹ * m * (P.s i)⁻¹ := by
            rw [eq_comm, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hcen]
            group
          show prefixProd Q.x (i + 1) * Q.x (i + 1) = prefixProd P.x (i + 1) * P.x (i + 1) ∧
            prefixProd Q.y (i + 1) * Q.y (i + 1) = prefixProd P.y (i + 1) * P.y (i + 1)
          rw [hone.1, hone.2]
          simp only [Q, Tuple.y, act, show i + 1 ≠ i by omega, e, and_self, if_false, if_true]
          constructor
          · group
          · rw [show P.s (i + 1) * (m⁻¹ * P.x (i + 1)) * (P.s (i + 1))⁻¹ =
                (m * (P.s (i + 1))⁻¹)⁻¹ * P.x (i + 1) * (P.s (i + 1))⁻¹ by group, hc']
            group
        | succ k hk ih =>
          show prefixProd Q.x k * Q.x k = prefixProd P.x k * P.x k ∧
            prefixProd Q.y k * Q.y k = prefixProd P.y k * P.y k
          rw [(ih (by omega)).1, (ih (by omega)).2]
          constructor <;>
            simp [Q, Tuple.y, act, show k ≠ i by omega, show ¬(k = i + 1 ∧ k < g) by omega]
      rw [Tuple.Relation, (hhigh g e le_rfl).1, (hhigh g e le_rfl).2, hP]
  | upper i j =>
    rw [Tuple.Relation, y_upper, prefixProd_upper hσ.1 h (.inr hσ.2)]
    exact hP
  | lower j =>
    rw [Tuple.Relation, prefixProd_lower h hσ]
    exact hP

/-- The loops and arcs without those of the first hole. -/
def _root_.Canon.CharacterVariety.HandlebodyDensity.Tuple.tail (P : Tuple G) : Tuple G :=
  ⟨fun k => P.x (k + 1), fun k => P.s (k + 1)⟩

/-- A product of first loops splits off the first. -/
theorem prefixProd_succ' (x : ℕ → G) (n : ℕ) :
    prefixProd x (n + 1) = x 0 * prefixProd (fun k => x (k + 1)) n := by
  induction n with
  | zero => simp [prefixProd_succ]
  | succ n ih => rw [prefixProd_succ, ih, prefixProd_succ, mul_assoc]

/-- Shifted circles are circles of the holes after the first. -/
theorem center_shift {σ : Circle} (hσ : ∀ j, σ ≠ lower j) (P : Tuple G) :
    σ.shift.center P = σ.center P.tail := by
  cases σ with
  | rim i => rfl
  | gap i => rfl
  | upper i j =>
    simp only [shift, center, prefixProd_succ']
    simp only [Tuple.tail]
    group
  | lower j => exact absurd rfl (hσ j)

/-- A shifted twist is the twist of the holes after the first and fixes those of the first. -/
theorem act_shift {σ : Circle} (hσ : ∀ j, σ ≠ lower j) (g : ℕ) (m : G) (P : Tuple G) :
    (σ.shift.act (g + 1) m P).tail = σ.act g m P.tail ∧
      (σ.shift.act (g + 1) m P).x 0 = P.x 0 ∧ (σ.shift.act (g + 1) m P).s 0 = P.s 0 := by
  cases σ with
  | lower j => exact absurd rfl (hσ j)
  | _ => simp [shift, act, Tuple.tail]

/-- The circles of the genus `g` lie on the surface one hole larger. -/
theorem valid_shift {g : ℕ} {σ : Circle} (hσ : σ.Valid g) : σ.shift.Valid (g + 1) := by
  cases σ <;> simp only [shift, Valid] at hσ ⊢ <;> omega

end Circle

end Surface.Wajnryb
