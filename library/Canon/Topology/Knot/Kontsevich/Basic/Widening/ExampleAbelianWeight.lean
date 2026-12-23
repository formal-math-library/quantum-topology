import Canon.Topology.Knot.Kontsevich.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination


noncomputable section

namespace KontsevichConnectedExample

open JacobiDiagram (HalfEdge IsRelabel)

variable {X : TangleSkeleton} {Y : Type*}

def weight (D : JacobiDiagram X Y) : ℚ :=
  if ∀ e ∈ D.ends, e.isInner = false then 2 ^ D.ends.card else 0

theorem weight_eq_zero_of_inner {D : JacobiDiagram X Y} {v : ℕ} {k : Fin 3}
    (hv : HalfEdge.inner v k ∈ D.ends) : weight D = 0 := by
  rw [weight, if_neg]
  intro h
  have := h _ hv
  simp [HalfEdge.isInner] at this

theorem inner_mem_of_pair_ne {D : JacobiDiagram X Y} {v : ℕ}
    (h : D.pair (.inner v 0) ≠ .inner v 0) : HalfEdge.inner v 0 ∈ D.ends := by
  by_contra hn
  exact h ((D.pair_eq_self _).2 hn)

theorem weight_eq_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (hσ : ∀ e, (σ e).isInner = e.isInner) : weight D' = weight D := by
  have hmem : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
  have hends : D'.ends = D.ends.map σ.toEmbedding := Finset.ext fun e => by
    rw [Finset.mem_map_equiv, ← hmem, Equiv.apply_symm_apply]
  have hall : (∀ e ∈ D'.ends, e.isInner = false) ↔ ∀ e ∈ D.ends, e.isInner = false := by
    rw [hends]
    constructor
    · intro H e he
      rw [← hσ e]
      exact H _ (Finset.mem_map_of_mem _ he)
    · intro H e he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 he
      rw [Equiv.coe_toEmbedding, hσ a]
      exact H a ha
  unfold weight
  rw [if_congr hall rfl rfl, hends, Finset.card_map]

theorem isInner_swap {_ : DecidableEq (HalfEdge X Y)} {a b : HalfEdge X Y}
    (hab : a.isInner = b.isInner)
    (e : HalfEdge X Y) : (Equiv.swap a b e).isInner = e.isInner := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hab]
  · rw [h2, hab]
  · rfl

theorem isInner_swap_inner {_ : DecidableEq (HalfEdge X Y)} (v w : ℕ) (k k' : Fin 3)
    (e : HalfEdge X Y) : (Equiv.swap (.inner v k) (.inner w k') e).isInner = e.isInner :=
  isInner_swap (a := .inner v k) (b := .inner w k') rfl e

theorem isInner_swap_foot {_ : DecidableEq (HalfEdge X Y)} (j j' : Fin X.circles ⊕ Fin X.arcs)
    (t t' : ℕ) (e : HalfEdge X Y) :
    (Equiv.swap (.foot j t) (.foot j' t') e).isInner = e.isInner :=
  isInner_swap (a := .foot j t) (b := .foot j' t') rfl e

theorem weight_relator {r : JacobiDiagram X Y →₀ ℚ} (hr : JacobiDiagram.Relator ℚ true r) :
    Finsupp.linearCombination ℚ weight r = 0 := by
  classical
  cases hr with
  | iso h =>
    obtain ⟨σ, hσ, hv, hl, φ, hf, -, -⟩ := h
    have hk : ∀ e, (σ e).isInner = e.isInner := fun e => by
      rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
      · obtain ⟨w, r, hw⟩ := hv v
        rw [hw]; rfl
      · obtain ⟨m, hm⟩ := hl y n
        rw [hm]; rfl
      · rw [hf]; rfl
    simp only [map_sub, Finsupp.linearCombination_single, one_smul,
      weight_eq_of_isRelabel hσ hk, sub_self]
  | as _ h =>
    obtain ⟨v, hv, hrel⟩ := h
    have h0 := weight_eq_zero_of_inner hv
    have h1 := weight_eq_of_isRelabel hrel (isInner_swap_inner _ _ _ _)
    simp only [map_add, Finsupp.linearCombination_single, one_smul, h1, h0, add_zero]
  | ihx _ h =>
    obtain ⟨u, w, huw, hp, h₁, h₂⟩ := h
    have hne : JacobiDiagram.HalfEdge.inner (X := X) (Y := Y) w 0 ≠ .inner u 0 := fun h =>
      huw (HalfEdge.inner.inj h).1.symm
    have h0 := weight_eq_zero_of_inner (inner_mem_of_pair_ne (hp ▸ hne))
    have e2 := weight_eq_of_isRelabel h₁ fun e => by
      rw [Equiv.Perm.mul_apply, isInner_swap_inner, isInner_swap_inner]
    have e3 := weight_eq_of_isRelabel h₂ fun e => by
      rw [Equiv.Perm.mul_apply, isInner_swap_inner, isInner_swap_inner]
    simp only [map_add, Finsupp.linearCombination_single, one_smul, e3, e2, h0, add_zero]
  | stu h =>
    obtain ⟨v, j, t, t', -, hS, -, hTU, -⟩ := h
    have hne : JacobiDiagram.HalfEdge.foot (X := X) (Y := Y) j t ≠ .inner v 0 := fun h => by
      cases h
    have h0 := weight_eq_zero_of_inner (inner_mem_of_pair_ne (hS ▸ hne))
    have hU := weight_eq_of_isRelabel hTU (isInner_swap_foot _ _ _ _)
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, hU, h0,
      zero_sub, neg_add_cancel]

variable (X Y) in
def weightForm : JacobiSpace ℚ X Y →ₗ[ℚ] ℚ :=
  (Submodule.span ℚ {r | JacobiDiagram.Relator ℚ true r}).liftQ
    (Finsupp.linearCombination ℚ weight)
    (Submodule.span_le.2 fun _ hr => LinearMap.mem_ker.2 (weight_relator hr))

theorem weightForm_mk (D : JacobiDiagram X Y) :
    weightForm X Y (Submodule.Quotient.mk (.single D 1)) = weight D := by
  rw [weightForm, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

abbrev circle : TangleSkeleton := (TangleSkeleton.twist 0).withCircles 1

abbrev j₀ : Fin circle.circles ⊕ Fin circle.arcs := .inl ⟨0, Nat.one_pos⟩

theorem eq_j₀ (j : Fin circle.circles ⊕ Fin circle.arcs) : j = j₀ := by
  rcases j with i | a
  · exact congrArg Sum.inl (Fin.ext (Nat.lt_one_iff.1 i.2))
  · exact a.elim0

def chord : JacobiDiagram circle Empty where
  ends := {.foot j₀ 0, .foot j₀ 1}
  pair := fun | .foot _ 0 => .foot j₀ 1 | .foot _ 1 => .foot j₀ 0 | e => e
  pair_pair e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | t⟩
    · rfl
    · exact y.elim
    · rw [eq_j₀ j]; rfl
    · rw [eq_j₀ j]; rfl
    · rfl
  pair_eq_self e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | t⟩
    · simp
    · exact y.elim
    · rw [eq_j₀ j]; simp
    · rw [eq_j₀ j]; simp
    · simp
  inner_mem v k k' h := by simp at h

def twoChords : JacobiDiagram circle Empty where
  ends := {.foot j₀ 0, .foot j₀ 1, .foot j₀ 2, .foot j₀ 3}
  pair := fun
    | .foot _ 0 => .foot j₀ 1 | .foot _ 1 => .foot j₀ 0
    | .foot _ 2 => .foot j₀ 3 | .foot _ 3 => .foot j₀ 2 | e => e
  pair_pair e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · rfl
    · exact y.elim
    · rw [eq_j₀ j]; rfl
    · rw [eq_j₀ j]; rfl
    · rw [eq_j₀ j]; rfl
    · rw [eq_j₀ j]; rfl
    · rfl
  pair_eq_self e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · simp
    · exact y.elim
    · rw [eq_j₀ j]; simp
    · rw [eq_j₀ j]; simp
    · rw [eq_j₀ j]; simp
    · rw [eq_j₀ j]; simp
    · simp
  inner_mem v k k' h := by simp at h

theorem chord_isConnected : chord.IsConnected := by
  refine ⟨⟨.foot j₀ 0, by simp [chord]⟩, fun e he e' he' => ?_⟩
  simp only [chord, Finset.mem_insert, Finset.mem_singleton] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact .refl
  · exact .single (Or.inl rfl)
  · exact .single (Or.inl rfl)
  · exact .refl

theorem twoChords_not_isConnected : twoChords.ends.Nonempty ∧ ¬ twoChords.IsConnected := by
  refine ⟨⟨.foot j₀ 0, by simp [twoChords]⟩, fun h => ?_⟩
  have hpath := h.2 (.foot j₀ 0) (by simp [twoChords]) (.foot j₀ 2) (by simp [twoChords])
  have key : ∀ b, Relation.ReflTransGen (fun a b => b = twoChords.pair a ∨
      ∃ v k k', a = .inner v k ∧ b = .inner v k') (.foot j₀ 0) b →
      b = .foot j₀ 0 ∨ b = .foot j₀ 1 := by
    intro b hb
    induction hb with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      rcases ih with rfl | rfl <;> rcases hbc with rfl | ⟨v, k, k', hv, -⟩
      · exact Or.inr rfl
      · cases hv
      · exact Or.inl rfl
      · cases hv
  rcases key _ hpath with h0 | h0 <;> simp at h0

theorem weight_empty : weight (JacobiDiagram.empty X Y) = 1 := by
  simp [weight, JacobiDiagram.empty]

theorem weight_chord : weight chord = 4 := by
  rw [weight, if_pos]
  · rw [show chord.ends = {.foot j₀ 0, .foot j₀ 1} from rfl, Finset.card_pair (by simp)]
    norm_num
  · intro e he
    simp only [chord, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rfl

theorem weight_twoChords : weight twoChords = 16 := by
  rw [weight, if_pos]
  · rw [show twoChords.ends = {.foot j₀ 0, .foot j₀ 1, .foot j₀ 2, .foot j₀ 3} from rfl,
      Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by simp)]
    norm_num
  · intro e he
    simp only [twoChords, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl

theorem chord_class_ne_zero :
    (Submodule.Quotient.mk (.single chord 1) : JacobiSpace ℚ circle Empty) ≠ 0 := by
  intro h
  have := congrArg (weightForm circle Empty) h
  rw [weightForm_mk, weight_chord, map_zero] at this
  norm_num at this

theorem chord_class_mem_connectedPart :
    (Submodule.Quotient.mk (.single chord 1) : JacobiSpace ℚ circle Empty) ∈
      JacobiSpace.connectedPart ℚ circle Empty :=
  Submodule.subset_span ⟨chord, chord_isConnected, rfl⟩

theorem connectedPart_ne_bot : JacobiSpace.connectedPart ℚ circle Empty ≠ ⊥ := fun h =>
  chord_class_ne_zero ((Submodule.mem_bot ℚ).1 (h ▸ chord_class_mem_connectedPart))

theorem empty_class_ne :
    (Submodule.Quotient.mk (.single (JacobiDiagram.empty circle Empty) 1) :
      JacobiSpace ℚ circle Empty) ≠ 0 ∧
    (Submodule.Quotient.mk (.single (JacobiDiagram.empty circle Empty) 1) :
      JacobiSpace ℚ circle Empty) ≠ Submodule.Quotient.mk (.single chord 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (weightForm circle Empty) h
    rw [weightForm_mk, weight_empty, map_zero] at this
    norm_num at this
  · have := congrArg (weightForm circle Empty) h
    rw [weightForm_mk, weightForm_mk, weight_empty, weight_chord] at this
    norm_num at this

theorem empty_not_isConnected : ¬ (JacobiDiagram.empty circle Empty).IsConnected :=
  fun h => Finset.not_nonempty_empty h.1

end KontsevichConnectedExample
