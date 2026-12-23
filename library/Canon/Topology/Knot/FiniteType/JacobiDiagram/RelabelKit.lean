import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space


noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

universe u₁ u₂ u₃ u₄

section Props

variable (R : Type u₁) [CommRing R]

def LegHomogeneous {X : TangleSkeleton} {Y : Type u₂} (y : Y) (r : JacobiDiagram X Y →₀ R) :
    Prop :=
  ∃ ℓ, ∀ D ∈ r.support, (D.legIndices y).card = ℓ

end Props

section Relabel

variable {X : TangleSkeleton} {Y : Type u₂}

theorem mem_legIndices {D : JacobiDiagram X Y} {y : Y} {n : ℕ} :
    n ∈ D.legIndices y ↔ HalfEdge.leg y n ∈ D.ends :=
  Finset.mem_preimage

theorem mem_ends_iff_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (e : HalfEdge X Y) : σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h e, σ.apply_eq_iff_eq]

theorem _root_.JacobiWheels.legIndices_eq_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} {y : Y} (h : IsRelabel σ D D') (hl : ∀ n, σ (.leg y n) = .leg y n) :
    D'.legIndices y = D.legIndices y := by
  ext n
  rw [mem_legIndices, mem_legIndices, ← mem_ends_iff_of_isRelabel h, hl n]

theorem card_legIndices_le_of_isIso {D D' : JacobiDiagram X Y} (h : IsIso D D') (y : Y) :
    (D.legIndices y).card ≤ (D'.legIndices y).card := by
  obtain ⟨σ, hσ, -, hl, -⟩ := h
  choose m hm using hl y
  refine Finset.card_le_card_of_injOn m (fun n hn => ?_) (fun a _ b _ hab => ?_)
  · rw [Finset.mem_coe, mem_legIndices, ← hm, mem_ends_iff_of_isRelabel hσ]
    exact mem_legIndices.1 hn
  · have := congrArg σ.symm ((hm a).trans (congrArg (HalfEdge.leg y) hab) |>.trans (hm b).symm)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
    exact (HalfEdge.leg.inj this).2

theorem card_legIndices_eq_of_isIso {D D' : JacobiDiagram X Y} (h : IsIso D D') (y : Y) :
    (D'.legIndices y).card = (D.legIndices y).card :=
  le_antisymm (card_legIndices_le_of_isIso ((isoSetoid X Y).iseqv.symm h) y)
    (card_legIndices_le_of_isIso h y)

theorem swap_inner_leg {inst : DecidableEq (HalfEdge X Y)} (v w : ℕ) (k l : Fin 3) (y : Y)
    (n : ℕ) : @Equiv.swap _ inst (.inner v k) (.inner w l) (.leg y n) = .leg y n :=
  @Equiv.swap_apply_of_ne_of_ne _ inst _ _ _ nofun nofun

theorem legIndices_eq_of_isAS {D D' : JacobiDiagram X Y} (h : IsAS D D') (y : Y) :
    D'.legIndices y = D.legIndices y := by
  obtain ⟨v, -, hσ⟩ := h
  exact JacobiWheels.legIndices_eq_of_isRelabel hσ fun n => swap_inner_leg _ _ _ _ y n

theorem legIndices_eq_of_isIHX₁₂ {D₁ D₂ D₃ : JacobiDiagram X Y} (h : IsIHX D₁ D₂ D₃) (y : Y) :
    D₂.legIndices y = D₁.legIndices y := by
  obtain ⟨u, w, -, -, h12, -⟩ := h
  refine JacobiWheels.legIndices_eq_of_isRelabel h12 fun n => ?_
  rw [Equiv.Perm.mul_apply, swap_inner_leg, swap_inner_leg]

theorem legIndices_eq_of_isIHX₂₃ {D₁ D₂ D₃ : JacobiDiagram X Y} (h : IsIHX D₁ D₂ D₃) (y : Y) :
    D₃.legIndices y = D₂.legIndices y := by
  obtain ⟨u, w, -, -, -, h23⟩ := h
  refine JacobiWheels.legIndices_eq_of_isRelabel h23 fun n => ?_
  rw [Equiv.Perm.mul_apply, swap_inner_leg, swap_inner_leg]

def footPerm (φ : Equiv.Perm ℕ) : Equiv.Perm (HalfEdge X Y) where
  toFun
    | .foot j t => .foot j (φ t)
    | e => e
  invFun
    | .foot j t => .foot j (φ.symm t)
    | e => e
  left_inv
    | .inner .. => rfl
    | .leg .. => rfl
    | .foot j t => congrArg (HalfEdge.foot j) (φ.symm_apply_apply t)
  right_inv
    | .inner .. => rfl
    | .leg .. => rfl
    | .foot j t => congrArg (HalfEdge.foot j) (φ.apply_symm_apply t)

theorem footPerm_foot (φ : Equiv.Perm ℕ) (j : Fin X.circles ⊕ Fin X.arcs) (t : ℕ) :
    footPerm (X := X) (Y := Y) φ (.foot j t) = .foot j (φ t) :=
  rfl

theorem footPerm_inner (φ : Equiv.Perm ℕ) (v : ℕ) (k : Fin 3) :
    footPerm (X := X) (Y := Y) φ (.inner v k) = .inner v k :=
  rfl

theorem footPerm_leg (φ : Equiv.Perm ℕ) (y : Y) (n : ℕ) :
    footPerm (X := X) (Y := Y) φ (.leg y n) = .leg y n :=
  rfl

end Relabel

section H3

variable (R : Type u₁) [CommRing R]

theorem legHomogeneous_pair {X : TangleSkeleton} {Y : Type u₂} (y : Y)
    {D D' : JacobiDiagram X Y} (hDD' : (D'.legIndices y).card = (D.legIndices y).card)
    (r : JacobiDiagram X Y →₀ R) (hr : ∀ E, E ≠ D → E ≠ D' → r E = 0) :
    LegHomogeneous R y r := by
  refine ⟨(D.legIndices y).card, fun E hE => ?_⟩
  by_cases h1 : E = D
  · rw [h1]
  by_cases h2 : E = D'
  · rw [h2, hDD']
  exact absurd (hr E h1 h2) (Finsupp.mem_support_iff.1 hE)

end H3

section Gluing

variable {X : TangleSkeleton} {Y : Type u₂}

def _root_.JacobiWheels.GlueAlive (y : Y) (D : JacobiDiagram X Y)
    (C : JacobiDiagram (.twist 0) Unit) (M : Finset (ℕ × ℕ))
    (a : HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit) : Prop :=
  (∃ x ∈ D.ends, a = .inl x ∧ ∀ p ∈ M, x ≠ .leg y p.1) ∨
    ∃ x ∈ C.ends, a = .inr x ∧ ∀ p ∈ M, x ≠ .leg () p.2

def _root_.JacobiWheels.GlueStep (y : Y) (D : JacobiDiagram X Y)
    (C : JacobiDiagram (.twist 0) Unit) (M : Finset (ℕ × ℕ))
    (a b : HalfEdge X Y ⊕ HalfEdge (.twist 0) Unit) : Prop :=
  (∃ x ∈ D.ends, a = .inl x ∧ b = .inl (D.pair x)) ∨
    (∃ x ∈ C.ends, a = .inr x ∧ b = .inr (C.pair x)) ∨ ∃ p ∈ M,
      a = .inl (.leg y p.1) ∧ b = .inr (.leg () p.2) ∨
        a = .inr (.leg () p.2) ∧ b = .inl (.leg y p.1)

def GluePartner : Prop :=
  ∀ (y : Y) (D : JacobiDiagram X Y) (C : JacobiDiagram (.twist 0) Unit) (M : Finset (ℕ × ℕ)),
    M ⊆ D.legIndices y ×ˢ C.legIndices () → Set.InjOn Prod.fst (↑M : Set (ℕ × ℕ)) →
    Set.InjOn Prod.snd (↑M : Set (ℕ × ℕ)) → ∀ a, JacobiWheels.GlueAlive y D C M a →
      ∃ b, JacobiWheels.GlueAlive y D C M b ∧ a ≠ b ∧
        Relation.ReflTransGen (JacobiWheels.GlueStep y D C M) a b

end Gluing

end JacobiDiagram
