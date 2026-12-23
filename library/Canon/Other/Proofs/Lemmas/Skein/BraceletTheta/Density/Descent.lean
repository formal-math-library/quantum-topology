import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Density.ShearWalk
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Lattice

/-!
# A flip that lowers the crossings

An exponent `x` on the edges of a gluing has on each side a reach: how far the strands turning
round the vertex at the start of the side get. It is found by going through the fan of that vertex.
With the reaches each edge gets a number of crossings, that of the curves of `x` pushed to the
marked points, and these numbers are all zero only if `x` is non-negative on the interior edges.
If some number is positive and the walks of `-x` have no loop, then some flip lowers the number on
its edge: otherwise the middle place of an edge with most crossings would walk for ever through
middle places of such edges.

## Main results

* `Canon.TriangleGluing.exists_isFanReach`
* `Canon.TriangleGluing.IsFanReach.exists_flipCrossings_lt`
-/

noncomputable section

open Function

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

open scoped Classical in
/-- What the fan beyond a side hands over to the next side of its face: the reach of the glued
side less the exponent of the edge; the opposite of the reach on the boundary. -/
def fanShift (x : E → ℤ) (ρ : F × Fin 3 → ℤ) (s : F × Fin 3) : ℤ :=
  if G.IsBoundarySide s then -ρ s else ρ (G.glueSide s) - x (G.side s.1 s.2)

/-- The reaches of an exponent: on each side the positive part of what the fan beyond the previous
side hands over. -/
def IsFanReach (x : E → ℤ) (ρ : F × Fin 3 → ℤ) : Prop :=
  ∀ s, ρ s = max 0 (G.fanShift x ρ (prevSide s))

/-- The crossings with the edge of a side of the curves of `x`, pushed to the marked points. -/
def crossings (x : E → ℤ) (ρ : F × Fin 3 → ℤ) (s : F × Fin 3) : ℤ :=
  max 0 (ρ s + G.fanShift x ρ s)

/-- The crossings with the new edge when the edge of a side is flipped. -/
def flipCrossings (x : E → ℤ) (ρ : F × Fin 3 → ℤ) (h : F × Fin 3) : ℤ :=
  max 0 (max 0 (G.fanShift x ρ (nextSide h) + max 0 (-x (G.side h.1 h.2))) +
    max 0 (G.fanShift x ρ (nextSide (G.glueSide h)) + max 0 (-x (G.side h.1 h.2))) +
    x (G.side h.1 h.2))

variable {G} {x : E → ℤ} {ρ : F × Fin 3 → ℤ}

lemma fanShift_of_isBoundarySide {s : F × Fin 3} (hs : G.IsBoundarySide s) :
    G.fanShift x ρ s = -ρ s :=
  if_pos hs

lemma fanShift_of_not_isBoundarySide {s : F × Fin 3} (hs : ¬G.IsBoundarySide s) :
    G.fanShift x ρ s = ρ (G.glueSide s) - x (G.side s.1 s.2) :=
  if_neg hs

variable [Finite F]

/-- An interior side is glued to a side of another face. -/
lemma fst_glueSide_ne (hc : ∀ k, ¬Relation.TransGen G.NextCorner k k) {h : F × Fin 3}
    (hh : ¬G.IsBoundarySide h) : (G.glueSide h).1 ≠ h.1 := fun e => by
  have hne : G.glueSide h ≠ h := fun e' => hh (glueSide_eq_self_iff.1 e')
  have key : ∀ {turn : F × Fin 3 → F × Fin 3}, turn = nextSide ∨ turn = prevSide →
      ∀ t, turn t = h → G.glueSide h = t → False := fun {turn} hturn t ht hglue => by
    obtain ⟨i, -, hi⟩ := exists_isBoundarySide_turn hc turn hturn t
    have hfix : IsFixedPt (G.glueSide ∘ turn) t := by
      rw [IsFixedPt, comp_apply, ht, hglue]
    rw [hfix.iterate i, ht] at hi
    exact hh hi
  rcases (show ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 by decide) h.2 (G.glueSide h).2 with
    e' | e' | e'
  · exact hne (Prod.ext e e')
  · exact key (.inr rfl) (nextSide h) (prevSide_nextSide h) (Prod.ext e e')
  · exact key (.inl rfl) (prevSide h) (nextSide_prevSide h) (Prod.ext e e')

/-- Fans end, so every exponent has reaches. -/
theorem exists_isFanReach (hc : ∀ k, ¬Relation.TransGen G.NextCorner k k) (x : E → ℤ) :
    ∃ ρ, G.IsFanReach x ρ := by
  set f : (F × Fin 3 → ℤ) → F × Fin 3 → ℤ := fun ρ s => max 0 (G.fanShift x ρ (prevSide s))
  have hnn : ∀ i s, 0 ≤ (f^[i]) 0 s := fun i s => by
    cases i with
    | zero => rfl
    | succ i => rw [iterate_succ_apply']; exact le_max_left _ _
  have hzero : ∀ i s, G.IsBoundarySide (prevSide s) → (f^[i + 1]) 0 s = 0 := fun i s hs => by
    rw [iterate_succ_apply']
    show max 0 (G.fanShift x _ (prevSide s)) = 0
    rw [fanShift_of_isBoundarySide hs]
    exact max_eq_left (neg_nonpos.2 (hnn i _))
  have hstable : ∀ d s, G.IsBoundarySide (prevSide ((G.glueSide ∘ prevSide)^[d] s)) →
      ∀ i, d ≤ i → (f^[i + 1]) 0 s = (f^[d + 1]) 0 s := by
    intro d
    induction d with
    | zero => exact fun s hs i _ => by rw [hzero i s hs, hzero 0 s hs]
    | succ d ih =>
      intro s hs i hi
      obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      by_cases hb : G.IsBoundarySide (prevSide s)
      · rw [hzero _ s hb, hzero _ s hb]
      · rw [iterate_succ_apply' f (i + 1), iterate_succ_apply' f (d + 1)]
        show max 0 (G.fanShift x _ _) = max 0 (G.fanShift x _ _)
        rw [fanShift_of_not_isBoundarySide hb, fanShift_of_not_isBoundarySide hb,
          ih _ (by simpa [iterate_succ_apply] using hs) i (by omega)]
  refine ⟨(f^[Nat.card (F × Fin 3) + 1]) 0, fun s => ?_⟩
  show _ = f _ s
  obtain ⟨d, hd, hb⟩ := exists_isBoundarySide_turn hc prevSide (.inr rfl) s
  rw [← iterate_succ_apply' f, hstable d s hb _ hd, hstable d s hb _ (hd.trans (Nat.le_succ _))]

namespace IsFanReach

omit [Finite F] in
lemma nonneg (hρ : G.IsFanReach x ρ) (s : F × Fin 3) : 0 ≤ ρ s :=
  (hρ s).symm ▸ le_max_left _ _

omit [Finite F] in
lemma crossings_of_isBoundarySide {s : F × Fin 3} (hs : G.IsBoundarySide s) :
    G.crossings x ρ s = 0 := by
  rw [crossings, fanShift_of_isBoundarySide hs, add_neg_cancel, max_self]

/-- The two sides of an edge have the same crossings. -/
lemma crossings_glueSide (s : F × Fin 3) :
    G.crossings x ρ (G.glueSide s) = G.crossings x ρ s := by
  by_cases hs : G.IsBoundarySide s
  · rw [glueSide_eq_self_iff.2 hs]
  have hs' : ¬G.IsBoundarySide (G.glueSide s) := by
    rwa [IsBoundarySide, side_glueSide]
  rw [crossings, crossings, fanShift_of_not_isBoundarySide hs',
    fanShift_of_not_isBoundarySide hs, involutive_glueSide, side_glueSide]
  ring_nf

omit [Finite F] in
/-- Without crossings the exponent of an interior edge is non-negative. -/
lemma nonneg_of_crossings_eq_zero (hρ : G.IsFanReach x ρ) {s : F × Fin 3}
    (hs : ¬G.IsBoundarySide s) (h : G.crossings x ρ s = 0) : 0 ≤ x (G.side s.1 s.2) := by
  rw [crossings, fanShift_of_not_isBoundarySide hs, max_eq_left_iff] at h
  linarith [hρ.nonneg s, hρ.nonneg (G.glueSide s)]

/-- If no flip lowers the crossings `C` of an edge with most crossings, the walk of a middle place
leaves over an edge with `C` crossings, at a middle place. -/
private lemma middle_step {F₁ G₁ H I t C m : ℤ} (hC : 0 < C)
    (hCe : C = max 0 G₁ + max 0 I - t)
    (ha : max 0 (max 0 (max 0 I - t) + F₁) ≤ C) (hb : max 0 (max 0 F₁ + G₁) ≤ C)
    (hc : max 0 (max 0 (max 0 G₁ - t) + H) ≤ C) (hd : max 0 (max 0 H + I) ≤ C)
    (hnew : C ≤ max 0 (max 0 (F₁ + max 0 (-t)) + max 0 (H + max 0 (-t)) + t))
    (hm : |2 * m + 1 + (max 0 G₁ + t - max 0 I)| ≤ 1) :
    if 0 ≤ m then max 0 (max 0 (max 0 I - t) + F₁) = C ∧
      |2 * m + 1 - (max 0 (max 0 I - t) - F₁)| ≤ 1
    else max 0 (max 0 F₁ + G₁) = C ∧ |2 * m + 1 - (max 0 F₁ - G₁)| ≤ 1 := by
  obtain ⟨p, hp⟩ : ∃ p, p = max 0 G₁ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = max 0 I := ⟨_, rfl⟩
  rw [← hp, ← hq] at hCe hm
  rw [← hq] at ha ⊢
  rw [← hp] at hc
  have hA : max 0 F₁ + G₁ ≤ C := (le_max_right _ _).trans hb
  have hD : max 0 H + I ≤ C := (le_max_right _ _).trans hd
  have hB : max 0 (q - t) + F₁ ≤ C := (le_max_right _ _).trans ha
  have hE : max 0 (p - t) + H ≤ C := (le_max_right _ _).trans hc
  have hpC : p ≤ C := by rw [hp]; exact max_le hC.le (by linarith [le_max_left (0 : ℤ) F₁])
  have hqC : q ≤ C := by rw [hq]; exact max_le hC.le (by linarith [le_max_left (0 : ℤ) H])
  rw [max_eq_right (by linarith : (0 : ℤ) ≤ q - t)] at hB ⊢
  rw [max_eq_right (by linarith : (0 : ℤ) ≤ p - t)] at hE
  clear ha hb hc hd
  replace hnew : C ≤ max 0 (F₁ + max 0 (-t)) + max 0 (H + max 0 (-t)) + t :=
    (le_max_iff.1 hnew).resolve_left (not_le.2 hC)
  rw [_root_.abs_le] at hm
  rcases max_cases (0 : ℤ) G₁ with ⟨e₁, h₁⟩ | ⟨e₁, h₁⟩ <;>
    rcases max_cases (0 : ℤ) I with ⟨e₂, h₂⟩ | ⟨e₂, h₂⟩ <;>
    rcases max_cases (0 : ℤ) F₁ with ⟨e₃, h₃⟩ | ⟨e₃, h₃⟩ <;> rw [e₃] at hA ⊢ <;>
    split_ifs <;> rw [_root_.abs_le] <;> omega

/-- **A flip lowers the crossings.** If some edge has crossings and the walks of `-x` have no
loop, then some edge has fewer crossings after its flip. -/
theorem exists_flipCrossings_lt (hρ : G.IsFanReach x ρ)
    (hloop : ∀ p k, 0 < k → (G.shearStep fun e => -x e)^[k] p = p →
      ¬G.WalksFor (fun e => -x e) k p)
    {s₀ : F × Fin 3} (hpos : 0 < G.crossings x ρ s₀) :
    ∃ h, ¬G.IsBoundarySide h ∧ G.flipCrossings x ρ h < G.crossings x ρ h := by
  have : Nonempty (F × Fin 3) := ⟨s₀⟩
  obtain ⟨s₁, hmax⟩ := Finite.exists_max (G.crossings x ρ)
  set C := G.crossings x ρ s₁
  have hC : 0 < C := hpos.trans_le (hmax s₀)
  have hint : ∀ {s}, G.crossings x ρ s = C → ¬G.IsBoundarySide s := fun {s} hs hb => by
    rw [crossings_of_isBoundarySide hb] at hs
    omega
  by_contra hnot
  push Not at hnot
  let M : Set ((F × Fin 3) × ℤ) := {p | G.crossings x ρ p.1 = C ∧
    |2 * p.2 + 1 + (ρ p.1 + x (G.side p.1.1 p.1.2) - ρ (G.glueSide p.1))| ≤ 1}
  have key : ∀ p ∈ M,
      ¬G.IsBoundarySide (shearExit p) ∧ G.shearStep (fun e => -x e) p ∈ M := by
    rintro ⟨h, m⟩ ⟨hh, hm⟩
    simp only at hh hm
    have hi := hint hh
    have hi' : ¬G.IsBoundarySide (G.glueSide h) := by rwa [IsBoundarySide, side_glueSide]
    have hFh : G.fanShift x ρ h = ρ (G.glueSide h) - x (G.side h.1 h.2) :=
      fanShift_of_not_isBoundarySide hi
    have hFh' : G.fanShift x ρ (G.glueSide h) = ρ h - x (G.side h.1 h.2) := by
      rw [fanShift_of_not_isBoundarySide hi', involutive_glueSide, side_glueSide]
    have e₁ := hρ h
    have e₂ := hρ (G.glueSide h)
    have e₃ := hρ (nextSide h)
    have e₄ := hρ (prevSide h)
    have e₅ := hρ (nextSide (G.glueSide h))
    have e₆ := hρ (prevSide (G.glueSide h))
    simp only [prevSide_nextSide, prevSide_prevSide, hFh, hFh'] at e₁ e₂ e₃ e₄ e₅ e₆
    have hnew : C ≤ G.flipCrossings x ρ h := hh ▸ hnot h hi
    have hce : C = ρ h + ρ (G.glueSide h) - x (G.side h.1 h.2) := by
      have := hh.symm
      rw [crossings, hFh] at this
      omega
    have hs := middle_step (F₁ := G.fanShift x ρ (nextSide h))
      (G₁ := G.fanShift x ρ (prevSide h)) (H := G.fanShift x ρ (nextSide (G.glueSide h)))
      (I := G.fanShift x ρ (prevSide (G.glueSide h))) (t := x (G.side h.1 h.2)) (m := m) hC
      (by rw [← e₁, ← e₂]; exact hce) (by rw [← e₂, ← e₃]; exact hmax (nextSide h))
      (by rw [← e₄]; exact hmax (prevSide h))
      (by rw [← e₁, ← e₅]; exact hmax (nextSide (G.glueSide h)))
      (by rw [← e₆]; exact hmax (prevSide (G.glueSide h))) hnew (by rw [← e₁, ← e₂]; exact hm)
    have hnext : ∀ g, G.crossings x ρ g = C →
        |2 * m + 1 - (ρ g - G.fanShift x ρ g)| ≤ 1 →
        (G.glueSide g, m + -x (G.side g.1 g.2)) ∈ M := fun g hg hgm => by
      refine ⟨(crossings_glueSide g).trans hg, ?_⟩
      simp only [involutive_glueSide g, side_glueSide]
      rw [fanShift_of_not_isBoundarySide (hint hg)] at hgm
      rw [_root_.abs_le] at hgm ⊢
      omega
    rw [← e₂, ← e₃, ← e₄] at hs
    by_cases h0 : (0 : ℤ) ≤ m
    · rw [if_pos h0] at hs
      simp only [shearExit, shearStep, h0, if_true]
      exact ⟨hint hs.1, hnext _ hs.1 hs.2⟩
    · rw [if_neg h0] at hs
      simp only [shearExit, shearStep, h0, if_false]
      exact ⟨hint hs.1, hnext _ hs.1 hs.2⟩
  have hfin : M.Finite := by
    refine (Set.finite_iUnion fun h : F × Fin 3 => (Set.finite_Icc
      (-|ρ h + x (G.side h.1 h.2) - ρ (G.glueSide h)| - 1)
      (|ρ h + x (G.side h.1 h.2) - ρ (G.glueSide h)| + 1)).image (Prod.mk h)).subset ?_
    rintro ⟨h, m⟩ ⟨-, hm⟩
    refine Set.mem_iUnion.2 ⟨h, m, ?_, rfl⟩
    simp only at hm
    rw [_root_.abs_le] at hm
    have := _root_.abs_le.1 (le_refl |ρ h + x (G.side h.1 h.2) - ρ (G.glueSide h)|)
    constructor <;> omega
  set k := ρ s₁ + x (G.side s₁.1 s₁.2) - ρ (G.glueSide s₁)
  let p₀ : (F × Fin 3) × ℤ := (s₁, -((k + 1) / 2))
  have hp₀ : p₀ ∈ M := by
    refine ⟨rfl, ?_⟩
    simp only [p₀]
    rw [_root_.abs_le]
    omega
  have hall : ∀ i, (G.shearStep fun e => -x e)^[i] p₀ ∈ M := fun i => by
    induction i with
    | zero => exact hp₀
    | succ i ih => rw [iterate_succ_apply']; exact (key _ ih).2
  have : Finite M := hfin
  obtain ⟨i, j, hij, e⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun i : ℕ => (⟨_, hall i⟩ : M)
  replace e := congrArg Subtype.val e
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (by omega)
  refine hloop _ (j - i) (by omega) (Injective.iterate
    (f := G.shearStep fun e => -x e) (fun _ _ => shearStep_injective) i ?_)
    fun l _ => (key _ (hall l)).1
  rw [← iterate_add_apply, show i + (j - i) = j by omega]
  exact e.symm

end IsFanReach

end Canon.TriangleGluing

end
