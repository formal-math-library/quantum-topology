import Canon.CobordismLow.Structured.Proofs.Tower.Existence
import Canon.TangleGeneral.Excision.Proofs.Pieces

/-!
# Pieces over small boxes climb a tower of stages

At one parameter let a family of a cut model have regular cuts at a mesh of spacings, one for
each direction, and intervals narrower than the spacings.  If all its pieces over boxes smaller
than the finest spacing lie in the first member of a sequence of subdiagrams, each of which
receives the families with a chain valid for the one before, then the pieces over boxes small in
the directions from `j` on lie in the `j`th.

## Main definitions

* `TangleGeneral.Excision.CutModel.ContainsPieces Y i v lo hi`: all pieces inside a box are in a
  subdiagram.
* `TangleGeneral.Excision.CutModel.IsStageSequence T`: valid chains lead to the next member.

## Main results

* `TangleGeneral.Excision.CutModel.exists_isValid_of_containsPieces`: one stage.
* `TangleGeneral.Excision.CutModel.IsStageSequence.containsPieces`: all of them.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open CobordismLow (Cuts.CutChain Cuts.Slot Cuts.slotKey Cuts.slotLo Cuts.slotHi)
open CobordismLow.Tower (HasRegularGaps exists_chain)

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {K : Fin N → ℕ} {L : SimplexCategoryᵒᵖ}

/-- The spans in the directions from `i` on lie in a box. -/
def InBox (i : ℕ) (w : (M.level K).obj L) (lo hi : Fin N → ℝ) : Prop :=
  ∀ j : Fin N, i ≤ (j : ℕ) → ∀ s, lo j ≤ (intervals w j).lo 0 s ∧
    (intervals w j).hi (Fin.last _) s ≤ hi j

/-- All pieces from `i` on whose spans lie in the box are in the subdiagram. -/
def ContainsPieces (Y : Local.Sub M.diagram) (i : ℕ) (v : (M.level K).obj L)
    (lo hi : Fin N → ℝ) : Prop :=
  ∀ {d' : (Fin N → SimplexCategory)ᵒᵖ} {L' : SimplexCategoryᵒᵖ}
    (w : (M.diagram.obj d').obj L')
    (c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex L.unop.len)),
    IsPiece i v w c → InBox i w lo hi → Y.Mem w

/-- A sequence of subdiagrams in which a family with a chain valid for one member in its
direction lies in the next. -/
def IsStageSequence (T : ℕ → Local.Sub M.diagram) : Prop :=
  ∀ (i : Fin N) {d : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (w : (M.diagram.obj d).obj L) (S : Cuts.CutChain),
    CobordismLow.Cuts.IsValid (IsRegular w i) (slabCondition (T i) i w) (intervals w i) S →
      (T ((i : ℕ) + 1)).Mem w

variable {v : (M.level K).obj L} [Subsingleton (Canon.TopologicalSimplex L.unop.len)]

/-- Placed cuts which are regular over a box are valid on the pieces inside it when the pieces
over the boxes between them are in the subdiagram. -/
theorem exists_isValid_of_containsPieces {Y : Local.Sub M.diagram} {i : Fin N} {lo hi : Fin N → ℝ}
    {S : Cuts.CutChain} (hp : CobordismLow.Cuts.IsPlacedChain (intervals v i) S)
    (hreg : ∀ q ∈ S.cuts, ∀ s, ∀ e ∈ (M.base (v.1 s)).part 0, e.2 i ∈ Icc (q.1 : ℝ) q.2 →
      (∀ j, i < j → e.2 j ∈ Icc (lo j) (hi j)) → SurjectsOntoTimesFrom
        (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 s)).part 0) e)) i)
    (hY : ∀ a b : Cuts.Slot (intervals v i) S, Cuts.slotKey a ≤ Cuts.slotKey b →
      (∀ q : ↥(CobordismLow.Cuts.insideCuts (intervals v i) S),
        ¬(Cuts.slotKey a < Cuts.slotKey (.inr q : Cuts.Slot (intervals v i) S) ∧
          Cuts.slotKey (.inr q : Cuts.Slot (intervals v i) S) < Cuts.slotKey b)) →
      ∀ s, ContainsPieces Y i v (Function.update lo i (Cuts.slotLo a s))
        (Function.update hi i (Cuts.slotHi b s)))
    {d : (Fin N → SimplexCategory)ᵒᵖ} {L' : SimplexCategoryᵒᵖ} {w : (M.diagram.obj d).obj L'}
    {c : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex L.unop.len)}
    (hw : IsPiece ((i : ℕ) + 1) v w c) (hbox : InBox ((i : ℕ) + 1) w lo hi) :
    CobordismLow.Cuts.IsValid (IsRegular w i) (slabCondition Y i w) (intervals w i) S := by
  let P : CobordismLow.Cuts.SpanCondition L.unop.len := fun l h ↦
    ∀ {d'' : (Fin N → SimplexCategory)ᵒᵖ} {L'' : SimplexCategoryᵒᵖ}
      (x : (M.diagram.obj d'').obj L'')
      (c' : C(Canon.TopologicalSimplex L''.unop.len, Canon.TopologicalSimplex L.unop.len)),
      IsPiece i v x c' → (∀ s, l (c' s) ≤ (intervals x i).lo 0 s ∧
        (intervals x i).hi (Fin.last _) s ≤ h (c' s)) → InBox ((i : ℕ) + 1) x lo hi → Y.Mem x
  obtain ⟨θ, hθ⟩ := hw.pullback i (Nat.lt_succ_self _)
  have hfine : CobordismLow.Cuts.IsFine P (intervals v i) S :=
    fun a b hab hbet d'' L'' x c' hx hspan hxbox ↦ by
      let s₀ : Canon.TopologicalSimplex L.unop.len := stdSimplex.vertex 0
      refine hY a b hab hbet s₀ x c' hx fun j hj s ↦ ?_
      rcases eq_or_ne j i with rfl | hne
      · simpa [Subsingleton.elim (c' s) s₀] using hspan s
      · have hlt : (i : ℕ) < j := lt_of_le_of_ne hj fun e ↦ hne (Fin.ext e.symm)
        simpa [Function.update_of_ne hne] using hxbox j hlt s
  refine ⟨fun q hq ↦ hθ.isPlaced (hp q hq), fun q hq s e he hd ↦ ?_,
    hθ.isFine (fun l h hP d'' L'' x c' hx hspan ↦ ?_) hp hfine⟩
  · rw [hw.part_eq s] at he ⊢
    rw [tangentConeAt_inter_nhds ((isOpen_timesInside _ _).mem_nhds he.2)]
    exact hreg q hq (c s) e he.1 hd fun j hj ↦
      ⟨(hbox j hj s).1.trans (he.2 j).1.le, (he.2 j).2.le.trans (hbox j hj s).2⟩
  · exact hP x (c.comp c') ((hw.mono (Nat.le_succ _)).trans hx) hspan fun j hj s ↦
      ⟨(hbox j hj (c' s)).1.trans (hx.span j s).1, (hx.span j s).2.trans (hbox j hj (c' s)).2⟩

/-- **Meshes carry pieces up the sequence.** -/
theorem IsStageSequence.containsPieces {T : ℕ → Local.Sub M.diagram} (hT : IsStageSequence T)
    {X : Type*} {t : X → Fin N → ℝ} {C : Fin N → Set X} {δ : Fin (N + 1) → ℝ}
    (hδ : ∀ j, 0 < δ j) (hanti : Antitone δ)
    (hreg : ∀ (i : Fin N) s, ∀ e ∈ (M.base (v.1 s)).part 0, ¬SurjectsOntoTimesFrom
      (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 s)).part 0) e)) i →
        ∃ x ∈ C i, t x = e.2)
    (hgaps : ∀ (i : Fin N) (lo hi : Fin N → ℝ), (∀ j, i < j → hi j - lo j ≤ δ i.succ) →
      HasRegularGaps t (C i) i lo hi (δ i.castSucc / (4 * ((K i : ℝ) + 2))))
    (hwidth : ∀ i j s, (intervals v i).hi j s - (intervals v i).lo j s ≤
      δ i.castSucc / (4 * ((K i : ℝ) + 2)))
    (h₀ : ∀ lo hi : Fin N → ℝ, (∀ i, hi i - lo i ≤ δ 0) → ContainsPieces (T 0) 0 v lo hi) :
    ∀ (j : ℕ) (hj : j ≤ N) (lo hi : Fin N → ℝ),
      (∀ i : Fin N, j ≤ (i : ℕ) → hi i - lo i ≤ δ ⟨j, Nat.lt_succ_of_le hj⟩) →
        ContainsPieces (T j) j v lo hi := by
  intro j
  induction j with
  | zero => exact fun _ lo hi h ↦ h₀ lo hi fun i ↦ h i (Nat.zero_le _)
  | succ j ih =>
    intro hj lo hi h
    let i : Fin N := ⟨j, hj⟩
    obtain ⟨S, hS, hSreg, hSspan⟩ := exists_chain (hgaps i lo hi fun i' hi' ↦ h i' hi')
      (div_pos (hδ _) (by positivity)) (intervals v i) (hwidth i)
    intro d' L' w c hw hbox
    refine hT i w S (exists_isValid_of_containsPieces (i := i) hS
      (fun q hq s e he hei hebox ↦ ?_) (fun a b hab hbet s ↦ ?_) hw hbox)
    · by_contra hns
      obtain ⟨x, hx, hxt⟩ := hreg i s e he hns
      exact hSreg q hq x hx (by rwa [hxt]) (by rwa [hxt])
    · refine ih (Nat.le_of_succ_le hj) _ _ fun i' hi' ↦ ?_
      rcases eq_or_ne i' i with rfl | hne
      · simp only [Function.update_self]
        refine (hSspan a b hab hbet s).trans (le_of_eq ?_)
        field_simp
        rfl
      · have hlt : i < i' := lt_of_le_of_ne hi' hne.symm
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact (h i' hlt).trans (hanti (Nat.le_succ j :
          (⟨j, _⟩ : Fin (N + 1)) ≤ ⟨j + 1, Nat.lt_succ_of_le hj⟩))

end TangleGeneral.Excision.CutModel
