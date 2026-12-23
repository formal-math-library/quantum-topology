import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgeryComponents
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.StatePieces
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.StateSumColouring

/-!
# The trace of a closed braid as a composite over its lines

With the states of the pieces, the moves of a closed braid carry the line below each letter to the
line above it. So its trace is that of the composite of the morphisms of the letters, and the
colouring sum of the centre is a sum over colours of the components and states of the pieces of
these traces.

## Main definitions

* `Canon.BraidSurgery.stateLetter`: the morphism of a letter between the two lines next to it;
* `Canon.BraidSurgery.stateComposite`: the composite of all letters, closed up.

## Main results

* `Canon.BraidSurgery.colouringSum_closeUp_eq_sum_stateComposite`
-/

open CategoryTheory MonoidalCategory Module Limits

noncomputable section

namespace Canon

open StateSum InducedLine CableFormula

universe w v u i

/-- A list of moves with a given number of steps, as a composite of steps. -/
theorem LineMove.act_heq_composite_of_length {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {α : Type w} {f : α → C} (M : List (LineMove f)) {N : ℕ} (e : M.length = N)
    (L : Fin (N + 1) → List α)
    (g : ∀ t : Fin N, tensorList f (L t.castSucc) ⟶ tensorList f (L t.succ))
    (h : ∀ t : Fin N,
      exchange (M[(t : ℕ)]'(e.symm ▸ t.isLt)).fromLeft (M[(t : ℕ)]'(e.symm ▸ t.isLt)).fromRight
          (L t.castSucc) (M[(t : ℕ)]'(e.symm ▸ t.isLt)).pos = L t.succ ∧
        HEq (exchangeHom (M[(t : ℕ)]'(e.symm ▸ t.isLt)).fromLeft
          (M[(t : ℕ)]'(e.symm ▸ t.isLt)).fromRight (M[(t : ℕ)]'(e.symm ▸ t.isLt)).hom
          (L t.castSucc) (M[(t : ℕ)]'(e.symm ▸ t.isLt)).pos) (g t)) :
    top (L 0) M = L (Fin.last N) ∧
      HEq (act (L 0) M) (composite (fun u => tensorList f (L u)) g) := by
  subst e
  exact act_heq_composite M L g h

namespace BraidSurgery

variable {n m : ℕ} {v : BraidWord (n + 1)} {c : Fin (n + 1) → Fin m}
  (hT : EveryStrandOver v) (hc : BraidWord.topColours c v = c) (h0 : 0 < v.length)

section Letter

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {ι : Type i} [Fintype ι] {s : ι → C}
  (hs : IsSplittingFamily k s) (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) (δ : ι → k) (X : Fin m → C)

/-- The morphism of a letter between the lines below and above it. -/
def stateLetter (j : Fin v.length → ι) (t : Fin v.length) :
    stateObj s X (stateLine h0 c j t.castSucc (v.get t).1.castSucc) ⊗
        stateObj s X (stateLine h0 c j t.castSucc (v.get t).1.succ) ⟶
      stateObj s X (stateLine h0 c j t.succ (v.get t).1.castSucc) ⊗
        stateObj s X (stateLine h0 c j t.succ (v.get t).1.succ) :=
  (stateMove hs ψ δ X (((v.get t).1 : ℕ), (v.get t).2) (j t)).hom _ _ ≫
    eqToHom (congrArg₂ (fun a b => stateObj s X a ⊗ stateObj s X b)
      (stateLine_move hT hs ψ δ X hc h0 j t).2.1.symm
      (stateLine_move hT hs ψ δ X hc h0 j t).2.2.symm)

/-- The morphism of a letter is the block of its move. -/
theorem stateLetter_heq (j : Fin v.length → ι) (t : Fin v.length) :
    HEq ((stateMove hs ψ δ X (((v.get t).1 : ℕ), (v.get t).2) (j t)).hom
        (stateLine h0 c j t.castSucc (v.get t).1.castSucc)
        (stateLine h0 c j t.castSucc (v.get t).1.succ))
      (stateLetter hT hc h0 hs ψ δ X j t) :=
  (comp_eqToHom_heq ..).symm

/-- The composite of the letters, closed up. -/
def stateComposite (j : Fin v.length → ι) :
    tensorList (stateObj s X) (List.ofFn (stateLine h0 c j 0)) ⟶
      tensorList (stateObj s X) (List.ofFn (stateLine h0 c j 0)) :=
  LineMove.composite (fun u => tensorList (stateObj s X) (List.ofFn (stateLine h0 c j u)))
      (fun t => LineMove.stepAt (stateLine_move hT hs ψ δ X hc h0 j t).1
        (stateLetter hT hc h0 hs ψ δ X j t)) ≫
    eqToHom (congrArg (fun l => tensorList (stateObj s X) (List.ofFn l))
      (stateLine_last h0 c j))

variable [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategory C]
  [IsFiniteSemisimpleSpherical k C]

/-- **The trace of the moves with the states of the pieces is that of the composite of the
letters.** -/
theorem traceScalar_act_eq_stateComposite (i₀ : ι) (j : Fin (natLetters v).length → ι)
    (hj : LineMove.top (mark (List.ofFn c) (extend i₀ (bottomStates h0 c j)))
        (stateMoves hs ψ δ X (natLetters v) j) =
      mark (List.ofFn c) (extend i₀ (bottomStates h0 c j))) :
    traceScalar k _ (LineMove.act (mark (List.ofFn c) (extend i₀ (bottomStates h0 c j)))
        (stateMoves hs ψ δ X (natLetters v) j) ≫
      eqToHom (congrArg (tensorList (stateObj s X)) hj)) =
    traceScalar k _ (stateComposite hT hc h0 hs ψ δ X
      fun t => j (Fin.cast (by simp [natLetters]) t)) := by
  set j' : Fin v.length → ι := fun t => j (Fin.cast (by simp [natLetters]) t)
  have hmark := mark_bottomStates h0 c i₀ j
  obtain ⟨htop, hact⟩ := LineMove.act_heq_composite_of_length
    (stateMoves hs ψ δ X (natLetters v) j) (N := v.length)
    (by rw [length_stateMoves]; simp [natLetters])
    (fun u => List.ofFn (stateLine h0 c j' u))
    (fun t => LineMove.stepAt (stateLine_move hT hs ψ δ X hc h0 j' t).1
      (stateLetter hT hc h0 hs ψ δ X j' t))
    fun t => by
      have hget : (stateMoves hs ψ δ X (natLetters v) j)[(t : ℕ)]'(by
          rw [length_stateMoves]; simp [natLetters]) =
          stateMove hs ψ δ X (((v.get t).1 : ℕ), (v.get t).2) (j' t) := by
        rw [getElem_stateMoves]
        exact congrArg₂ (stateMove hs ψ δ X) (List.getElem_map (Prod.map Fin.val id)) rfl
      rw [hget]
      have hpos : (stateMove hs ψ δ X (((v.get t).1 : ℕ), (v.get t).2) (j' t)).pos =
          ((v.get t).1 : ℕ) := by
        cases (v.get t).2 <;> rfl
      rw [hpos]
      exact LineMove.exchangeHom_heq_stepAt _ _ _ (stateLine_move hT hs ψ δ X hc h0 j' t).1
        (stateLine_move hT hs ψ δ X hc h0 j' t).2.1 (stateLine_move hT hs ψ δ X hc h0 j' t).2.2
        (stateLetter_heq hT hc h0 hs ψ δ X j' t)
  have key : ∀ {L L' : List (Fin m × ι)} (eL : L = L') (M : List (LineMove (stateObj s X)))
      (hM : LineMove.top L M = L) (Y : C) (g : tensorList (stateObj s X) L' ⟶ Y)
      (eY : Y = tensorList (stateObj s X) L'), HEq (LineMove.act L' M) g →
      traceScalar k _ (LineMove.act L M ≫ eqToHom (congrArg (tensorList (stateObj s X)) hM)) =
        traceScalar k _ (g ≫ eqToHom eY) := by
    intro L L' eL M hM Y g eY hg
    subst eL
    obtain rfl : tensorList (stateObj s X) (LineMove.top L M) = Y :=
      (congrArg (tensorList (stateObj s X)) hM).trans eY.symm
    rw [eq_of_heq hg]
  exact key hmark _ hj _ _ _ hact

end Letter

section Sum

attribute [local instance 10000] RibbonCategory.pivotalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] {A : Type u} [Category.{v} A] [Abelian A]
  [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A]
  [PivotalCategory A] [IsFusionCategory k A] [HasFiniteBiproducts A]
  [IsFiniteSemisimpleSpherical k A]
  [IsFusionCategory k (DrinfeldCenter A)] [RibbonCategory (DrinfeldCenter A)]
  [Finite (SimpleClass (DrinfeldCenter A))]
  [∀ W : SimpleClass (DrinfeldCenter A), HasScalarEnd_o k W.rep]

omit hT hc in
/-- **The colouring sum of the centre over colours of the components and states of the pieces**:
the traces of the composites of the letters. -/
theorem colouringSum_closeUp_eq_sum_stateComposite
    [IsFiniteSemisimpleSpherical k (DrinfeldCenter A)]
    (hpiv : ∀ X : DrinfeldCenter A,
      (RibbonCategory.pivotalIso X).hom.f = (PivotalCategory.pivotalIso X.1).hom)
    {ι : Type i} [Fintype ι] {s : ι → A} (hs : IsSplittingFamily k s) {u₀ : ι} (e : s u₀ ≅ 𝟙_ A)
    (hu : qdim k (s u₀) = 1) (h1 : 𝟙 (𝟙_ A) ≠ 0) (hδ0 : ∀ i, qdim k (s i) ≠ 0)
    (f : Fin (n + 1) → Fin m) (hf : Function.Surjective f) (w : BraidWord (n + 1))
    (hv : v = w.map (Prod.map Fin.rev _root_.id))
    (h : BraidWord.topColours (f ∘ Fin.rev) v = f ∘ Fin.rev)
    (hcyc : ∀ p q, f p = f q → (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle p q)
    (hover : ∀ l, ∃ x : Place v, colourAt v (f ∘ Fin.rev) x = l ∧ x.2 = overPos v x.1)
    (hd : (SlicedTangle.closeUp (BraidWord.cutClosure (Coupon := SlicedTangle.NoCoupon (Fin m))
      (f ∘ Fin.rev) v h)).IsComponentLabelled) :
    colouringSum k (DrinfeldCenter A) _ hd =
      ∑ a : Fin m → ι, (∏ l, qdim k (s (a l))) * ∑ j : Fin v.length → ι,
        traceScalar k _ (stateComposite
          (everyStrandOver (sameCycle_of_colourAt_eq hv h hcyc) hover) h h0
          hs (fun i => PivotalCategory.pivotalIso (s i)) (fun i => qdim k (s i))
          (fun l => s (a l)) j) := by
  classical
  subst hv
  rw [DrinfeldCenter.colouringSum_closeUp_eq_sum_states hpiv hs e hu h1 hδ0 f hf w h hcyc hd]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr (by simp [natLetters])) (Equiv.refl ι)) _ _
    fun j => ?_
  refine Eq.trans ?_ (traceScalar_act_eq_stateComposite
    (everyStrandOver (sameCycle_of_colourAt_eq rfl h hcyc) hover) h h0
    hs _ _ (fun l => s (a l)) u₀ j ((top_stateMoves_eq_iff
      (everyStrandOver (sameCycle_of_colourAt_eq rfl h hcyc) hover) hs _ _ _ h _ u₀ _ j).2 rfl))
  refine Eq.trans ?_ (sum_dite_top_stateMoves
    (everyStrandOver (sameCycle_of_colourAt_eq rfl h hcyc) hover) hs
    (fun i => PivotalCategory.pivotalIso (s i)) (fun i => qdim k (s i)) (fun l => s (a l)) h _ u₀ j
    fun P hP => traceScalar k _ (LineMove.act _ _ ≫
      eqToHom (congrArg (tensorList (stateObj s fun l => s (a l))) hP)))
  exact Finset.sum_congr rfl fun P _ => by congr

end Sum

end BraidSurgery

end Canon
