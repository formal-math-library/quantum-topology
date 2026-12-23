import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgeryNames
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.StatePieces
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.TunnelPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.TurnRemoval
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Term
import Canon.Other.Proofs.Lemmas.StateSum.Resolution

/-!
# The picture of surgery on a closed braid

Colour the segments of the code of surgery on a closed braid so that the two sides of each piece
get its state and each component its colour. Then the closed braid with each summand on three
named ends is a picture of the code: its tunnels are drawn by the vectors of the meridians, and its
trace is the scalar of their blocks.

## Main results

* `Canon.BraidSurgery.exists_drawn_step_over`, `Canon.BraidSurgery.exists_drawn_step_under`: the
  letters drawn;
* `Canon.BraidSurgery.evaluates_sideBlocks`: the scalar of the blocks.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.BraidSurgery

open InducedLine (stateObj)
open FusionCode
open DrinfeldCenter (strand coStrand)
open StringNet (Block renameEnds endsObject_renameEnds)
open StringNet.Block (rename_eq_mk)

universe u' v' w

variable {n m : ℕ} {v : BraidWord (n + 1)} {c : Fin (n + 1) → Fin m} {ι : Type w}

variable (hv : 0 < v.length) (hT : EveryStrandOver v) (hc : BraidWord.topColours c v = c)
  (hcyc : ∀ x y : Place v, colourAt v c x = colourAt v c y → (flow v).SameCycle x y)
  (hU : ∀ l, ∃ t, colourAt v c (t, underPos v t) = l)
  {j : Fin v.length → ι}

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {s : ι → C} {X : Fin m → C} {F : Fin (v.length * 5) → C}
  (hup : ∀ x, F (segmentAt v c .up x) = s (j (pieceAt v x)))
  (hdown : ∀ x, F (segmentAt v c .down x) = s (j (pieceAt v x)))
  (hcentre : ∀ x, F (segmentAt v c .centre x) = X (colourAt v c x))

include hT hcyc hU hup hdown hcentre

omit [PivotalCategory C] in
/-- The names at a position stand for its summand. -/
theorem tripleObj_namesAt (u : Fin (v.length + 1)) (q : Fin (n + 1)) :
    tripleObj (F ∘ segmentOf hv c) (namesAt v u q) = stateObj s X (stateLine hv c j u q) := by
  have e := fun sl => congrArg F (segmentOf_nameAt hv hT hcyc hU sl u (Nat.le_of_lt_succ u.isLt) q)
  have key : ∀ {a b a' : C}, a = s (j (pieceAt v (placeAbove hv u q))) →
      b = X (colourAt v c (placeAbove hv u q)) → a' = s (j (pieceAt v (placeAbove hv u q))) →
        (a ⊗ b) ⊗ (a'ᘁ : C) = stateObj s X (stateLine hv c j u q) := by
    rintro _ _ _ rfl rfl rfl
    rfl
  exact key ((e .up).trans (hup _)) ((e .centre).trans (hcentre _)) ((e .down).trans (hdown _))

/-- A step drawn from the drawing of its pair. -/
theorem isDrawnOn_stepAt (t : Fin v.length)
    {a b a' b' : EndName v × EndName v × EndName v} {p : Fin n} (hp : (v.get t).1 = p)
    (ha : namesAt v t p.castSucc = a) (hb : namesAt v t p.succ = b)
    (ha' : namesAt v ((t : ℕ) + 1) p.castSucc = a') (hb' : namesAt v ((t : ℕ) + 1) p.succ = b')
    (hoff : ∀ q, q ≠ p.castSucc → q ≠ p.succ →
      stateLine hv c j t.succ q = stateLine hv c j t.castSucc q)
    {M : stateObj s X (stateLine hv c j t.castSucc p.castSucc) ⊗
        stateObj s X (stateLine hv c j t.castSucc p.succ) ⟶
      stateObj s X (stateLine hv c j t.succ p.castSucc) ⊗
        stateObj s X (stateLine hv c j t.succ p.succ)}
    {μ : tripleObj (F ∘ segmentOf hv c) a ⊗ tripleObj (F ∘ segmentOf hv c) b ⟶
      tripleObj (F ∘ segmentOf hv c) a' ⊗ tripleObj (F ∘ segmentOf hv c) b'}
    (hM : HEq M μ) {S : List (Block (F ∘ segmentOf hv c))}
    (hμ : IsDrawnOn [a, b] [a', b']
      (tripleObj (F ∘ segmentOf hv c) a ◁ (ρ_ (tripleObj (F ∘ segmentOf hv c) b)).hom ≫ μ ≫
        tripleObj (F ∘ segmentOf hv c) a' ◁ (ρ_ (tripleObj (F ∘ segmentOf hv c) b')).inv) S) :
    IsDrawnOn (List.ofFn (namesAt v t)) (List.ofFn (namesAt v ((t : ℕ) + 1)))
      (LineMove.stepAt hoff M) S := by
  subst hp ha hb ha' hb'
  exact IsDrawnOn.stepAt hoff (fun q h₁ h₂ => namesAt_succ_of_ne t h₁ h₂)
    (tripleObj_namesAt hv hT hcyc hU hup hdown hcentre t.castSucc)
    (tripleObj_namesAt hv hT hcyc hU hup hdown hcentre t.succ) hM hμ

include hc

omit [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C] in
omit hup hdown hcentre in
/-- The ends of the coupons at a letter whose strand over comes from the lower left are the
half-segments on the two sides of its meridian. -/
theorem renameEnds_over (t : Fin v.length) (hb : (v.get t).2 = true)
    {a b a' b' : EndName v × EndName v × EndName v}
    (ha : a = namesAt v t (overPos v t)) (hb₀ : b = namesAt v t (underPos v t))
    (ha' : a' = ((.inl (t, underPos v t), .up), (.inl (t, underPos v t), .centre),
      (.inl (t, underPos v t), .down)))
    (hb' : b' = ((.inl (t, overPos v t), .up), a.2.1, (.inl (t, overPos v t), .down))) :
    renameEnds (segmentOf hv c)
        [(a.2.2, true), (b'.2.2, false), (b.2.2, true), (b.2.1, false), (b.1, false)] =
        (code v c).sideWord t false ∧
      renameEnds (segmentOf hv c)
        [(a'.1, true), (a'.2.1, true), (a'.2.2, false), (b'.1, true), (a.1, false)] =
        (code v c).sideWord t true := by
  have hlow : (code v c).lower t = [point v t .old, point v t .new, point v t .right,
      point v t .centre, point v t .left] := by
    show (meridianRoles (v.get t).2).map _ = _
    rw [hb]
    rfl
  have hto : isTunnel v (t, overPos v t) = true := isTunnel_iff.2 rfl
  have htu : isTunnel v (t, underPos v t) = false :=
    Bool.eq_false_iff.2 (not_isTunnel_underPos t)
  have ho' : (Slot.up.IsHit (t, overPos v t)) ∧ (Slot.down.IsHit (t, overPos v t)) :=
    ⟨.inl rfl, .inl rfl⟩
  have hu' : (Slot.up.IsHit (t, underPos v t)) ∧ (Slot.centre.IsHit (t, underPos v t)) ∧
      (Slot.down.IsHit (t, underPos v t)) := ⟨.inr rfl, rfl, .inr rfl⟩
  have hborn : ∀ (x : Place v) (sl : Slot),
      segmentOf hv c (.inl x, sl) = segmentAt v c sl (flow v x) := fun _ _ => rfl
  subst ha hb₀ ha' hb'
  constructor <;>
    simp [namesAt, renameEnds, hborn, segmentOf_nameAt hv hT hcyc hU _ _ t.isLt.le,
      placeAbove_of_lt hv t.isLt, CrossingCode.sideWord, CrossingCode.sideEnd, isPositive_point,
      hlow, isPositiveRole, segmentAt_of_isHit, segmentAt_down_of_isHit,
      segmentAt_flow_of_isHit hT hcyc hU hc, segmentAt_down_flow_of_isHit hT hcyc hU hc,
      Slot.inRole, Slot.outRole, hto, htu, ho'.1, ho'.2, hu'.1, hu'.2.1, hu'.2.2,
      show v[(t : ℕ)].2 = true from hb]

/-- **A letter whose strand over comes from the lower left is drawn** by the vectors of the two
sides of its meridian, as a strand through their coupons. -/
theorem exists_drawn_step_over (t : Fin v.length) (hb : (v.get t).2 = true)
    (hoff : ∀ q, q ≠ (v.get t).1.castSucc → q ≠ (v.get t).1.succ →
      stateLine hv c j t.succ q = stateLine hv c j t.castSucc q)
    (φ : 𝟙_ C ⟶ endsObject F ((code v c).sideWord t false))
    (ψ : 𝟙_ C ⟶ endsObject F ((code v c).sideWord t true))
    {M : stateObj s X (stateLine hv c j t.castSucc (v.get t).1.castSucc) ⊗
        stateObj s X (stateLine hv c j t.castSucc (v.get t).1.succ) ⟶
      stateObj s X (stateLine hv c j t.succ (v.get t).1.castSucc) ⊗
        stateObj s X (stateLine hv c j t.succ (v.get t).1.succ)}
    {a b a' b' : EndName v × EndName v × EndName v}
    (ha : a = namesAt v t (overPos v t)) (hb₀ : b = namesAt v t (underPos v t))
    (ha' : a' = ((.inl (t, underPos v t), .up), (.inl (t, underPos v t), .centre),
      (.inl (t, underPos v t), .down)))
    (hb' : b' = ((.inl (t, overPos v t), .up), a.2.1, (.inl (t, overPos v t), .down)))
    (ψ' : 𝟙_ C ⟶ endsObject (F ∘ segmentOf hv c)
      [(a'.1, true), (a'.2.1, true), (a'.2.2, false), (b'.1, true), (a.1, false)])
    (φ' : 𝟙_ C ⟶ endsObject (F ∘ segmentOf hv c)
      [(a.2.2, true), (b'.2.2, false), (b.2.2, true), (b.2.1, false), (b.1, false)])
    (hψ : HEq ψ' ψ) (hφ : HEq φ' φ)
    (hM : HEq M (strand ((F ∘ segmentOf hv c) a.2.1) (overLeft ψ') (overRight φ'))) :
    ∃ S : List (Block (F ∘ segmentOf hv c)),
      IsDrawnOn (List.ofFn (namesAt v t)) (List.ofFn (namesAt v ((t : ℕ) + 1)))
          (LineMove.stepAt hoff M) S ∧
        S.map (StringNet.Block.rename F (segmentOf hv c)) =
          [⟨(code v c).sideWord t false, φ⟩, ⟨(code v c).sideWord t true, ψ⟩] := by
  have ho : overPos v t = (v.get t).1.castSucc := by rw [overPos, hb]; rfl
  have hu : underPos v t = (v.get t).1.succ := by rw [underPos, hb]; rfl
  have hxo : exchange v t (overPos v t) = underPos v t := by
    rw [ho, hu]; exact Equiv.swap_apply_left _ _
  have hxu : exchange v t (underPos v t) = overPos v t := by
    rw [ho, hu]; exact Equiv.swap_apply_right _ _
  have ho' : (Slot.up.IsHit (t, overPos v t)) ∧ (Slot.down.IsHit (t, overPos v t)) :=
    ⟨.inl rfl, .inl rfl⟩
  have hu' : (Slot.up.IsHit (t, underPos v t)) ∧ (Slot.centre.IsHit (t, underPos v t)) ∧
      (Slot.down.IsHit (t, underPos v t)) := ⟨.inr rfl, rfl, .inr rfl⟩
  have hco : ¬Slot.centre.IsHit (t, overPos v t) := fun h => underPos_ne_overPos t h.symm
  refine ⟨[⟨[(a.2.2, true), (b'.2.2, false), (b.2.2, true), (b.2.1, false), (b.1, false)], φ'⟩,
    ⟨[(a'.1, true), (a'.2.1, true), (a'.2.2, false), (b'.1, true), (a.1, false)], ψ'⟩], ?_, ?_⟩
  · obtain ⟨u, y, u'⟩ := a
    obtain ⟨p, q, r⟩ := b
    obtain ⟨p₂, q₂, r₂⟩ := a'
    obtain ⟨n₁, y₁, n₂⟩ := b'
    obtain rfl : y₁ = y := congrArg (fun z => z.2.1) hb'
    refine isDrawnOn_stepAt hv hT hcyc hU hup hdown hcentre t rfl (ho ▸ ha.symm) (hu ▸ hb₀.symm)
      ?_ ?_ hoff hM (isDrawnOn_strand ψ' φ')
    · rw [← ho, ← hxu, ha']
      simp [namesAt, nameAt_succ_of_isHit (x := (t, underPos v t)), hu'.1, hu'.2.1, hu'.2.2]
    · have hcentre' : y₁ = nameAt v t (overPos v t) .centre := congrArg (fun z => z.2.1) ha
      rw [← hu, ← hxo, hb']
      simp [namesAt, nameAt_succ_of_isHit (x := (t, overPos v t)), ho'.1, ho'.2,
        nameAt_succ_of_not_isHit (x := (t, overPos v t)) hco, hcentre']
  · obtain ⟨hR, hL⟩ := renameEnds_over hv hT hc hcyc hU t hb ha hb₀ ha' hb'
    simp only [List.map_cons, List.map_nil]
    exact congrArg₂ (fun x y => [x, y]) (rename_eq_mk _ hR hφ.symm) (rename_eq_mk _ hL hψ.symm)

omit [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C] in
omit hup hdown hcentre in
/-- The ends of the coupons at a letter whose strand over comes from the lower right are the
half-segments on the two sides of its meridian. -/
theorem renameEnds_under (t : Fin v.length) (hb : (v.get t).2 = false)
    {a b a' b' : EndName v × EndName v × EndName v}
    (ha : a = namesAt v t (overPos v t)) (hb₀ : b = namesAt v t (underPos v t))
    (ha' : a' = ((.inl (t, underPos v t), .up), (.inl (t, underPos v t), .centre),
      (.inl (t, underPos v t), .down)))
    (hb' : b' = ((.inl (t, overPos v t), .up), a.2.1, (.inl (t, overPos v t), .down))) :
    renameEnds (segmentOf hv c)
        [(a.2.2, true), (b'.2.2, false), (a'.1, true), (a'.2.1, true), (a'.2.2, false)] =
        (code v c).sideWord t false ∧
      renameEnds (segmentOf hv c)
        [(b.2.2, true), (b.2.1, false), (b.1, false), (b'.1, true), (a.1, false)] =
        (code v c).sideWord t true := by
  have hlow : (code v c).lower t = [point v t .old, point v t .new, point v t .left,
      point v t .centre, point v t .right] := by
    show (meridianRoles (v.get t).2).map _ = _
    rw [hb]
    rfl
  have hto : isTunnel v (t, overPos v t) = true := isTunnel_iff.2 rfl
  have htu : isTunnel v (t, underPos v t) = false :=
    Bool.eq_false_iff.2 (not_isTunnel_underPos t)
  have ho' : (Slot.up.IsHit (t, overPos v t)) ∧ (Slot.down.IsHit (t, overPos v t)) :=
    ⟨.inl rfl, .inl rfl⟩
  have hu' : (Slot.up.IsHit (t, underPos v t)) ∧ (Slot.centre.IsHit (t, underPos v t)) ∧
      (Slot.down.IsHit (t, underPos v t)) := ⟨.inr rfl, rfl, .inr rfl⟩
  have hborn : ∀ (x : Place v) (sl : Slot),
      segmentOf hv c (.inl x, sl) = segmentAt v c sl (flow v x) := fun _ _ => rfl
  subst ha hb₀ ha' hb'
  constructor <;>
    simp [namesAt, renameEnds, hborn, segmentOf_nameAt hv hT hcyc hU _ _ t.isLt.le,
      placeAbove_of_lt hv t.isLt, CrossingCode.sideWord, CrossingCode.sideEnd, isPositive_point,
      hlow, isPositiveRole, segmentAt_of_isHit, segmentAt_down_of_isHit,
      segmentAt_flow_of_isHit hT hcyc hU hc, segmentAt_down_flow_of_isHit hT hcyc hU hc,
      Slot.inRole, Slot.outRole, hto, htu, ho'.1, ho'.2, hu'.1, hu'.2.1, hu'.2.2,
      show v[(t : ℕ)].2 = false from hb]

/-- **A letter whose strand over comes from the lower right is drawn** by the vectors of the two
sides of its meridian, as a strand through their coupons. -/
theorem exists_drawn_step_under (t : Fin v.length) (hb : (v.get t).2 = false)
    (hoff : ∀ q, q ≠ (v.get t).1.castSucc → q ≠ (v.get t).1.succ →
      stateLine hv c j t.succ q = stateLine hv c j t.castSucc q)
    (φ : 𝟙_ C ⟶ endsObject F ((code v c).sideWord t false))
    (ψ : 𝟙_ C ⟶ endsObject F ((code v c).sideWord t true))
    {M : stateObj s X (stateLine hv c j t.castSucc (v.get t).1.castSucc) ⊗
        stateObj s X (stateLine hv c j t.castSucc (v.get t).1.succ) ⟶
      stateObj s X (stateLine hv c j t.succ (v.get t).1.castSucc) ⊗
        stateObj s X (stateLine hv c j t.succ (v.get t).1.succ)}
    {a b a' b' : EndName v × EndName v × EndName v}
    (ha : a = namesAt v t (overPos v t)) (hb₀ : b = namesAt v t (underPos v t))
    (ha' : a' = ((.inl (t, underPos v t), .up), (.inl (t, underPos v t), .centre),
      (.inl (t, underPos v t), .down)))
    (hb' : b' = ((.inl (t, overPos v t), .up), a.2.1, (.inl (t, overPos v t), .down)))
    (ψ' : 𝟙_ C ⟶ endsObject (F ∘ segmentOf hv c)
      [(b.2.2, true), (b.2.1, false), (b.1, false), (b'.1, true), (a.1, false)])
    (φ' : 𝟙_ C ⟶ endsObject (F ∘ segmentOf hv c)
      [(a.2.2, true), (b'.2.2, false), (a'.1, true), (a'.2.1, true), (a'.2.2, false)])
    (hψ : HEq ψ' ψ) (hφ : HEq φ' φ)
    (hM : HEq M (coStrand ((F ∘ segmentOf hv c) a.2.1) (underLeft ψ') (underRight φ'))) :
    ∃ S : List (Block (F ∘ segmentOf hv c)),
      IsDrawnOn (List.ofFn (namesAt v t)) (List.ofFn (namesAt v ((t : ℕ) + 1)))
          (LineMove.stepAt hoff M) S ∧
        S.map (StringNet.Block.rename F (segmentOf hv c)) =
          [⟨(code v c).sideWord t false, φ⟩, ⟨(code v c).sideWord t true, ψ⟩] := by
  have ho : overPos v t = (v.get t).1.succ := by rw [overPos, hb]; rfl
  have hu : underPos v t = (v.get t).1.castSucc := by rw [underPos, hb]; rfl
  have hxo : exchange v t (overPos v t) = underPos v t := by
    rw [ho, hu]; exact Equiv.swap_apply_right _ _
  have hxu : exchange v t (underPos v t) = overPos v t := by
    rw [ho, hu]; exact Equiv.swap_apply_left _ _
  have ho' : (Slot.up.IsHit (t, overPos v t)) ∧ (Slot.down.IsHit (t, overPos v t)) :=
    ⟨.inl rfl, .inl rfl⟩
  have hu' : (Slot.up.IsHit (t, underPos v t)) ∧ (Slot.centre.IsHit (t, underPos v t)) ∧
      (Slot.down.IsHit (t, underPos v t)) := ⟨.inr rfl, rfl, .inr rfl⟩
  have hco : ¬Slot.centre.IsHit (t, overPos v t) := fun h => underPos_ne_overPos t h.symm
  refine ⟨[⟨[(a.2.2, true), (b'.2.2, false), (a'.1, true), (a'.2.1, true), (a'.2.2, false)], φ'⟩,
    ⟨[(b.2.2, true), (b.2.1, false), (b.1, false), (b'.1, true), (a.1, false)], ψ'⟩], ?_, ?_⟩
  · obtain ⟨u, y, u'⟩ := a
    obtain ⟨p, q, r⟩ := b
    obtain ⟨p₂, q₂, r₂⟩ := a'
    obtain ⟨n₁, y₁, n₂⟩ := b'
    obtain rfl : y₁ = y := congrArg (fun z => z.2.1) hb'
    refine isDrawnOn_stepAt hv hT hcyc hU hup hdown hcentre t rfl (hu ▸ hb₀.symm) (ho ▸ ha.symm)
      ?_ ?_ hoff hM (isDrawnOn_coStrand ψ' φ')
    · have hcentre' : y₁ = nameAt v t (overPos v t) .centre := congrArg (fun z => z.2.1) ha
      rw [← hu, ← hxo, hb']
      simp [namesAt, nameAt_succ_of_isHit (x := (t, overPos v t)), ho'.1, ho'.2,
        nameAt_succ_of_not_isHit (x := (t, overPos v t)) hco, hcentre']
    · rw [← ho, ← hxu, ha']
      simp [namesAt, nameAt_succ_of_isHit (x := (t, underPos v t)), hu'.1, hu'.2.1, hu'.2.2]
  · obtain ⟨hR, hL⟩ := renameEnds_under hv hT hc hcyc hU t hb ha hb₀ ha' hb'
    simp only [List.map_cons, List.map_nil]
    exact congrArg₂ (fun x y => [x, y]) (rename_eq_mk _ hR hφ.symm) (rename_eq_mk _ hL hψ.symm)

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- **The scalar of the blocks of the code is the trace of the drawn braid**, when every strand is
under on its way from the bottom to the top and each letter is drawn by the vectors of its
meridian. -/
theorem evaluates_sideBlocks
    (hunder : ∀ x : Place v, (x.1 : ℕ) = 0 →
      ∃ t : Fin v.length, (flow v)^[(t : ℕ)] x = (t, underPos v t))
    {φ : ∀ t, 𝟙_ C ⟶ endsObject F ((code v c).sideWord t false)}
    {ψ : ∀ t, 𝟙_ C ⟶ endsObject F ((code v c).sideWord t true)}
    {g : ∀ t : Fin v.length, tensorList (stateObj s X) (List.ofFn (stateLine hv c j t.castSucc)) ⟶
      tensorList (stateObj s X) (List.ofFn (stateLine hv c j t.succ))}
    (hg : ∀ t : Fin v.length, ∃ S : List (Block (F ∘ segmentOf hv c)),
      IsDrawnOn (List.ofFn (namesAt v t)) (List.ofFn (namesAt v ((t : ℕ) + 1))) (g t) S ∧
        S.map (StringNet.Block.rename F (segmentOf hv c)) =
          [⟨(code v c).sideWord t false, φ t⟩, ⟨(code v c).sideWord t true, ψ t⟩]) :
    ∃ z, StringNet.Block.Evaluates ((code v c).sideBlocks φ ψ) z ∧
      endScalar k z = StateSum.traceScalar k _
        (LineMove.composite (fun τ : Fin (v.length + 1) =>
            tensorList (stateObj s X) (List.ofFn (stateLine hv c j τ))) g ≫
          eqToHom (congrArg (fun L => tensorList (stateObj s X) (List.ofFn L))
            (stateLine_last hv c j))) := by
  choose S hS hSr using hg
  let G := F ∘ segmentOf hv c
  obtain ⟨e, e', hd⟩ := IsDrawnOn.composite
    (Z := fun τ : Fin (v.length + 1) => tensorList (stateObj s X) (List.ofFn (stateLine hv c j τ)))
    (g := g) (names := fun τ => List.ofFn (namesAt v τ)) (blocks := S)
    (tensorList_congr (by
      simp only [List.map_ofFn, Fin.val_zero]
      exact congrArg List.ofFn (funext fun q =>
        (tripleObj_namesAt hv hT hcyc hU hup hdown hcentre 0 q).symm))) hS
  set comp := LineMove.composite
    (fun τ : Fin (v.length + 1) => tensorList (stateObj s X) (List.ofFn (stateLine hv c j τ))) g
  -- the turns that close the line
  let qs : List (TangleEnd (EndName v) × EndName v) := (List.finRange (n + 1)).flatMap fun q =>
    [((nameAt v 0 q .up, true), nameAt v v.length q .up),
      ((nameAt v 0 q .centre, true), nameAt v v.length q .centre),
      ((nameAt v 0 q .down, false), nameAt v v.length q .down)]
  have hfst : tripleEnds (List.ofFn (namesAt v 0)) = qs.map Prod.fst := by
    rw [tripleEnds_eq_flatMap, List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]
    rfl
  have hsnd : tripleEnds (List.ofFn (namesAt v v.length)) = qs.map StringNet.Block.upperEnd := by
    rw [tripleEnds_eq_flatMap, List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]
    rfl
  have hseg : ∀ q sl, segmentOf hv c (nameAt v v.length q sl) =
      segmentOf hv c (nameAt v 0 q sl) := fun q sl => by
    rw [segmentOf_nameAt hv hT hcyc hU sl _ le_rfl, segmentOf_nameAt hv hT hcyc hU sl _
      (Nat.zero_le _), placeAbove_length]
  have hqs : ∀ q ∈ qs, segmentOf hv c q.2 = segmentOf hv c q.1.1 := fun q hq => by
    obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact hseg _ _
  have hnames : (qs.flatMap fun q => [q.1.1, q.2]).Nodup := by
    have hne : ∀ q q' sl sl', nameAt v 0 q sl ≠ nameAt v v.length q' sl' := fun q q' sl sl' h => by
      obtain ⟨x, hx⟩ := exists_nameAt_length hv hunder q' sl'
      simp [hx, nameAt] at h
    simp only [qs, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append]
    refine List.nodup_flatMap.2 ⟨fun q _ => ?_, (List.nodup_finRange _).imp fun {q q'} hqq => ?_⟩
    · have h0 : ∀ {sl sl'}, sl ≠ sl' → nameAt v 0 q sl ≠ nameAt v 0 q sl' :=
        fun h e => h (nameAt_injective (Nat.zero_le _) e).2
      have h1 : ∀ {sl sl'}, sl ≠ sl' → nameAt v v.length q sl ≠ nameAt v v.length q sl' :=
        fun h e => h (nameAt_injective le_rfl e).2
      simp [hne, fun sl sl' => (hne q q sl sl').symm, h0, h1]
    · have h0 : ∀ sl sl', nameAt v 0 q sl ≠ nameAt v 0 q' sl' :=
        fun _ _ e => hqq (nameAt_injective (Nat.zero_le _) e).1
      have h1 : ∀ sl sl', nameAt v v.length q sl ≠ nameAt v v.length q' sl' :=
        fun _ _ e => hqq (nameAt_injective le_rfl e).1
      intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hne, h0, h1, fun sl sl' => (hne q' q sl sl').symm] at hx'
  have hev := (hd.of_heq hfst hsnd
    (g' := eqToHom (congrArg (endsObject G) hfst.symm) ≫ ((lineIso G _).hom ≫ eqToHom e.symm ≫
      comp ≫ eqToHom e' ≫ (lineIso G _).inv) ≫ eqToHom (congrArg (endsObject G) hsnd))
    ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm).evaluates_closed k qs
      fun q hq => congrArg F (hqs q hq)
  -- the renamed blocks are the blocks of the code
  have hperm : ((List.ofFn S).reverse.flatten.map
      (StringNet.Block.rename F (segmentOf hv c))).Perm ((code v c).sideBlocks φ ψ) := by
    refine ((List.reverse_perm _).flatten.map _).trans ?_
    rw [List.map_flatten, List.map_ofFn]
    simp only [Function.comp_def, hSr]
    rw [List.ofFn_eq_map, ← List.flatMap_def, CrossingCode.sideBlocks]
    exact List.Perm.flatMap_left _ fun t _ => List.Perm.swap _ _ _
  have hnodup := (isSimple_code hT hc hcyc).nodup_darts_sideBlocks φ ψ
  have hS' := StringNet.Block.Evaluates.rename_of_closed qs hqs
    ((hperm.flatMap_right _).nodup_iff.2 hnodup) hnames hev
  refine ⟨_, .similar (StringNet.Block.Similar.of_perm hperm.symm) hS', ?_⟩
  rw [← StateSum.traceScalar_apply]
  refine congrArg (endScalar k) ?_
  have hmap : (List.ofFn (namesAt v v.length)).map (fun x => (G x.1, G x.2.1, G x.2.2)) =
      (List.ofFn (namesAt v 0)).map fun x => (G x.1, G x.2.1, G x.2.2) := by
    simp only [List.map_ofFn]
    refine congrArg List.ofFn (funext fun q => ?_)
    simp [G, namesAt, hseg]
  have conj : ∀ {E E' Q Q' Y Y' Z₀ Z₁ : C} (a : E ≅ Y) (a' : E' ≅ Y') (f : Z₀ ⟶ Z₁)
      (e₀ : Y = Z₀) (e₁ : Z₁ = Y') (i : Q = E) (i' : E' = Q') (j : Q' = Q) (h : Z₁ = Z₀)
      (hj : E' = E) (hY : Y' = Y), a'.inv ≫ eqToHom hj ≫ a.hom = eqToHom hY →
      catTrace ((eqToHom i ≫ (a.hom ≫ eqToHom e₀ ≫ f ≫ eqToHom e₁ ≫ a'.inv) ≫ eqToHom i') ≫
        eqToHom j) = catTrace (f ≫ eqToHom h) := by
    intro E E' Q Q' Y Y' Z₀ Z₁ a a' f e₀ e₁ i i' j h hj hY hk
    subst e₀ e₁ i i' h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc] at hk ⊢
    rw [catTrace_comp_comm a.hom, Category.assoc, Category.assoc, hk, Category.comp_id]
  exact conj _ _ comp _ _ _ _ _ _ ((lineIso_heq hmap).1) _
    (lineIso_inv_eqToHom_hom hmap _)

end Canon.BraidSurgery
