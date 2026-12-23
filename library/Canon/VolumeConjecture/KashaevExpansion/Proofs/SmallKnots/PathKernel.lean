import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.KernelMoves

/-!
# Checking lists of stellar moves on facets in blocks

`Canon.FacetComplex.checkMoves` walks the whole list of facets several times for each move.  Here
the facets are kept in blocks of about sixteen, each with the union of its masks, so that a block
without the new vertex and without the face is passed over in one step, and the other blocks are
walked once.  The facets and their order are those of `Canon.FacetComplex.applyMoves`.

## Main results

* `VolumeConjecture.Expansion.PathKernel.applyMoves_of_check`
* `VolumeConjecture.Expansion.PathKernel.canConeOff_of_check`: the subdivisions before coning off
-/

noncomputable section

namespace VolumeConjecture.Expansion.PathKernel

open Canon.FacetComplex


/-! ### Blocks -/

/-- The facets of all blocks. -/
def flat (bs : List (ℕ × List ℕ)) : List ℕ :=
  List.rec [] (fun p _ r => Kernel.append p.2 r) bs

/-- The union of the masks. -/
def unionMask (L : List ℕ) : ℕ :=
  List.rec 0 (fun t _ r => Nat.lor t r) L

/-- A block in front of others, left out when it is empty. -/
def consBlock (L : List ℕ) (bs : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  List.rec (motive := fun _ => List (ℕ × List ℕ)) bs (fun _ _ _ => (unionMask L, L) :: bs) L

/-- Facets put in front of blocks, in the first one while it is small. -/
def prepend (L : List ℕ) (bs : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  List.rec (motive := fun _ => List (ℕ × List ℕ)) (consBlock L bs)
    (fun p bs' _ => Bool.rec (motive := fun _ => List (ℕ × List ℕ)) (consBlock L bs)
      ((Nat.lor (unionMask L) p.1, Kernel.append L p.2) :: bs')
      (Kernel.drop p.2 12).isEmpty) bs

/-- The facets cut into blocks of sixteen. -/
def blocks (L : List ℕ) : List (ℕ × List ℕ) :=
  List.rec (motive := fun _ => List (ℕ × List ℕ)) [] (fun t _ r => prepend [t] r) L

/-- The union of the masks of each block holds its facets. -/
def Valid (bs : List (ℕ × List ℕ)) : Prop :=
  ∀ p ∈ bs, ∀ t ∈ p.2, t &&& p.1 = t

/-! ### One pass -/

/-- Starring in one pass: none if a facet has the new bit. -/
def starPass {α : Type} (m b : ℕ) (ps L : List ℕ) : (List ℕ → Option α) → Option α :=
  List.rec (motive := fun _ => (List ℕ → Option α) → Option α) (fun k => k [])
    (fun t _ r k => Bool.rec (motive := fun _ => Option α) none
      (Bool.rec (motive := fun _ => Option α) (r fun R => k (t :: R))
        (r fun R => k (Kernel.append (Kernel.map (fun p => Nat.lor (Nat.xor t p) b) ps) R))
        (Nat.beq (Nat.land m t) m))
      (Nat.beq (Nat.land t b) 0)) L

/-- Starring in blocks. -/
def starBlocks {α : Type} (m b : ℕ) (ps : List ℕ) (bs : List (ℕ × List ℕ)) :
    (List (ℕ × List ℕ) → Option α) → Option α :=
  List.rec (motive := fun _ => (List (ℕ × List ℕ) → Option α) → Option α) (fun k => k [])
    (fun p _ r k => Bool.rec (motive := fun _ => Option α)
      (starPass m b ps p.2 fun X => r fun R => k (consBlock X R))
      (Bool.rec (motive := fun _ => Option α) (r fun R => k (p :: R))
        (starPass m b ps p.2 fun X => r fun R => k (consBlock X R))
        (Nat.beq (Nat.land m p.1) m))
      (Nat.beq (Nat.land p.1 b) 0)) bs

/-- The facets with the given bit and the others: none if one of the others contains the face. -/
def splitPass {α : Type} (m b : ℕ) (L : List ℕ) :
    (List ℕ → List ℕ → Option α) → Option α :=
  List.rec (motive := fun _ => (List ℕ → List ℕ → Option α) → Option α) (fun k => k [] [])
    (fun t _ r k => Bool.rec (motive := fun _ => Option α) (r fun A B => k (t :: A) B)
      (Bool.rec (motive := fun _ => Option α) (r fun A B => k A (t :: B)) none
        (Nat.beq (Nat.land m t) m))
      (Nat.beq (Nat.land t b) 0)) L

/-- Splitting in blocks. -/
def splitBlocks {α : Type} (m b : ℕ) (bs : List (ℕ × List ℕ)) :
    (List ℕ → List (ℕ × List ℕ) → Option α) → Option α :=
  List.rec (motive := fun _ => (List ℕ → List (ℕ × List ℕ) → Option α) → Option α)
    (fun k => k [] [])
    (fun p _ r k => Bool.rec (motive := fun _ => Option α)
      (splitPass m b p.2 fun X Y => r fun A B => k (Kernel.append X A) (consBlock Y B))
      (Bool.rec (motive := fun _ => Option α) (r fun A B => k A (p :: B))
        (splitPass m b p.2 fun X Y => r fun A B => k (Kernel.append X A) (consBlock Y B))
        (Nat.beq (Nat.land m p.1) m))
      (Nat.beq (Nat.land p.1 b) 0)) bs

/-- A move on blocks. -/
def applyMove {α : Type} (N : ℕ) (mv : Move) (bs : List (ℕ × List ℕ)) :
    (List (ℕ × List ℕ) → Option α) → Option α :=
  Move.rec (motive := fun _ => (List (ℕ × List ℕ) → Option α) → Option α)
    (fun w σ k => bif Kernel.canStar N w σ []
      then starBlocks (Kernel.mask σ) (Nat.pow 2 w) (Kernel.map (Nat.pow 2) σ) bs k else none)
    (fun w σ k => splitBlocks (Kernel.mask σ) (Nat.pow 2 w) bs fun near rest =>
      (fun old => (fun new =>
        bif Kernel.canStar N w σ old && Kernel.all (Kernel.mem new) near &&
          Kernel.all (Kernel.mem near) new then k (prepend old rest) else none)
        (Kernel.star w σ old))
      (Kernel.dedup (Kernel.map
        (fun t => Nat.lor (Nat.xor t (Nat.pow 2 w)) (Kernel.mask σ)) near))) mv

/-- The moves on a pair. -/
def applyMoves (N : ℕ) (ms : List Move) :
    List (ℕ × List ℕ) → List (ℕ × List ℕ) → Option (List (ℕ × List ℕ) × List (ℕ × List ℕ)) :=
  List.rec (motive := fun _ => List (ℕ × List ℕ) → List (ℕ × List ℕ) →
      Option (List (ℕ × List ℕ) × List (ℕ × List ℕ)))
    (fun L K => some (L, K))
    (fun m _ r L K => applyMove N m L fun L' => applyMove N m K fun K' => r L' K') ms

/-- The moves lead from the first pair to the second. -/
def check (N : ℕ) (ms : List Move) (p q : List ℕ × List ℕ) : Bool :=
  Option.rec (motive := fun _ => Bool) false
    (fun x => Kernel.eqList (flat x.1) q.1 && Kernel.eqList (flat x.2) q.2)
    (applyMoves N ms (blocks p.1) (blocks p.2))

/-! ### Agreement -/

variable {α : Type} {r : α} {m b : ℕ}

theorem flat_cons (p : ℕ × List ℕ) (bs : List (ℕ × List ℕ)) :
    flat (p :: bs) = p.2 ++ flat bs :=
  Kernel.append_eq _ _

theorem and_unionMask : ∀ {L : List ℕ}, ∀ t ∈ L, t &&& unionMask L = t
  | a :: L, t, h => by
    show t &&& (a ||| unionMask L) = t
    rcases List.mem_cons.1 h with rfl | h
    · apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases t.testBit i <;> simp
    · rw [Nat.and_or_distrib_left, and_unionMask t h]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_or, Nat.testBit_and]
      cases t.testBit i <;> simp

theorem flat_consBlock (L : List ℕ) (bs : List (ℕ × List ℕ)) :
    flat (consBlock L bs) = L ++ flat bs := by
  cases L with
  | nil => rfl
  | cons a L => exact flat_cons _ _

theorem Valid.cons {p : ℕ × List ℕ} {bs : List (ℕ × List ℕ)} (hp : ∀ t ∈ p.2, t &&& p.1 = t)
    (h : Valid bs) : Valid (p :: bs) :=
  List.forall_mem_cons.2 ⟨hp, h⟩

theorem Valid.consBlock {bs : List (ℕ × List ℕ)} (h : Valid bs) (L : List ℕ) :
    Valid (consBlock L bs) := by
  cases L with
  | nil => exact h
  | cons a L => exact h.cons and_unionMask

theorem flat_prepend (L : List ℕ) (bs : List (ℕ × List ℕ)) :
    flat (prepend L bs) = L ++ flat bs := by
  cases bs with
  | nil => exact flat_consBlock L []
  | cons p bs =>
    show flat (Bool.rec (motive := fun _ => List (ℕ × List ℕ)) (consBlock L (p :: bs)) _ _) = _
    cases (Kernel.drop p.2 12).isEmpty
    · exact flat_consBlock L _
    · simp [flat_cons, Kernel.append_eq]

theorem Valid.prepend {bs : List (ℕ × List ℕ)} (h : Valid bs) (L : List ℕ) :
    Valid (prepend L bs) := by
  cases bs with
  | nil => exact h.consBlock L
  | cons p bs =>
    show Valid (Bool.rec (motive := fun _ => List (ℕ × List ℕ))
      (PathKernel.consBlock L (p :: bs)) _ _)
    cases (Kernel.drop p.2 12).isEmpty
    · exact h.consBlock L
    · refine Valid.cons (fun t ht => ?_) (List.forall_mem_cons.1 h).2
      show t &&& (unionMask L ||| p.1) = t
      rw [Nat.and_or_distrib_left]
      rw [Kernel.append_eq, List.mem_append] at ht
      rcases ht with ht | ht
      · rw [and_unionMask t ht]
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_or, Nat.testBit_and]
        cases t.testBit i <;> simp
      · rw [(List.forall_mem_cons.1 h).1 t ht]
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_or, Nat.testBit_and]
        cases t.testBit i <;> simp

theorem blocks_spec : ∀ L : List ℕ, flat (blocks L) = L ∧ Valid (blocks L)
  | [] => ⟨rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | t :: L =>
    ⟨by show flat (prepend [t] (blocks L)) = _; rw [flat_prepend, (blocks_spec L).1]; rfl,
      (blocks_spec L).2.prepend [t]⟩

/-- A facet of a passed block has neither the bit nor the face. -/
theorem passed {u t : ℕ} (ht : t &&& u = t) (hb : Nat.beq (Nat.land u b) 0 = true)
    (hm : Nat.beq (Nat.land m u) m = false) :
    Nat.beq (Nat.land t b) 0 = true ∧ Nat.beq (Nat.land m t) m = false := by
  have hb' : u &&& b = 0 := Nat.eq_of_beq_eq_true hb
  refine ⟨?_, ?_⟩
  · rw [Nat.beq_eq]
    show t &&& b = 0
    rw [← ht, Nat.and_assoc, hb', Nat.and_zero]
  · rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq] at hm ⊢
    intro h
    refine hm ?_
    show m &&& u = m
    calc m &&& u = (m &&& t) &&& u := by rw [show m &&& t = m from h]
      _ = m := by rw [Nat.and_assoc, ht]; exact h

theorem starPass_spec (ps : List ℕ) : ∀ {L : List ℕ} {k : List ℕ → Option α},
    starPass m b ps L k = some r →
      k (Kernel.starBits m b ps L) = some r ∧ ∀ t ∈ L, Nat.beq (Nat.land t b) 0 = true
  | [], _, h => ⟨h, fun _ h => absurd h List.not_mem_nil⟩
  | t :: L, k, h => by
    change Bool.rec (motive := fun _ => Option α) none
      (Bool.rec (motive := fun _ => Option α) (starPass m b ps L _) (starPass m b ps L _)
        (Nat.beq (Nat.land m t) m)) (Nat.beq (Nat.land t b) 0) = some r at h
    cases hb : Nat.beq (Nat.land t b) 0 <;> rw [hb] at h
    · exact absurd h (by simp)
    · show k (Bool.rec (motive := fun _ => List ℕ) _ _ (Nat.beq (Nat.land m t) m)) = some r ∧ _
      cases hm : Nat.beq (Nat.land m t) m <;> rw [hm] at h <;>
        exact ⟨(starPass_spec ps h).1, List.forall_mem_cons.2 ⟨hb, (starPass_spec ps h).2⟩⟩

theorem starBits_append (ps A B : List ℕ) :
    Kernel.starBits m b ps (A ++ B) = Kernel.starBits m b ps A ++ Kernel.starBits m b ps B := by
  induction A with
  | nil => rfl
  | cons t A ih =>
    show Bool.rec (motive := fun _ => List ℕ) (t :: Kernel.starBits m b ps (A ++ B))
        (Kernel.append _ (Kernel.starBits m b ps (A ++ B))) _ =
      Bool.rec (motive := fun _ => List ℕ) (t :: Kernel.starBits m b ps A)
        (Kernel.append _ (Kernel.starBits m b ps A)) _ ++ _
    cases Nat.beq (Nat.land m t) m <;> simp [ih, Kernel.append_eq]

theorem starBits_passed (ps : List ℕ) : ∀ {L : List ℕ},
    (∀ t ∈ L, Nat.beq (Nat.land m t) m = false) → Kernel.starBits m b ps L = L
  | [], _ => rfl
  | t :: L, h => by
    show Bool.rec (motive := fun _ => List ℕ) _ _ (Nat.beq (Nat.land m t) m) = _
    rw [(List.forall_mem_cons.1 h).1]
    exact congrArg (t :: ·) (starBits_passed ps (List.forall_mem_cons.1 h).2)

theorem starBlocks_spec (ps : List ℕ) : ∀ {bs : List (ℕ × List ℕ)}
    {k : List (ℕ × List ℕ) → Option α}, Valid bs → starBlocks m b ps bs k = some r →
      ∃ bs', k bs' = some r ∧ Valid bs' ∧ flat bs' = Kernel.starBits m b ps (flat bs) ∧
        ∀ t ∈ flat bs, Nat.beq (Nat.land t b) 0 = true
  | [], k, hv, h => ⟨[], h, hv, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | p :: bs, k, hv, h => by
    obtain ⟨hp, hv'⟩ := List.forall_mem_cons.1 hv
    rw [flat_cons, starBits_append]
    have scan : (starPass m b ps p.2 fun X => starBlocks m b ps bs fun R =>
        k (consBlock X R)) = some r → ∃ bs', k bs' = some r ∧ Valid bs' ∧
          flat bs' = Kernel.starBits m b ps p.2 ++ Kernel.starBits m b ps (flat bs) ∧
            ∀ t ∈ p.2 ++ flat bs, Nat.beq (Nat.land t b) 0 = true := fun h => by
      obtain ⟨h1, h2⟩ := starPass_spec ps h
      obtain ⟨R, hk, hR, hf, hall⟩ := starBlocks_spec ps hv' h1
      exact ⟨_, hk, hR.consBlock _, by rw [flat_consBlock, hf],
        List.forall_mem_append.2 ⟨h2, hall⟩⟩
    change Bool.rec (motive := fun _ => Option α)
      (starPass m b ps p.2 _) (Bool.rec (motive := fun _ => Option α)
        (starBlocks m b ps bs fun R => k (p :: R)) (starPass m b ps p.2 _)
        (Nat.beq (Nat.land m p.1) m)) (Nat.beq (Nat.land p.1 b) 0) = some r at h
    cases hb : Nat.beq (Nat.land p.1 b) 0 <;> rw [hb] at h
    · exact scan h
    · cases hm : Nat.beq (Nat.land m p.1) m <;> rw [hm] at h
      · obtain ⟨R, hk, hR, hf, hall⟩ := starBlocks_spec ps hv' h
        exact ⟨_, hk, hR.cons hp,
          by rw [flat_cons, hf, starBits_passed ps fun t ht => (passed (hp t ht) hb hm).2],
          List.forall_mem_append.2 ⟨fun t ht => (passed (hp t ht) hb hm).1, hall⟩⟩
      · exact scan h

theorem splitPass_spec : ∀ {L : List ℕ} {k : List ℕ → List ℕ → Option α},
    splitPass m b L k = some r →
      k (L.filter fun t => !Nat.beq (Nat.land t b) 0)
          (L.filter fun t => Nat.beq (Nat.land t b) 0) = some r ∧
        ∀ t ∈ L, Nat.beq (Nat.land t b) 0 = true → Nat.beq (Nat.land m t) m = false
  | [], _, h => ⟨h, fun _ h => absurd h List.not_mem_nil⟩
  | t :: L, k, h => by
    change Bool.rec (motive := fun _ => Option α) (splitPass m b L _)
      (Bool.rec (motive := fun _ => Option α) (splitPass m b L _) none
        (Nat.beq (Nat.land m t) m)) (Nat.beq (Nat.land t b) 0) = some r at h
    rw [List.filter_cons, List.filter_cons]
    cases hb : Nat.beq (Nat.land t b) 0 <;> rw [hb] at h
    · exact ⟨(splitPass_spec h).1, List.forall_mem_cons.2
        ⟨fun e => absurd (hb.symm.trans e) Bool.false_ne_true, (splitPass_spec h).2⟩⟩
    · cases hm : Nat.beq (Nat.land m t) m <;> rw [hm] at h
      · exact ⟨(splitPass_spec h).1, List.forall_mem_cons.2 ⟨fun _ => hm, (splitPass_spec h).2⟩⟩
      · exact absurd h (by simp)

theorem splitBlocks_spec : ∀ {bs : List (ℕ × List ℕ)}
    {k : List ℕ → List (ℕ × List ℕ) → Option α}, Valid bs → splitBlocks m b bs k = some r →
      ∃ rest, k ((flat bs).filter fun t => !Nat.beq (Nat.land t b) 0) rest = some r ∧
        Valid rest ∧ flat rest = (flat bs).filter (fun t => Nat.beq (Nat.land t b) 0) ∧
        ∀ t ∈ flat bs, Nat.beq (Nat.land t b) 0 = true → Nat.beq (Nat.land m t) m = false
  | [], k, hv, h => ⟨[], h, hv, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | p :: bs, k, hv, h => by
    obtain ⟨hp, hv'⟩ := List.forall_mem_cons.1 hv
    rw [flat_cons, List.filter_append, List.filter_append]
    have scan : (splitPass m b p.2 fun X Y => splitBlocks m b bs fun A B =>
        k (Kernel.append X A) (consBlock Y B)) = some r → ∃ rest,
          k (p.2.filter (fun t => !Nat.beq (Nat.land t b) 0) ++
              (flat bs).filter fun t => !Nat.beq (Nat.land t b) 0) rest = some r ∧ Valid rest ∧
            flat rest = p.2.filter (fun t => Nat.beq (Nat.land t b) 0) ++
              (flat bs).filter (fun t => Nat.beq (Nat.land t b) 0) ∧
            ∀ t ∈ p.2 ++ flat bs, Nat.beq (Nat.land t b) 0 = true →
              Nat.beq (Nat.land m t) m = false := fun h => by
      obtain ⟨h1, h2⟩ := splitPass_spec h
      obtain ⟨R, hk, hR, hf, hall⟩ := splitBlocks_spec hv' h1
      rw [Kernel.append_eq] at hk
      exact ⟨_, hk, hR.consBlock _, by rw [flat_consBlock, hf],
        List.forall_mem_append.2 ⟨h2, hall⟩⟩
    change Bool.rec (motive := fun _ => Option α)
      (splitPass m b p.2 _) (Bool.rec (motive := fun _ => Option α)
        (splitBlocks m b bs fun A B => k A (p :: B)) (splitPass m b p.2 _)
        (Nat.beq (Nat.land m p.1) m)) (Nat.beq (Nat.land p.1 b) 0) = some r at h
    cases hb : Nat.beq (Nat.land p.1 b) 0 <;> rw [hb] at h
    · exact scan h
    · cases hm : Nat.beq (Nat.land m p.1) m <;> rw [hm] at h
      · obtain ⟨R, hk, hR, hf, hall⟩ := splitBlocks_spec hv' h
        have e1 : p.2.filter (fun t => Nat.beq (Nat.land t b) 0) = p.2 :=
          List.filter_eq_self.2 fun t ht => (passed (hp t ht) hb hm).1
        have e2 : p.2.filter (fun t => !Nat.beq (Nat.land t b) 0) = [] :=
          List.filter_eq_nil_iff.2 fun t ht => by
            rw [(passed (hp t ht) hb hm).1]
            decide
        exact ⟨p :: R, by rw [e2]; exact hk, hR.cons hp, by rw [flat_cons, hf, e1],
          List.forall_mem_append.2 ⟨fun t ht _ => (passed (hp t ht) hb hm).2, hall⟩⟩
      · exact scan h

theorem applyMove_spec {N : ℕ} {mv : Move} {bs : List (ℕ × List ℕ)}
    {k : List (ℕ × List ℕ) → Option α} (hv : Valid bs) (h : applyMove N mv bs k = some r) :
    ∃ bs', k bs' = some r ∧ Valid bs' ∧ Kernel.applyMove N mv (flat bs) = some (flat bs') := by
  cases mv with
  | up w σ =>
    simp only [applyMove] at h
    cases hc : Kernel.canStar N w σ [] <;> rw [hc] at h
    · exact absurd h (by simp)
    · obtain ⟨bs', hk, hv', hf, hall⟩ := starBlocks_spec _ hv h
      refine ⟨bs', hk, hv', ?_⟩
      have : Kernel.canStar N w σ (flat bs) = true := by
        simp only [Kernel.canStar, Kernel.all_eq, List.all_nil, Bool.and_true,
          Bool.and_eq_true] at hc ⊢
        exact ⟨hc, List.all_eq_true.2 hall⟩
      simp only [Kernel.applyMove, this, cond_true, hf, Kernel.star]
  | down w σ =>
    simp only [applyMove] at h
    obtain ⟨rest, hk, hv', hf, hall⟩ := splitBlocks_spec hv h
    cases hc : (Kernel.canStar N w σ _ && _ && _) <;> rw [hc] at hk
    · exact absurd hk (by simp)
    refine ⟨_, hk, hv'.prepend _, ?_⟩
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have hnear : ((flat bs).filter fun t => !Nat.beq (Nat.land t (Nat.pow 2 w)) 0) =
        Kernel.filter (fun t => Nat.beq (Nat.land t (Nat.pow 2 w)) (Nat.pow 2 w)) (flat bs) := by
      rw [Kernel.filter_eq]
      refine List.filter_congr fun t _ => ?_
      rw [Kernel.beq_land_two_pow, Kernel.beq_land_two_pow_zero, Bool.not_not]
    rw [hnear] at c1 c2 c3 ⊢
    show Kernel.unstarSplit N w σ _ _ = _
    rw [Kernel.unstarSplit]
    simp only [Kernel.filter_eq, Kernel.all_eq] at c1 c2 c3 ⊢
    simp only [c1, c2, c3, Bool.and_true, Bool.true_and, flat_prepend, hf, Kernel.append_eq]
    rw [List.all_eq_true.2, cond_true]
    intro t ht
    obtain ⟨ht1, ht2⟩ := List.mem_filter.1 ht
    rw [hall t ht1 ht2]
    rfl

theorem applyMoves_spec {N : ℕ} : ∀ {ms : List Move} {L K L' K' : List (ℕ × List ℕ)},
    Valid L → Valid K → applyMoves N ms L K = some (L', K') →
      Kernel.applyMoves N ms (flat L, flat K) = some (flat L', flat K')
  | [], L, K, L', K', _, _, h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ (Option.some.inj h)
    rfl
  | mv :: ms, L, K, L', K', hL, hK, h => by
    change applyMove N mv L (fun L' => applyMove N mv K fun K' => applyMoves N ms L' K') = _ at h
    obtain ⟨L₁, h1, hL₁, e1⟩ := applyMove_spec hL h
    obtain ⟨K₁, h2, hK₁, e2⟩ := applyMove_spec hK h1
    show Option.rec (motive := fun _ => Option (List ℕ × List ℕ)) none
      (fun L => Option.rec none (fun K => Kernel.applyMoves N ms (L, K))
        (Kernel.applyMove N mv (flat K))) (Kernel.applyMove N mv (flat L)) = _
    rw [e1, e2]
    exact applyMoves_spec hL₁ hK₁ h2

/-- Checked moves are the value of `applyMoves`. -/
theorem applyMoves_of_check {N : ℕ} {ms : List Move} {p q : List ℕ × List ℕ}
    (h : check N ms p q = true) : Canon.FacetComplex.applyMoves N ms p = some q := by
  rw [check] at h
  cases hp : applyMoves N ms (blocks p.1) (blocks p.2) with
  | none => rw [hp] at h; exact absurd h Bool.false_ne_true
  | some x =>
    rw [hp, Bool.and_eq_true] at h
    have := applyMoves_spec (blocks_spec p.1).2 (blocks_spec p.2).2 hp
    rw [(blocks_spec p.1).1, (blocks_spec p.2).1, Kernel.applyMoves_eq] at this
    rw [this, Kernel.eq_of_eqList h.1, Kernel.eq_of_eqList h.2]

/-! ### Coning off -/

/-- Stellar subdivisions at weighted points, in blocks. -/
def applyStars (N : ℕ) (ops : List (ℕ × List (ℕ × ℚ))) :
    List (ℕ × List ℕ) → Option (List (ℕ × List ℕ)) :=
  List.rec (motive := fun _ => List (ℕ × List ℕ) → Option (List (ℕ × List ℕ)))
    (fun bs => some bs)
    (fun o _ r bs => bif Kernel.canStar N o.1 (supportList o.2) [] &&
        o.2.all (fun e => decide (0 < e.2)) && decide ((o.2.map Prod.snd).sum = 1)
      then starBlocks (Kernel.mask (supportList o.2)) (Nat.pow 2 o.1)
        (Kernel.map (Nat.pow 2) (supportList o.2)) bs r
      else none) ops

/-- The conditions for coning off, with the subdivisions in blocks. -/
def checkConeOff (N v KM MM : ℕ) (L K L' : List ℕ) (ops : List (ℕ × List (ℕ × ℚ)))
    (W : List ℕ) : Bool :=
  Option.rec (motive := fun _ => Bool) false (fun x => Kernel.eqList (flat x) L')
    (applyStars N ops (blocks L)) &&
  (decide (v < N) && !KM.testBit v && !MM.testBit v && KM &&& MM == 0 &&
  ops.all (fun o => decide (level KM MM o.1 = (o.2.map fun e => e.2 * level KM MM e.1).sum)) &&
  L.all (fun t => !t.testBit v && t &&& MM == 0 &&
    (t &&& KM == 0 || K.any fun k => (t &&& KM) &&& k == t &&& KM)) &&
  K.all (fun k => k &&& KM == k) &&
  Kernel.allWith (fun t i => !t.testBit v &&
    if t &&& KM == 0 then t &&& MM == 0 ||
      (Kernel.get L' i &&& KM != 0 && (t &&& MM) &&& Kernel.get L' i == t &&& MM)
    else t &&& (KM ||| MM) == t) L' W)

theorem applyStars_spec {N : ℕ} : ∀ {ops : List (ℕ × List (ℕ × ℚ))} {bs x : List (ℕ × List ℕ)},
    Valid bs → applyStars N ops bs = some x → Kernel.applyStars N ops (flat bs) = some (flat x)
  | [], _, _, _, h => by rw [← Option.some.inj h]; rfl
  | (w, sc) :: ops, bs, x, hv, h => by
    change (bif _ then starBlocks _ _ _ bs (applyStars N ops) else none) = some x at h
    cases hc : (Kernel.canStar N w (supportList sc) [] &&
      sc.all (fun e => decide (0 < e.2)) && decide ((sc.map Prod.snd).sum = 1)) <;> rw [hc] at h
    · exact absurd h (by simp)
    obtain ⟨bs', hk, hv', hf, hall⟩ := starBlocks_spec _ hv h
    simp only [Bool.and_eq_true] at hc
    have hs : Kernel.canStar N w (supportList sc) (flat bs) = true := by
      have h' := hc.1.1
      simp only [Kernel.canStar, Kernel.all_eq, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at h' ⊢
      exact ⟨h', List.all_eq_true.2 hall⟩
    show (bif _ then Kernel.applyStars N ops _ else none) = _
    rw [hs, hc.1.2, hc.2]
    show Kernel.applyStars N ops (Kernel.star w (supportList sc) (flat bs)) = _
    rw [Kernel.star, ← hf]
    exact applyStars_spec hv' hk

/-- The checked conditions are those for coning off. -/
theorem canConeOff_of_check {N v KM MM : ℕ} {L K L' : List ℕ}
    {ops : List (ℕ × List (ℕ × ℚ))} {W : List ℕ}
    (h : checkConeOff N v KM MM L K L' ops W = true) :
    canConeOff N v KM MM L K L' ops W = true := by
  refine canConeOff_of_checkConeOff ?_
  rw [checkConeOff] at h
  cases hx : applyStars N ops (blocks L) with
  | none => rw [hx] at h; exact absurd h (by simp)
  | some x =>
    have e := applyStars_spec (blocks_spec L).2 hx
    rw [(blocks_spec L).1] at e
    simp only [hx, Bool.and_eq_true] at h
    simp only [Canon.FacetComplex.checkConeOff, e, Bool.and_eq_true]
    obtain ⟨hl, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨⟨⟨⟨⟨h1, hl⟩, h2⟩, h3⟩, h4⟩, h5⟩

end VolumeConjecture.Expansion.PathKernel
