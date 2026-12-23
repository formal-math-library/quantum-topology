import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.ConeOff

/-!
# Checking certificates of facet lists fast in the kernel

`applyMoves`, `coversFaces` and `canConeOff` are written with the list functions of the library,
which the kernel unfolds through many layers. The same functions written by the recursors, with
the arithmetic operations that the kernel evaluates directly, are several times faster; a check
with them yields the value of the slower function.

## Main definitions

* `Canon.FacetComplex.checkMoves`, `Canon.FacetComplex.checkFaces`,
  `Canon.FacetComplex.checkConeOff`

## Main results

* `Canon.FacetComplex.applyMoves_of_checkMoves`,
  `Canon.FacetComplex.coversFaces_of_checkFaces`,
  `Canon.FacetComplex.canConeOff_of_checkConeOff`
-/

noncomputable section

namespace Canon.FacetComplex

namespace Kernel

/-- `List.all`, by the recursor. -/
def all (p : ℕ → Bool) (L : List ℕ) : Bool :=
  List.rec true (fun a _ r => Bool.rec (motive := fun _ => Bool) false r (p a)) L

/-- `List.any`, by the recursor. -/
def any (p : ℕ → Bool) (L : List ℕ) : Bool :=
  List.rec false (fun a _ r => Bool.rec (motive := fun _ => Bool) r true (p a)) L

/-- `List.filter`, by the recursor. -/
def filter (p : ℕ → Bool) (L : List ℕ) : List ℕ :=
  List.rec [] (fun a _ r => Bool.rec (motive := fun _ => List ℕ) r (a :: r) (p a)) L

/-- `List.map`, by the recursor. -/
def map (f : ℕ → ℕ) (L : List ℕ) : List ℕ :=
  List.rec [] (fun a _ r => f a :: r) L

/-- `List.append`, by the recursor. -/
def append (L M : List ℕ) : List ℕ :=
  List.rec M (fun a _ r => a :: r) L

/-- Membership, by the recursor. -/
def mem (L : List ℕ) (a : ℕ) : Bool := any (Nat.beq a) L

/-- `List.dedup`, by the recursor. -/
def dedup (L : List ℕ) : List ℕ :=
  List.rec [] (fun a _ r => Bool.rec (motive := fun _ => List ℕ) (a :: r) r (mem r a)) L

/-- Having no repetition, by the recursor. -/
def nodup (L : List ℕ) : Bool :=
  List.rec true (fun a l r => Bool.rec (motive := fun _ => Bool) r false (mem l a)) L

/-- `maskOf`, by the recursor. -/
def mask (σ : List ℕ) : ℕ := List.rec 0 (fun i _ r => Nat.lor (Nat.pow 2 i) r) σ

/-- Equality of lists, by the recursor. -/
def eqList (L M : List ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun M => M.isEmpty)
    (fun a _ r M => List.rec (motive := fun _ => Bool) false
      (fun b M' _ => Bool.rec (motive := fun _ => Bool) false (r M') (Nat.beq a b)) M) L M

/-- Starring, from the mask of the face, the bit of the new vertex and the bits of the face. -/
def starBits (m b : ℕ) (ps L : List ℕ) : List ℕ :=
  List.rec [] (fun t _ r => Bool.rec (motive := fun _ => List ℕ) (t :: r)
    (append (map (fun p => Nat.lor (Nat.xor t p) b) ps) r) (Nat.beq (Nat.land m t) m)) L

/-- `star`, by the recursor. -/
def star (w : ℕ) (σ L : List ℕ) : List ℕ := starBits (mask σ) (Nat.pow 2 w) (map (Nat.pow 2) σ) L

/-- `canStar`, by the recursor. -/
def canStar (N w : ℕ) (σ L : List ℕ) : Bool :=
  Nat.blt w N && all (fun i => Nat.blt i N && !Nat.beq i w) σ && nodup σ && !σ.isEmpty &&
    all (fun t => Nat.beq (Nat.land t (Nat.pow 2 w)) 0) L

/-- `unstar`, from the facets at the new vertex and the others. -/
def unstarSplit (N w : ℕ) (σ near rest : List ℕ) : Option (List ℕ) :=
  let old := dedup (map (fun t => Nat.lor (Nat.xor t (Nat.pow 2 w)) (mask σ)) near)
  let new := star w σ old
  bif canStar N w σ old && all (fun t => !Nat.beq (Nat.land (mask σ) t) (mask σ)) rest &&
    all (mem new) near && all (mem near) new then some (append old rest) else none

/-- `unstar`, by the recursor. -/
def unstar (N w : ℕ) (σ L : List ℕ) : Option (List ℕ) :=
  unstarSplit N w σ (filter (fun t => Nat.beq (Nat.land t (Nat.pow 2 w)) (Nat.pow 2 w)) L)
    (filter (fun t => Nat.beq (Nat.land t (Nat.pow 2 w)) 0) L)

/-- `Move.apply`, by the recursor. -/
def applyMove (N : ℕ) (m : Move) (L : List ℕ) : Option (List ℕ) :=
  Move.rec (fun w σ => bif canStar N w σ L then some (star w σ L) else none)
    (fun w σ => unstar N w σ L) m

/-- `applyMoves`, by the recursor. -/
def applyMoves (N : ℕ) (ms : List Move) : List ℕ × List ℕ → Option (List ℕ × List ℕ) :=
  List.rec (motive := fun _ => List ℕ × List ℕ → Option (List ℕ × List ℕ)) (fun p => some p)
    (fun m _ r p => Option.rec none (fun L => Option.rec none (fun K => r (L, K))
      (applyMove N m p.2)) (applyMove N m p.1)) ms

/-- The first entry, or zero. -/
def head (L : List ℕ) : ℕ := List.rec 0 (fun a _ _ => a) L

/-- All but the first entry. -/
def tail (L : List ℕ) : List ℕ := List.rec [] (fun _ l _ => l) L

/-- `List.drop`, by the recursor. -/
def drop (L : List ℕ) (n : ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun a l r n => Nat.rec (motive := fun _ => List ℕ) (a :: l) (fun m _ => r m) n) L n

/-- The entry at a position, or zero, reached in blocks of 64 to keep the kernel's recursion
shallow. -/
def get (L : List ℕ) (n : ℕ) : ℕ :=
  head (drop (Nat.rec (motive := fun _ => List ℕ) L (fun _ r => drop r 64) (Nat.div n 64))
    (Nat.mod n 64))

/-- Every entry passes `p` together with the entry of `W` at its position. -/
def allWith (p : ℕ → ℕ → Bool) (L W : List ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun a _ r W => Bool.rec (motive := fun _ => Bool) false (r (tail W)) (p a (head W))) L W

/-- `applyStars`, by the recursor. -/
def applyStars (N : ℕ) (ops : List (ℕ × List (ℕ × ℚ))) : List ℕ → Option (List ℕ) :=
  List.rec (motive := fun _ => List ℕ → Option (List ℕ)) (fun L => some L)
    (fun o _ r L => bif canStar N o.1 (supportList o.2) L && o.2.all (fun e => decide (0 < e.2)) &&
      decide ((o.2.map Prod.snd).sum = 1) then r (star o.1 (supportList o.2) L) else none) ops

theorem all_eq (p : ℕ → Bool) : ∀ L : List ℕ, all p L = L.all p
  | [] => rfl
  | a :: L => by
    rw [List.all_cons, ← all_eq p L]
    show Bool.rec (motive := fun _ => Bool) false (all p L) (p a) = _
    cases p a <;> simp

theorem any_eq (p : ℕ → Bool) : ∀ L : List ℕ, any p L = L.any p
  | [] => rfl
  | a :: L => by
    rw [List.any_cons, ← any_eq p L]
    show Bool.rec (motive := fun _ => Bool) (any p L) true (p a) = _
    cases p a <;> simp

theorem filter_eq (p : ℕ → Bool) : ∀ L : List ℕ, filter p L = L.filter p
  | [] => rfl
  | a :: L => by
    rw [List.filter_cons, ← filter_eq p L]
    show Bool.rec (motive := fun _ => List ℕ) (filter p L) (a :: filter p L) (p a) = _
    cases p a <;> simp

theorem map_eq (f : ℕ → ℕ) : ∀ L : List ℕ, map f L = L.map f
  | [] => rfl
  | a :: L => congrArg (f a :: ·) (map_eq f L)

theorem append_eq (M : List ℕ) : ∀ L : List ℕ, append L M = L ++ M
  | [] => rfl
  | a :: L => congrArg (a :: ·) (append_eq M L)

theorem mem_eq (L : List ℕ) (a : ℕ) : mem L a = L.contains a := by
  rw [mem, any_eq, Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  simp only [Nat.beq_eq]
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun h => ⟨a, h, rfl⟩⟩

theorem dedup_eq : ∀ L : List ℕ, dedup L = L.dedup
  | [] => rfl
  | a :: L => by
    show Bool.rec (motive := fun _ => List ℕ) (a :: dedup L) (dedup L) (mem (dedup L) a) = _
    rw [dedup_eq L, mem_eq]
    by_cases h : a ∈ L
    · rw [List.contains_iff_mem.2 (List.mem_dedup.2 h), List.dedup_cons_of_mem h]
    · rw [List.dedup_cons_of_notMem h, Bool.eq_false_iff.2 fun h' =>
        h (List.mem_dedup.1 (List.contains_iff_mem.1 h'))]

theorem nodup_eq : ∀ L : List ℕ, nodup L = decide L.Nodup
  | [] => rfl
  | a :: L => by
    show Bool.rec (motive := fun _ => Bool) (nodup L) false (mem L a) = _
    rw [nodup_eq L, mem_eq]
    by_cases h : a ∈ L
    · simp [h]
    · simp [h]

theorem mask_eq : ∀ σ : List ℕ, mask σ = maskOf σ
  | [] => rfl
  | i :: σ => congrArg (2 ^ i ||| ·) (mask_eq σ)

theorem eq_of_eqList : ∀ {L M : List ℕ}, eqList L M = true → L = M
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | a :: L, b :: M, h => by
    change Bool.rec (motive := fun _ => Bool) false (eqList L M) (Nat.beq a b) = true at h
    cases hab : Nat.beq a b <;> rw [hab] at h
    · exact absurd h Bool.false_ne_true
    · rw [Nat.eq_of_beq_eq_true hab, eq_of_eqList h]

theorem natBeq_eq (a b : ℕ) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]

theorem starBits_eq (w : ℕ) (σ : List ℕ) :
    ∀ L : List ℕ, starBits (maskOf σ) (2 ^ w) (σ.map (2 ^ ·)) L = FacetComplex.star w σ L
  | [] => rfl
  | t :: L => by
    show Bool.rec (motive := fun _ => List ℕ) (t :: starBits _ _ _ L)
      (append (map (fun p => (t ^^^ p) ||| 2 ^ w) (σ.map (2 ^ ·))) (starBits _ _ _ L))
      (Nat.beq (maskOf σ &&& t) (maskOf σ)) = _
    rw [starBits_eq w σ L, append_eq, map_eq, List.map_map]
    simp only [FacetComplex.star, List.flatMap_cons, starFacet, ← natBeq_eq]
    cases Nat.beq (maskOf σ &&& t) (maskOf σ) <;> rfl

theorem star_eq (w : ℕ) (σ L : List ℕ) : star w σ L = FacetComplex.star w σ L := by
  rw [star, mask_eq, map_eq]
  exact starBits_eq w σ L

theorem beq_land_two_pow_zero (t w : ℕ) :
    Nat.beq (Nat.land t (Nat.pow 2 w)) 0 = !t.testBit w := by
  rw [natBeq_eq]
  show ((t &&& 2 ^ w) == 0) = _
  rw [Nat.and_two_pow]
  cases t.testBit w <;> simp

theorem beq_land_two_pow (t w : ℕ) :
    Nat.beq (Nat.land t (Nat.pow 2 w)) (Nat.pow 2 w) = t.testBit w := by
  rw [natBeq_eq]
  show ((t &&& 2 ^ w) == 2 ^ w) = _
  rw [Nat.and_two_pow]
  cases t.testBit w <;> simp [(Nat.two_pow_pos w).ne]

theorem blt_eq (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt, Nat.ble_eq]
  exact Iff.rfl

theorem canStar_eq (N w : ℕ) (σ L : List ℕ) : canStar N w σ L = FacetComplex.canStar N w σ L := by
  simp only [canStar, FacetComplex.canStar, all_eq, nodup_eq, beq_land_two_pow_zero]
  congr 4
  · exact blt_eq w N
  · congr 1
    funext i
    rw [blt_eq, natBeq_eq]
    rfl

theorem unstar_eq (N w : ℕ) (σ L : List ℕ) : unstar N w σ L = FacetComplex.unstar N w σ L := by
  have hc : ∀ old : List ℕ, FacetComplex.canStar N w σ old =
      FacetComplex.canStar N w σ (old ++ L.filter fun t => !t.testBit w) := by
    intro old
    have : (L.filter fun t => !t.testBit w).all (fun t => !t.testBit w) = true :=
      List.all_eq_true.2 fun t ht => (List.mem_filter.1 ht).2
    simp [FacetComplex.canStar, List.all_append, this]
  simp only [unstar, unstarSplit, FacetComplex.unstar, collapsed, filter_eq, map_eq, dedup_eq,
    star_eq, canStar_eq, all_eq, append_eq, mask_eq, beq_land_two_pow, beq_land_two_pow_zero,
    Bool.cond_eq_ite]
  rw [hc]
  simp only [funext (mem_eq _), natBeq_eq, bne]
  rfl

theorem applyMove_eq (N : ℕ) (m : Move) (L : List ℕ) : applyMove N m L = m.apply N L := by
  cases m
  · simp only [applyMove, Move.apply, canStar_eq, star_eq, Bool.cond_eq_ite]
  · exact unstar_eq N _ _ L

theorem applyMoves_eq (N : ℕ) : ∀ (ms : List Move) (p : List ℕ × List ℕ),
    applyMoves N ms p = FacetComplex.applyMoves N ms p
  | [], _ => rfl
  | m :: ms, p => by
    show Option.rec (motive := fun _ => Option (List ℕ × List ℕ)) none
      (fun L => Option.rec none (fun K => applyMoves N ms (L, K)) (applyMove N m p.2))
      (applyMove N m p.1) = _
    rw [applyMove_eq, applyMove_eq, FacetComplex.applyMoves]
    cases m.apply N p.1 <;> cases m.apply N p.2 <;> simp [applyMoves_eq N ms]

theorem drop_eq : ∀ (L : List ℕ) (n : ℕ), drop L n = L.drop n
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | _ :: L, n + 1 => drop_eq L n

theorem head_drop (W : List ℕ) (k : ℕ) : head (W.drop k) = W.getD k 0 := by
  induction W generalizing k with
  | nil => cases k <;> rfl
  | cons a W ih =>
    cases k
    · rfl
    · exact ih _

theorem get_eq (L : List ℕ) (n : ℕ) : get L n = L.getD n 0 := by
  have hskip : ∀ q, Nat.rec (motive := fun _ => List ℕ) L (fun _ r => drop r 64) q =
      L.drop (64 * q) := fun q => by
    induction q with
    | zero => rfl
    | succ q ih =>
      show drop (Nat.rec (motive := fun _ => List ℕ) L (fun _ r => drop r 64) q) 64 = _
      rw [ih, drop_eq, List.drop_drop, Nat.mul_succ]
  show head (drop (Nat.rec (motive := fun _ => List ℕ) L (fun _ r => drop r 64) (n / 64))
    (n % 64)) = _
  rw [hskip, drop_eq, List.drop_drop, head_drop, Nat.div_add_mod]

theorem tail_drop (W : List ℕ) (k : ℕ) : tail (W.drop k) = W.drop (k + 1) := by
  induction W generalizing k with
  | nil => cases k <;> rfl
  | cons a W ih =>
    cases k
    · rfl
    · exact ih _

theorem allWith_drop_eq (p : ℕ → ℕ → Bool) (W : List ℕ) : ∀ (L : List ℕ) (k : ℕ),
    allWith p L (W.drop k) = (L.zipIdx k).all fun q => p q.1 (W.getD q.2 0)
  | [], _ => rfl
  | a :: L, k => by
    show Bool.rec (motive := fun _ => Bool) false (allWith p L (tail (W.drop k)))
      (p a (head (W.drop k))) = _
    rw [tail_drop, head_drop, allWith_drop_eq p W L (k + 1), List.zipIdx_cons, List.all_cons]
    cases p a (W.getD k 0) <;> simp

theorem allWith_eq (p : ℕ → ℕ → Bool) (L W : List ℕ) :
    allWith p L W = L.zipIdx.all fun q => p q.1 (W.getD q.2 0) :=
  allWith_drop_eq p W L 0

theorem applyStars_eq (N : ℕ) : ∀ (ops : List (ℕ × List (ℕ × ℚ))) (L : List ℕ),
    applyStars N ops L = FacetComplex.applyStars N ops L
  | [], _ => rfl
  | (w, sc) :: ops, L => by
    show (bif _ then applyStars N ops (star w (supportList sc) L) else none) = _
    rw [canStar_eq, star_eq, applyStars_eq N ops, Bool.cond_eq_ite, FacetComplex.applyStars]
    rfl

end Kernel

/-- The moves lead from the first pair of lists to the second, as the kernel checks it. -/
def checkMoves (N : ℕ) (ms : List Move) (p q : List ℕ × List ℕ) : Bool :=
  Option.rec (motive := fun _ => Bool) false
    (fun x => Kernel.eqList x.1 q.1 && Kernel.eqList x.2 q.2) (Kernel.applyMoves N ms p)

/-- Checked moves are the value of `applyMoves`. -/
theorem applyMoves_of_checkMoves {N : ℕ} {ms : List Move} {p q : List ℕ × List ℕ}
    (h : checkMoves N ms p q = true) : applyMoves N ms p = some q := by
  rw [checkMoves, Kernel.applyMoves_eq] at h
  cases hp : applyMoves N ms p with
  | none => rw [hp] at h; exact absurd h Bool.false_ne_true
  | some x =>
    rw [hp, Bool.and_eq_true] at h
    exact congrArg some (Prod.ext (Kernel.eq_of_eqList h.1) (Kernel.eq_of_eqList h.2))

/-- Each member of the second list is a face of the member of the first whose position the table
`W` gives, as the kernel checks it. -/
def checkFaces (L L' W : List ℕ) : Bool :=
  Kernel.allWith (fun t i => Nat.blt i L.length && Nat.beq (Nat.land t (Kernel.get L i)) t) L' W

/-- The checked condition is `coversFaces`. -/
theorem coversFaces_of_checkFaces {L L' W : List ℕ} (h : checkFaces L L' W = true) :
    coversFaces L L' W = true := by
  rw [checkFaces, Kernel.allWith_eq] at h
  simp only [Kernel.blt_eq, Kernel.natBeq_eq, Kernel.get_eq] at h
  exact h

/-- The conditions for coning off, as the kernel checks them. -/
def checkConeOff (N v KM MM : ℕ) (L K L' : List ℕ) (ops : List (ℕ × List (ℕ × ℚ))) (W : List ℕ) :
    Bool :=
  decide (v < N) && !KM.testBit v && !MM.testBit v && KM &&& MM == 0 &&
  Option.rec (motive := fun _ => Bool) false (fun x => Kernel.eqList x L')
    (Kernel.applyStars N ops L) &&
  ops.all (fun o => decide (level KM MM o.1 = (o.2.map fun e => e.2 * level KM MM e.1).sum)) &&
  L.all (fun t => !t.testBit v && t &&& MM == 0 &&
    (t &&& KM == 0 || K.any fun k => (t &&& KM) &&& k == t &&& KM)) &&
  K.all (fun k => k &&& KM == k) &&
  Kernel.allWith (fun t i => !t.testBit v &&
    if t &&& KM == 0 then t &&& MM == 0 ||
      (Kernel.get L' i &&& KM != 0 && (t &&& MM) &&& Kernel.get L' i == t &&& MM)
    else t &&& (KM ||| MM) == t) L' W

/-- The checked conditions are those for coning off. -/
theorem canConeOff_of_checkConeOff {N v KM MM : ℕ} {L K L' : List ℕ}
    {ops : List (ℕ × List (ℕ × ℚ))} {W : List ℕ}
    (h : checkConeOff N v KM MM L K L' ops W = true) :
    canConeOff N v KM MM L K L' ops W = true := by
  simp only [checkConeOff, Kernel.allWith_eq, Kernel.get_eq, Kernel.applyStars_eq,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hops⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [canConeOff, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨h1, decide_eq_true ?_⟩, h2⟩, h3⟩, h4⟩, h5⟩
  cases hx : applyStars N ops L with
  | none => rw [hx] at hops; exact absurd hops Bool.false_ne_true
  | some x => rw [hx] at hops; exact congrArg some (Kernel.eq_of_eqList hops)

end Canon.FacetComplex

end
