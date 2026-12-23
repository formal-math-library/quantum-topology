import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Closing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadCalculus
import Canon.Other.Proofs.QuantumInvariant.Hennings.Basic

/-!
# States of beads and numbered pieces of strand

Formal words on numbered pieces are modelled by a state of beads when a naming of the ends of the
pieces carries the words, read from their first letter, to the products of the state, and the
finished pieces to its scalar. Open bottom points are kept beside the line. Every slice keeps the
model, so the value of a closed diagram computed on states is that of its bead tensor, and so is
that of a diagram whose bottom points have been joined in pairs.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BeadCalculus

open SlicedTangle SlicedTangle.StrandTrace BeadState

universe u

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- A maximum keeps the number of every piece other than the second one. -/
theorem absorb_of_ne {n : ℕ} (i j : Fin (n + 1)) (h : i ≠ j) {x : Fin (n + 1)} (hx : x ≠ j) :
    j.succAbove (absorb i j h x) = x := by
  obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx
  simp [absorb, hx]

/-- A maximum sends the second piece to the place of the first. -/
theorem absorb_self {n : ℕ} (i j : Fin (n + 1)) (h : i ≠ j) :
    absorb i j h j = absorb i j h i := by
  simp [absorb, h]

/-- A maximum renumbers the kept pieces in their order. -/
theorem absorb_succAbove {n : ℕ} (i j : Fin (n + 1)) (h : i ≠ j) (x : Fin n) :
    absorb i j h (j.succAbove x) = x :=
  Fin.succAbove_right_injective (absorb_of_ne i j h (Fin.succAbove_ne j x))

/-- A maximum identifies the two pieces that it joins and no others. -/
theorem absorb_eq_iff {n : ℕ} (i j : Fin (n + 1)) (h : i ≠ j) (x y : Fin (n + 1)) :
    absorb i j h x = absorb i j h y ↔ x = y ∨ x = i ∧ y = j ∨ x = j ∧ y = i := by
  constructor
  · intro e
    by_cases hx : x = j
    · by_cases hy : y = j
      · exact .inl (hx.trans hy.symm)
      · subst hx
        rw [absorb_self] at e
        have := congrArg x.succAbove e
        rw [absorb_of_ne i x h h, absorb_of_ne i x h hy] at this
        exact .inr (.inr ⟨rfl, this.symm⟩)
    · by_cases hy : y = j
      · subst hy
        rw [absorb_self] at e
        have := congrArg y.succAbove e
        rw [absorb_of_ne i y h h, absorb_of_ne i y h hx] at this
        exact .inr (.inl ⟨this, rfl⟩)
      · have := congrArg j.succAbove e
        rw [absorb_of_ne i j h hx, absorb_of_ne i j h hy] at this
        exact .inl this
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [rfl, (absorb_self _ _ h).symm, absorb_self _ _ h]

/-- The product of the letters of a word, as an algebra map. -/
def letterProduct : TensorAlgebra k H →ₐ[k] H := TensorAlgebra.lift k LinearMap.id

/-- The words `f` on `n` pieces with the ends `top` are modelled by the state `st` on the line
`L`, the end `e` having the name `name e`. -/
structure Models (μ : H →ₗ[k] k) {n : ℕ} (name : Fin n × Bool → ℕ) (top : List (Fin n × Bool))
    (f : Fin n → TensorAlgebra k H) (L : NamedLine) (st : BeadState k H) : Prop where
  line : L = top.map fun e => (name e, e.2)
  nodup : top.Nodup
  injOn : ∀ e ∈ top, ∀ e' ∈ top, name e = name e' → e = e'
  mem : ∀ e ∈ top, (e.1, !e.2) ∈ top
  partner : ∀ e ∈ top, st.partner (name e) = name (e.1, !e.2)
  word : ∀ i, (i, false) ∈ top → st.word (name (i, false)) = letterProduct (f i)
  scalar : st.scalar = ∏ i, if (i, false) ∈ top then 1 else μ (letterProduct (f i))

/-- The word of a piece after a bead on the end `e`. -/
def wordWithBead {n : ℕ} (f : Fin n → TensorAlgebra k H) (e : Fin n × Bool)
    (c : TensorAlgebra k H) : Fin n → TensorAlgebra k H :=
  update f e.1 (if e.2 then c * f e.1 else f e.1 * c)

namespace Models

variable {μ : H →ₗ[k] k} {n : ℕ} {name : Fin n × Bool → ℕ} {top top' : List (Fin n × Bool)}
  {f : Fin n → TensorAlgebra k H} {L : NamedLine} {st : BeadState k H}

/-- A model after the points of the line are rearranged. -/
theorem of_perm (h : Models μ name top f L st) (p : top.Perm top') :
    Models μ name top' f (top'.map fun e => (name e, e.2)) st where
  line := rfl
  nodup := p.nodup_iff.1 h.nodup
  injOn e he e' he' := h.injOn e (p.mem_iff.2 he) e' (p.mem_iff.2 he')
  mem e he := p.mem_iff.1 (h.mem e (p.mem_iff.2 he))
  partner e he := h.partner e (p.mem_iff.2 he)
  word i hi := h.word i (p.mem_iff.2 hi)
  scalar := by simpa only [p.mem_iff] using h.scalar

/-- The state of a model is well formed. -/
theorem isWellFormed (h : Models μ name top f L st) : IsWellFormed L st where
  nodup := by
    rw [h.line, List.map_map]
    exact h.nodup.map_on h.injOn
  mem p hp := by
    rw [h.line] at hp ⊢
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    exact List.mem_map.2 ⟨_, h.mem e he, Prod.ext (h.partner e he).symm rfl⟩
  partner_partner p hp := by
    rw [h.line] at hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    simp [h.partner e he, h.partner _ (h.mem e he)]

/-- Every piece on the line has an end pointing down there. -/
theorem mem_false (h : Models μ name top f L st) {e : Fin n × Bool} (he : e ∈ top) :
    (e.1, false) ∈ top := by
  rcases e with ⟨i, _ | _⟩
  exacts [he, h.mem _ he]

/-- A bead on an end of a piece. -/
theorem bead (h : Models μ name top f L st) {e : Fin n × Bool} (he : e ∈ top)
    (c : TensorAlgebra k H) :
    Models μ name top (wordWithBead f e c) L (st.bead (name e, e.2) (letterProduct c)) := by
  have hs : st.start (name e, e.2) = name (e.1, false) := by
    rcases e with ⟨i, _ | _⟩
    · rfl
    · exact h.partner _ he
  refine ⟨h.line, h.nodup, h.injOn, h.mem, h.partner, fun i hi => ?_, ?_⟩
  · simp only [BeadState.bead, BeadState.setWord, hs]
    by_cases hie : i = e.1
    · subst hie
      rcases e with ⟨j, _ | _⟩ <;> simp [wordWithBead, h.word _ hi]
    · rw [Function.update_of_ne fun e' => hie
        (congrArg Prod.fst (h.injOn _ hi _ (h.mem_false he) e')), h.word i hi]
      simp [wordWithBead, hie]
  · refine h.scalar.trans (Finset.prod_congr rfl fun i _ => ?_)
    split_ifs with hi
    · rfl
    · have : i ≠ e.1 := fun e' => hi (e' ▸ h.mem_false he)
      simp [wordWithBead, this]

/-- The naming after a minimum. -/
def cupName (name : Fin n × Bool → ℕ) (a : Bool) (p q : ℕ) (e : Fin (n + 1) × Bool) : ℕ :=
  Fin.lastCases (if e.2 = a then p else q) (fun i => name (i, e.2)) e.1

/-- A minimum starts a piece. -/
theorem cup {A B : List (Fin n × Bool)} (h : Models μ name (A ++ B) f L st) (a : Bool) {p q : ℕ}
    (hp : p ∉ L.map Prod.fst) (hq : q ∉ L.map Prod.fst) (hpq : p ≠ q) {R : H ⊗[k] H} {v : H}
    (hv : IsRibbonElement R v) (c : TensorAlgebra k H) (hc : letterProduct c = cupValue hv a) :
    Models μ (cupName name a p q)
      (A.map (Prod.map Fin.castSucc id) ++ (Fin.last n, a) :: (Fin.last n, !a) ::
        B.map (Prod.map Fin.castSucc id))
      (Fin.snoc f c : Fin (n + 1) → TensorAlgebra k H)
      (A.map (fun e => (name e, e.2)) ++ (p, a) :: (q, !a) :: B.map (fun e => (name e, e.2)))
      (cupState hv a p q st) := by
  have hold : ∀ e : Fin n × Bool,
      cupName name a p q (Prod.map Fin.castSucc id e) = name e := fun e => by
    simp [cupName]
  have hne : ∀ e ∈ A ++ B, name e ≠ p ∧ name e ≠ q := fun e he => by
    have : name e ∈ L.map Prod.fst := by
      rw [h.line, List.map_map]
      exact List.mem_map.2 ⟨e, he, rfl⟩
    exact ⟨fun e' => hp (e' ▸ this), fun e' => hq (e' ▸ this)⟩
  have hperm : (A.map (Prod.map Fin.castSucc id) ++ (Fin.last n, a) :: (Fin.last n, !a) ::
      B.map (Prod.map Fin.castSucc id)).Perm
      ((Fin.last n, a) :: (Fin.last n, !a) :: (A ++ B).map (Prod.map Fin.castSucc id)) := by
    rw [List.map_append]
    exact List.perm_middle.trans (List.perm_middle.cons _)
  have hmem : ∀ e : Fin (n + 1) × Bool,
      e ∈ (Fin.last n, a) :: (Fin.last n, !a) :: (A ++ B).map (Prod.map Fin.castSucc id) ↔
        e.1 = Fin.last n ∨ ∃ e' ∈ A ++ B, Prod.map Fin.castSucc id e' = e := fun e => by
    simp only [List.mem_cons, List.mem_map]
    rcases e with ⟨i, b⟩
    cases a <;> cases b <;> simp
  refine ⟨?_, ?_, fun e he e' he' hn => ?_, fun e he => ?_, fun e he => ?_, fun i hi => ?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def, hold]
    simp [cupName]
  · refine hperm.nodup_iff.2 ?_
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons, List.mem_map, List.mem_map]
    refine ⟨?_, ?_, h.nodup.map ((Fin.castSucc_injective n).prodMap Function.injective_id)⟩
    · rintro (hm | ⟨e, -, he⟩)
      exacts [Bool.not_ne_self a (congrArg Prod.snd hm).symm,
        Fin.castSucc_ne_last e.1 (congrArg Prod.fst he)]
    · rintro ⟨e, -, he⟩
      exact Fin.castSucc_ne_last e.1 (congrArg Prod.fst he)
  · replace he := (hmem e).1 (hperm.mem_iff.1 he)
    replace he' := (hmem e').1 (hperm.mem_iff.1 he')
    rcases he with he | ⟨x, hx, rfl⟩ <;> rcases he' with he' | ⟨y, hy, rfl⟩
    · rcases e with ⟨i, b⟩
      rcases e' with ⟨j, b'⟩
      simp only at he he'
      subst he he'
      cases a <;> cases b <;> cases b' <;> simp_all [cupName]
    · rw [hold] at hn
      rcases e with ⟨i, b⟩
      simp only at he
      subst he
      simp only [cupName, Fin.lastCases_last] at hn
      split_ifs at hn
      exacts [absurd hn.symm (hne y hy).1, absurd hn.symm (hne y hy).2]
    · rw [hold] at hn
      rcases e' with ⟨i, b⟩
      simp only at he'
      subst he'
      simp only [cupName, Fin.lastCases_last] at hn
      split_ifs at hn
      exacts [absurd hn (hne x hx).1, absurd hn (hne x hx).2]
    · rw [hold, hold] at hn
      rw [h.injOn x hx y hy hn]
  · refine hperm.mem_iff.2 ((hmem _).2 ?_)
    rcases (hmem e).1 (hperm.mem_iff.1 he) with he | ⟨x, hx, rfl⟩
    exacts [.inl he, .inr ⟨_, h.mem x hx, rfl⟩]
  · rcases (hmem e).1 (hperm.mem_iff.1 he) with he | ⟨x, hx, rfl⟩
    · rcases e with ⟨i, b⟩
      simp only at he
      subst he
      cases a <;> cases b <;>
        simp [cupState, BeadState.cup, cupName, hpq, hpq.symm]
    · obtain ⟨h₁, h₂⟩ := hne x hx
      rw [show ((Prod.map Fin.castSucc id x).1, !(Prod.map Fin.castSucc id x).2) =
        Prod.map Fin.castSucc id (x.1, !x.2) from rfl, hold, hold]
      cases a <;> simp [cupState, BeadState.cup, h₁, h₂, h.partner x hx]
  · rcases (hmem _).1 (hperm.mem_iff.1 hi) with he | ⟨x, hx, he⟩
    · obtain rfl : i = Fin.last n := he
      cases a <;> simp [cupState, BeadState.cup, cupName, hc]
    · obtain ⟨h₁, h₂⟩ := hne x hx
      obtain ⟨rfl, hx2⟩ : x.1.castSucc = i ∧ x.2 = false := Prod.ext_iff.1 he
      obtain ⟨j, b⟩ := x
      simp only at hx2
      subst hx2
      cases a <;> simp [cupState, BeadState.cup, cupName, h₁, h₂, h.word j hx]
  · have hs : (cupState hv a p q st).scalar = st.scalar := by cases a <;> rfl
    rw [hs, Fin.prod_univ_castSucc, if_pos (hperm.mem_iff.2 ((hmem _).2 (.inl rfl))), mul_one,
      h.scalar]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (i, false) ∈ A ++ B ↔ (i.castSucc, false) ∈ A.map (Prod.map Fin.castSucc id) ++
        (Fin.last n, a) :: (Fin.last n, !a) :: B.map (Prod.map Fin.castSucc id) := by
      rw [hperm.mem_iff, hmem]
      simp [Fin.castSucc_ne_last]
    by_cases hi : (i, false) ∈ A ++ B
    · rw [if_pos hi, if_pos (this.1 hi)]
    · rw [if_neg hi, if_neg (this.not.1 hi), Fin.snoc_castSucc]

/-- A maximum on the two ends of one piece closes it. -/
theorem close {A B : List (Fin n × Bool)} {i : Fin n} {a : Bool}
    (h : Models μ name (A ++ (i, a) :: (i, !a) :: B) f L st) {R : H ⊗[k] H} {v : H}
    (hv : IsRibbonElement R v) (hμ : ∀ x y : H, μ (x * y) = μ (y * x))
    (c : TensorAlgebra k H) (hc : letterProduct c = capValue hv a) :
    Models μ name (A ++ B) (update f i (c * f i)) ((A ++ B).map fun e => (name e, e.2))
      (capState hv μ (name (i, a), a) (name (i, !a), !a) st) := by
  have hp : (A ++ (i, a) :: (i, !a) :: B).Perm ((i, a) :: (i, !a) :: (A ++ B)) :=
    List.perm_middle.trans (List.perm_middle.cons _)
  have hn := hp.nodup_iff.1 h.nodup
  rw [List.nodup_cons, List.mem_cons, List.nodup_cons] at hn
  have hi : ∀ b, (i, b) ∉ A ++ B := fun b => by
    rcases Bool.eq_or_eq_not b a with rfl | rfl
    exacts [fun hm => hn.1 (.inr hm), hn.2.1]
  have hm : ∀ e, e ∈ A ++ B → e ∈ A ++ (i, a) :: (i, !a) :: B := fun e he =>
    hp.mem_iff.2 (by simp [List.mem_append.1 he])
  have hpa := h.partner (i, true) (by
    rcases a with _ | _ <;> simp)
  have hwd := h.word i (by rcases a with _ | _ <;> simp)
  have hcap : capState hv μ (name (i, a), a) (name (i, !a), !a) st =
      { st with scalar := st.scalar * μ (letterProduct (c * f i)) } := by
    rw [map_mul, hμ, hc]
    cases a <;> simp [capState, BeadState.join, hpa, hwd]
  rw [hcap]
  refine ⟨rfl, hn.2.2, fun e he e' he' => h.injOn e (hm e he) e' (hm e' he'), fun e he => ?_,
    fun e he => h.partner e (hm e he), fun j hj => ?_, ?_⟩
  · have := hp.mem_iff.1 (h.mem e (hm e he))
    simp only [List.mem_cons, Prod.mk.injEq] at this
    rcases this with ⟨e₁, -⟩ | ⟨e₁, -⟩ | this
    · exact absurd (show (i, e.2) ∈ A ++ B by rw [← e₁]; exact he) (hi _)
    · exact absurd (show (i, e.2) ∈ A ++ B by rw [← e₁]; exact he) (hi _)
    · exact this
  · change st.word _ = _
    have : j ≠ i := fun e => hi false (e ▸ hj)
    rw [h.word j (hm _ hj), Function.update_of_ne this]
  · change st.scalar * _ = _
    rw [h.scalar, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => if (j, false) ∈ A ++ B then 1
        else μ (letterProduct (update f i (c * f i) j))) (Finset.mem_univ i),
      if_pos (by rcases a with _ | _ <;> simp), if_neg (hi false), one_mul, mul_comm,
      Function.update_self]
    refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
    have hji := Finset.ne_of_mem_erase hj
    have : (j, false) ∈ A ++ (i, a) :: (i, !a) :: B ↔ (j, false) ∈ A ++ B :=
      hp.mem_iff.trans (by simp [hji])
    simp [this, hji]

/-- The naming after a maximum on the pieces `i` and `j`: the joined piece keeps the two ends
that are left. -/
def joinName {n : ℕ} (name : Fin (n + 1) × Bool → ℕ) (i j : Fin (n + 1)) (h : i ≠ j) (a : Bool)
    (e : Fin n × Bool) : ℕ :=
  if e.1 = absorb i j h i then name (if e.2 = a then j else i, e.2)
  else name (j.succAbove e.1, e.2)

/-- A maximum on two pieces joins them. -/
theorem join {n : ℕ} {name : Fin (n + 1) × Bool → ℕ} {f : Fin (n + 1) → TensorAlgebra k H}
    {A B : List (Fin (n + 1) × Bool)} {i j : Fin (n + 1)} (hij : i ≠ j) {a : Bool}
    (h : Models μ name (A ++ (i, a) :: (j, !a) :: B) f L st) {R : H ⊗[k] H} {v : H}
    (hv : IsRibbonElement R v) (c : TensorAlgebra k H) (hc : letterProduct c = capValue hv a) :
    Models μ (joinName name i j hij a) ((A ++ B).map (Prod.map (absorb i j hij) id))
      (update (f ∘ j.succAbove) (absorb i j hij i)
        (if a then f j * c * f (j.succAbove (absorb i j hij i))
         else f (j.succAbove (absorb i j hij i)) * (c * f j)))
      ((A ++ B).map fun e => (name e, e.2))
      (capState hv μ (name (i, a), a) (name (j, !a), !a) st) := by
  have hi' : j.succAbove (absorb i j hij i) = i := absorb_of_ne i j hij hij
  have hp : (A ++ (i, a) :: (j, !a) :: B).Perm ((i, a) :: (j, !a) :: (A ++ B)) :=
    List.perm_middle.trans (List.perm_middle.cons _)
  have hn := hp.nodup_iff.1 h.nodup
  rw [List.nodup_cons, List.mem_cons, List.nodup_cons] at hn
  set T := A ++ B with hT
  have hm : ∀ e, e ∈ T → e ∈ A ++ (i, a) :: (j, !a) :: B := fun e he =>
    hp.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  have hne : ∀ e ∈ T, e ≠ (i, a) ∧ e ≠ (j, !a) := fun e he =>
    ⟨fun e' => hn.1 (.inr (e' ▸ he)), fun e' => hn.2.1 (e' ▸ he)⟩
  have hback : ∀ e, e ∈ A ++ (i, a) :: (j, !a) :: B → e ≠ (i, a) → e ≠ (j, !a) → e ∈ T :=
    fun e he h₁ h₂ => by simpa [h₁, h₂] using hp.mem_iff.1 he
  have hia : (i, !a) ∈ T :=
    hback _ (h.mem (i, a) (by simp)) (by simp) (by simp [hij])
  have hja : (j, a) ∈ T := hback _ (by simpa using h.mem (j, !a) (by simp))
    (by simp [hij.symm]) (by simp)
  have habs : ∀ e ∈ T, joinName name i j hij a (Prod.map (absorb i j hij) id e) = name e := by
    rintro ⟨x, d⟩ he
    obtain ⟨h₁, h₂⟩ := hne _ he
    simp only [joinName, Prod.map, id_eq]
    by_cases hx : x = i
    · subst hx
      have : ¬ d = a := fun e => h₁ (e ▸ rfl)
      simp [this]
    by_cases hx' : x = j
    · subst hx'
      have : d = a := by
        rcases Bool.eq_or_eq_not d a with e | e
        exacts [e, absurd (e ▸ rfl) h₂]
      simp [absorb_self, this]
    have : ¬ absorb i j hij x = absorb i j hij i := fun e => by
      rcases (absorb_eq_iff i j hij x i).1 e with e | ⟨e, -⟩ | ⟨e, -⟩
      exacts [hx e, hx e, hx' e]
    rw [if_neg this, absorb_of_ne i j hij hx']
  have hinj : ∀ x ∈ T, ∀ y ∈ T,
      Prod.map (absorb i j hij) id x = Prod.map (absorb i j hij) id y → x = y := fun x hx y hy e =>
    h.injOn x (hm x hx) y (hm y hy) (by rw [← habs x hx, ← habs y hy, e])
  have hflip : ∀ e ∈ T, ∃ e' ∈ T,
      Prod.map (absorb i j hij) id e' = (absorb i j hij e.1, !e.2) := fun e he => by
    by_cases h₁ : (e.1, !e.2) = (i, a)
    · refine ⟨(j, a), hja, ?_⟩
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h₁
      simp_all [absorb_self]
    by_cases h₂ : (e.1, !e.2) = (j, !a)
    · refine ⟨(i, !a), hia, ?_⟩
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h₂
      simp_all [absorb_self]
    exact ⟨_, hback _ (h.mem e (hm e he)) h₁ h₂, rfl⟩
  have hX : ∀ d, st.partner (name (i, d)) = name (i, !d) := fun d => by
    rcases Bool.eq_or_eq_not d a with rfl | rfl
    exacts [h.partner _ (by simp), h.partner _ (hm _ hia)]
  have hY : ∀ d, st.partner (name (j, d)) = name (j, !d) := fun d => by
    rcases Bool.eq_or_eq_not d a with rfl | rfl
    exacts [h.partner _ (hm _ hja), h.partner _ (by simp)]
  have hnm : ∀ b, (i, b) ∈ A ++ (i, a) :: (j, !a) :: B := fun b => by
    rcases Bool.eq_or_eq_not b a with rfl | rfl
    exacts [by simp, hm _ hia]
  have hnm' : ∀ b, (j, b) ∈ A ++ (i, a) :: (j, !a) :: B := fun b => by
    rcases Bool.eq_or_eq_not b a with rfl | rfl
    exacts [hm _ hja, by simp]
  have hcap : capState hv μ (name (i, a), a) (name (j, !a), !a) st =
      { partner := update (update st.partner (name (i, !a)) (name (j, a))) (name (j, a))
          (name (i, !a))
        word := update st.word (name (if a then i else j, false))
          (letterProduct (if a then f j * c * f i else f i * (c * f j)))
        scalar := st.scalar } := by
    cases a
    · have : name (j, false) ≠ name (i, false) := fun e =>
        hij (congrArg Prod.fst (h.injOn _ (hnm' false) _ (hnm false) e)).symm
      simp [capState, BeadState.join, hX, hY, this, hc, h.word i (hnm false),
        h.word j (hnm' false), mul_assoc]
      exact Function.update_comm (fun e => hij (congrArg Prod.fst
        (h.injOn _ (hnm' false) _ (hnm true) e)).symm) _ _ _
    · have : name (i, false) ≠ name (j, false) := fun e =>
        hij (congrArg Prod.fst (h.injOn _ (hnm false) _ (hnm' false) e))
      simp [capState, BeadState.join, hX, hY, this, hc, h.word i (hnm false),
        h.word j (hnm' false), mul_assoc]
  rw [hcap]
  refine ⟨?_, hn.2.2.map_on hinj, fun e he e' he' hn' => ?_, fun e he => ?_, fun e he => ?_,
    fun x hx => ?_, ?_⟩
  · rw [List.map_map]
    exact List.map_congr_left fun e he => by simp [Function.comp, habs e he]
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he'
    rw [habs x hx, habs y hy] at hn'
    rw [h.injOn x (hm x hx) y (hm y hy) hn']
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, hy, e⟩ := hflip x hx
    exact List.mem_map.2 ⟨y, hy, e⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    change update (update st.partner _ _) _ _ _ = _
    rw [habs x hx]
    have hne' : ∀ y ∈ T, name x = name y → x = y := fun y hy =>
      h.injOn x (hm x hx) y (hm y hy)
    by_cases h₁ : x = (j, a)
    · subst h₁
      rw [Function.update_self, ← habs _ hia]
      simp [absorb_self]
    rw [Function.update_of_ne fun e => h₁ (hne' _ hja e)]
    by_cases h₂ : x = (i, !a)
    · subst h₂
      rw [Function.update_self, ← habs _ hja]
      simp [absorb_self]
    rw [Function.update_of_ne fun e => h₂ (hne' _ hia e), h.partner x (hm x hx),
      ← habs (x.1, !x.2) (hback _ (h.mem x (hm x hx)) (fun e => h₂ (by
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        exact Prod.ext e₁ (Bool.not_inj (e₂.trans (Bool.not_not a).symm)))) (fun e => h₁ (by
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        exact Prod.ext e₁ (Bool.not_inj e₂))))]
    simp
  · obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hx
    obtain ⟨rfl, hy2⟩ : absorb i j hij y.1 = x ∧ y.2 = false := Prod.ext_iff.1 hyx
    rcases y with ⟨y, d⟩
    simp only at hy2
    subst hy2
    change update st.word _ _ _ = _
    rw [show (absorb i j hij (y, false).1, false) = Prod.map (absorb i j hij) id
        (y, false) from rfl,
      habs _ hy]
    have hP : (if a then i else j, false) ∈ T := by cases a <;> simpa
    by_cases hyP : y = if a then i else j
    · subst hyP
      rw [Function.update_self]
      have : absorb i j hij (if a then i else j) = absorb i j hij i := by
        cases a <;> simp [absorb_self]
      rw [this, Function.update_self, hi']
    · rw [Function.update_of_ne fun e => hyP (congrArg Prod.fst
        (h.injOn _ (hm _ hy) _ (hm _ hP) e)), h.word y (hm _ hy)]
      have h₁ : ¬ absorb i j hij y = absorb i j hij i := fun e => by
        obtain ⟨h₁, h₂⟩ := hne _ hy
        rcases (absorb_eq_iff i j hij y i).1 e with rfl | ⟨rfl, e'⟩ | ⟨rfl, -⟩
        · cases a
          · exact h₁ rfl
          · exact hyP rfl
        · exact hij e'
        · cases a
          · exact hyP rfl
          · exact h₂ rfl
      have hyj : y ≠ j := fun e => h₁ (by rw [e, absorb_self])
      rw [Function.update_of_ne h₁]
      simp [absorb_of_ne i j hij hyj]
  · change st.scalar = _
    rw [h.scalar, Fin.prod_univ_succAbove _ j, if_pos (hnm' false), one_mul]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x = absorb i j hij i
    · subst hx
      rw [hi', if_pos (hnm false), if_pos]
      cases a
      · exact List.mem_map.2 ⟨_, hja, by simp [absorb_self]⟩
      · exact List.mem_map.2 ⟨_, hia, rfl⟩
    have hxi : j.succAbove x ≠ i := fun e =>
      hx ((absorb_succAbove i j hij x).symm.trans (congrArg (absorb i j hij) e))
    have : (j.succAbove x, false) ∈ A ++ (i, a) :: (j, !a) :: B ↔
        (x, false) ∈ T.map (Prod.map (absorb i j hij) id) := by
      constructor
      · intro hm'
        exact List.mem_map.2 ⟨_, hback _ hm' (fun e => hxi (congrArg Prod.fst e))
          (fun e => Fin.succAbove_ne j x (congrArg Prod.fst e)),
          Prod.ext (absorb_succAbove i j hij x) rfl⟩
      · intro hm'
        obtain ⟨⟨y, d⟩, hy, e⟩ := List.mem_map.1 hm'
        simp only [Prod.map, id_eq, Prod.mk.injEq] at e
        obtain ⟨e, rfl⟩ := e
        have hyj : y ≠ j := fun e' => hx (e.symm.trans (by rw [e', absorb_self]))
        rw [← e, absorb_of_ne i j hij hyj]
        exact hm _ hy
    by_cases hxm : (j.succAbove x, false) ∈ A ++ (i, a) :: (j, !a) :: B
    · rw [if_pos hxm, if_pos (this.1 hxm)]
    · rw [if_neg hxm, if_neg (this.not.1 hxm), Function.update_of_ne hx]
      rfl

end Models

/-- A list split at two neighbouring places. -/
theorem eq_take_append_cons_cons {α : Type*} (L : List α) (m : ℕ) (h : m + 1 < L.length) :
    L = L.take m ++ L[m] :: L[m + 1] :: L.drop (m + 2) := by
  conv_lhs => rw [← L.take_append_drop m, List.drop_eq_getElem_cons (by omega : m < L.length),
    List.drop_eq_getElem_cons h]

/-- A list that agrees with another outside two neighbouring places. -/
theorem eq_take_append_of_agree {α : Type*} (L L' : List α) (m : ℕ) (x y : α)
    (hlen : L'.length = L.length) (hm : m + 1 < L.length) (hx : L'[m] = x) (hy : L'[m + 1] = y)
    (h : ∀ (i : ℕ) (_ : i < L'.length) (_ : i < L.length), i ≠ m → i ≠ m + 1 → L'[i] = L[i]) :
    L' = L.take m ++ x :: y :: L.drop (m + 2) := by
  rw [eq_take_append_cons_cons L' m (hlen ▸ hm), hx, hy]
  congr 1
  · refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp only [List.getElem_take]
    simp only [List.length_take] at h₁
    exact h i (by omega) (by omega) (by omega) (by omega)
  · congr 2
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp only [List.getElem_drop]
    simp only [List.length_drop] at h₁
    exact h _ (by omega) (by omega) (by omega) (by omega)

section Lines

variable {κ : Type u} {s t : List (TangleEnd κ)}

/-- The piece and the direction at each point of the line. -/
def lineEnds (p : StrandTrace s t) : List (Fin p.numPieces × Bool) :=
  List.ofFn fun j : Fin t.length => (p.top j, (t.get j).2)

/-- The piece at each point of the bottom, with the direction opposite to that of the point. -/
def lineBottom (p : StrandTrace s t) : List (Fin p.numPieces × Bool) :=
  List.ofFn fun j : Fin s.length => (p.bottom j, !(s.get j).2)

/-- A minimum only renumbers the pieces at the bottom. -/
theorem lineBottom_addCup (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (p : StrandTrace s (l ++ ([] ++ r))) :
    (lineBottom (p.addCup l r a) : List (Fin (p.numPieces + 1) × Bool)) =
      (lineBottom p).map (Prod.map Fin.castSucc _root_.id) := by
  simp only [lineBottom, List.map_ofFn]
  rfl

/-- There is one end for each point of the line. -/
theorem length_lineEnds (p : StrandTrace s t) : (lineEnds p).length = t.length :=
  List.length_ofFn

/-- The end at a point of the line. -/
theorem getElem_lineEnds (p : StrandTrace s t) (n : ℕ) (h : n < (lineEnds p).length) :
    (lineEnds p)[n] =
      (p.top ⟨n, h.trans_eq (length_lineEnds p)⟩, (t[n]'(h.trans_eq (length_lineEnds p))).2) := by
  simp [lineEnds]

/-- The two middle points of a line. -/
theorem lineEnds_eq_cons_cons (l r : List (TangleEnd κ)) (a b : TangleEnd κ)
    (p : StrandTrace s (l ++ ([a, b] ++ r))) :
    lineEnds p = (lineEnds p).take l.length ++
      (p.top (middle l [a, b] r ⟨0, by simp⟩), a.2) ::
        (p.top (middle l [a, b] r ⟨1, by simp⟩), b.2) :: (lineEnds p).drop (l.length + 2) := by
  have h : l.length + 1 < (lineEnds p).length := by simp [length_lineEnds]
  conv_lhs => rw [eq_take_append_cons_cons _ _ h, getElem_lineEnds, getElem_lineEnds]
  simp [middle, List.getElem_append_right]

/-- A crossing exchanges the two middle points. -/
theorem lineEnds_addCrossing (l r : List (TangleEnd κ)) (a b : TangleEnd κ)
    (p : StrandTrace s (l ++ ([a, b] ++ r))) :
    (lineEnds (p.addCrossing l r a b) : List (Fin p.numPieces × Bool)) =
      (lineEnds p).take l.length ++ (p.top (middle l [a, b] r ⟨1, by simp⟩), b.2) ::
        (p.top (middle l [a, b] r ⟨0, by simp⟩), a.2) :: (lineEnds p).drop (l.length + 2) := by
  refine eq_take_append_of_agree (α := Fin p.numPieces × Bool) _ _ _ _ _
    ((length_lineEnds _).trans (Eq.trans (by simp) (length_lineEnds p).symm))
    (lt_of_lt_of_eq (by simp) (length_lineEnds p).symm) ?_ ?_ fun i h h' hi hi' => ?_
  · refine (getElem_lineEnds _ _ _).trans ?_
    simp [StrandTrace.addCrossing, StrandTrace.top, middle, List.getElem_append_right]
  · refine (getElem_lineEnds _ _ _).trans ?_
    simp [StrandTrace.addCrossing, StrandTrace.top, middle, List.getElem_append_right]
  · refine (getElem_lineEnds _ _ _).trans (Eq.trans ?_ (getElem_lineEnds p i h').symm)
    simp only [StrandTrace.addCrossing, StrandTrace.top, hi, hi', if_false]
    congr 2
    rcases lt_or_gt_of_ne hi with h₁ | h₁
    · simp [List.getElem_append_left h₁]
    · obtain ⟨d, rfl⟩ : ∃ d, i = l.length + 2 + d := ⟨i - (l.length + 2), by omega⟩
      simp [List.getElem_append_right (show l.length ≤ l.length + 2 + d by omega),
        show l.length + 2 + d - l.length = d + 2 by omega]

/-- A minimum puts two ends of the new piece in the middle. -/
theorem lineEnds_addCup (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (p : StrandTrace s (l ++ ([] ++ r))) :
    (lineEnds (p.addCup l r a) : List (Fin (p.numPieces + 1) × Bool)) =
      ((lineEnds p).take l.length).map (Prod.map Fin.castSucc id) ++
        (Fin.last _, a.2) :: (Fin.last _, !a.2) ::
          ((lineEnds p).drop l.length).map (Prod.map Fin.castSucc id) := by
  have hlen : (lineEnds p).length = l.length + r.length := by simp [length_lineEnds]
  refine List.ext_getElem (α := Fin (p.numPieces + 1) × Bool) ((length_lineEnds _).trans (by
    simp only [List.length_append, List.length_map, List.length_cons, List.length_take,
      List.length_drop, List.length_nil, hlen]
    omega)) fun n h₁ h₂ => ?_
  refine (getElem_lineEnds _ _ _).trans ?_
  simp only [StrandTrace.addCup, StrandTrace.top]
  rcases lt_or_ge n l.length with hn | hn
  · have hlt : n < (((lineEnds p).take l.length).map
        (Prod.map Fin.castSucc (_root_.id (α := Bool)))).length := by
      simp only [List.length_map, List.length_take, hlen]
      omega
    rw [List.getElem_append_left hlt, dif_pos (Or.inl hn)]
    simp [getElem_lineEnds, beside, hn, List.getElem_append_left hn]
  · have hle : (((lineEnds p).take l.length).map
        (Prod.map Fin.castSucc (_root_.id (α := Bool)))).length ≤ n := by
      simp only [List.length_map, List.length_take, hlen]
      omega
    rw [List.getElem_append_right hle]
    obtain ⟨d, rfl⟩ : ∃ d, n = l.length + d := ⟨n - l.length, by omega⟩
    rcases d with _ | _ | d
    · rw [dif_neg (by omega)]
      simp [hlen, List.getElem_append_right, StrandTrace.numPieces]
    · rw [dif_neg (by omega)]
      simp [hlen, List.getElem_append_right, TangleEnd.flip, StrandTrace.numPieces]
    · rw [dif_pos (Or.inr (by omega))]
      simp [hlen, getElem_lineEnds, beside, List.getElem_drop, List.getElem_append_right,
        show ¬ l.length + (d + 2) < l.length by omega,
        show l.length + (d + 2) - 2 = l.length + d by omega]

/-- The ends beside the middle, in their order. -/
theorem ofFn_beside_eq (l r : List (TangleEnd κ)) (a : TangleEnd κ)
    (p : StrandTrace s (l ++ ([a, a.flip] ++ r))) :
    (List.ofFn fun j : Fin (l ++ ([] ++ r)).length =>
      (p.top (beside l [] [a, a.flip] r j (by have := j.2; simp; omega)),
        ((l ++ ([] ++ r)).get j).2)) =
      (lineEnds p).take l.length ++ (lineEnds p).drop (l.length + 2) := by
  have hlen : (lineEnds p).length = l.length + (r.length + 2) := by simp [length_lineEnds]
  refine List.ext_getElem (by simp [hlen]; omega) fun n h₁ h₂ => ?_
  simp only [List.getElem_ofFn]
  rcases lt_or_ge n l.length with hn | hn
  · rw [List.getElem_append_left (by simp [hlen]; omega)]
    simp [getElem_lineEnds, beside, hn, List.getElem_append_left hn]
  · obtain ⟨d, rfl⟩ : ∃ d, n = l.length + d := ⟨n - l.length, by omega⟩
    rw [List.getElem_append_right (by simp [hlen])]
    simp [hlen, getElem_lineEnds, beside, List.getElem_drop, List.getElem_append_right,
      show l.length + d + 2 = l.length + 2 + d by omega]
    rw [List.getElem_append_right (by omega)]
    simp [show l.length + 2 + d - l.length = d + 2 by omega]

/-- A maximum on one piece takes its two ends away; the bottom ends stay. -/
theorem lineEnds_addCap_eq (l r : List (TangleEnd κ)) (a : TangleEnd κ) {n : ℕ}
    (top : Fin (l ++ ([a, a.flip] ++ r)).length → Fin (n + 1)) (bot : Fin s.length → Fin (n + 1))
    (h : top (middle l [a, a.flip] r ⟨0, by simp⟩) = top (middle l [a, a.flip] r ⟨1, by simp⟩)) :
    ∃ e : (StrandTrace.addCap (s := s) l r a ⟨n + 1, top, bot⟩).numPieces = n + 1,
      (lineEnds (StrandTrace.addCap (s := s) l r a ⟨n + 1, top, bot⟩) ++
          lineBottom (StrandTrace.addCap (s := s) l r a ⟨n + 1, top, bot⟩)).map
          (Prod.map (Fin.cast e) id) =
        (lineEnds (s := s) ⟨n + 1, top, bot⟩).take l.length ++
          ((lineEnds (s := s) ⟨n + 1, top, bot⟩).drop (l.length + 2) ++
            lineBottom (s := s) (t := l ++ ([a, a.flip] ++ r)) ⟨n + 1, top, bot⟩) := by
  rw [StrandTrace.addCap, dif_pos h]
  refine ⟨rfl, ?_⟩
  refine Eq.trans ?_ (List.append_assoc _ _ _)
  rw [← ofFn_beside_eq]
  simp [lineEnds, lineBottom, StrandTrace.top, StrandTrace.bottom, StrandTrace.numPieces]

/-- A maximum on two pieces takes the two ends away and identifies the pieces. -/
theorem lineEnds_addCap_ne (l r : List (TangleEnd κ)) (a : TangleEnd κ) {n : ℕ}
    (top : Fin (l ++ ([a, a.flip] ++ r)).length → Fin (n + 1)) (bot : Fin s.length → Fin (n + 1))
    (h : top (middle l [a, a.flip] r ⟨0, by simp⟩) ≠ top (middle l [a, a.flip] r ⟨1, by simp⟩)) :
    ∃ e : (StrandTrace.addCap (s := s) l r a ⟨n + 1, top, bot⟩).numPieces = n,
      (lineEnds (StrandTrace.addCap (s := s) l r a ⟨n + 1, top, bot⟩) ++
          lineBottom (StrandTrace.addCap (s := s) l r a ⟨n + 1, top, bot⟩)).map
          (Prod.map (Fin.cast e) id) =
        ((lineEnds (s := s) ⟨n + 1, top, bot⟩).take l.length ++
          ((lineEnds (s := s) ⟨n + 1, top, bot⟩).drop (l.length + 2) ++
            lineBottom (s := s) (t := l ++ ([a, a.flip] ++ r)) ⟨n + 1, top, bot⟩)).map
            (Prod.map (absorb _ _ h) id) := by
  rw [StrandTrace.addCap, dif_neg h]
  refine ⟨rfl, ?_⟩
  refine Eq.trans ?_ (congrArg (List.map _) (List.append_assoc _ _ _))
  rw [← ofFn_beside_eq]
  simp [lineEnds, lineBottom, StrandTrace.top, StrandTrace.bottom, StrandTrace.numPieces,
    List.map_ofFn, Function.comp_def]

end Lines

/-- The product over the pieces of the values of the products of their letters. -/
def piecesValue (μ : H →ₗ[k] k) (n : ℕ) : (⨂[k] _ : Fin n, TensorAlgebra k H) →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun _ =>
    μ ∘ₗ letterProduct.toLinearMap)

/-- The product of the bead of a leg is the leg with the antipode on upward strands. -/
theorem letterProduct_legBead (up : Bool) (z : H) :
    letterProduct (legBead k up z) = leg (k := k) up z := by
  cases up <;> simp [legBead, letterProduct]

/-- Models carried along a renumbering of the pieces by an equality. -/
theorem Models.cast {μ : H →ₗ[k] k} {m n : ℕ} (e : m = n) {name : Fin n × Bool → ℕ}
    {top : List (Fin m × Bool)} {T : List (Fin n × Bool)}
    (hT : top.map (Prod.map (Fin.cast e) id) = T) {f : Fin n → TensorAlgebra k H} {L : NamedLine}
    {st : BeadState k H} (h : Models μ name T f L st) :
    Models μ (name ∘ Prod.map (Fin.cast e) id) top (f ∘ Fin.cast e) L st := by
  subst e hT
  simpa using h

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) {μ : H →ₗ[k] k}

/-- A model after a crossing, the bottom ends lying beside the line. -/
theorem models_addCrossing {κ : Type u} {s : List (TangleEnd κ)} (l r : List (TangleEnd κ))
    (a b : TangleEnd κ) (o : Bool) (p : StrandTrace s (l ++ ([a, b] ++ r)))
    {f : Fin p.numPieces → TensorAlgebra k H} {name : Fin p.numPieces × Bool → ℕ} {L : NamedLine}
    {st : BeadState k H} (hm : Models μ name (lineEnds p ++ lineBottom p) f L st) :
    ∃ x y B, L.drop l.length = x :: y :: B ∧ ∀ e : H × H,
      Models μ name (List.append (α := Fin p.numPieces × Bool)
          (lineEnds (p.addCrossing l r a b)) (lineBottom (p.addCrossing l r a b)))
        (crossingWords l r a b o e.1 e.2 p f) (L.take l.length ++ y :: x :: B)
        (crossState o x y e st) := by
  have hd := lineEnds_eq_cons_cons l r a b p
  set i := p.top (middle l [a, b] r ⟨0, by simp⟩) with hidef
  set j := p.top (middle l [a, b] r ⟨1, by simp⟩) with hjdef
  set A := (lineEnds p).take l.length with hA
  set B := (lineEnds p).drop (l.length + 2) ++ lineBottom p with hB
  have hlen : A.length = l.length := by simp [hA, length_lineEnds]
  replace hm : Models μ name (A ++ (i, a.2) :: (j, _) :: B) f L st :=
    Eq.subst (motive := fun T => Models μ name T f L st)
      ((congrArg (· ++ lineBottom _) hd).trans (List.append_assoc _ _ _)) hm
  have hL := hm.line
  rw [List.map_append, List.map_cons, List.map_cons] at hL
  refine ⟨(name (i, a.2), a.2), (name (j, b.2), b.2), B.map fun x => (name x, x.2),
    by rw [hL, List.drop_left' (by simpa using hlen)], fun e => ?_⟩
  rw [show List.append (α := Fin p.numPieces × Bool) (lineEnds (p.addCrossing l r a b))
      (lineBottom (p.addCrossing l r a b)) = A ++ (j, b.2) :: (i, a.2) :: B from
    (congrArg (fun T => List.append T (lineBottom p)) (lineEnds_addCrossing l r a b p)).trans
      (List.append_assoc _ _ _), hL, List.take_left' (by simpa using hlen)]
  have hi : (i, a.2) ∈ A ++ (i, a.2) :: (j, b.2) :: B := by simp
  have hj : (j, b.2) ∈ A ++ (i, a.2) :: (j, b.2) :: B := by simp
  have hswap := List.Perm.append_left A (List.Perm.swap (j, b.2) (i, a.2) B)
  have hmap : (A.map (fun x => (name x, x.2)) ++ (name (j, b.2), b.2) :: (name (i, a.2), a.2) ::
      B.map fun x => (name x, x.2)) =
      (A ++ (j, b.2) :: (i, a.2) :: B).map fun x => (name x, x.2) := by simp
  rw [hmap]
  cases o
  · have := ((hm.bead hj (legBead k b.2 e.2)).bead hi (legBead k a.2 e.1)).of_perm hswap
    rw [letterProduct_legBead, letterProduct_legBead] at this
    exact this
  · have := ((hm.bead hi (legBead k a.2 e.2)).bead hj (legBead k b.2 e.1)).of_perm hswap
    rw [letterProduct_legBead, letterProduct_legBead] at this
    exact this

/-- A model after a minimum, the bottom ends lying beside the line. -/
theorem models_addCup {κ : Type u} {s : List (TangleEnd κ)} (l r : List (TangleEnd κ))
    (a : TangleEnd κ) (p : StrandTrace s (l ++ ([] ++ r)))
    {f : Fin p.numPieces → TensorAlgebra k H} {name : Fin p.numPieces × Bool → ℕ} {L : NamedLine}
    {st : BeadState k H} (hm : Models μ name (lineEnds p ++ lineBottom p) f L st) :
    Models μ (Models.cupName name a.2 (freshName L) (freshName L + 1))
      (List.append (α := Fin (p.numPieces + 1) × Bool) (lineEnds (p.addCup l r a))
        (lineBottom (p.addCup l r a)))
      (Fin.snoc f (cupBead hv a) : Fin (p.numPieces + 1) → TensorAlgebra k H)
      (L.take l.length ++ (freshName L, a.2) :: (freshName L + 1, !a.2) :: L.drop l.length)
      (cupState hv a.2 (freshName L) (freshName L + 1) st) := by
  have hd := (List.take_append_drop l.length (lineEnds p)).symm
  set A := (lineEnds p).take l.length with hA
  set B := (lineEnds p).drop l.length ++ lineBottom p with hB
  have hlen : A.length = l.length := by simp [hA, length_lineEnds]
  replace hm : Models μ name (A ++ B) f L st :=
    Eq.subst (motive := fun T => Models μ name T f L st)
      ((congrArg (· ++ lineBottom _) hd).trans (List.append_assoc _ _ _)) hm
  have hm' := hm.cup a.2 (freshName_notMem L).1 (freshName_notMem L).2 (Nat.lt_succ_self _).ne
    hv (cupBead hv a) (by
      simp only [cupBead, cupValue]
      split_ifs <;> simp [letterProduct])
  have hL := hm.line
  rw [List.map_append] at hL
  have htake : L.take l.length = A.map fun x => (name x, x.2) := by
    rw [hL, List.take_left' (by simpa using hlen)]
  have hdrop : L.drop l.length = B.map fun x => (name x, x.2) := by
    rw [hL, List.drop_left' (by simpa using hlen)]
  rw [show List.append (α := Fin (p.numPieces + 1) × Bool) (lineEnds (p.addCup l r a))
      (lineBottom (p.addCup l r a)) = A.map (Prod.map Fin.castSucc _root_.id) ++
        (Fin.last _, a.2) :: (Fin.last _, !a.2) :: B.map (Prod.map Fin.castSucc _root_.id) from
    (congrArg₂ List.append (lineEnds_addCup l r a p) (lineBottom_addCup l r a p)).trans
      ((List.append_assoc _ _ _).trans (by simp [A, B]; rfl)), htake, hdrop]
  exact hm'

/-- A model after a maximum, the bottom ends lying beside the line. -/
theorem models_addCap {κ : Type u} {s : List (TangleEnd κ)} (l r : List (TangleEnd κ))
    (a : TangleEnd κ) (hμ : ∀ x y : H, μ (x * y) = μ (y * x)) :
    ∀ (p : StrandTrace s (l ++ ([a, a.flip] ++ r))) {f : Fin p.numPieces → TensorAlgebra k H}
      {name : Fin p.numPieces × Bool → ℕ} {L : NamedLine} {st : BeadState k H},
      Models μ name (lineEnds p ++ lineBottom p) f L st →
      ∃ x y B name', L.drop l.length = x :: y :: B ∧ y.2 = !x.2 ∧
        Models μ name' (lineEnds (p.addCap l r a) ++ lineBottom (p.addCap l r a))
          (capWords l r a (capBead hv a) p f)
          (L.take l.length ++ B) (capState hv μ x y st) := by
  rintro ⟨_ | n, top, bot⟩ f name L st hm
  · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  have hd := lineEnds_eq_cons_cons l r a a.flip
    (⟨n + 1, top, bot⟩ : StrandTrace s (l ++ ([a, a.flip] ++ r)))
  simp only [StrandTrace.top] at hd
  set A := (lineEnds (⟨n + 1, top, bot⟩ : StrandTrace s (l ++ ([a, a.flip] ++ r)))).take l.length
    with hA
  set B := (lineEnds (⟨n + 1, top, bot⟩ :
    StrandTrace s (l ++ ([a, a.flip] ++ r)))).drop (l.length + 2) ++
      lineBottom (⟨n + 1, top, bot⟩ : StrandTrace s (l ++ ([a, a.flip] ++ r))) with hB
  set i := top (middle l [a, a.flip] r ⟨0, by simp⟩) with hidef
  set j := top (middle l [a, a.flip] r ⟨1, by simp⟩) with hjdef
  have hlen : A.length = l.length := by simp [hA, length_lineEnds]
  replace hm : Models μ name (A ++ (i, a.2) :: (j, _) :: B) f L st :=
    Eq.subst (motive := fun T => Models μ name T f L st)
      ((congrArg (· ++ lineBottom _) hd).trans (List.append_assoc _ _ _)) hm
  have hc : letterProduct (capBead hv a) = capValue hv a.2 := by
    simp only [capBead, capValue]
    split_ifs <;> simp [letterProduct]
  have hL := hm.line
  rw [List.map_append, List.map_cons, List.map_cons] at hL
  have htake : L.take l.length = A.map fun x => (name x, x.2) := by
    rw [hL, List.take_left' (by simpa using hlen)]
  refine ⟨(name (i, a.2), a.2), (name (j, !a.2), !a.2), B.map fun x => (name x, x.2), ?_⟩
  rw [htake, ← List.map_append]
  by_cases hij : i = j
  · obtain ⟨e, he⟩ := lineEnds_addCap_eq l r a top bot hij
    have hm₀ : Models μ name (A ++ (i, a.2) :: (i, !a.2) :: B) f L st := by
      rw [← hij] at hm
      exact hm
    have hm' := (hm₀.close hv hμ (capBead hv a) hc).cast e he
    refine ⟨name ∘ Prod.map (Fin.cast e) _root_.id,
      by rw [hL, List.drop_left' (by simpa using hlen)]; rfl, rfl, ?_⟩
    rw [capWords, dif_pos hij]
    have hn : name (j, !a.2) = name (i, !a.2) := congrArg (fun x => name (x, !a.2)) hij.symm
    rw [hn]
    exact hm'
  · obtain ⟨e, he⟩ := lineEnds_addCap_ne l r a top bot hij
    have hm' := (Models.join hij (a := a.2) hm hv (capBead hv a) hc).cast e he
    refine ⟨Models.joinName name i j hij a.2 ∘ Prod.map (Fin.cast e) _root_.id,
      by rw [hL, List.drop_left' (by simpa using hlen)]; rfl, rfl, ?_⟩
    rw [capWords, dif_neg hij]
    exact hm'

/-- A model of a diagram with the pairs `P` of its bottom points beside the line is carried up to
the words: if at the top the joins turn words into `Φ`, so do they below. -/
theorem value_closePairs_eq (hμ : ∀ x y : H, μ (x * y) = μ (y * x)) (c : ℕ → H) {κ : Type u}
    {s : List (TangleEnd κ)} (P : List (ℕ × ℕ)) : ∀ (w : List (Slice κ (NoCoupon κ)))
    {t : List (TangleEnd κ)} (h : IsPath t w []) (p : StrandTrace s t)
    (f : Fin p.numPieces → TensorAlgebra k H)
    (Φ : Words k H (StrandTrace.addWord w h p) →ₗ[k] k),
    (∀ (g : Fin (StrandTrace.addWord w h p).numPieces → TensorAlgebra k H) name' st',
      Models μ name' (lineBottom (StrandTrace.addWord w h p)) g (pairsLine P) st' →
        (BeadState.closePairs μ c P st').scalar = Φ (PiTensorProduct.tprod k g)) →
    ∀ {name : Fin p.numPieces × Bool → ℕ} {L : NamedLine} {st : BeadState k H},
      L.length = t.length → Models μ name (lineEnds p ++ lineBottom p) f (L ++ pairsLine P) st →
      value hv μ w L (st.closePairs μ c P) =
        Φ (wordSum hv (crossingLegs hv) (fun _ e => e.1) (fun _ e => e.2) w h p f) := by
  intro w
  induction w with
  | nil =>
    intro t h p f Φ hend name L st hL hm
    cases h
    obtain rfl := List.length_eq_zero_iff.1 hL
    simp only [lineEnds, List.length_nil, List.ofFn_zero, List.nil_append] at hm
    exact hend f name st hm
  | cons z w ih =>
    obtain ⟨l, g, r⟩ := z
    intro t h p f Φ hend name L st hL hm
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    have hlen : l.length ≤ L.length := by simp [hL, Slice.src]
    have hwf := hm.isWellFormed
    rw [← List.take_append_drop l.length L] at hwf ⊢
    set A := L.take l.length with hA
    have hAl : A.length = l.length := by simp [hA, hlen]
    cases g with
    | coupon box => exact nomatch box
    | crossing a b o =>
      simp only [Slice.src, Generator.src, List.length_append, List.length_cons,
        List.length_nil] at hL
      rcases e : L.drop l.length with _ | ⟨x, _ | ⟨y, B⟩⟩
      · have := congrArg List.length e; simp at this; omega
      · have := congrArg List.length e; simp at this; omega
      rw [e] at hwf
      obtain ⟨x', y', B', hdrop, hm'⟩ := models_addCrossing l r a b o p hm
      rw [List.drop_append_of_le_length hlen, e, List.cons_append, List.cons_append,
        List.cons.injEq, List.cons.injEq] at hdrop
      obtain ⟨rfl, rfl, rfl⟩ := hdrop
      rw [value_crossing hv μ a b o w hAl]
      simp only [wordSum, labelSum]
      refine Eq.trans ?_ (map_sum _ _ _).symm
      refine Finset.sum_congr rfl fun d _ => ?_
      have hp : (A ++ x :: y :: B ++ pairsLine P).Perm (A ++ y :: x :: B ++ pairsLine P) :=
        ((List.Perm.swap y x B).append_left A).append_right _
      have hq : (A ++ x :: y :: B).Perm (A ++ y :: x :: B) := (List.Perm.swap y x B).append_left A
      refine (value_eq_of_agreesOn hv μ w ?_
        ((agreesOn_closePairs_crossState hwf o (by simp) (by simp) d).of_perm hq)).symm.trans ?_
      · exact ((hwf.closePairs).crossState o x y d).of_perm hq
      · have hm'' := hm' d
        rw [List.take_append_of_le_length hlen, ← hA] at hm''
        refine ih h₂ (StrandTrace.addCrossing l r a b p) _ Φ hend
          (L := A ++ y :: x :: B) ?_ (by rw [List.append_assoc]; exact hm'')
        have := congrArg List.length e
        simp at this
        simp [Slice.tgt, Generator.tgt, hAl]
        omega
    | cup a =>
      simp only [Slice.src, Generator.src, List.length_append, List.length_nil] at hL
      set B := L.drop l.length with hB
      obtain ⟨n₁, n₂⟩ := freshName_notMem (L ++ pairsLine P)
      have hm' := models_addCup hv l r a p hm
      rw [List.take_append_of_le_length hlen, List.drop_append_of_le_length hlen, ← hA, ← hB]
        at hm'
      set q := freshName (L ++ pairsLine P)
      rw [show L ++ pairsLine P = A ++ B ++ pairsLine P by simp [A, B]] at n₁ n₂
      have hsub : ∀ z, z ∈ (A ++ B).map Prod.fst → z ∈ (A ++ B ++ pairsLine P).map Prod.fst :=
        fun z hz => by simp only [List.map_append, List.mem_append] at hz ⊢; exact Or.inl hz
      rw [value_cup hv μ a w hAl hwf.closePairs (fun hz => n₁ (hsub _ hz))
        (fun hz => n₂ (hsub _ hz)) (Nat.lt_succ_self q).ne]
      simp only [wordSum, labelSum]
      refine (value_eq_of_agreesOn hv μ w ?_
        (agreesOn_closePairs_cupState hv hwf n₁ n₂ (Nat.lt_succ_self q).ne a.2)).symm.trans ?_
      · exact hwf.closePairs.cupState hv (fun hz => n₁ (hsub _ hz)) (fun hz => n₂ (hsub _ hz))
          (Nat.lt_succ_self q).ne a.2
      · refine ih h₂ _ _ Φ hend (L := A ++ (q, a.2) :: (q + 1, !a.2) :: B) ?_
          (by rw [List.append_assoc]; exact hm')
        simp [Slice.tgt, Generator.tgt, hAl, B, hL]
    | cap a =>
      simp only [Slice.src, Generator.src, List.length_append, List.length_cons,
        List.length_nil] at hL
      rcases e : L.drop l.length with _ | ⟨x, _ | ⟨y, B⟩⟩
      · have := congrArg List.length e; simp at this; omega
      · have := congrArg List.length e; simp at this; omega
      rw [e] at hwf
      obtain ⟨x', y', B', name', hdrop, hxy, hm'⟩ := models_addCap hv l r a hμ p hm
      rw [List.drop_append_of_le_length hlen, e, List.cons_append, List.cons_append,
        List.cons.injEq, List.cons.injEq] at hdrop
      obtain ⟨rfl, rfl, rfl⟩ := hdrop
      rw [value_cap hv μ a w hAl hxy]
      simp only [wordSum, labelSum]
      refine (value_eq_of_agreesOn hv μ w ?_
        (agreesOn_closePairs_capState hv hμ hwf hxy)).symm.trans ?_
      · exact hwf.closePairs.capState hv hxy
      · rw [List.take_append_of_le_length hlen, ← hA] at hm'
        refine ih h₂ _ _ Φ hend (L := A ++ B) ?_ (by rw [List.append_assoc]; exact hm')
        have := congrArg List.length e
        simp at this
        simp [Slice.tgt, Generator.tgt, hAl]
        omega

/-- An ad-invariant functional multiplied by the inverse of the balanced element is cyclic. -/
theorem circleFunctional_cyclic {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ) (x y : H) :
    (χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv))) (x * y) =
      (χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv))) (y * x) := by
  have := congrArg hχ.onCoinvariants
    (universalQuantumTrace_cyclic (isPivotalElement_balancedElement hv) x y)
  simpa [hχ.onCoinvariants_apply] using this

/-- The value of a closed diagram computed on states is the evaluation of the diagram by the
functional. -/
theorem value_eq_adInvariantEvaluation {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ) {κ : Type u}
    (d : SlicedTangle κ (NoCoupon κ) [] []) :
    value hv (χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv))) d.slices []
        ⟨id, fun _ => 1, 1⟩ =
      adInvariantEvaluation hv χ hχ d := by
  set μ := χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv))
  have hμ : ∀ x y : H, μ (x * y) = μ (y * x) := circleFunctional_cyclic hv hχ
  have hm : Models μ (fun _ => 0) (lineEnds (StrandTrace.initial ([] : List (TangleEnd κ))) ++
      lineBottom (StrandTrace.initial ([] : List (TangleEnd κ))))
      (fun _ => 1) ([] ++ pairsLine []) (⟨id, fun _ => 1, 1⟩ : BeadState k H) := by
    refine ⟨by simp [lineEnds, lineBottom], by simp [lineEnds, lineBottom],
      by simp [lineEnds, lineBottom], by simp [lineEnds, lineBottom],
      by simp [lineEnds, lineBottom], by simp [lineEnds, lineBottom], ?_⟩
    exact (Finset.prod_eq_one fun i _ => i.elim0).symm
  refine (value_closePairs_eq hv hμ 1 [] d.slices d.isPath _ _ (piecesValue μ _)
    (fun g _ _ hg => ?_) rfl hm).trans ?_
  · simp [BeadState.closePairs, hg.scalar, piecesValue, lineBottom]
  rw [← addWord_tprod hv (crossingLegs hv) (fun _ e => e.1) (fun _ e => e.2)
    (crossingElement_eq_sum hv)]
  change piecesValue μ d.numComponents (wordTensor hv d) = _
  simp only [adInvariantEvaluation, componentTensor]
  refine Eq.trans ?_ (LinearMap.comp_apply _ _ _)
  refine LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)) _
  simp [piecesValue, readFrom_zero, μ, letterProduct, hχ.onCoinvariants_apply]

end Canon.BeadCalculus
