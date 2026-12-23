/-
The bounded search that decides conjugacy of tuples of outer classes with marked classes.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Values

/-!
# The search

A state is a tuple of endomorphisms, each by the words of its images, and a list of words for
conjugacy classes.  An edge from one state to another is a pair of mutually inverse substitutions
of short words which carries the one to the other up to conjugation by short elements.  The search
answers whether the target is one edge away from the part of the short states reachable from the
start.

## Main results

* `NormalSurfaces.Conjugacy.computable_searchConjugate`: the search is computable.
-/

open FreeGroup (invRev)

namespace NormalSurfaces.Conjugacy

/-- A tuple of endomorphisms by their image words, and words for conjugacy classes. -/
abbrev ClassState : Type := List (List GenWord) × List GenWord

/-- The generator with the given number as a word. -/
def genLetter (k : ℕ) : GenWord := [(k, true)]

/-- The words have the same value. -/
def sameVal (A : ℕ → GenWord → Bool) (G : ℕ) (u v : GenWord) : Bool :=
  A G ((u ++ invRev v).filter fun p => decide (p.1 < 2 * G))

/-- One element of length at most `B` conjugates the first list of words to the second. -/
def conjugateBy (A : ℕ → GenWord → Bool) (G B : ℕ) (us vs : List GenWord) : Bool :=
  decide (us.length = vs.length) && (wordsUpTo (alphabet G) B).any fun z =>
    (List.range us.length).all fun k =>
      sameVal A G (z ++ us.getD k [] ++ invRev z) (vs.getD k [])

/-- The images respect the relator. -/
def respects (A : ℕ → GenWord → Bool) (G : ℕ) (h : List GenWord) : Bool :=
  sameVal A G (substWord h (surfaceRelator G)) []

/-- The second list of images followed by the first gives back the generators. -/
def undoes (A : ℕ → GenWord → Bool) (G : ℕ) (h h' : List GenWord) : Bool :=
  (List.range (2 * G)).all fun k => sameVal A G (substWord h (h'.getD k [])) (genLetter k)

/-- The substitution `h` carries the endomorphism `F` to `F'` up to an inner one. -/
def carriesEnd (A : ℕ → GenWord → Bool) (G B : ℕ) (h F F' : List GenWord) : Bool :=
  respects A G F && respects A G F' && conjugateBy A G B
    ((List.range (2 * G)).map fun k => substWord h (F.getD k []))
    ((List.range (2 * G)).map fun k => substWord F' (h.getD k []))

/-- The substitution carries the one state to the other. -/
def carriesState (A : ℕ → GenWord → Bool) (G B : ℕ) (h : List GenWord) (s t : ClassState) :
    Bool :=
  decide (s.1.length = t.1.length) && decide (s.2.length = t.2.length) &&
    ((List.range s.1.length).all fun i => carriesEnd A G B h (s.1.getD i []) (t.1.getD i [])) &&
    (List.range s.2.length).all fun j =>
      conjugateBy A G B [substWord h (s.2.getD j [])] [t.2.getD j []]

/-- Mutually inverse images respecting the relator. -/
def isInversePair (A : ℕ → GenWord → Bool) (G : ℕ) (h h' : List GenWord) : Bool :=
  respects A G h && respects A G h' && undoes A G h h' && undoes A G h' h

/-- The tuples of `2 G` words of length at most `L`. -/
def imageLists (G L : ℕ) : List (List GenWord) :=
  listsOfLength (wordsUpTo (alphabet G) L) (2 * G)

/-- The substitutions of short words which are automorphisms, among the tuples of images. -/
def shortAuts (A : ℕ → GenWord → Bool) (G L : ℕ) : List (List GenWord) :=
  (imageLists G L).filter fun h => (imageLists G L).any fun h' => isInversePair A G h h'

/-- An edge of the graph of states. -/
def stateEdge (A : ℕ → GenWord → Bool) (G L B : ℕ) (s t : ClassState) : Bool :=
  (shortAuts A G L).any fun h => carriesState A G B h s t

/-- The start and the short states of the same shape. -/
def shortStates (G L : ℕ) (s : ClassState) : List ClassState :=
  s :: (listsOfLength (imageLists G L) s.1.length).flatMap fun F =>
    (listsOfLength (wordsUpTo (alphabet G) L) s.2.length).map fun C => (F, C)

/-- **The search.**  With the word problem `A`, short states of length `L` and conjugators of
length `B`: is the state `t` reached from `s`. -/
def searchConjugate (A : ℕ → GenWord → Bool) (G L B : ℕ) (s t : ClassState) : Bool :=
  (reached (shortStates G L s) (stateEdge A G L B) s).any fun u => stateEdge A G L B u t

section computable

variable {α : Type*} [Primcodable α]

/-- The alphabet is primitive recursive. -/
theorem primrec_alphabet : Primrec alphabet :=
  Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
    (Primrec.list_cons.comp (Primrec.snd.pair (Primrec.const true)) (Primrec.list_cons.comp
      (Primrec.snd.pair (Primrec.const false)) (Primrec.const []))).to₂

/-- The relator is primitive recursive. -/
theorem primrec_surfaceRelator : Primrec surfaceRelator := by
  have h2 : Primrec fun q : ℕ × ℕ => 2 * q.2 :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have h3 := Primrec.succ.comp h2
  exact Primrec.list_flatMap Primrec.list_range
    (Primrec.list_cons.comp (h2.pair (Primrec.const true)) (Primrec.list_cons.comp
      (h3.pair (Primrec.const true)) (Primrec.list_cons.comp (h2.pair (Primrec.const false))
        (Primrec.list_cons.comp (h3.pair (Primrec.const false)) (Primrec.const []))))).to₂

/-- Reading a member of a computed list is computable. -/
theorem computable_getD {β : Type*} [Primcodable β] (d : β) {l : α → List β} {k : α → ℕ}
    (hl : Computable l) (hk : Computable k) : Computable fun a => (l a).getD (k a) d :=
  ((Primrec.list_getD d).to_comp.comp hl hk).of_eq fun _ => rfl

/-- Substitution is computable. -/
theorem computable_substWord {h : α → List GenWord} {w : α → GenWord} (hh : Computable h)
    (hw : Computable w) : Computable fun a => substWord (h a) (w a) :=
  have hi : Computable fun q : α × (ℕ × Bool) => (h q.1).getD q.2.1 [] :=
    computable_getD [] (hh.comp Computable.fst) (Computable.fst.comp Computable.snd)
  computable_flatMap hw (Computable.cond (Computable.snd.comp Computable.snd) hi
    (primrec_invRev.to_comp.comp hi)).to₂

/-- The test of values is computable. -/
theorem computable_sameVal {A : ℕ → GenWord → Bool} (hA : Computable₂ A) {G : α → ℕ}
    {u v : α → GenWord} (hG : Computable G) (hu : Computable u) (hv : Computable v) :
    Computable fun a => sameVal A (G a) (u a) (v a) := by
  refine hA.comp hG (computable_filter
    (Computable.list_append.comp hu (primrec_invRev.to_comp.comp hv))
    (Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp Computable.snd)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) (hG.comp Computable.fst))).to₂)

/-- The test of conjugation is computable. -/
theorem computable_conjugateBy {A : ℕ → GenWord → Bool} (hA : Computable₂ A) {G B : α → ℕ}
    {us vs : α → List GenWord} (hG : Computable G) (hB : Computable B) (hu : Computable us)
    (hv : Computable vs) : Computable fun a => conjugateBy A (G a) (B a) (us a) (vs a) := by
  refine Primrec.and.to_comp.comp (Primrec.eq (α := ℕ).decide.to_comp.comp
    (Computable.list_length.comp hu) (Computable.list_length.comp hv)) ?_
  refine computable_any (computable_wordsUpTo (primrec_alphabet.to_comp.comp hG) hB) ?_
  refine (computable_all (α := α × GenWord) (p := fun q k =>
      sameVal A (G q.1) (q.2 ++ (us q.1).getD k [] ++ invRev q.2) ((vs q.1).getD k []))
    (Primrec.list_range.to_comp.comp
      (Computable.list_length.comp (hu.comp Computable.fst))) ?_).to₂
  have hz : Computable fun q : (α × GenWord) × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have hk : Computable fun q : (α × GenWord) × ℕ => q.2 := Computable.snd
  have ha : Computable fun q : (α × GenWord) × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  exact (computable_sameVal hA (hG.comp ha)
    (Computable.list_append.comp
      (Computable.list_append.comp hz (computable_getD [] (hu.comp ha) hk))
      (primrec_invRev.to_comp.comp hz))
    (computable_getD [] (hv.comp ha) hk)).to₂

/-- The test of the relator is computable. -/
theorem computable_respects {A : ℕ → GenWord → Bool} (hA : Computable₂ A) {G : α → ℕ}
    {h : α → List GenWord} (hG : Computable G) (hh : Computable h) :
    Computable fun a => respects A (G a) (h a) :=
  computable_sameVal hA hG (computable_substWord hh (primrec_surfaceRelator.to_comp.comp hG))
    (Computable.const [])

/-- The test of inverse substitutions is computable. -/
theorem computable_undoes {A : ℕ → GenWord → Bool} (hA : Computable₂ A) {G : α → ℕ}
    {h h' : α → List GenWord} (hG : Computable G) (hh : Computable h) (hh' : Computable h') :
    Computable fun a => undoes A (G a) (h a) (h' a) :=
  computable_all (Primrec.list_range.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hG))
    (computable_sameVal hA (hG.comp Computable.fst)
      (computable_substWord (hh.comp Computable.fst)
        (computable_getD [] (hh'.comp Computable.fst) Computable.snd))
      (Computable.list_cons.comp (Computable.snd.pair (Computable.const true))
        (Computable.const []))).to₂

/-- The test on one endomorphism is computable. -/
theorem computable_carriesEnd {A : ℕ → GenWord → Bool} (hA : Computable₂ A) {G B : α → ℕ}
    {h F F' : α → List GenWord} (hG : Computable G) (hB : Computable B) (hh : Computable h)
    (hF : Computable F) (hF' : Computable F') :
    Computable fun a => carriesEnd A (G a) (B a) (h a) (F a) (F' a) := by
  have hr : Computable fun a => List.range (2 * G a) :=
    Primrec.list_range.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hG)
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (computable_respects hA hG hF) (computable_respects hA hG hF'))
    (computable_conjugateBy hA hG hB
      (computable_map hr (computable_substWord (hh.comp Computable.fst)
        (computable_getD [] (hF.comp Computable.fst) Computable.snd)).to₂)
      (computable_map hr (computable_substWord (hF'.comp Computable.fst)
        (computable_getD [] (hh.comp Computable.fst) Computable.snd)).to₂))

/-- The test on states is computable. -/
theorem computable_carriesState {A : ℕ → GenWord → Bool} (hA : Computable₂ A) {G B : α → ℕ}
    {h : α → List GenWord} {s t : α → ClassState} (hG : Computable G) (hB : Computable B)
    (hh : Computable h) (hs : Computable s) (ht : Computable t) :
    Computable fun a => carriesState A (G a) (B a) (h a) (s a) (t a) := by
  have hs₁ := Computable.fst.comp hs
  have hs₂ := Computable.snd.comp hs
  have ht₁ := Computable.fst.comp ht
  have ht₂ := Computable.snd.comp ht
  refine Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hs₁)
      (Computable.list_length.comp ht₁))
    (Primrec.eq.decide.to_comp.comp (Computable.list_length.comp hs₂)
      (Computable.list_length.comp ht₂))) ?_) ?_
  · exact computable_all (Primrec.list_range.to_comp.comp (Computable.list_length.comp hs₁))
      (computable_carriesEnd hA (hG.comp Computable.fst) (hB.comp Computable.fst)
        (hh.comp Computable.fst) (computable_getD [] (hs₁.comp Computable.fst) Computable.snd)
        (computable_getD [] (ht₁.comp Computable.fst) Computable.snd)).to₂
  · exact computable_all (Primrec.list_range.to_comp.comp (Computable.list_length.comp hs₂))
      (computable_conjugateBy hA (hG.comp Computable.fst) (hB.comp Computable.fst)
        (Computable.list_cons.comp (computable_substWord (hh.comp Computable.fst)
          (computable_getD [] (hs₂.comp Computable.fst) Computable.snd)) (Computable.const []))
        (Computable.list_cons.comp (computable_getD [] (ht₂.comp Computable.fst) Computable.snd)
          (Computable.const []))).to₂

/-- The short tuples of images are computable. -/
theorem computable_imageLists {G L : α → ℕ} (hG : Computable G) (hL : Computable L) :
    Computable fun a => imageLists (G a) (L a) :=
  computable_listsOfLength (computable_wordsUpTo (primrec_alphabet.to_comp.comp hG) hL)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) hG)

/-- The short automorphisms are computable. -/
theorem computable_shortAuts {A : ℕ → GenWord → Bool} (hA : Computable₂ A) {G L : α → ℕ}
    (hG : Computable G) (hL : Computable L) :
    Computable fun a => shortAuts A (G a) (L a) := by
  have hi := computable_imageLists hG hL
  refine computable_filter hi (computable_any (p := fun (q : α × List GenWord) h' =>
    isInversePair A (G q.1) q.2 h') (hi.comp Computable.fst) ?_).to₂
  have hG' : Computable fun q : (α × List GenWord) × List GenWord => G q.1.1 :=
    hG.comp (Computable.fst.comp Computable.fst)
  have h1 : Computable fun q : (α × List GenWord) × List GenWord => q.1.2 :=
    Computable.snd.comp Computable.fst
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (computable_respects hA hG' h1) (computable_respects hA hG' Computable.snd))
    (computable_undoes hA hG' h1 Computable.snd))
    (computable_undoes hA hG' Computable.snd h1)).to₂

/-- The edges of the graph of states are computable. -/
theorem computable_stateEdge {A : ℕ → GenWord → Bool} (hA : Computable₂ A) {G L B : α → ℕ}
    {s t : α → ClassState} (hG : Computable G) (hL : Computable L) (hB : Computable B)
    (hs : Computable s) (ht : Computable t) :
    Computable fun a => stateEdge A (G a) (L a) (B a) (s a) (t a) :=
  computable_any (computable_shortAuts hA hG hL)
    (computable_carriesState hA (hG.comp Computable.fst) (hB.comp Computable.fst) Computable.snd
      (hs.comp Computable.fst) (ht.comp Computable.fst)).to₂

/-- **The search is computable.** -/
theorem computable_searchConjugate {A : ℕ → GenWord → Bool} (hA : Computable₂ A) {G L B : α → ℕ}
    {s t : α → ClassState} (hG : Computable G) (hL : Computable L) (hB : Computable B)
    (hs : Computable s) (ht : Computable t) :
    Computable fun a => searchConjugate A (G a) (L a) (B a) (s a) (t a) := by
  have hC : Computable fun q : α × List (List GenWord) =>
      (listsOfLength (wordsUpTo (alphabet (G q.1)) (L q.1)) (s q.1).2.length).map fun C =>
        ((q.2, C) : ClassState) :=
    computable_map (computable_listsOfLength (computable_wordsUpTo
        (primrec_alphabet.to_comp.comp (hG.comp Computable.fst)) (hL.comp Computable.fst))
        (Computable.list_length.comp (Computable.snd.comp (hs.comp Computable.fst))))
      ((Computable.snd.comp Computable.fst).pair Computable.snd).to₂
  have hV : Computable fun a => shortStates (G a) (L a) (s a) :=
    Computable.list_cons.comp hs (computable_flatMap (computable_listsOfLength
      (computable_imageLists hG hL) (Computable.list_length.comp (Computable.fst.comp hs)))
      hC.to₂)
  have he : Computable fun q : α × ClassState × ClassState =>
      stateEdge A (G q.1) (L q.1) (B q.1) q.2.1 q.2.2 :=
    computable_stateEdge hA (hG.comp Computable.fst) (hL.comp Computable.fst)
      (hB.comp Computable.fst) (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  exact computable_any (computable_reached hV hs he)
    (computable_stateEdge hA (hG.comp Computable.fst) (hL.comp Computable.fst)
      (hB.comp Computable.fst) Computable.snd (ht.comp Computable.fst)).to₂

end computable

end NormalSurfaces.Conjugacy
