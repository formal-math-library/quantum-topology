/-
The program that reads an encoded homeomorphism of a listed surface as words on its double.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.EdgeWalk
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Search

/-!
# The words of the double

A step is an edge of the complex on one of the two sides; a step between rim labels along the rim
counts on both.  The group of the steps has the relations of the faces on each side and of the
rim, which identifies it with the edge group of the double.  A certificate gives `2 G` closed
walks with walks from the base to all vertices and a word for each step; checking it shows that
the closed walks are a marking of the double of genus `G`.  The encoded homeomorphism sends
steps to walks and so is read as words, and so are the cycles of the rim.

* `stepRelators`, `checksMarking`, `checksCycles`: the group and the tests of a certificate.
* `doubleState`: the state that the search of conjugacy starts from.
* `computable_checksDouble`, `computable_doubleState`: the program is computable.

This file contains lemmas and auxiliary definitions only.
-/

open FreeGroup (invRev)

namespace NormalSurfaces.Conjugacy

/-- An edge from one label to another on a side. -/
abbrev EdgeStep : Type := Bool × ℕ × ℕ

/-- Labelled vertices of the double: a side and a label. -/
abbrev SideLabel : Type := Bool × ℕ

/-- Whether the label is listed. -/
def hasLabel (l : List ℕ) (a : ℕ) : Bool := l.any fun x => decide (x = a)

/-- The labels up to the bound of a listed simplex, increasingly. -/
def faceLabels (c : ℕ × List (List ℕ)) (m : List ℕ) : List ℕ :=
  (List.range (c.1 + 1)).filter (hasLabel m)

/-- Whether some simplex has both labels. -/
def inCommonFace (c : ℕ × List (List ℕ)) (a b : ℕ) : Bool :=
  c.2.any fun m => hasLabel (faceLabels c m) a && hasLabel (faceLabels c m) b

/-- Whether the simplex is a triangle with both labels. -/
def isTriangleAt (c : ℕ × List (List ℕ)) (a b : ℕ) (m : List ℕ) : Bool :=
  decide ((faceLabels c m).length = 3) && hasLabel (faceLabels c m) a &&
    hasLabel (faceLabels c m) b

/-- Whether the two labels span an edge in one triangle only. -/
def isRimPair (c : ℕ × List (List ℕ)) (a b : ℕ) : Bool :=
  !decide (a = b) && c.2.any (isTriangleAt c a b) && c.2.all fun m => c.2.all fun m' =>
    !(isTriangleAt c a b m && isTriangleAt c a b m') || decide (faceLabels c m = faceLabels c m')

/-- All pairs of labels that span a rim edge. -/
def rimPairs (c : ℕ × List (List ℕ)) : List (ℕ × ℕ) :=
  ((List.range (c.1 + 1)).flatMap fun a => (List.range (c.1 + 1)).map fun b => (a, b)).filter
    fun p => isRimPair c p.1 p.2

/-- Whether the segment of the two labels is shared by the sides: it lies in a rim edge, and
everything is shared when there is none. -/
def isShared (c : ℕ × List (List ℕ)) (a b : ℕ) : Bool :=
  decide ((rimPairs c).length = 0) || (rimPairs c).any fun p =>
    (decide (a = p.1) || decide (a = p.2)) && (decide (b = p.1) || decide (b = p.2))

/-- The side that a label counts on. -/
def labelVertex (c : ℕ × List (List ℕ)) (k : Bool) (a : ℕ) : SideLabel :=
  (k && !isShared c a a, a)

/-- The letter of a step. -/
def stepCode (g : EdgeStep) : ℕ := Nat.pair (bif g.1 then 1 else 0) (Nat.pair g.2.1 g.2.2)

/-- The word of a list of steps. -/
def stepsWord (l : List EdgeStep) : GenWord := l.map fun g => (stepCode g, true)

/-- All steps of the complex. -/
def allSteps (c : ℕ × List (List ℕ)) : List EdgeStep :=
  [false, true].flatMap fun k => (List.range (c.1 + 1)).flatMap fun a =>
    ((List.range (c.1 + 1)).filter (inCommonFace c a)).map fun b => (k, a, b)

/-- The relations of three labels of a simplex on one side. -/
def faceRelators (c : ℕ × List (List ℕ)) (k : Bool) (m : List ℕ) : List GenWord :=
  (faceLabels c m).flatMap fun a => (faceLabels c m).flatMap fun b => (faceLabels c m).map fun d =>
    [(stepCode (k, a, b), true), (stepCode (k, b, d), true), (stepCode (k, a, d), false)]

/-- The relations between the sides. -/
def sharedRelators (c : ℕ × List (List ℕ)) : List GenWord :=
  (List.range (c.1 + 1)).flatMap fun a =>
    ((List.range (c.1 + 1)).filter fun b => inCommonFace c a b && isShared c a b).map fun b =>
      [(stepCode (true, a, b), true), (stepCode (false, a, b), false)]

/-- The relations of the group of steps of the double. -/
def stepRelators (c : ℕ × List (List ℕ)) : List GenWord :=
  (c.2.flatMap fun m => faceRelators c false m ++ faceRelators c true m) ++ sharedRelators c

/-- One step of following a walk. -/
def stepFrom (c : ℕ × List (List ℕ)) (o : Option SideLabel) (g : EdgeStep) : Option SideLabel :=
  o.bind fun u => bif inCommonFace c g.2.1 g.2.2 && decide (labelVertex c g.1 g.2.1 = u) then
    some (labelVertex c g.1 g.2.2) else none

/-- Where a walk from `u` ends, if it is one. -/
def walkEnd (c : ℕ × List (List ℕ)) (u : SideLabel) (l : List EdgeStep) : Option SideLabel :=
  l.foldl (stepFrom c) (some u)

/-- The first label of the first simplex that has one. -/
def baseLabel (c : ℕ × List (List ℕ)) : ℕ :=
  (c.2.flatMap (faceLabels c)).getD 0 0

/-- The base vertex. -/
def baseVertex (c : ℕ × List (List ℕ)) : SideLabel := labelVertex c false (baseLabel c)

/-- A certificate: the genus, the closed walks, the walks from the base to the vertices, the
words of the steps, the cycles of the rim and the proofs of triviality. -/
abbrev DoubleCert : Type :=
  (ℕ × List (List EdgeStep) × List (List EdgeStep)) ×
    List GenWord × List (List ℕ) × List (List (GenWord × ℕ × Bool))

/-- The walk of the certificate from the base to a vertex. -/
def treeWalk (z : DoubleCert) (u : SideLabel) : List EdgeStep :=
  z.1.2.2.getD (2 * u.2 + bif u.1 then 1 else 0) []

/-- The place of a step in the tables of a certificate. -/
def stepIndex (c : ℕ × List (List ℕ)) (g : EdgeStep) : ℕ :=
  (2 * g.2.1 + bif g.1 then 1 else 0) * (c.1 + 1) + g.2.2

/-- The word of the certificate for a step. -/
def stepImage (c : ℕ × List (List ℕ)) (z : DoubleCert) (g : EdgeStep) : GenWord :=
  z.2.1.getD (stepIndex c g) []

/-- The words of the certificate put in for the steps of a list. -/
def stepsImage (c : ℕ × List (List ℕ)) (z : DoubleCert) (l : List EdgeStep) : GenWord :=
  l.flatMap (stepImage c z)

/-- The closed walks of the certificate as words. -/
def markingWords (z : DoubleCert) : List GenWord := z.1.2.1.map stepsWord

/-- The vertices of the certificate's walks are reached. -/
def checksWalks (c : ℕ × List (List ℕ)) (z : DoubleCert) : Bool :=
  decide (treeWalk z (baseVertex c) = []) &&
    ((allSteps c).all fun g => decide (walkEnd c (baseVertex c)
      (treeWalk z (labelVertex c g.1 g.2.1)) = some (labelVertex c g.1 g.2.1))) &&
    decide (z.1.2.1.length = 2 * z.1.1) &&
    z.1.2.1.all fun l => decide (walkEnd c (baseVertex c) l = some (baseVertex c))

/-- The word of a step sent through the marking, against the step moved to the base. -/
def stepDefect (c : ℕ × List (List ℕ)) (z : DoubleCert) (g : EdgeStep) : GenWord :=
  substWord (markingWords z) (stepImage c z g) ++
    invRev (stepsWord (treeWalk z (labelVertex c g.1 g.2.1) ++ [g]) ++
      invRev (stepsWord (treeWalk z (labelVertex c g.1 g.2.2))))

/-- The step words respect the relations. -/
def respectsSteps (A : ℕ → GenWord → Bool) (c : ℕ × List (List ℕ)) (z : DoubleCert) : Bool :=
  (allSteps c).all (fun g => (stepImage c z g).all fun p => decide (p.1 < 2 * z.1.1)) &&
    (c.2.all fun m => [false, true].all fun k => (faceLabels c m).all fun a =>
      (faceLabels c m).all fun b => (faceLabels c m).all fun d =>
        sameVal A z.1.1 (stepImage c z (k, a, b) ++ stepImage c z (k, b, d))
          (stepImage c z (k, a, d))) &&
    (allSteps c).all fun g => !isShared c g.2.1 g.2.2 ||
      sameVal A z.1.1 (stepImage c z (true, g.2)) (stepImage c z (false, g.2))

/-- The certificate gives a marking. -/
def checksMarking (A : ℕ → GenWord → Bool) (c : ℕ × List (List ℕ)) (z : DoubleCert) : Bool :=
  checksWalks c z && respectsSteps A c z &&
    ((List.range (2 * z.1.1)).all fun k =>
      sameVal A z.1.1 (stepsImage c z (z.1.2.1.getD k [])) (genLetter k)) &&
    showsTrivial (stepRelators c) (substWord (markingWords z) (surfaceRelator z.1.1))
      (z.2.2.2.getD 0 []) &&
    (allSteps c).all fun g => showsTrivial (stepRelators c) (stepDefect c z g)
      (z.2.2.2.getD (stepIndex c g + 1) [])

/-- The successor in a cycle. -/
def cycleNext (l : List ℕ) (i : ℕ) : ℕ := l.getD (bif decide (i + 1 = l.length) then 0 else i + 1) 0

/-- The cycles are disjoint simple cycles of the rim and use every rim edge. -/
def checksCycles (c : ℕ × List (List ℕ)) (z : DoubleCert) : Bool :=
  let Z := z.2.2.1
  (Z.all fun l => decide (3 ≤ l.length) && (List.range l.length).all fun i =>
      isRimPair c (l.getD i 0) (cycleNext l i)) &&
    ((List.range Z.flatten.length).all fun i => (List.range Z.flatten.length).all fun j =>
      decide (i = j) || !decide (Z.flatten.getD i 0 = Z.flatten.getD j 0)) &&
    (rimPairs c).all fun p => Z.any fun l => (List.range l.length).any fun i =>
      decide ((l.getD i 0, cycleNext l i) = p) || decide ((cycleNext l i, l.getD i 0) = p)

/-- The certificate is accepted. -/
def checksDouble (A : ℕ → GenWord → Bool) (c : ℕ × List (List ℕ)) (z : DoubleCert) : Bool :=
  checksMarking A c z && checksCycles c z

/-- The walk of the image of a step. -/
def imageSteps (e : List (List ℕ) × List (List ℕ) × List (List ℕ)) (g : EdgeStep) :
    List EdgeStep :=
  let w := edgeWalk e g.2.1 g.2.2
  (List.range (w.length - 1)).map fun i => (g.1, w.getD i 0, w.getD (i + 1) 0)

/-- The steps of a cycle, on the first side. -/
def cycleSteps (l : List ℕ) : List EdgeStep :=
  (List.range l.length).map fun i => (false, l.getD i 0, cycleNext l i)

/-- The state of the search: the images of the marking under the double of the encoded map, and
the cycles of the rim. -/
def doubleState (c : ℕ × List (List ℕ)) (z : DoubleCert)
    (e : List (List ℕ) × List (List ℕ) × List (List ℕ)) : ClassState :=
  ([z.1.2.1.map fun l => stepsImage c z (l.flatMap (imageSteps e))],
    z.2.2.1.map fun l => stepsImage c z (cycleSteps l))

section computable

open Computable (fst snd const)

variable {α : Type*} [Primcodable α]

theorem computable_beq {β : Type*} [Primcodable β] [DecidableEq β] {f g : α → β}
    (hf : Computable f) (hg : Computable g) : Computable fun a => decide (f a = g a) :=
  Primrec.eq.decide.to_comp.comp hf hg

theorem computable_and {f g : α → Bool} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a && g a :=
  Primrec.and.to_comp.comp hf hg

theorem computable_or {f g : α → Bool} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a || g a :=
  Primrec.or.to_comp.comp hf hg

theorem computable_hasLabel {l : α → List ℕ} {a : α → ℕ} (hl : Computable l) (ha : Computable a) :
    Computable fun x => hasLabel (l x) (a x) :=
  computable_any hl (computable_beq snd (ha.comp fst)).to₂

theorem computable_range {n : α → ℕ} (hn : Computable n) :
    Computable fun a => List.range (n a) :=
  Primrec.list_range.to_comp.comp hn

theorem computable_faceLabels {c : α → ℕ × List (List ℕ)} {m : α → List ℕ} (hc : Computable c)
    (hm : Computable m) : Computable fun x => faceLabels (c x) (m x) :=
  computable_filter (computable_range (Computable.succ.comp (fst.comp hc)))
    (computable_hasLabel (hm.comp fst) snd).to₂

theorem computable_inCommonFace {c : α → ℕ × List (List ℕ)} {a b : α → ℕ} (hc : Computable c)
    (ha : Computable a) (hb : Computable b) :
    Computable fun x => inCommonFace (c x) (a x) (b x) :=
  have hl := computable_faceLabels (hc.comp fst) (snd : Computable (Prod.snd : α × List ℕ → _))
  computable_any (snd.comp hc) (computable_and (computable_hasLabel hl (ha.comp fst))
    (computable_hasLabel hl (hb.comp fst))).to₂

theorem computable_isTriangleAt {c : α → ℕ × List (List ℕ)} {a b : α → ℕ} {m : α → List ℕ}
    (hc : Computable c) (ha : Computable a) (hb : Computable b) (hm : Computable m) :
    Computable fun x => isTriangleAt (c x) (a x) (b x) (m x) :=
  have hl := computable_faceLabels hc hm
  computable_and (computable_and (computable_beq (Computable.list_length.comp hl) (const 3))
    (computable_hasLabel hl ha)) (computable_hasLabel hl hb)

theorem computable_isRimPair {c : α → ℕ × List (List ℕ)} {a b : α → ℕ} (hc : Computable c)
    (ha : Computable a) (hb : Computable b) : Computable fun x => isRimPair (c x) (a x) (b x) := by
  refine computable_and (computable_and (Primrec.not.to_comp.comp (computable_beq ha hb))
    (computable_any (snd.comp hc)
      (computable_isTriangleAt (hc.comp fst) (ha.comp fst) (hb.comp fst) snd).to₂))
    (computable_all (snd.comp hc) (Computable₂.mk ?_))
  refine computable_all (snd.comp (hc.comp fst)) (Computable₂.mk ?_)
  have h : Computable fun q : (α × List ℕ) × List ℕ => q.1.1 := fst.comp fst
  exact computable_or (Primrec.not.to_comp.comp (computable_and
    (computable_isTriangleAt (hc.comp h) (ha.comp h) (hb.comp h) (snd.comp fst))
    (computable_isTriangleAt (hc.comp h) (ha.comp h) (hb.comp h) snd)))
    (computable_beq (computable_faceLabels (hc.comp h) (snd.comp fst))
      (computable_faceLabels (hc.comp h) snd))

theorem computable_rimPairs {c : α → ℕ × List (List ℕ)} (hc : Computable c) :
    Computable fun x => rimPairs (c x) :=
  have hr := computable_range (Computable.succ.comp (fst.comp hc))
  computable_filter (computable_flatMap hr (computable_map (hr.comp fst)
    ((snd.comp fst).pair snd).to₂).to₂)
    (computable_isRimPair (hc.comp fst) (fst.comp snd) (snd.comp snd)).to₂

theorem computable_isShared {c : α → ℕ × List (List ℕ)} {a b : α → ℕ} (hc : Computable c)
    (ha : Computable a) (hb : Computable b) : Computable fun x => isShared (c x) (a x) (b x) :=
  have hp := computable_rimPairs hc
  computable_or (computable_beq (Computable.list_length.comp hp) (const 0))
    (computable_any hp (computable_and
      (computable_or (computable_beq (ha.comp fst) (fst.comp snd))
        (computable_beq (ha.comp fst) (snd.comp snd)))
      (computable_or (computable_beq (hb.comp fst) (fst.comp snd))
        (computable_beq (hb.comp fst) (snd.comp snd)))).to₂)

theorem computable_labelVertex {c : α → ℕ × List (List ℕ)} {k : α → Bool} {a : α → ℕ}
    (hc : Computable c) (hk : Computable k) (ha : Computable a) :
    Computable fun x => labelVertex (c x) (k x) (a x) :=
  (computable_and hk (Primrec.not.to_comp.comp (computable_isShared hc ha ha))).pair ha

theorem computable_stepsWord {l : α → List EdgeStep} (hl : Computable l) :
    Computable fun x => stepsWord (l x) :=
  computable_map hl (((Primrec₂.natPair.to_comp.comp
    (Computable.cond (fst.comp snd) (const 1) (const 0))
    (Primrec₂.natPair.to_comp.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))).pair
      (const true)).to₂

theorem computable_letter {g : α → EdgeStep} {b : Bool} (hg : Computable g) :
    Computable fun x => (stepCode (g x), b) :=
  (Primrec₂.natPair.to_comp.comp
    (Computable.cond (fst.comp hg) (const 1) (const 0))
    (Primrec₂.natPair.to_comp.comp (fst.comp (snd.comp hg)) (snd.comp (snd.comp hg)))).pair
      (const b)

theorem computable_allSteps {c : α → ℕ × List (List ℕ)} (hc : Computable c) :
    Computable fun x => allSteps (c x) := by
  refine computable_flatMap (const [false, true]) (Computable₂.mk ?_)
  refine computable_flatMap (computable_range (Computable.succ.comp (fst.comp (hc.comp fst))))
    (Computable₂.mk ?_)
  have hc' : Computable fun q : (α × Bool) × ℕ => c q.1.1 := hc.comp (fst.comp fst)
  exact computable_map (computable_filter (computable_range (Computable.succ.comp (fst.comp hc')))
    (computable_inCommonFace (hc'.comp fst) (snd.comp fst) snd).to₂)
    ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)).to₂

theorem computable_stepRelators {c : α → ℕ × List (List ℕ)} (hc : Computable c) :
    Computable fun x => stepRelators (c x) := by
  refine Computable.list_append.comp (computable_flatMap (snd.comp hc) (Computable₂.mk ?_)) ?_
  · have h : ∀ k : Bool, Computable fun p : α × List ℕ => faceRelators (c p.1) k p.2 := fun k => by
      have hl := computable_faceLabels (hc.comp fst) (snd : Computable (Prod.snd : α × List ℕ → _))
      refine computable_flatMap hl (Computable₂.mk ?_)
      refine computable_flatMap (hl.comp fst) (Computable₂.mk ?_)
      refine computable_map (hl.comp (fst.comp fst)) (Computable₂.mk ?_)
      have ha : Computable fun q : (((α × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2 :=
        snd.comp (fst.comp fst)
      have hb : Computable fun q : (((α × List ℕ) × ℕ) × ℕ) × ℕ => q.1.2 := snd.comp fst
      exact Computable.list_cons.comp (computable_letter ((const k).pair (ha.pair hb)))
        (Computable.list_cons.comp (computable_letter ((const k).pair (hb.pair snd)))
          (Computable.list_cons.comp (computable_letter ((const k).pair (ha.pair snd)))
            (const [])))
    exact Computable.list_append.comp (h false) (h true)
  · refine computable_flatMap (computable_range (Computable.succ.comp (fst.comp hc)))
      (Computable₂.mk ?_)
    have hc' : Computable fun q : α × ℕ => c q.1 := hc.comp fst
    refine computable_map (computable_filter (computable_range
      (Computable.succ.comp (fst.comp hc'))) (computable_and
        (computable_inCommonFace (hc'.comp fst) (snd.comp fst) snd)
        (computable_isShared (hc'.comp fst) (snd.comp fst) snd)).to₂) (Computable₂.mk ?_)
    exact Computable.list_cons.comp
      (computable_letter ((const true).pair ((snd.comp fst).pair snd)))
      (Computable.list_cons.comp (computable_letter ((const false).pair ((snd.comp fst).pair snd)))
        (const []))

theorem computable_foldl {β σ : Type*} [Primcodable β] [Primcodable σ] {l : α → List β}
    {i : α → σ} {h : α → σ → β → σ} (hl : Computable l) (hi : Computable i)
    (hh : Computable fun q : α × σ × β => h q.1 q.2.1 q.2.2) :
    Computable fun a => (l a).foldl (h a) (i a) := by
  have hstep : Computable fun q : α × ℕ × σ =>
      ((l q.1)[q.2.1]?.map (h q.1 q.2.2)).getD q.2.2 :=
    Computable.option_getD (Computable.option_map
      (Computable.list_getElem?.comp (hl.comp fst) (fst.comp snd))
      (hh.comp ((fst.comp fst).pair ((snd.comp (snd.comp fst)).pair snd))).to₂) (snd.comp snd)
  refine (Computable.nat_rec (Computable.list_length.comp hl) hi hstep.to₂).of_eq fun a => ?_
  have key : ∀ k, (Nat.rec (i a) (fun j s => ((l a)[j]?.map (h a s)).getD s) k : σ) =
      ((l a).take k).foldl (h a) (i a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      show _ = ((l a).take (k + 1)).foldl (h a) (i a)
      rw [List.take_add_one, List.foldl_append, ← ih]
      rcases h' : (l a)[k]? with _ | b <;> simp [h']
  rw [key, List.take_length]

theorem computable_walkEnd {c : α → ℕ × List (List ℕ)} {u : α → SideLabel}
    {l : α → List EdgeStep} (hc : Computable c) (hu : Computable u) (hl : Computable l) :
    Computable fun x => walkEnd (c x) (u x) (l x) := by
  have hstep : Computable fun q : α × Option SideLabel × EdgeStep =>
      stepFrom (c q.1) q.2.1 q.2.2 := by
    refine Computable.option_bind (fst.comp snd) (Computable₂.mk ?_)
    have hg : Computable fun q : (α × Option SideLabel × EdgeStep) × SideLabel => q.1.2.2 :=
      snd.comp (snd.comp fst)
    have hc' : Computable fun q : (α × Option SideLabel × EdgeStep) × SideLabel => c q.1.1 :=
      hc.comp (fst.comp fst)
    exact Computable.cond (computable_and
      (computable_inCommonFace hc' (fst.comp (snd.comp hg)) (snd.comp (snd.comp hg)))
      (computable_beq (computable_labelVertex hc' (fst.comp hg) (fst.comp (snd.comp hg))) snd))
      (Computable.option_some.comp
        (computable_labelVertex hc' (fst.comp hg) (snd.comp (snd.comp hg)))) (const none)
  exact computable_foldl hl (Computable.option_some.comp hu) hstep

theorem computable_baseVertex {c : α → ℕ × List (List ℕ)} (hc : Computable c) :
    Computable fun x => baseVertex (c x) :=
  computable_labelVertex hc (const false) (computable_getD 0
    (computable_flatMap (snd.comp hc) (computable_faceLabels (hc.comp fst) snd).to₂) (const 0))

theorem computable_treeWalk {z : α → DoubleCert} {u : α → SideLabel} (hz : Computable z)
    (hu : Computable u) : Computable fun x => treeWalk (z x) (u x) :=
  computable_getD [] (snd.comp (snd.comp (fst.comp hz))) (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (const 2) (snd.comp hu))
    (Computable.cond (fst.comp hu) (const 1) (const 0)))

theorem computable_stepIndex {c : α → ℕ × List (List ℕ)} {g : α → EdgeStep} (hc : Computable c)
    (hg : Computable g) : Computable fun x => stepIndex (c x) (g x) :=
  Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (const 2) (fst.comp (snd.comp hg)))
    (Computable.cond (fst.comp hg) (const 1) (const 0))) (Computable.succ.comp (fst.comp hc)))
    (snd.comp (snd.comp hg))

theorem computable_stepImage {c : α → ℕ × List (List ℕ)} {z : α → DoubleCert}
    {g : α → EdgeStep} (hc : Computable c) (hz : Computable z) (hg : Computable g) :
    Computable fun x => stepImage (c x) (z x) (g x) :=
  computable_getD [] (fst.comp (snd.comp hz)) (computable_stepIndex hc hg)

theorem computable_stepsImage {c : α → ℕ × List (List ℕ)} {z : α → DoubleCert}
    {l : α → List EdgeStep} (hc : Computable c) (hz : Computable z) (hl : Computable l) :
    Computable fun x => stepsImage (c x) (z x) (l x) :=
  computable_flatMap hl (computable_stepImage (hc.comp fst) (hz.comp fst) snd).to₂

theorem computable_markingWords {z : α → DoubleCert} (hz : Computable z) :
    Computable fun x => markingWords (z x) :=
  computable_map (fst.comp (snd.comp (fst.comp hz))) (computable_stepsWord snd).to₂

theorem computable_showsTrivial {R : α → List GenWord} {w : α → GenWord}
    {p : α → List (GenWord × ℕ × Bool)} (hR : Computable R) (hw : Computable w)
    (hp : Computable p) : Computable fun x => showsTrivial (R x) (w x) (p x) :=
  computable_beq (primrec_reduce.to_comp.comp (primrec_conjugatesWord.to_comp.comp hR hp))
    (primrec_reduce.to_comp.comp hw)

theorem computable_checksWalks {c : α → ℕ × List (List ℕ)} {z : α → DoubleCert}
    (hc : Computable c) (hz : Computable z) : Computable fun x => checksWalks (c x) (z x) := by
  have hb := computable_baseVertex hc
  refine computable_and (computable_and (computable_and
    (computable_beq (computable_treeWalk hz hb) (const []))
    (computable_all (computable_allSteps hc) (Computable₂.mk ?_)))
    (computable_beq (Computable.list_length.comp (fst.comp (snd.comp (fst.comp hz))))
      (Primrec.nat_mul.to_comp.comp (const 2) (fst.comp (fst.comp hz)))))
    (computable_all (fst.comp (snd.comp (fst.comp hz))) (Computable₂.mk ?_))
  · have hu := computable_labelVertex (hc.comp fst) (fst.comp snd)
      (fst.comp (snd.comp (snd : Computable (Prod.snd : α × EdgeStep → _))))
    exact computable_beq (computable_walkEnd (hc.comp fst) (hb.comp fst)
      (computable_treeWalk (hz.comp fst) hu)) (Computable.option_some.comp hu)
  · exact computable_beq (computable_walkEnd (hc.comp fst) (hb.comp fst) snd)
      (Computable.option_some.comp (hb.comp fst))

theorem computable_stepDefect {c : α → ℕ × List (List ℕ)} {z : α → DoubleCert}
    {g : α → EdgeStep} (hc : Computable c) (hz : Computable z) (hg : Computable g) :
    Computable fun x => stepDefect (c x) (z x) (g x) :=
  Computable.list_append.comp
    (computable_substWord (computable_markingWords hz) (computable_stepImage hc hz hg))
    (primrec_invRev.to_comp.comp (Computable.list_append.comp
      (computable_stepsWord (Computable.list_append.comp
        (computable_treeWalk hz (computable_labelVertex hc (fst.comp hg) (fst.comp (snd.comp hg))))
        (Computable.list_cons.comp hg (const []))))
      (primrec_invRev.to_comp.comp (computable_stepsWord
        (computable_treeWalk hz
          (computable_labelVertex hc (fst.comp hg) (snd.comp (snd.comp hg))))))))

theorem computable_respectsSteps {A : ℕ → GenWord → Bool} (hA : Computable₂ A)
    {c : α → ℕ × List (List ℕ)} {z : α → DoubleCert} (hc : Computable c) (hz : Computable z) :
    Computable fun x => respectsSteps A (c x) (z x) := by
  have hG : Computable fun x => (z x).1.1 := fst.comp (fst.comp hz)
  refine computable_and (computable_and (computable_all (computable_allSteps hc)
    (computable_all (computable_stepImage (hc.comp fst) (hz.comp fst) snd)
      (Primrec.nat_lt.decide.to_comp.comp (fst.comp snd)
        (Primrec.nat_mul.to_comp.comp (const 2) (hG.comp (fst.comp fst)))).to₂).to₂)
    (computable_all (snd.comp hc) (Computable₂.mk ?_)))
    (computable_all (computable_allSteps hc) (Computable₂.mk ?_))
  · have hl := computable_faceLabels (hc.comp fst) (snd : Computable (Prod.snd : α × List ℕ → _))
    refine computable_all (const [false, true]) (Computable₂.mk ?_)
    refine computable_all (hl.comp fst) (Computable₂.mk ?_)
    refine computable_all (hl.comp (fst.comp fst)) (Computable₂.mk ?_)
    refine computable_all (hl.comp (fst.comp (fst.comp fst))) (Computable₂.mk ?_)
    have hx : Computable fun q : ((((α × List ℕ) × Bool) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1 :=
      fst.comp (fst.comp (fst.comp (fst.comp fst)))
    have hk : Computable fun q : ((((α × List ℕ) × Bool) × ℕ) × ℕ) × ℕ => q.1.1.1.2 :=
      snd.comp (fst.comp (fst.comp fst))
    have ha : Computable fun q : ((((α × List ℕ) × Bool) × ℕ) × ℕ) × ℕ => q.1.1.2 :=
      snd.comp (fst.comp fst)
    have hb : Computable fun q : ((((α × List ℕ) × Bool) × ℕ) × ℕ) × ℕ => q.1.2 := snd.comp fst
    exact computable_sameVal hA (hG.comp hx) (Computable.list_append.comp
      (computable_stepImage (hc.comp hx) (hz.comp hx) (hk.pair (ha.pair hb)))
      (computable_stepImage (hc.comp hx) (hz.comp hx) (hk.pair (hb.pair snd))))
      (computable_stepImage (hc.comp hx) (hz.comp hx) (hk.pair (ha.pair snd)))
  · exact computable_or (Primrec.not.to_comp.comp (computable_isShared (hc.comp fst)
      (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))
      (computable_sameVal hA (hG.comp fst)
        (computable_stepImage (hc.comp fst) (hz.comp fst) ((const true).pair (snd.comp snd)))
        (computable_stepImage (hc.comp fst) (hz.comp fst) ((const false).pair (snd.comp snd))))

theorem computable_checksMarking {A : ℕ → GenWord → Bool} (hA : Computable₂ A)
    {c : α → ℕ × List (List ℕ)} {z : α → DoubleCert} (hc : Computable c) (hz : Computable z) :
    Computable fun x => checksMarking A (c x) (z x) := by
  have hG : Computable fun x => (z x).1.1 := fst.comp (fst.comp hz)
  have hP : Computable fun x => (z x).2.2.2 := snd.comp (snd.comp (snd.comp hz))
  refine computable_and (computable_and (computable_and (computable_and
    (computable_checksWalks hc hz) (computable_respectsSteps hA hc hz))
    (computable_all (computable_range (Primrec.nat_mul.to_comp.comp (const 2) hG))
      (computable_sameVal hA (hG.comp fst)
        (computable_stepsImage (hc.comp fst) (hz.comp fst)
          (computable_getD [] (fst.comp (snd.comp (fst.comp (hz.comp fst)))) snd))
        (Computable.list_cons.comp (snd.pair (const true)) (const []))).to₂))
    (computable_showsTrivial (computable_stepRelators hc)
      (computable_substWord (computable_markingWords hz)
        (primrec_surfaceRelator.to_comp.comp hG))
      (computable_getD [] hP (const 0))))
    (computable_all (computable_allSteps hc) (Computable₂.mk ?_))
  exact computable_showsTrivial (computable_stepRelators (hc.comp fst))
    (computable_stepDefect (hc.comp fst) (hz.comp fst) snd)
    (computable_getD [] (hP.comp fst)
      (Computable.succ.comp (computable_stepIndex (hc.comp fst) snd)))

theorem computable_cycleNext {l : α → List ℕ} {i : α → ℕ} (hl : Computable l)
    (hi : Computable i) : Computable fun x => cycleNext (l x) (i x) :=
  computable_getD 0 hl (Computable.cond
    (computable_beq (Computable.succ.comp hi) (Computable.list_length.comp hl)) (const 0)
    (Computable.succ.comp hi))

theorem computable_checksCycles {c : α → ℕ × List (List ℕ)} {z : α → DoubleCert}
    (hc : Computable c) (hz : Computable z) : Computable fun x => checksCycles (c x) (z x) := by
  have hZ : Computable fun x => (z x).2.2.1 := fst.comp (snd.comp (snd.comp hz))
  have hflat : Computable fun x => (z x).2.2.1.flatten :=
    (computable_flatMap (f := fun _ l => l) hZ Computable.snd.to₂).of_eq fun x => by
      simp [List.flatMap_id']
  have hcons : Computable fun q : (α × List ℕ) × ℕ => q.1.2.getD q.2 0 :=
    computable_getD 0 (snd.comp fst) snd
  refine computable_and (computable_and (computable_all hZ (Computable₂.mk ?_))
    (computable_all (computable_range (Computable.list_length.comp hflat)) (Computable₂.mk ?_)))
    (computable_all (computable_rimPairs hc) (Computable₂.mk ?_))
  · exact computable_and (Primrec.nat_le.decide.to_comp.comp (const 3)
      (Computable.list_length.comp snd))
      (computable_all (computable_range (Computable.list_length.comp snd))
        (computable_isRimPair (hc.comp (fst.comp fst)) hcons
          (computable_cycleNext (snd.comp fst) snd)).to₂)
  · refine computable_all (computable_range (Computable.list_length.comp (hflat.comp fst)))
      (Computable₂.mk ?_)
    exact computable_or (computable_beq (snd.comp fst) snd)
      (Primrec.not.to_comp.comp (computable_beq
        (computable_getD 0 (hflat.comp (fst.comp fst)) (snd.comp fst))
        (computable_getD 0 (hflat.comp (fst.comp fst)) snd)))
  · refine computable_any (hZ.comp fst) (Computable₂.mk ?_)
    refine computable_any (computable_range (Computable.list_length.comp snd)) (Computable₂.mk ?_)
    have hp : Computable fun q : ((α × ℕ × ℕ) × List ℕ) × ℕ => q.1.1.2 := snd.comp (fst.comp fst)
    have hx : Computable fun q : ((α × ℕ × ℕ) × List ℕ) × ℕ => q.1.2.getD q.2 0 :=
      computable_getD 0 (snd.comp fst) snd
    have hy : Computable fun q : ((α × ℕ × ℕ) × List ℕ) × ℕ => cycleNext q.1.2 q.2 :=
      computable_cycleNext (snd.comp fst) snd
    exact computable_or (computable_beq (hx.pair hy) hp) (computable_beq (hy.pair hx) hp)

/-- **The test of a certificate is computable.** -/
theorem computable_checksDouble {A : ℕ → GenWord → Bool} (hA : Computable₂ A)
    {c : α → ℕ × List (List ℕ)} {z : α → DoubleCert} (hc : Computable c) (hz : Computable z) :
    Computable fun x => checksDouble A (c x) (z x) :=
  computable_and (computable_checksMarking hA hc hz) (computable_checksCycles hc hz)

/-- **The state is computable.** -/
theorem computable_doubleState {c : α → ℕ × List (List ℕ)} {z : α → DoubleCert}
    {e : α → List (List ℕ) × List (List ℕ) × List (List ℕ)} (hc : Computable c)
    (hz : Computable z) (he : Computable e) :
    Computable fun x => doubleState (c x) (z x) (e x) := by
  have hgen : Computable fun x => (z x).1.2.1 := fst.comp (snd.comp (fst.comp hz))
  have himage : Computable fun q : α × EdgeStep => imageSteps (e q.1) q.2 := by
    have hw : Computable fun q : α × EdgeStep => edgeWalk (e q.1) q.2.2.1 q.2.2.2 :=
      primrec_edgeWalk.to_comp.comp ((he.comp fst).pair (snd.comp snd))
    exact computable_map (computable_range (Primrec.nat_sub.to_comp.comp
      (Computable.list_length.comp hw) (const 1))) ((fst.comp (snd.comp fst)).pair
        ((computable_getD 0 (hw.comp fst) snd).pair
          (computable_getD 0 (hw.comp fst) (Computable.succ.comp snd)))).to₂
  refine (Computable.list_cons.comp (computable_map hgen ?_) (const [])).pair
      (computable_map (fst.comp (snd.comp (snd.comp hz))) ?_)
  · exact (computable_stepsImage (hc.comp fst) (hz.comp fst)
      (computable_flatMap snd (himage.comp ((fst.comp fst).pair snd)).to₂)).to₂
  · exact (computable_stepsImage (hc.comp fst) (hz.comp fst)
      (computable_map (computable_range (Computable.list_length.comp snd))
        ((const false).pair ((computable_getD 0 (snd.comp fst) snd).pair
          (computable_cycleNext (snd.comp fst) snd))).to₂)).to₂

end computable

end NormalSurfaces.Conjugacy
