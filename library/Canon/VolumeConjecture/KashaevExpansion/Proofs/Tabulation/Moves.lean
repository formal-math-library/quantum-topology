import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.SignedWord

/-!
# Checkable moves of signed Gauss words

A move is a compact witness, applied by computation.  The first two Reidemeister moves erase one
or two crossings; in the other direction the new crossings get the last numbers, and the checker
compares the word after their erasure with the old one.  The third move interchanges three
neighbouring pairs of visits, and a turn moves the start and numbers the crossings afresh.  A
chain is accepted when all its words are planar.

* `VolumeConjecture.Expansion.SignedWord.Move`: the witnesses.
* `VolumeConjecture.Expansion.SignedWord.step?`, `chainEnd?`: the checker.
-/

namespace VolumeConjecture.Expansion.SignedWord

/-- The witness of a move of signed Gauss words. -/
inductive Move where
  /-- The loop at the crossing `c` is removed. -/
  | eraseLoop (c : ℕ)
  /-- The bigon with the corners `c` and `d` is removed. -/
  | eraseBigon (c d : ℕ)
  /-- A loop is put in at the position `k`: whether its upper visit comes first, and its sign. -/
  | insertLoop (k : ℕ) (upperFirst positive : Bool)
  /-- A bigon is put in: in the new word the upper visits stand at `k`, `k + 1` and the lower ones
  at `l`, `l + 1`, in the same order of the two crossings exactly when `aligned`; `positive` is
  the sign of the crossing at `k`. -/
  | insertBigon (k l : ℕ) (aligned positive : Bool)
  /-- The triangle with the arrows `tm`, `tb`, `mb` is slid. -/
  | slide (tm tb mb : ℕ)
  /-- The start is moved `r` positions on and the crossings are numbered by their first visits. -/
  | turn (r : ℕ)

variable (W : SignedWord)

/-- The visit that follows `x` round the circle. -/
def nextVisit (x : ℕ) : ℕ := W.word.getD ((W.word.idxOf x + 1) % W.word.length) 0

/-- Whether two visits are neighbours. -/
def adjacentVisits (x y : ℕ) : Bool := W.nextVisit x == y || W.nextVisit y == x

/-- The crossings that remain when those of the list `cs` are taken away, in increasing order. -/
def survivors (cs : List ℕ) : List ℕ := (List.range W.size).filter fun c => !cs.contains c

/-- The crossings in the order of `ord` get the numbers `0, 1, …`; visits of others are left
out. -/
def renumber (ord : List ℕ) : SignedWord where
  word := (W.word.filter fun x => ord.contains (x / 2)).map fun x =>
    2 * ord.idxOf (x / 2) + x % 2
  signs := ord.map fun c => W.signs.getD c false

/-- The word without the crossings of the list `cs`. -/
def erase (cs : List ℕ) : SignedWord := W.renumber (W.survivors cs)

/-- A list with the entries of `u` put in from the position `k` on. -/
def insertAt (w : List ℕ) (k : ℕ) (u : List ℕ) : List ℕ := w.take k ++ u ++ w.drop k

/-- The word with a new loop. -/
def withLoop (k : ℕ) (upperFirst positive : Bool) : SignedWord where
  word := insertAt W.word k
    (if upperFirst then [2 * W.size + 1, 2 * W.size] else [2 * W.size, 2 * W.size + 1])
  signs := W.signs ++ [positive]

/-- The word with a new bigon. -/
def withBigon (k l : ℕ) (aligned positive : Bool) : SignedWord where
  word :=
    let upper := [2 * W.size + 1, 2 * W.size + 3]
    let lower := if aligned then [2 * W.size, 2 * W.size + 2] else [2 * W.size + 2, 2 * W.size]
    if k < l then insertAt (insertAt W.word k upper) l lower
    else insertAt (insertAt W.word l lower) k upper
  signs := W.signs ++ [positive, !positive]

/-- The crossing numbers of a list of visits in the order in which they first appear. -/
def firstVisits : List ℕ → List ℕ
  | [] => []
  | c :: cs => c :: (firstVisits cs).filter (· != c)

/-- The word from another start, with the crossings numbered by their first visits. -/
def turned (r : ℕ) : SignedWord :=
  let v : SignedWord := ⟨W.word.rotate r, W.signs⟩
  v.renumber (firstVisits (v.word.map (· / 2)))

/-- The exchange of the visits on the three sides of a triangle. -/
def slideVisit (tm tb mb : ℕ) (x : ℕ) : ℕ :=
  if x = 2 * tm + 1 then 2 * tb + 1 else if x = 2 * tb + 1 then 2 * tm + 1
  else if x = 2 * tm then 2 * mb + 1 else if x = 2 * mb + 1 then 2 * tm
  else if x = 2 * tb then 2 * mb else if x = 2 * mb then 2 * tb else x

/-- The word after the slide of a triangle. -/
def slid (tm tb mb : ℕ) : SignedWord := ⟨W.word.map (slideVisit tm tb mb), W.signs⟩

/-- The conditions of a first move at the crossing `c`. -/
def isLoopAt (c : ℕ) : Bool :=
  decide (c < W.size) && adjacentVisits W (2 * c) (2 * c + 1)

/-- The conditions of a second move at the crossings `c` and `d`. -/
def isBigonAt (c d : ℕ) : Bool :=
  decide (c < W.size ∧ d < W.size ∧ c ≠ d) && (W.signs.getD c false != W.signs.getD d false) &&
    adjacentVisits W (2 * c + 1) (2 * d + 1) && adjacentVisits W (2 * c) (2 * d)

/-- The conditions of a third move with the arrows `tm`, `tb`, `mb`. -/
def isTriangleAt (tm tb mb : ℕ) : Bool :=
  let oT := W.nextVisit (2 * tm + 1) == 2 * tb + 1
  let oM := W.nextVisit (2 * tm) == 2 * mb + 1
  let oB := W.nextVisit (2 * tb) == 2 * mb
  let s := fun c => W.signs.getD c false
  decide (tm < W.size ∧ tb < W.size ∧ mb < W.size ∧ tm ≠ tb ∧ tb ≠ mb ∧ tm ≠ mb) &&
    (oT || W.nextVisit (2 * tb + 1) == 2 * tm + 1) &&
    (oM || W.nextVisit (2 * mb + 1) == 2 * tm) &&
    (oB || W.nextVisit (2 * mb) == 2 * tb) &&
    ((oM == oB) == (s tm == s tb)) && ((oT == oM) == (s tb == s mb))

/-- The word that a witness gives, if its conditions hold. -/
def move? : Move → Option SignedWord
  | .eraseLoop c => if W.isLoopAt c then some (W.erase [c]) else none
  | .eraseBigon c d => if W.isBigonAt c d then some (W.erase [c, d]) else none
  | .insertLoop k u s =>
    let V := W.withLoop k u s
    if V.isLoopAt W.size && decide (V.erase [W.size] = W) then some V else none
  | .insertBigon k l a s =>
    let V := W.withBigon k l a s
    if V.isBigonAt W.size (W.size + 1) && decide (V.erase [W.size, W.size + 1] = W) then some V
    else none
  | .slide tm tb mb => if W.isTriangleAt tm tb mb then some (W.slid tm tb mb) else none
  | .turn r => some (W.turned r)

/-- One step of a chain: the word of the witness, if it is planar. -/
def step? (m : Move) : Option SignedWord := (W.move? m).filter fun V => decide V.IsPlanarWord

/-- The last word of a chain of moves, if all steps are accepted. -/
def chainEnd? : SignedWord → List Move → Option SignedWord
  | V, [] => some V
  | V, m :: ms => (V.step? m).bind fun V' => chainEnd? V' ms

end VolumeConjecture.Expansion.SignedWord
