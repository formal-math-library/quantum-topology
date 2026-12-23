/-
The spider of `SL_n` webs of Cautis, Kamnitzer and Morrison by generators and relations.
-/
import Canon.QuantumGroup.QNumber
import Canon.QuantumGroup.RestrictedWeight
import Canon.Skein.Spider.PlanarWeb

/-!
# The spider of `SL_n` webs

The strands of an `SL_n` web carry a label `1, …, n - 1` and an orientation.  Its vertices are
merges, splits and tags; a tag joins a strand `k` to a strand `n - k` of the opposite orientation
and has a distinguished side.  The relations are associativity of merges and of splits, the two
bigons (the loop among them), square removal, the square switches, the switch of a tag and the two
migrations of tags, together with their mirror images and their images under reversal of all
arrows.

Strands labelled `0` are erased, strands labelled `n` are erased leaving tags at their ends, and
a diagram with another label out of range is zero.  At a merge into `n` and at a split of `n` the
tag lies above the arc of the two other strands.  Reversing all arrows exchanges the two, so it
takes a tag to the other side of its strand.

## Main definitions

* `Skein.CKM.signature n`: the colours and vertices.
* `Skein.CKM.mergeWeb`, `Skein.CKM.splitWeb`, `Skein.CKM.tagWeb`: the generating webs.
* `Skein.CKM.relations n v`: the relations.
* `Skein.CKM.Spider n v`: the spider `Sp(SL_n)` at the parameter `v`.
-/

universe u

open CategoryTheory PresentedBicategory

namespace Skein.CKM

open PlanarWebSignature QuantumGroup

variable (n : ℕ)

/-- The labels `1, …, n - 1` of strands. -/
abbrev Label : Type :=
  {k : ℕ // 0 < k ∧ k < n}

variable {n}

/-- The label `n - k`. -/
def Label.compl (k : Label n) : Label n :=
  ⟨n - k.1, by have := k.2; omega, by have := k.2; omega⟩

/-- The label `k + l`, when it is in range. -/
def Label.add (k l : Label n) (h : k.1 + l.1 < n) : Label n :=
  ⟨k.1 + l.1, by have := k.2; omega, h⟩

/-- The complement of the complement. -/
theorem Label.compl_compl (k : Label n) : k.compl.compl = k :=
  Subtype.ext (Nat.sub_sub_self k.2.2.le)

variable (n)

/-- The four kinds of vertices, with their labels: the merge, the split and the two tags.

See more: ckm-webs-quantum-skew p.5
Convention: the distinguished side of a tag is told by which of its two strands carries the name `k`; the turns of a vertex are kept by `Skein.CKM.Vertex`. -/
inductive VertexKind where
  /-- Two strands `k`, `l` merge into one strand `k + l`. -/
  | merge (k l : Label n) (h : k.1 + l.1 < n)
  /-- One strand `k + l` splits into strands `k`, `l`. -/
  | split (k l : Label n) (h : k.1 + l.1 < n)
  /-- A tag between strands `k` and `n - k` that both point into it. -/
  | tagIn (k : Label n)
  /-- A tag between strands `k` and `n - k` that both point away from it. -/
  | tagOut (k : Label n)

namespace VertexKind

variable {n}

/-- The number of legs of a vertex. -/
def arity : VertexKind n → ℕ
  | merge .. => 3
  | split .. => 3
  | tagIn _ => 2
  | tagOut _ => 2

/-- The legs of a vertex, all turned upwards, in their first position: for the merge and the
split the legs at the bottom are bent down to the left, and the distinguished side of a tag is
above the arc of its two legs if they point into it, below the arc if they point away from it. -/
def baseLegs : VertexKind n → List (Label n × ℤˣ)
  | merge k l h => [(l, -1), (k, -1), (k.add l h, 1)]
  | split k l h => [(k.add l h, -1), (k, 1), (l, 1)]
  | tagIn k => [(k, -1), (k.compl, -1)]
  | tagOut k => [(k, 1), (k.compl, 1)]

/-- A vertex has as many legs as its arity. -/
theorem length_baseLegs (x : VertexKind n) : x.baseLegs.length = x.arity := by
  cases x <;> rfl

instance (x : VertexKind n) : NeZero x.arity :=
  ⟨by cases x <;> exact Nat.succ_ne_zero _⟩

end VertexKind

/-- A vertex of an `SL_n` web: its kind and how many of its legs have been turned over. -/
abbrev Vertex : Type :=
  (x : VertexKind n) × Fin x.arity

/-- The local models of `SL_n` webs: a colour is a label with an orientation, `1` for upwards.

See more: ckm-webs-quantum-skew p.5 -/
def signature : PlanarWebSignature where
  Colour := Label n × ℤˣ
  Vertex := Vertex n
  dual c := (c.1, -c.2)
  dual_dual c := Prod.ext rfl (neg_neg c.2)
  legs v := v.1.baseLegs.rotate v.2
  turn v := ⟨v.1, v.2 + 1⟩
  legs_turn v := by
    rw [List.rotate_rotate, ← List.rotate_mod _ ((v.2 : ℕ) + 1), v.1.length_baseLegs,
      Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  turn_orbit v := by
    obtain ⟨x, i⟩ := v
    have key : ∀ j : ℕ, (fun w : Vertex n => (⟨w.1, w.2 + 1⟩ : Vertex n))^[j] ⟨x, i⟩ =
        ⟨x, ⟨((i : ℕ) + j) % x.arity, Nat.mod_lt _ (NeZero.pos _)⟩⟩ := by
      intro j
      induction j with
      | zero => simp [Nat.mod_eq_of_lt i.2]
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        rw [Fin.val_add, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    refine .inr ⟨fun h => NeZero.ne x.arity ?_, ?_⟩
    · rw [← x.length_baseLegs, ← List.length_rotate x.baseLegs i, h, List.length_nil]
    rw [List.length_rotate, x.length_baseLegs]
    refine minimalPeriod_eq_of_iterate (NeZero.pos _) ?_ fun j hj hij => ?_
    · rw [key]
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      simp [Nat.mod_eq_of_lt i.2]
    · rw [key] at hij
      have e : ((i : ℕ) + j) % x.arity = (i : ℕ) % x.arity := by
        rw [Nat.mod_eq_of_lt i.2]
        exact congrArg (fun y : Fin x.arity => (y : ℕ)) (eq_of_heq (Sigma.mk.inj hij).2)
      have e' : Nat.ModEq x.arity j 0 := Nat.ModEq.add_left_cancel' (i : ℕ) e
      exact Nat.eq_zero_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.1 e') hj

variable {n}

/-- The colour of an upward strand. -/
abbrev upward (k : Label n) : (signature n).Colour :=
  (k, 1)

/-- The colour of a downward strand. -/
abbrev downward (k : Label n) : (signature n).Colour :=
  (k, -1)

variable (n) in
/-- An upward strand labelled `a` as a word: strands with a label that is not among
`1, …, n - 1` are erased. -/
def strand (a : ℕ) : List (signature n).Colour :=
  if h : 0 < a ∧ a < n then [upward ⟨a, h⟩] else []

variable (K : Type u) [CommRing K]

/-- The layer that holds the vertex of kind `x` turned `i` times. -/
def vertexLayer (l : List (signature n).Colour) (x : VertexKind n) (i : Fin x.arity)
    (r : List (signature n).Colour) : (signature n).Diagram K :=
  layer K l (.vertex ⟨x, i⟩) r

/-- The tag on an upward strand `k` with its distinguished side on the left, a web from `k` up to
`n - k` down. -/
def tagWeb (k : Label n) : (signature n).Diagram K :=
  vertexLayer K [upward k] (.tagIn k) 0 [] * layer K [] (.cap (upward k)) [downward k.compl]

/-- The tag on an upward strand `k` with its distinguished side on the right. -/
def tagWebRight (k : Label n) : (signature n).Diagram K :=
  vertexLayer K [upward k] (.tagIn k.compl) 1 [] *
    layer K [] (.cap (upward k)) [downward k.compl]

/-- The tag on a downward strand `k` with its distinguished side on the right as seen along the
strand, which is the left side of the picture: a web from `k` down to `n - k` up. -/
def cotagWebRight (k : Label n) : (signature n).Diagram K :=
  vertexLayer K [downward k] (.tagOut k.compl) 1 [] *
    layer K [] (.cap (downward k)) [upward k.compl]

/-- The merge of upward strands `a` and `b` into `a + b`: the vertex, a straight strand if `a` or
`b` is `0`, the tag on `b` followed by the cap if `a + b = n`, and zero if `a + b > n`. -/
def mergeWeb (a b : ℕ) : (signature n).Diagram K :=
  if n < a + b then 0
  else if h : 0 < a ∧ 0 < b then
    if h' : a + b < n then
      let k : Label n := ⟨a, h.1, by omega⟩
      let l : Label n := ⟨b, h.2, by omega⟩
      vertexLayer K [upward k, upward l] (.merge k l (by dsimp only [k, l]; omega)) 0 [] *
          layer K [upward k] (.cap (upward l)) [downward k, upward (k.add l h')] *
        layer K [] (.cap (upward k)) [upward (k.add l h')]
    else if h'' : a < n ∧ b < n then
      whisk K [upward ⟨a, h.1, h''.1⟩] [] (tagWebRight K ⟨b, h.2, h''.2⟩) *
        layer K [] (.cap (upward ⟨a, h.1, h''.1⟩)) []
    else 0
  else 1

/-- The split of an upward strand `a + b` into `a` and `b`: the vertex, a straight strand if `a`
or `b` is `0`, the cup with a tag above it if `a + b = n`, and zero if `a + b > n`. -/
def splitWeb (a b : ℕ) : (signature n).Diagram K :=
  if n < a + b then 0
  else if h : 0 < a ∧ 0 < b then
    if h' : a + b < n then
      let k : Label n := ⟨a, h.1, by omega⟩
      let l : Label n := ⟨b, h.2, by omega⟩
      vertexLayer K [upward (k.add l h')] (.split k l (by dsimp only [k, l]; omega)) 0 [] *
        layer K [] (.cap (upward (k.add l h'))) [upward k, upward l]
    else if h'' : a < n ∧ b < n then
      layer K [] (.cup (upward ⟨a, h.1, h''.1⟩)) [] *
        whisk K [upward ⟨a, h.1, h''.1⟩] [] (cotagWebRight K ⟨a, h.1, h''.1⟩)
    else 0
  else 1

/-- The ladder rung `E^{(r)}` on upward strands `(a, b)`: `r` units go from the right strand to
the left one. -/
def rungE (r a b : ℕ) : (signature n).Diagram K :=
  if b < r ∨ n < a + r then 0
  else whisk K (strand n a) [] (splitWeb K r (b - r)) *
    whisk K [] (strand n (b - r)) (mergeWeb K a r)

/-- The ladder rung `F^{(s)}` on upward strands `(a, b)`: `s` units go from the left strand to
the right one. -/
def rungF (s a b : ℕ) : (signature n).Diagram K :=
  if a < s ∨ n < b + s then 0
  else whisk K [] (strand n b) (splitWeb K (a - s) s) *
    whisk K (strand n (a - s)) [] (mergeWeb K s b)

variable {K} (v : Kˣ)

variable (n) in
/-- The relations of the spider, before their mirror images and arrow reversals are added.

See more: ckm-webs-quantum-skew p.6
Convention: the tag of a merge into `n` and of a split of `n` lies above the arc, as drawn. The two are arrow reversals of each other, so reversing arrows takes a tag to the other side of its strand; if tags kept their sides, every web for `n = 4` would be zero at `v = 1`. -/
inductive baseRelation :
    List (signature n).Colour → List (signature n).Colour → (signature n).Diagram K → Prop
  /-- Merging is associative. -/
  | mergeAssoc (a b c : ℕ) (h : a + b + c ≤ n) :
      baseRelation (strand n a ++ strand n b ++ strand n c) (strand n (a + b + c))
        (whisk K [] (strand n c) (mergeWeb K a b) * mergeWeb K (a + b) c -
          whisk K (strand n a) [] (mergeWeb K b c) * mergeWeb K a (b + c))
  /-- Splitting is coassociative. -/
  | splitAssoc (a b c : ℕ) (h : a + b + c ≤ n) :
      baseRelation (strand n (a + b + c)) (strand n a ++ strand n b ++ strand n c)
        (splitWeb K (a + b) c * whisk K [] (strand n c) (splitWeb K a b) -
          splitWeb K a (b + c) * whisk K (strand n a) [] (splitWeb K b c))
  /-- Splitting `a + b` and merging back multiplies by a binomial coefficient. -/
  | bigon (a b : ℕ) (h : a + b ≤ n) : baseRelation (strand n (a + b)) (strand n (a + b))
      (splitWeb K a b * mergeWeb K a b - qBinomial v (a + b) a • 1)
  /-- The bigon whose left edge `l` runs downwards multiplies the strand `k` by a binomial
  coefficient; for `k + l = n` it is a zigzag through two tags. -/
  | bigon' (k : ℕ) (l : Label n) (h : k + l.1 ≤ n) : baseRelation (strand n k) (strand n k)
      (layer K [] (.cup (downward l)) (strand n k) *
            whisk K [downward l] [] (mergeWeb K l.1 k) *
          whisk K [downward l] [] (splitWeb K l.1 k) *
        layer K [] (.cap (downward l)) (strand n k) - qBinomial v (n - k) l.1 • 1)
  /-- Square removal: two rungs in the same direction combine into one. -/
  | squareRemoval (a b r s : ℕ) (ha : a ≤ n) (hrs : r + s ≤ a) (hb : b + (r + s) ≤ n) :
      baseRelation (strand n a ++ strand n b)
        (strand n (a - (r + s)) ++ strand n (b + (r + s)))
        (rungF K s a b * rungF K r (a - s) (b + s) -
          qBinomial v (r + s) r • rungF K (r + s) a b)
  /-- The square switch: `E^{(r)} F^{(s)}` expands in the products `F^{(s-t)} E^{(r-t)}`. -/
  | squareSwitch (a b r s a' b' : ℕ) (ha : a ≤ n) (hb : b ≤ n) (ha' : a' ≤ n) (hb' : b' ≤ n)
      (h₁ : a' + s = a + r) (h₂ : b' + r = b + s) :
      baseRelation (strand n a ++ strand n b) (strand n a' ++ strand n b')
        (rungF K s a b * rungE K r (a - s) (b + s) -
          ∑ t ∈ Finset.range (min r s + 1),
            qBinomialInt v ((a : ℤ) - b + r - s) t •
              (rungE K (r - t) a b * rungF K (s - t) (a + (r - t)) (b - (r - t))))
  /-- Moving a tag to the other side of its strand `k` multiplies by `(-1)^(k(n-k))`. -/
  | switchTag (k : Label n) : baseRelation [upward k] [downward k.compl]
      (tagWeb K k - (-1 : K) ^ (k.1 * (n - k.1)) • tagWebRight K k)
  /-- A tag migrates from the outgoing strand of a merge to an incoming one. -/
  | tagMigration (k l : Label n) (h : k.1 + l.1 < n) :
      baseRelation [upward k, upward l] [downward (k.add l h).compl]
        (mergeWeb K k.1 l.1 * tagWebRight K (k.add l h) -
          whisk K [upward k] [] (tagWebRight K l) *
              layer K [] (.cup (downward (k.add l h).compl)) [upward k, downward l.compl] *
            whisk K [downward (k.add l h).compl] [downward l.compl]
                (mergeWeb K (n - (k.1 + l.1)) k.1) *
            layer K [downward (k.add l h).compl] (.cap (upward l.compl)) [])
  /-- A tag migrates across a vertex with strands of both orientations at the bottom. -/
  | tagMigration' (k l : Label n) (h : k.1 + l.1 < n) :
      baseRelation [upward (k.add l h), downward k] [downward l.compl]
        (whisk K [] [downward k] (splitWeb K l.1 k.1) *
            layer K [upward l] (.cap (upward k)) [] * tagWeb K l -
          whisk K [] [downward k] (tagWeb K (k.add l h)) *
              layer K [] (.cup (downward l.compl)) [downward (k.add l h).compl, downward k] *
            whisk K [downward l.compl] [downward (k.add l h).compl, downward k]
                (splitWeb K k.1 (n - (k.1 + l.1))) *
            layer K [downward l.compl, upward k] (.cap (upward (k.add l h).compl)) [downward k] *
            layer K [downward l.compl] (.cap (upward k)) [])

/-- The vertex seen in a mirror that exchanges left and right. -/
def mirrorVertex : Vertex n → Vertex n
  | ⟨.merge k l h, i⟩ => ⟨.merge l k (Nat.add_comm k.1 l.1 ▸ h), Fin.sub (2 : Fin 3) i⟩
  | ⟨.split k l h, i⟩ => ⟨.split l k (Nat.add_comm k.1 l.1 ▸ h), Fin.sub (1 : Fin 3) i⟩
  | ⟨.tagIn k, i⟩ => ⟨.tagIn k.compl, i⟩
  | ⟨.tagOut k, i⟩ => ⟨.tagOut k.compl, i⟩

/-- The vertex with all its arrows reversed; a tag comes to lie on the other side of its strand. -/
def reverseVertex : Vertex n → Vertex n
  | ⟨.merge k l h, i⟩ => ⟨.split l k (Nat.add_comm k.1 l.1 ▸ h), (Fin.add i (1 : Fin 3))⟩
  | ⟨.split k l h, i⟩ => ⟨.merge l k (Nat.add_comm k.1 l.1 ▸ h), (Fin.add i (2 : Fin 3))⟩
  | ⟨.tagIn k, i⟩ => ⟨.tagOut k, i⟩
  | ⟨.tagOut k, i⟩ => ⟨.tagIn k, i⟩

/-- A piece seen in a mirror. -/
def mirrorPiece : (signature n).Piece → (signature n).Piece
  | .cup c => .cup ((signature n).dual c)
  | .cap c => .cap ((signature n).dual c)
  | .vertex x => .vertex (mirrorVertex x)

/-- A piece with all arrows reversed. -/
def reversePiece : (signature n).Piece → (signature n).Piece
  | .cup c => .cup ((signature n).dual c)
  | .cap c => .cap ((signature n).dual c)
  | .vertex x => .vertex (reverseVertex x)

variable (K) in
/-- The mirror image, left and right exchanged, of a combination of webs. -/
def mirror : (signature n).Diagram K →ₐ[K] (signature n).Diagram K :=
  FreeAlgebra.lift K fun x => FreeAlgebra.ι K (x.2.2.reverse, mirrorPiece x.2.1, x.1.reverse)

variable (K) in
/-- A combination of webs with all arrows reversed. -/
def reverseArrows : (signature n).Diagram K →ₐ[K] (signature n).Diagram K :=
  FreeAlgebra.lift K fun x =>
    FreeAlgebra.ι K (x.1.map (signature n).dual, reversePiece x.2.1, x.2.2.map (signature n).dual)

variable (n) in
/-- The relations of `Sp(SL_n)` at the parameter `v`: the two associativity laws, the two bigons,
square removal, the square switches, the switch and the two migrations of tags, with the mirror
images and the arrow reversals of all of them.

See more: ckm-webs-quantum-skew p.5 -/
def relations : (signature n).Relations K := fun s t =>
  {m | baseRelation n v s t m ∨
    (∃ x y m₀, baseRelation n v x y m₀ ∧ s = x.reverse ∧ t = y.reverse ∧ m = mirror K m₀) ∨
    (∃ x y m₀, baseRelation n v x y m₀ ∧ s = x.map (signature n).dual ∧
      t = y.map (signature n).dual ∧ m = reverseArrows K m₀) ∨
    ∃ x y m₀, baseRelation n v x y m₀ ∧ s = (x.map (signature n).dual).reverse ∧
      t = (y.map (signature n).dual).reverse ∧ m = mirror K (reverseArrows K m₀)}

/-- A loop labelled `k`, of either orientation, is the binomial coefficient `n` over `k`: this is
the second bigon at `0`, as strands labelled `0` are erased, and its arrow reversal. -/
theorem loop_mem_relations (k : Label n) (e : ℤˣ) :
    layer K [] (.cup (k, e)) [] * layer K [] (.cap (k, e)) [] - qBinomial v n k.1 • 1 ∈
      relations n v [] [] := by
  have hk : baseRelation n v [] []
      (layer K [] (.cup (downward k)) [] * layer K [] (.cap (downward k)) [] -
        qBinomial v n k.1 • 1) := by
    simpa [strand, mergeWeb, splitWeb, Nat.not_lt.2 k.2.2.le] using
      baseRelation.bigon' (v := v) 0 k (by have := k.2; omega)
  rcases Int.units_eq_one_or e with rfl | rfl
  · refine .inr (.inr (.inl ⟨[], [], _, hk, rfl, rfl, ?_⟩))
    simp only [reverseArrows, layer, downward, map_sub, map_mul, map_smul, map_one,
      FreeAlgebra.lift_ι_apply]
    simp [reversePiece, signature]
  · exact .inl hk

variable (n) in
/-- The spider `Sp(SL_n)` of Cautis, Kamnitzer and Morrison at the parameter `v`: the linear
monoidal category whose objects are the words in `k⁺`, `k⁻`, `1 ≤ k ≤ n - 1`, and whose morphisms
are the combinations of planar webs built from merges, splits and tags, modulo planar isotopy and
the relations `Skein.CKM.relations`.

See more: ckm-webs-quantum-skew p.5
Convention: `k⁺` is the colour `(k, 1)`, `k⁻` is `(k, -1)`; the merge (split) of `k`, `n - k` into (from) `n` is a tag and a cap (cup) with the tag above the arc; any commutative ring and unit in place of `ℂ(q)` and `q`. -/
abbrev Spider : Type :=
  PlanarWebCategory (signature n) (relations n v)

end Skein.CKM
