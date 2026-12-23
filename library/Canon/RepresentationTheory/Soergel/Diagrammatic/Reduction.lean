import Canon.RepresentationTheory.Soergel.Diagrammatic.Relations
import Canon.RepresentationTheory.Soergel.Diagrammatic.OneColor
import Canon.RepresentationTheory.Soergel.Diagrammatic.PathMorphism
import Canon.RepresentationTheory.Soergel.BottSamelson

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace IsotopyGraph

variable {B : Type u} {L : Type*}

/-- The `T`-graph of a word: each layer keeps its strands coloured in `T`; a vertex keeps its legs
coloured in `T`, is dropped when 0-valent, and every 2-valent vertex is ignored (its two edges are
joined): one leg below and one above, dropped; two legs of one colour `c` below (above), the cap
(cup) of colour `c`, as a rotated 4-valent crossing leaves; cups and caps of colours outside `T`,
and decorations, are dropped.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose, p. 35).
Catalogue: rt-def-t-graph-graph-i-graph. -/
def tGraph [DecidableEq B] (T : Finset B) (ls : List (Layer B L)) : List (Layer B Empty) :=
  let f : List B → List B := List.filter fun c ↦ decide (c ∈ T)
  ls.filterMap fun a ↦ match a.gen with
    | .vertex b t => match f b, f t with
      | [], [] | [_], [_] => none
      | [c, c'], [] => some ⟨f a.left, if c = c' then .cap c else .vertex [c, c'] [], f a.right⟩
      | [], [c, c'] => some ⟨f a.left, if c = c' then .cup c else .vertex [] [c, c'], f a.right⟩
      | b', t' => some ⟨f a.left, .vertex b' t', f a.right⟩
    | .cup c => if c ∈ T then some ⟨f a.left, .cup c, f a.right⟩ else none
    | .cap c => if c ∈ T then some ⟨f a.left, .cap c, f a.right⟩ else none
    | .deco _ => none

/-- The `i`-graph: the `T`-graph for `T = {i}`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (prose, p. 35).
Catalogue: rt-def-t-graph-graph-i-graph. -/
abbrev iGraph [DecidableEq B] (i : B) (ls : List (Layer B L)) : List (Layer B Empty) :=
  tGraph {i} ls

/-- The colours appearing in a graph: on its bottom boundary or on a strand or leg of a layer of
one of its representatives.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 41, prose (unnumbered).
Catalogue: rt-def-extremal-color-graph. -/
def colors {A : Gen B L → Prop} {x y : List B} (Γ : IsotopyGraph B L A x y) : Set B :=
  {c | ∃ ρ : Rep A x y, Quot.mk _ ρ = Γ ∧ (c ∈ x ∨ ∃ a ∈ ρ.1, c ∈ a.ends.1 ∨ c ∈ a.ends.2)}

/-- The colour `i` is extremal for `Γ` (colours `Fin n`): `i` appears in `Γ` and `i - 1` or `i + 1`
does not (a colour outside `Fin n` never appears).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, p. 41, prose (unnumbered).
Catalogue: rt-def-extremal-color-graph. -/
def IsExtremalColor {n : ℕ} {A : Gen (Fin n) L → Prop} {x y : List (Fin n)}
    (Γ : IsotopyGraph (Fin n) L A x y) (i : Fin n) : Prop :=
  i ∈ Γ.colors ∧ ((∀ j ∈ Γ.colors, (j : ℕ) + 1 ≠ i) ∨ ∀ j ∈ Γ.colors, (j : ℕ) ≠ i + 1)

/-- `S` results from `Γ` by the `i`-coloured version of the one-colour move `μ`: some representative
of `Γ` has `i`-graph isotopic to `μ.start` placed as `id_l ⊗ - ⊗ id_q` above `pre` (which runs from
the `i`-coloured bottom boundary to `l μ.src q`) and below `post`, and `S` is the set of graphs with
a representative whose `i`-graph is isotopic to a Finish of `μ` placed in the same way.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.18.
Catalogue: rt-def-strict-weak-i-colored-moves. -/
def IsColoredMoveResult [DecidableEq B] (i : B) (μ : LocalMove B Empty) {A : Gen B L → Prop}
    {x y : List B} (Γ : IsotopyGraph B L A x y) (S : Set (IsotopyGraph B L A x y)) : Prop :=
  ∃ (pre post : List (Layer B Empty)) (l q : List B),
    Chain pre (x.filter fun c ↦ decide (c ∈ ({i} : Finset B))) (l ++ (μ.src ++ q)) ∧
    (∃ ρ : Rep A x y, Quot.mk _ ρ = Γ ∧
      Relation.EqvGen Step (iGraph i ρ.1) (embed pre post l q μ.start)) ∧
    S = {Γ' | ∃ ρ : Rep A x y, Quot.mk _ ρ = Γ' ∧
      ∃ f ∈ μ.finish, Relation.EqvGen Step (iGraph i ρ.1) (embed pre post l q f)}

/-- The strict `i`-coloured move: `Γ` is replaced by `S`, its `i`-graph by the Finish of a basic
move of Definition 4.3.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.18.
Catalogue: rt-def-strict-weak-i-colored-moves. -/
def IsStrictColoredMove [DecidableEq B] (i : B) {A : Gen B L → Prop} {x y : List B}
    (Γ : IsotopyGraph B L A x y) (S : Set (IsotopyGraph B L A x y)) : Prop :=
  ∃ β : BasicMove, IsColoredMoveResult i (β.toLocalMove i) Γ S

/-- Auxiliary: the weak `i`-coloured move for the five `WeakBasicMove`s only, the moves of
Propositions 4.16 and 4.17 (weak associativity, needle, double dot removal, weak dot contraction,
dot extension): `Γ` is replaced by `W`, its `i`-graph by any Finish of one of them. It leaves out
the connecting move, which the source (p. 40) counts among the weak basic moves; the printed
notion is `IsBrokenColoredMove`, of which this is the special case.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.18 (auxiliary; the
printed notion is `IsBrokenColoredMove`).
Catalogue: rt-def-strict-weak-i-colored-moves. -/
def IsWeakColoredMove [DecidableEq B] (i : B) {A : Gen B L → Prop} {x y : List B}
    (Γ : IsotopyGraph B L A x y) (W : Set (IsotopyGraph B L A x y)) : Prop :=
  ∃ β : WeakBasicMove, IsColoredMoveResult i (β.toLocalMove i) Γ W

/-- The weak `i`-coloured move: `Γ` is replaced by `W`, its `i`-graph by any Finish of a broken
or weak basic move, that is, of a move of Definition 4.15 (`WeakBasicMove`, through
`IsWeakColoredMove`) or of a basic move of Definition 4.3 with no weak analog. The basic moves
with no weak analog are needle, dot extension, double dot removal (already `WeakBasicMove`s,
with their strict Finish) and the connecting move. Ours: Definition 4.18 names only the finish
column of Definition 4.15, which has no row for these four; by p. 40 they keep their strict Finish.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, Definition 4.18; the weak basic
moves, p. 40.
Catalogue: rt-def-strict-weak-i-colored-moves. -/
def IsBrokenColoredMove [DecidableEq B] (i : B) {A : Gen B L → Prop} {x y : List B}
    (Γ : IsotopyGraph B L A x y) (W : Set (IsotopyGraph B L A x y)) : Prop :=
  IsWeakColoredMove i Γ W ∨ IsColoredMoveResult i (BasicMove.connecting.toLocalMove i) Γ W

end IsotopyGraph

namespace CoxeterMatrix.Realization.SoergelGenerators

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {C : Type*}
  [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C] (G : P.SoergelGenerators C)

/-- `id_{B_a} ⊗ f ⊗ id_{B_b} : B_{a m b} → B_{a m' b}`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-con-maps-mu-br-i-phi-i-chi-i-between-bott-samelson-bimodules. -/
def wordWhisker (a b : List B) {m m' : List B} (f : G.wordObj m ⟶ G.wordObj m') :
    G.wordObj (a ++ m ++ b) ⟶ G.wordObj (a ++ m' ++ b) :=
  (G.wordAppendIso₃ a m b).hom ≫ (G.wordObj a ◁ f) ▷ G.wordObj b ≫ (G.wordAppendIso₃ a m' b).inv

/-- The dot `m_s = μ : B_s → R`, `f ⊗ g ↦ fg` (the end dot), on `B_{(s)}`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered (Figure 21).
Catalogue: rt-def-birdcage. -/
def dotWord (s : B) : G.wordObj [s] ⟶ G.wordObj [] := (ρ_ _).hom ≫ G.endDot s

/-- The trivalent vertex `j_s : B_s B_s → B_s` on `B_{(s, s)}`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered (Figure 20).
Catalogue: rt-def-hanging-birdcage. -/
def mergeWord (s : B) : G.wordObj [s, s] ⟶ G.wordObj [s] :=
  G.obj s ◁ (ρ_ _).hom ≫ G.merge s ≫ (ρ_ _).inv

/-- The hanging birdcage `B_s^{k+1} → B_s`: `k` trivalent vertices (nested to the right); for
`k = 0` the identity of `B_s`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered (Figure 20).
Catalogue: rt-def-hanging-birdcage. -/
def hangingBirdcage (s : B) : (k : ℕ) → G.wordObj (List.replicate (k + 1) s) ⟶ G.wordObj [s]
  | 0 => 𝟙 _
  | k + 1 => G.obj s ◁ hangingBirdcage s k ≫ G.mergeWord s

/-- The (non-hanging) birdcage `B_s^{k+1} → R`: the hanging birdcage with the dot `m_s` on top.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered (Figure 21).
Catalogue: rt-def-birdcage. -/
def birdcage (s : B) (k : ℕ) : G.wordObj (List.replicate (k + 1) s) ⟶ G.wordObj [] :=
  G.hangingBirdcage s k ≫ G.dotWord s

/-- The hanging cage of colour `s` over the inner morphisms `l = [β₁, …, β_k]`, `βⱼ : B_{wⱼ} → R`:
from `s w₁ s w₂ ⋯ s w_k s` to `B_s`, each `βⱼ` applied to its block and the `k + 1` strands of
colour `s` merged; for `l = []` the identity of `B_s`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.4, unnumbered.
Catalogue: rt-def-hanging-birdcagecage. -/
def hangingCage (s : B) : (l : List (Σ w : List B, G.wordObj w ⟶ 𝟙_ C)) →
    G.wordObj (s :: (l.map fun p ↦ p.1 ++ [s]).flatten) ⟶ G.wordObj [s]
  | [] => 𝟙 _
  | p :: l => G.obj s ◁ (eqToHom (congrArg G.wordObj (List.append_assoc _ _ _)) ≫
      (G.wordAppendIso p.1 _).hom ≫ p.2 ▷ _ ≫ (λ_ _).hom ≫ hangingCage s l) ≫ G.mergeWord s

/-- The full birdcage of colour `s` (inner colour `r`): `B_s B_r B_s ⋯ B_r B_s → R`, the birdcage
of colour `s` with a dot of colour `r` between consecutive bars; for `k = 0` the dot of colour `s`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.4, unnumbered (Figure 24).
Catalogue: rt-def-full-birdcage. -/
def fullBirdcage (s r : B) (k : ℕ) :=
  G.hangingCage s (List.replicate k ⟨[r], G.dotWord r⟩) ≫ G.dotWord s

/-- Birdcagecages of colour `s` (inner colour `r`): from a dot, replace dots by full birdcages of
their colour; so a cage of colour `s` whose inner morphisms are birdcagecages of colour `r`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.4, unnumbered.
Catalogue: rt-con-birdcagecage. -/
inductive IsBirdcagecage : B → B → (w : List B) → (G.wordObj w ⟶ 𝟙_ C) → Prop
  | cage (s r : B) (l : List (Σ w : List B, G.wordObj w ⟶ 𝟙_ C)) :
      (∀ p ∈ l, IsBirdcagecage r s p.1 p.2) →
      IsBirdcagecage s r _ (G.hangingCage s l ≫ G.dotWord s)

/-- Hanging birdcagecages of colour `s`: a birdcagecage with its top dot replaced by a strand;
the identity of `B_s` is one.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.4, unnumbered.
Catalogue: rt-def-hanging-birdcagecage. -/
inductive IsHangingBirdcagecage (s r : B) : (w : List B) → (G.wordObj w ⟶ G.wordObj [s]) → Prop
  | cage (l : List (Σ w : List B, G.wordObj w ⟶ 𝟙_ C)) :
      (∀ p ∈ l, G.IsBirdcagecage r s p.1 p.2) → IsHangingBirdcagecage s r _ (G.hangingCage s l)

variable {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- A choice of path morphisms for `T_s`: for `t` reduced with `ℓ(ts) < ℓ(t)`, a reduced
expression `r s` of `t` and a path morphism `B_t → B_{rs}` of `Rex(t)` taking `s` to the right.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §6.4, unnumbered.
Catalogue: rt-con-tree-ts-bott-samelson-bimodules. -/
structure PathChoice where
  /-- The expression `r`. -/
  word : List B → B → List B
  /-- The chosen morphism `B_t → B_{rs}`. -/
  hom (t : List B) (s : B) : G.wordObj t ⟶ G.wordObj (word t s ++ [s])
  reduced (t : List B) (s : B) : cs.IsReduced t →
    cs.length (cs.wordProd t * cs.simple s) < cs.length (cs.wordProd t) →
    cs.IsReduced (word t s ++ [s])
  prod (t : List B) (s : B) : cs.IsReduced t →
    cs.length (cs.wordProd t * cs.simple s) < cs.length (cs.wordProd t) →
    cs.wordProd (word t s ++ [s]) = cs.wordProd t
  isPath (t : List B) (s : B) (ht : cs.IsReduced t)
    (hs : cs.length (cs.wordProd t * cs.simple s) < cs.length (cs.wordProd t)) :
    G.IsPathMorphismTakingRight (⟨t, ht, rfl⟩ : cs.RexGraph (cs.wordProd t)) s
      (y := ⟨word t s ++ [s], reduced t s ht hs, prod t s ht hs⟩) (hom t s)

variable {G cs}

/-- The two children of a node `(B_t)(B_s B_rest)` of `T_s`: if `ℓ(ts) > ℓ(t)`, `(B_t)(B_rest)` by
the dot on `s` (`false`) and `(B_{ts})(B_rest)` by the identity (`true`); otherwise the chosen
`B_t → B_{rs}` and the trivalent vertex on `s s`, then the dot on `s` (`false`) or nothing.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §6.4, unnumbered.
Catalogue: rt-con-tree-ts-bott-samelson-bimodules. -/
def treeChild (F : G.PathChoice cs) (t : List B) (s : B) (rest : List B) (b : Bool) :
    Σ t' : List B, G.wordObj (t ++ s :: rest) ⟶ G.wordObj (t' ++ rest) :=
  if cs.length (cs.wordProd t) < cs.length (cs.wordProd t * cs.simple s) then
    if b then ⟨t ++ [s], eqToHom (by rw [List.append_assoc, List.singleton_append])⟩
    else ⟨t, eqToHom (by rw [List.append_assoc, List.singleton_append]) ≫
      G.wordWhisker t rest (G.dotWord s) ≫ eqToHom (by rw [List.append_nil])⟩
  else
    let f := G.wordWhisker [] (s :: rest) (F.hom t s) ≫
      eqToHom (by simp only [List.nil_append, List.append_assoc, List.cons_append]) ≫
      G.wordWhisker (F.word t s) rest (G.mergeWord s)
    if b then ⟨F.word t s ++ [s], f⟩
    else ⟨F.word t s, f ≫ G.wordWhisker (F.word t s) rest (G.dotWord s) ≫
      eqToHom (by rw [List.append_nil])⟩

/-- The tree `T_s`: the node reached from `(B_t)(B_rest)` along `p` (`false` left, `true` right),
with its expression and the composite morphism; `T_s` is `treeNode F s []` (depth `|s|`).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §6.4, unnumbered.
Catalogue: rt-con-tree-ts-bott-samelson-bimodules. -/
def treeNode (F : G.PathChoice cs) : (rest t : List B) → (p : List Bool) →
    Σ t' : List B, G.wordObj (t ++ rest) ⟶ G.wordObj (t' ++ rest.drop p.length)
  | _, t, [] => ⟨t, 𝟙 _⟩
  | [], t, _ :: _ => ⟨t, 𝟙 _⟩
  | s :: rest, t, b :: p =>
    ⟨(treeNode F rest (treeChild F t s rest b).1 p).1,
      (treeChild F t s rest b).2 ≫ (treeNode F rest (treeChild F t s rest b).1 p).2⟩

end CoxeterMatrix.Realization.SoergelGenerators

namespace MvPolynomial

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The cup–cap trick's two-term image of the 1-tensor under the StartDot of colour `i` in
`B_i = R ⊗_{R^{s_i}} R` (`DC_1`, zero-indexed): `x_i ⊗ 1 - 1 ⊗ x_{i+1}` (equal there to
`1 ⊗ x_i - x_{i+1} ⊗ 1`); next to a cap or Merge one term dies and one is carried through.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §5.1, unnumbered, named on p. 53.
Catalogue: rt-con-cupcap-trick. -/
def startDotImage (i : Fin n) : ParabolicTensor k n {i} :=
  Ideal.Quotient.mk _ (X i.castSucc ⊗ₜ[k] 1 - 1 ⊗ₜ[k] X i.succ)

end MvPolynomial
