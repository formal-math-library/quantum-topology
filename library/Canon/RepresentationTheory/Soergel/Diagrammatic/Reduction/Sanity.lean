import Canon.RepresentationTheory.Soergel.Diagrammatic.Reduction
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace IsotopyGraph

/-- The `6`-valent vertex of colours `0, 1` (bottom `0 1 0`, top `1 0 1`). -/
def hexWord : List (Layer (Fin 2) Empty) := [⟨[], .vertex [0, 1, 0] [1, 0, 1], []⟩]

/-- The `4`-valent crossing of colours `0, 1` (bottom `0 1`, top `1 0`). -/
def crossWord : List (Layer (Fin 2) Empty) := [⟨[], .vertex [0, 1] [1, 0], []⟩]

/-- The same crossing with its top-right leg of colour `0` bent down (`Elementary.bendRight`). -/
def crossBentWord : List (Layer (Fin 2) Empty) :=
  [⟨[0, 1], .cup 0, []⟩, ⟨[], .vertex [0, 1, 0] [1], [0]⟩]

/-- The identity graph on the boundary `x` (empty word, every generator admissible). -/
def idGraph {B : Type*} (x : List B) : IsotopyGraph B Empty (fun _ ↦ True) x x :=
  Quot.mk _ ⟨[], .nil x, by simp⟩

/-- The barbell of colour `0`: a start dot and an end dot, empty boundary. -/
def barbellGraph : IsotopyGraph (Fin 1) Empty (fun _ ↦ True) [] [] :=
  Quot.mk _ ⟨[⟨[], .vertex [] [0], []⟩, ⟨[], .vertex [0] [], []⟩], .cons _ (.cons _ (.nil _)),
    by simp⟩

/-- The Start of associativity of colour `i`, as a graph from `i i i` to `i`. -/
def assocGraph {B : Type*} (i : B) : IsotopyGraph B Empty (fun _ ↦ True) [i, i, i] [i] :=
  Quot.mk _ ⟨[⟨[], .vertex [i, i] [i], [i]⟩, ⟨[], .vertex [i, i] [i], []⟩],
    .cons _ (.cons _ (.nil _)), by simp⟩

/-- For `T` the full colour set, the `T`-graph of the `6`-valent vertex is itself.
Catalogue: rt-def-t-graph-graph-i-graph. -/
theorem tGraph_univ_hexWord : tGraph Finset.univ hexWord = hexWord := rfl

/-- For `T = ∅` the `T`-graph of any word is empty.
Catalogue: rt-def-t-graph-graph-i-graph. -/
theorem tGraph_empty {B L : Type*} [DecidableEq B] (ls : List (Layer B L)) :
    tGraph ∅ ls = [] := by
  simp only [tGraph, List.filterMap_eq_nil_iff]
  rintro ⟨l, g, r⟩ -
  cases g <;> simp

/-- The `{0}`-graph of the `6`-valent vertex is a trivalent (merge) vertex of colour `0`.
Catalogue: rt-def-t-graph-graph-i-graph. -/
theorem tGraph_hexWord_zero :
    tGraph {0} hexWord = [⟨[], .vertex [0, 0] [0], []⟩] := rfl

/-- The `1`-graph of the `6`-valent vertex is a trivalent (split) vertex of colour `1`.
Catalogue: rt-def-t-graph-graph-i-graph. -/
theorem iGraph_hexWord_one : iGraph 1 hexWord = [⟨[], .vertex [1] [1, 1], []⟩] := rfl

/-- The `0`-graph of a `4`-valent crossing is empty: the vertex is 2-valent and is ignored.
Catalogue: rt-def-t-graph-graph-i-graph. -/
theorem iGraph_crossWord : iGraph 0 crossWord = [] := rfl

/-- Isotopy invariance on a rotated crossing: the crossing and its leg bent down by
`Elementary.bendRight` are isotopic, and so are their `{0}`-graphs (`[]`, and a cup then a cap:
the 2-valent vertex with both legs below is the cap, and the two form a zigzag).
Catalogue: rt-def-t-graph-graph-i-graph. -/
theorem tGraph_zero_bendRight_crossWord :
    Step crossWord crossBentWord ∧
      Relation.EqvGen Step (tGraph {0} crossWord) (tGraph {0} crossBentWord) :=
  ⟨⟨[], [], _, _, .bendRight [] [] [0, 1] [1] 0, rfl, rfl⟩,
    .symm _ _ (.rel _ _ ⟨[], [], _, _, .zigzagLeft [] [] 0, rfl, rfl⟩)⟩

/-- A colour appearing only inside the graph (the barbell) is a colour of the graph.
Catalogue: rt-def-extremal-color-graph. -/
theorem zero_mem_colors_barbellGraph : (0 : Fin 1) ∈ barbellGraph.colors :=
  ⟨_, rfl, Or.inr ⟨⟨[], .vertex [] [0], []⟩, List.mem_cons_self .., Or.inr (List.Mem.head _)⟩⟩

/-- With colours `0, 1, 2` present, the minimal colour `0` is extremal.
Catalogue: rt-def-extremal-color-graph. -/
theorem isExtremalColor_zero : (idGraph ([0, 1, 2] : List (Fin 3))).IsExtremalColor 0 :=
  ⟨⟨_, rfl, Or.inl (by simp)⟩, Or.inl fun j _ ↦ Nat.succ_ne_zero _⟩

/-- With colours `0, 1, 2` present, the middle colour `1` is not extremal.
Catalogue: rt-def-extremal-color-graph. -/
theorem not_isExtremalColor_one : ¬ (idGraph ([0, 1, 2] : List (Fin 3))).IsExtremalColor 1 := by
  rintro ⟨-, h | h⟩
  · exact h 0 ⟨_, rfl, Or.inl (by simp)⟩ rfl
  · exact h 2 ⟨_, rfl, Or.inl (by simp)⟩ rfl

variable {B : Type*} [DecidableEq B]

/-- The connecting move of colour `i` applies to the identity graph on `i i`, with the set of
graphs whose `i`-graph is isotopic to its Finish.
Catalogue: rt-def-strict-weak-i-colored-moves. -/
theorem isColoredMoveResult_connecting (i : B) :
    IsColoredMoveResult i (BasicMove.connecting.toLocalMove i) (idGraph [i, i])
      {Γ' | ∃ ρ : Rep (fun _ : Gen B Empty ↦ True) [i, i] [i, i], Quot.mk _ ρ = Γ' ∧
        ∃ f ∈ (BasicMove.connecting.toLocalMove i).finish,
          Relation.EqvGen Step (iGraph i ρ.1) (embed [] [] [] [] f)} := by
  refine ⟨[], [], [], [], ?_, ⟨_, rfl, .refl _⟩, rfl⟩
  have hf : List.filter (fun c ↦ decide (c ∈ ({i} : Finset B))) [i, i] = [i, i] := by simp
  rw [hf]
  exact .nil _

/-- The strict connecting move of colour `i` (a move with no weak version) applies to `id_{i i}`.
Catalogue: rt-def-strict-weak-i-colored-moves. -/
theorem isStrictColoredMove_connecting (i : B) :
    IsStrictColoredMove i (idGraph [i, i])
      {Γ' | ∃ ρ : Rep (fun _ : Gen B Empty ↦ True) [i, i] [i, i], Quot.mk _ ρ = Γ' ∧
        ∃ f ∈ (BasicMove.connecting.toLocalMove i).finish,
          Relation.EqvGen Step (iGraph i ρ.1) (embed [] [] [] [] f)} :=
  ⟨.connecting, isColoredMoveResult_connecting i⟩

/-- The weak associativity move of colour `i` applies to the Start of associativity, with the
broken Finishes of Definition 4.15.
Catalogue: rt-def-strict-weak-i-colored-moves. -/
theorem isWeakColoredMove_weakAssociativity (i : B) :
    IsWeakColoredMove i (assocGraph i)
      {Γ' | ∃ ρ : Rep (fun _ : Gen B Empty ↦ True) [i, i, i] [i], Quot.mk _ ρ = Γ' ∧
        ∃ f ∈ (WeakBasicMove.weakAssociativity.toLocalMove i).finish,
          Relation.EqvGen Step (iGraph i ρ.1) (embed [] [] [] [] f)} := by
  refine ⟨.weakAssociativity, [], [], [], [], ?_, ⟨_, rfl, ?_⟩, rfl⟩
  · have hf : List.filter (fun c ↦ decide (c ∈ ({i} : Finset B))) [i, i, i] = [i, i, i] := by
      simp
    rw [hf]
    exact .nil _
  · have he : iGraph (L := Empty) i [⟨[], .vertex [i, i] [i], [i]⟩, ⟨[], .vertex [i, i] [i], []⟩] =
        embed [] [] [] [] (WeakBasicMove.weakAssociativity.toLocalMove i).start := by
      simp [tGraph, embed, WeakBasicMove.toLocalMove, LocalMove.weaken, BasicMove.toLocalMove]
    exact he ▸ .refl _

/-- The identity graph on one strand of colour `i`, no generator admissible (so `[]` is its only
representative).
Catalogue: rt-def-strict-weak-i-colored-moves. -/
def idStrand (i : B) : IsotopyGraph B Empty (fun _ ↦ False) [i] [i] :=
  Quot.mk _ ⟨[], .nil [i], by simp⟩

/-- The connecting move of colour `i` applies to `id_i` placed by a zigzag: the `i`-graph `[]` is
isotopic, not equal, to the empty Start between the cup `pre` and the cap `post`.
Catalogue: rt-def-strict-weak-i-colored-moves. -/
theorem isColoredMoveResult_zigzag (i : B) :
    IsColoredMoveResult i (BasicMove.connecting.toLocalMove i) (idStrand i)
      {Γ' | ∃ ρ : Rep (fun _ : Gen B Empty ↦ False) [i] [i], Quot.mk _ ρ = Γ' ∧
        ∃ f ∈ (BasicMove.connecting.toLocalMove i).finish,
          Relation.EqvGen Step (iGraph i ρ.1)
            (embed [⟨[i], .cup i, []⟩] [⟨[], .cap i, [i]⟩] [] [i] f)} := by
  refine ⟨[⟨[i], .cup i, []⟩], [⟨[], .cap i, [i]⟩], [], [i], ?_, ⟨_, rfl, ?_⟩, rfl⟩
  · have hf : List.filter (fun c ↦ decide (c ∈ ({i} : Finset B))) [i] = [i] := by
      simp only [Finset.mem_singleton, decide_true, List.filter_cons_of_pos, List.filter_nil]
    rw [hf]
    exact .cons _ (.nil _)
  · exact .symm _ _ (.rel _ _ ⟨[], [], _, _, .zigzagLeft [] [] i, rfl, rfl⟩)

/-- The weak moves of `IsWeakColoredMove` are the five of Propositions 4.16 and 4.17: none of them
has the two-strand bottom boundary `i i` of the connecting move, so the connecting move is not
among them (the source's weak basic moves also take in the connecting move).
Catalogue: rt-def-strict-weak-i-colored-moves. -/
theorem weakBasicMove_src_ne_connecting {B₀ : Type*} (i : B₀) (β : WeakBasicMove) :
    (β.toLocalMove i).src ≠ (BasicMove.connecting.toLocalMove i).src := by
  cases β <;> simp only [WeakBasicMove.toLocalMove, BasicMove.toLocalMove, LocalMove.weaken,
    ne_eq, List.cons.injEq, reduceCtorEq, and_false, not_false_eq_true, List.ne_cons_self]

/-- The five-move weak `i`-coloured move is a weak `i`-coloured move: `IsWeakColoredMove` is the
special case of `IsBrokenColoredMove` without the connecting move.
Catalogue: rt-def-strict-weak-i-colored-moves. -/
theorem isBrokenColoredMove_of_isWeakColoredMove (i : B) {A : Gen B Empty → Prop} {x y : List B}
    {Γ : IsotopyGraph B Empty A x y} {W : Set (IsotopyGraph B Empty A x y)}
    (h : IsWeakColoredMove i Γ W) : IsBrokenColoredMove i Γ W := by
  unfold IsBrokenColoredMove
  tauto

/-- The weak connecting move (the connecting move has no weak analog, so it is a weak basic move,
p. 40) of colour `()` applies to the identity graph on `() ()`, with the set of graphs whose
`()`-graph is isotopic to the merge followed by the split.
Catalogue: rt-def-strict-weak-i-colored-moves. -/
theorem isBrokenColoredMove_connecting :
    IsBrokenColoredMove ()
      (Quot.mk _ ⟨[], .nil [(), ()], by simp⟩ :
        IsotopyGraph Unit Empty (fun _ ↦ True) [(), ()] [(), ()])
      {Γ' | ∃ ρ : Rep (fun _ : Gen Unit Empty ↦ True) [(), ()] [(), ()], Quot.mk _ ρ = Γ' ∧
        ∃ f ∈ (BasicMove.connecting.toLocalMove ()).finish,
          Relation.EqvGen Step (iGraph () ρ.1) (embed [] [] [] [] f)} :=
  Or.inr (isColoredMoveResult_connecting ())

/-- Near miss: at the same graph and set, no move of the five `WeakBasicMove`s applies. The
graph has no vertex, so its `()`-graph is isotopic to no Start with a vertex (isotopy keeps the
number of vertices of each valence); the empty Start of dot extension would make the set the
graphs isotopic to a word with a dot, while the merge-split graph of the set has none.
Catalogue: rt-def-strict-weak-i-colored-moves. -/
theorem not_isWeakColoredMove_connecting :
    ¬ IsWeakColoredMove ()
      (Quot.mk _ ⟨[], .nil [(), ()], by simp⟩ :
        IsotopyGraph Unit Empty (fun _ ↦ True) [(), ()] [(), ()])
      {Γ' | ∃ ρ : Rep (fun _ : Gen Unit Empty ↦ True) [(), ()] [(), ()], Quot.mk _ ρ = Γ' ∧
        ∃ f ∈ (BasicMove.connecting.toLocalMove ()).finish,
          Relation.EqvGen Step (iGraph () ρ.1) (embed [] [] [] [] f)} := by
  have cnt : ∀ (k : ℕ) (ls ls' : List (Layer Unit Empty)), Relation.EqvGen Step ls ls' →
      ls.countP (fun a ↦ match a.gen with | .vertex b t => b.length + t.length == k | _ => false) =
        ls'.countP
          (fun a ↦ match a.gen with | .vertex b t => b.length + t.length == k | _ => false) := by
    intro k ls ls' h
    induction h with
    | rel x y hs =>
      obtain ⟨pre, post, A, A', he, rfl, rfl⟩ := hs
      simp only [List.countP_append]
      congr 2
      cases he with
      | interchange x y z g h => simp only [List.countP_cons, List.countP_nil]; omega
      | zigzagRight => simp
      | zigzagLeft => simp
      | bendRight x z b t c => simp; split_ifs <;> omega
      | bendLeft x z b t c => simp; split_ifs <;> omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hf : ∀ l : List Unit, l.filter (fun c ↦ decide (c ∈ ({()} : Finset Unit))) = l :=
    fun l ↦ List.filter_eq_self.2 (by simp)
  have ig : ∀ (k : ℕ) (ls : List (Layer Unit Empty)),
      (iGraph () ls).countP
          (fun a ↦ match a.gen with | .vertex b t => b.length + t.length == k | _ => false) ≤
        ls.countP
          (fun a ↦ match a.gen with | .vertex b t => b.length + t.length == k | _ => false) := by
    intro k ls
    induction ls with
    | nil => simp [tGraph]
    | cons a ls ih =>
      rcases a with ⟨l, g, r⟩
      cases g with
      | vertex b t =>
        simp only [iGraph, tGraph, List.filterMap_cons, hf] at ih ⊢
        rcases b with _ | ⟨x, _ | ⟨y, _ | ⟨z, b⟩⟩⟩ <;>
          rcases t with _ | ⟨u, _ | ⟨v, _ | ⟨w, t⟩⟩⟩ <;>
          simp [List.countP_cons] at ih ⊢ <;> omega
      | cup c => simp only [iGraph, tGraph, List.filterMap_cons, hf] at ih ⊢; simp at ih ⊢; omega
      | cap c => simp only [iGraph, tGraph, List.filterMap_cons, hf] at ih ⊢; simp at ih ⊢; omega
      | deco e => exact e.elim
  have hv : ∀ (ρ σ : Rep (fun _ : Gen Unit Empty ↦ True) [(), ()] [(), ()]),
      Relation.EqvGen (fun ρ σ : Rep (fun _ : Gen Unit Empty ↦ True) [(), ()] [(), ()] ↦
        Step ρ.1 σ.1) ρ σ → Relation.EqvGen Step ρ.1 σ.1 := by
    intro ρ σ h
    induction h with
    | rel x y hs => exact .rel _ _ hs
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  have he : ∀ (k : ℕ) (pre post : List (Layer Unit Empty)) (l q : List Unit)
      (m : List (Layer Unit Empty)),
      m.countP (fun a ↦ match a.gen with | .vertex b t => b.length + t.length == k | _ => false) ≤
      (embed pre post l q m).countP
        (fun a ↦ match a.gen with | .vertex b t => b.length + t.length == k | _ => false) := by
    intro k pre post l q m
    simp only [embed, List.countP_append, List.countP_map]
    have :
        m.countP (fun a ↦ match a.gen with | .vertex b t => b.length + t.length == k | _ => false)
          = m.countP
          ((fun a ↦ match a.gen with | .vertex b t => b.length + t.length == k | _ => false) ∘
            fun a ↦ (⟨l ++ a.left, a.gen, a.right ++ q⟩ : Layer Unit Empty)) := rfl
    omega
  rintro ⟨β, pre, post, l, q, -, ⟨ρ, hρ, hiso⟩, hW⟩
  have h0 : ∀ k, ρ.1.countP
      (fun a ↦ match a.gen with | .vertex b t => b.length + t.length == k | _ => false) = 0 := by
    intro k
    rw [cnt k _ _ (hv _ _ (Quot.eqvGen_exact hρ))]
    rfl
  cases β with
  | dotExtension =>
    let ρH : Rep (fun _ : Gen Unit Empty ↦ True) [(), ()] [(), ()] :=
      ⟨[⟨[], .vertex [(), ()] [()], []⟩, ⟨[], .vertex [()] [(), ()], []⟩],
        .cons _ (.cons _ (.nil _)), by simp⟩
    have hH : Quot.mk _ ρH ∈ ({Γ' | ∃ ρ : Rep (fun _ : Gen Unit Empty ↦ True) [(), ()] [(), ()],
        Quot.mk _ ρ = Γ' ∧ ∃ f ∈ (BasicMove.connecting.toLocalMove ()).finish,
          Relation.EqvGen Step (iGraph () ρ.1) (embed [] [] [] [] f)} :
          Set (IsotopyGraph Unit Empty (fun _ ↦ True) [(), ()] [(), ()])) := by
      refine ⟨ρH, rfl, _, rfl, ?_⟩
      have : iGraph () ρH.1 = embed [] [] [] []
          [⟨[], .vertex [(), ()] [()], []⟩, ⟨[], .vertex [()] [(), ()], []⟩] := by
        simp [ρH, tGraph, embed]
      exact this ▸ .refl _
    rw [hW] at hH
    obtain ⟨ρ', hρ', f, hfm, hiso'⟩ := hH
    simp only [WeakBasicMove.toLocalMove, BasicMove.toLocalMove, Set.mem_singleton_iff] at hfm
    subst hfm
    have h1 := cnt 1 _ _ hiso'
    have h2 := ig 1 ρ'.1
    have h3 : ρ'.1.countP
        (fun a ↦ match a.gen with | .vertex b t => b.length + t.length == 1 | _ => false) = 0 := by
      rw [cnt 1 _ _ (hv _ _ (Quot.eqvGen_exact hρ'))]
      rfl
    have h4 := he 1 pre post l q [⟨[], .vertex [] [()], [()]⟩, ⟨[], .vertex [(), ()] [()], []⟩]
    have h5 : List.countP
        (fun a : Layer Unit Empty ↦ match a.gen with
          | .vertex b t => b.length + t.length == 1 | _ => false)
        [⟨[], .vertex [] [()], [()]⟩, ⟨[], .vertex [(), ()] [()], []⟩] = 1 := rfl
    omega
  | weakAssociativity =>
    have h1 := cnt 3 _ _ hiso
    have h2 := ig 3 ρ.1
    have h4 := he 3 pre post l q (WeakBasicMove.weakAssociativity.toLocalMove ()).start
    have h5 : List.countP
        (fun a : Layer Unit Empty ↦ match a.gen with
          | .vertex b t => b.length + t.length == 3 | _ => false)
        (WeakBasicMove.weakAssociativity.toLocalMove ()).start = 2 := rfl
    have := h0 3
    omega
  | weakDotContraction =>
    have h1 := cnt 3 _ _ hiso
    have h2 := ig 3 ρ.1
    have h4 := he 3 pre post l q (WeakBasicMove.weakDotContraction.toLocalMove ()).start
    have h5 : List.countP
        (fun a : Layer Unit Empty ↦ match a.gen with
          | .vertex b t => b.length + t.length == 3 | _ => false)
        (WeakBasicMove.weakDotContraction.toLocalMove ()).start = 1 := rfl
    have := h0 3
    omega
  | needle =>
    have h1 := cnt 3 _ _ hiso
    have h2 := ig 3 ρ.1
    have h4 := he 3 pre post l q (WeakBasicMove.needle.toLocalMove ()).start
    have h5 : List.countP
        (fun a : Layer Unit Empty ↦ match a.gen with
          | .vertex b t => b.length + t.length == 3 | _ => false)
        (WeakBasicMove.needle.toLocalMove ()).start = 1 := rfl
    have := h0 3
    omega
  | doubleDotRemoval =>
    have h1 := cnt 1 _ _ hiso
    have h2 := ig 1 ρ.1
    have h4 := he 1 pre post l q (WeakBasicMove.doubleDotRemoval.toLocalMove ()).start
    have h5 : List.countP
        (fun a : Layer Unit Empty ↦ match a.gen with
          | .vertex b t => b.length + t.length == 1 | _ => false)
        (WeakBasicMove.doubleDotRemoval.toLocalMove ()).start = 2 := rfl
    have := h0 1
    omega

end IsotopyGraph

namespace CoxeterMatrix.Realization.SoergelGenerators

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {C : Type*}
  [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C] (G : P.SoergelGenerators C)
  {W : Type*} [Group W] {cs : CoxeterSystem M W} (D : P.DiagrammaticHeckeModel cs)

/-- `id_a ⊗ - ⊗ id_b` is functorial: it respects composition.
Catalogue: rt-con-maps-mu-br-i-phi-i-chi-i-between-bott-samelson-bimodules. -/
@[reassoc]
theorem wordWhisker_comp (a b : List B) {m m' m'' : List B} (f : G.wordObj m ⟶ G.wordObj m')
    (g : G.wordObj m' ⟶ G.wordObj m'') :
    G.wordWhisker a b f ≫ G.wordWhisker a b g = G.wordWhisker a b (f ≫ g) := by
  simp [wordWhisker]

/-- The start dot followed by the dot `μ` is the barbell `α_s`.
Catalogue: rt-def-birdcage. -/
theorem startDot_comp_dotWord (s : B) :
    D.gens.startDot s ≫ (ρ_ _).inv ≫ D.gens.dotWord s =
      (D.gens.box (SymmetricAlgebra.ι k _ (P.root s)) : 𝟙_ D.C ⟶ 𝟙_ D.C) := by
  simp [dotWord]
  exact D.barbell s

/-- Degenerate case: the hanging birdcage on one strand is the identity of `B_s`.
Catalogue: rt-def-hanging-birdcage. -/
theorem hangingBirdcage_zero (s : B) : G.hangingBirdcage s 0 = 𝟙 _ := rfl

/-- Unit law: a start dot on the left strand of the two-strand hanging birdcage gives the
identity of `B_s`.
Catalogue: rt-def-hanging-birdcage. -/
theorem hangingBirdcage_one_unit (s : B) :
    (ρ_ (D.gens.obj s)).hom ≫ (λ_ _).inv ≫ D.gens.startDot s ▷ D.gens.obj s ≫
      D.gens.obj s ◁ (ρ_ (D.gens.obj s)).inv ≫ D.gens.hangingBirdcage s 1 = 𝟙 _ := by
  show (ρ_ (D.gens.obj s)).hom ≫ (λ_ _).inv ≫ D.gens.startDot s ▷ D.gens.obj s ≫
      D.gens.obj s ◁ (ρ_ (D.gens.obj s)).inv ≫ D.gens.obj s ◁ 𝟙 (D.gens.obj s ⊗ 𝟙_ D.C) ≫
        D.gens.obj s ◁ (ρ_ (D.gens.obj s)).hom ≫ D.gens.merge s ≫ (ρ_ (D.gens.obj s)).inv = _
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, reassoc_of% (D.unit s),
    Iso.hom_inv_id]

/-- The birdcage on two strands is the cap `B_s B_s → R`.
Catalogue: rt-def-birdcage. -/
theorem birdcage_one (s : B) : G.birdcage s 1 = G.obj s ◁ (ρ_ (G.obj s)).hom ≫ G.cap s := by
  show (G.obj s ◁ 𝟙 (G.obj s ⊗ 𝟙_ C) ≫ G.obj s ◁ (ρ_ (G.obj s)).hom ≫ G.merge s ≫
    (ρ_ (G.obj s)).inv) ≫ (ρ_ (G.obj s)).hom ≫ G.endDot s = _
  simp [cap]

/-- Degenerate case: the birdcage on one strand (`k = 0`) is the dot `m_s` itself.
Catalogue: rt-def-birdcage. -/
theorem birdcage_zero (s : B) : G.birdcage s 0 = G.dotWord s :=
  Category.id_comp _

/-- A hanging cage whose inner morphism is empty (a bare bar) is the hanging birdcage.
Catalogue: rt-def-hanging-birdcagecage. -/
theorem hangingCage_bar (s : B) : G.hangingCage s [⟨[], 𝟙 (𝟙_ C)⟩] = G.hangingBirdcage s 1 := by
  show G.obj s ◁ (𝟙 (G.obj s ⊗ 𝟙_ C) ≫ (λ_ (G.obj s ⊗ 𝟙_ C)).inv ≫ 𝟙 (𝟙_ C) ▷ (G.obj s ⊗ 𝟙_ C) ≫
    (λ_ (G.obj s ⊗ 𝟙_ C)).hom ≫ 𝟙 (G.obj s ⊗ 𝟙_ C)) ≫ G.mergeWord s =
      G.obj s ◁ 𝟙 (G.obj s ⊗ 𝟙_ C) ≫ G.mergeWord s
  simp

/-- Degenerate case: the full birdcage with no inner dot is the dot of colour `s`.
Catalogue: rt-def-full-birdcage. -/
theorem fullBirdcage_zero (s r : B) : G.fullBirdcage s r 0 = G.dotWord s :=
  Category.id_comp _

/-- The dot of colour `s` is a birdcagecage (the start of the game).
Catalogue: rt-con-birdcagecage. -/
theorem isBirdcagecage_dotWord (s r : B) : G.IsBirdcagecage s r [s] (G.dotWord s) := by
  have h := IsBirdcagecage.cage (G := G) s r [] (fun p hp ↦ by simp at hp)
  rw [hangingCage] at h
  erw [Category.id_comp] at h
  exact h

/-- Every full birdcage of colour `s` (inner colour `r`) is a birdcagecage.
Catalogue: rt-con-birdcagecage. -/
theorem isBirdcagecage_fullBirdcage (s r : B) (k : ℕ) :
    G.IsBirdcagecage s r _ (G.fullBirdcage s r k) :=
  IsBirdcagecage.cage s r _ fun p hp ↦ by
    obtain rfl := List.eq_of_mem_replicate hp
    exact G.isBirdcagecage_dotWord r s

/-- Degenerate case: the identity of `B_s` is a hanging birdcagecage.
Catalogue: rt-def-hanging-birdcagecage. -/
theorem isHangingBirdcagecage_id (s r : B) : G.IsHangingBirdcagecage s r [s] (𝟙 _) :=
  .cage [] fun p hp ↦ by simp at hp

/-- The hanging cage of colour `s` around one dot of colour `r` is a hanging birdcagecage.
Catalogue: rt-def-hanging-birdcagecage. -/
theorem isHangingBirdcagecage_dot (s r : B) :
    G.IsHangingBirdcagecage s r _ (G.hangingCage s [⟨[r], G.dotWord r⟩]) :=
  .cage _ fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    exact G.isBirdcagecage_dotWord r s

variable {G}

/-- The replacement `r s` of a descent has the length of `t`: `|r| + 1 = |t|`.
Catalogue: rt-con-tree-ts-bott-samelson-bimodules. -/
theorem PathChoice.length_word (F : G.PathChoice cs) (t : List B) (s : B) (ht : cs.IsReduced t)
    (hs : cs.length (cs.wordProd t * cs.simple s) < cs.length (cs.wordProd t)) :
    (F.word t s).length + 1 = t.length := by
  have h := F.reduced t s ht hs
  rw [CoxeterSystem.IsReduced, F.prod t s ht hs,
    show cs.length (cs.wordProd t) = t.length from ht, List.length_append] at h
  simpa using h.symm

/-- `T_{(s)}`: the left child of the root is `()` (the dot on `s`).
Catalogue: rt-con-tree-ts-bott-samelson-bimodules. -/
theorem treeNode_left (F : G.PathChoice cs) (s : B) : (treeNode F [s] [] [false]).1 = [] := by
  simp [treeNode, treeChild, CoxeterSystem.length_simple]

/-- `T_{(s)}`: the right child of the root is `(s)`.
Catalogue: rt-con-tree-ts-bott-samelson-bimodules. -/
theorem treeNode_right (F : G.PathChoice cs) (s : B) : (treeNode F [s] [] [true]).1 = [s] := by
  simp [treeNode, treeChild, CoxeterSystem.length_simple]

/-- `T_{(s, s)}`: at `(s)(s)` the length drops, so the right child is the chosen `r s`.
Catalogue: rt-con-tree-ts-bott-samelson-bimodules. -/
theorem treeNode_descent (F : G.PathChoice cs) (s : B) :
    (treeNode F [s, s] [] [true, true]).1 = F.word [s] s ++ [s] := by
  simp [treeNode, treeChild, CoxeterSystem.length_simple, CoxeterSystem.simple_mul_simple_self]

/-- `T_{(s)}`, morphism level: the left child of the root is reached by `m_s ⊗ id_rest`.
Catalogue: rt-con-tree-ts-bott-samelson-bimodules. -/
theorem treeNode_left_hom (F : G.PathChoice cs) (s : B) (rest : List B) :
    treeNode F (s :: rest) [] [false] = ⟨[], G.wordWhisker [] rest (G.dotWord s)⟩ := by
  have h1 : cs.length (cs.wordProd []) < cs.length (cs.wordProd [] * cs.simple s) := by simp
  have key : treeChild F [] s rest false = ⟨[], G.wordWhisker [] rest (G.dotWord s)⟩ := by
    unfold treeChild
    rw [if_pos h1, if_neg (by decide)]
    exact Sigma.ext rfl (heq_of_eq (by simp))
  have h0 : treeNode F rest [] [] = ⟨[], 𝟙 _⟩ := by cases rest <;> rfl
  unfold treeNode
  rw [key, h0]
  exact Sigma.ext rfl (heq_of_eq (Category.comp_id _))

/-- `T_{(s, s)}`, morphism level: the descent edge at `(B_s)(B_s B_rest)` (right child) is the
chosen path morphism `F.hom [s] s : B_s → B_{r s}` followed by the trivalent vertex on `s s`.
Catalogue: rt-con-tree-ts-bott-samelson-bimodules. -/
theorem treeChild_descent_hom (F : G.PathChoice cs) (s : B) (rest : List B) :
    treeChild F [s] s rest true = ⟨F.word [s] s ++ [s],
      G.wordWhisker [] (s :: rest) (F.hom [s] s) ≫
        eqToHom (by simp only [List.nil_append, List.append_assoc, List.cons_append]) ≫
        G.wordWhisker (F.word [s] s) rest (G.mergeWord s)⟩ := by
  have h2 : ¬ cs.length (cs.wordProd [s]) < cs.length (cs.wordProd [s] * cs.simple s) := by
    simp [CoxeterSystem.wordProd_singleton, CoxeterSystem.length_simple]
  unfold treeChild
  rw [if_neg h2, if_pos rfl]

end CoxeterMatrix.Realization.SoergelGenerators

namespace CoxeterSystem.A1A1Model

open CoxeterMatrix.Realization.SoergelGenerators

/-- The Coxeter matrix of type `A₁ × A₁` (`I₂(2)`). -/
abbrev mA1A1 : CoxeterMatrix (Fin 2) := CoxeterMatrix.I 0

/-- The Coxeter system of type `A₁ × A₁`. -/
abbrev csA1A1 := mA1A1.toCoxeterSystem

/-- The realization of `A₁ × A₁` on `𝔥 = ℚ²`: `α_i^∨ = e_i`, `α_i = 2 x_i`. -/
def realA1A1 : mA1A1.Realization ℚ (Fin 2 → ℚ) where
  coroot i := Pi.single i 1
  root i := 2 • LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) i
  root_coroot i := by simp
  isLiftable i i' := by
    refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    fin_cases i <;> fin_cases i' <;> fin_cases j <;>
      simp [mA1A1, CoxeterMatrix.I, pow_two, Module.preReflection_apply] <;> ring
  twoColorQuantum_eq_zero s t hst _ := by
    fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst |
      simp [mA1A1, CoxeterMatrix.I, CoxeterMatrix.Realization.twoColorQuantum]

/-- The braid word of `(0, 1)` is `s₀ s₁` (`m₀₁ = 2`). -/
theorem braidWord_01 : braidWord mA1A1 0 1 = [0, 1] := rfl

/-- The braid word of `(1, 0)` is `s₁ s₀`. -/
theorem braidWord_10 : braidWord mA1A1 1 0 = [1, 0] := rfl

/-- `s₀ s₁ = s₁ s₀` in `W(A₁ × A₁)`. -/
theorem wordProd_10 : csA1A1.wordProd [1, 0] = csA1A1.wordProd [0, 1] := by
  rw [← braidWord_01, ← braidWord_10, wordProd_braidWord_eq]

/-- The simple reflections of `W(A₁ × A₁)` commute. -/
theorem simple_comm (i a : Fin 2) :
    csA1A1.simple i * csA1A1.simple a = csA1A1.simple a * csA1A1.simple i := by
  have h10 := wordProd_10
  simp only [wordProd_cons, wordProd_nil, mul_one] at h10
  fin_cases i <;> fin_cases a
  · rfl
  · exact h10.symm
  · exact h10
  · rfl

/-- Every element of `W(A₁ × A₁)` is a product of at most two simple reflections. -/
theorem exists_wordProd_length_le_two (w : mA1A1.Group) :
    ∃ ω : List (Fin 2), ω.length ≤ 2 ∧ csA1A1.wordProd ω = w := by
  obtain ⟨ω, rfl⟩ := csA1A1.wordProd_surjective w
  induction ω with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons i ω ih =>
    obtain ⟨ω', hl, he⟩ := ih
    rw [csA1A1.wordProd_cons, ← he]
    have hss := csA1A1.simple_mul_simple_self
    match ω', hl with
    | [], _ => exact ⟨[i], by simp, by simp only [wordProd_cons, wordProd_nil]⟩
    | [a], _ =>
      by_cases hia : i = a
      · subst hia
        exact ⟨[], by simp, by simp only [wordProd_cons, wordProd_nil, mul_one, hss]⟩
      · exact ⟨[i, a], by simp, by simp only [wordProd_cons, wordProd_nil]⟩
    | [a, b], _ =>
      simp only [wordProd_cons, wordProd_nil, mul_one]
      by_cases hab : a = b
      · subst hab
        exact ⟨[i], by simp, by simp only [wordProd_cons, wordProd_nil, mul_one, hss]⟩
      by_cases hia : i = a
      · subst hia
        exact ⟨[b], by simp, by simp only [wordProd_cons, wordProd_nil, mul_one,
          ← mul_assoc, hss, one_mul]⟩
      · have hib : i = b := by omega
        subst hib
        refine ⟨[a], by simp, ?_⟩
        simp only [wordProd_cons, wordProd_nil, mul_one]
        rw [← mul_assoc, simple_comm i a, mul_assoc, hss, mul_one]

/-- `s_i² = 1`, in the form `simp` leaves the simple reflections of `W(A₁ × A₁)`. -/
theorem simple_sq (i : Fin 2) : mA1A1.simple i * mA1A1.simple i = 1 :=
  csA1A1.simple_mul_simple_self i

/-- Lengths in `W(A₁ × A₁)` are at most `2`. -/
theorem length_le_two (w : mA1A1.Group) : csA1A1.length w ≤ 2 := by
  obtain ⟨ω, hl, rfl⟩ := exists_wordProd_length_le_two w
  exact (csA1A1.length_wordProd_le ω).trans hl

/-- The swap `B_s B_r → B_r B_s` on `ℚ² ⊗ (ℚ² ⊗ ℚ)`, by the symmetric braiding of
`ModuleCat ℚ`. -/
def swapV : (ModuleCat.of ℚ (Fin 2 → ℚ)) ⊗ ((ModuleCat.of ℚ (Fin 2 → ℚ)) ⊗ 𝟙_ (ModuleCat ℚ)) ⟶
    (ModuleCat.of ℚ (Fin 2 → ℚ)) ⊗ ((ModuleCat.of ℚ (Fin 2 → ℚ)) ⊗ 𝟙_ (ModuleCat ℚ)) :=
  (α_ _ _ _).inv ≫ (β_ (ModuleCat.of ℚ (Fin 2 → ℚ)) (ModuleCat.of ℚ (Fin 2 → ℚ))).hom ▷ _ ≫
    (α_ _ _ _).hom

/-- The swap exchanges the two tensor factors: `e₀ ⊗ e₁ ⊗ 1 ↦ e₁ ⊗ e₀ ⊗ 1`. -/
theorem swapV_apply :
    swapV.hom ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ))) =
      (Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  simp only [swapV, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [ModuleCat.MonoidalCategory.associator_inv_apply]
  exact ModuleCat.MonoidalCategory.associator_hom_apply (R := ℚ)
    (M := ModuleCat.of ℚ (Fin 2 → ℚ)) (N := ModuleCat.of ℚ (Fin 2 → ℚ))
    (K := 𝟙_ (ModuleCat ℚ)) _ _ (1 : ℚ)

/-- The swap is not the identity (`x₀ ⊗ x₁ ⊗ 1` separates `e₀ ⊗ e₁ ⊗ 1` from `e₁ ⊗ e₀ ⊗ 1`). -/
theorem swapV_ne_id : swapV ≠ 𝟙 _ := by
  intro h
  have key := swapV_apply
  rw [h, ModuleCat.hom_id, LinearMap.id_apply] at key
  let g : (Fin 2 → ℚ) ⊗[ℚ] ℚ →ₗ[ℚ] ℚ :=
    TensorProduct.lift ((LinearMap.mul ℚ ℚ).comp (LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) 1))
  let f : (Fin 2 → ℚ) ⊗[ℚ] ((Fin 2 → ℚ) ⊗[ℚ] ℚ) →ₗ[ℚ] ℚ :=
    TensorProduct.lift (((LinearMap.mul ℚ ℚ).comp
      (LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) 0)).compl₂ g)
  have := congrArg f key
  simp [f, g] at this

/-- `s₀ ≠ s₁` in `W(A₁ × A₁)`: they act differently on `𝔥`. -/
theorem simple_zero_ne_one : csA1A1.simple 0 ≠ csA1A1.simple 1 := by
  intro h
  have := congrArg (fun w ↦ realA1A1.representation csA1A1 w (Pi.single 0 1) 0) h
  simp only [CoxeterMatrix.Realization.representation_simple] at this
  simp [realA1A1, Module.preReflection_apply] at this

/-- `s₀ s₁` is reduced. -/
theorem isReduced_01 : csA1A1.IsReduced [0, 1] := by
  unfold CoxeterSystem.IsReduced
  have h1 : csA1A1.wordProd [0, 1] = csA1A1.wordProd [0] * csA1A1.simple 1 := by
    simp only [wordProd_cons, wordProd_nil, mul_one]
  rw [h1]
  have hl0 : csA1A1.length (csA1A1.wordProd [0]) = 1 := by
    rw [csA1A1.wordProd_singleton, csA1A1.length_simple]
  rcases csA1A1.length_mul_simple (csA1A1.wordProd [0]) 1 with h | h
  · rw [h, hl0]; rfl
  · exfalso
    rw [hl0, Nat.add_eq_right, csA1A1.length_eq_zero_iff] at h
    simp only [wordProd_cons, wordProd_nil, mul_one] at h
    apply simple_zero_ne_one
    have := congrArg (· * csA1A1.simple 1) h
    simp only [one_mul] at this
    rwa [mul_assoc, csA1A1.simple_mul_simple_self, mul_one] at this

/-- `s₁ s₀` is reduced. -/
theorem isReduced_10 : csA1A1.IsReduced [1, 0] :=
  (csA1A1.isReduced_reverse_iff [0, 1]).mpr isReduced_01

/-- The reduced expressions with a right descent, and the descent: `(s)`, `(r)` at themselves,
`(s, r)` and `(r, s)` at either letter. -/
theorem descent_cases (t : List (Fin 2)) (s : Fin 2) (ht : csA1A1.IsReduced t)
    (hs : csA1A1.length (csA1A1.wordProd t * csA1A1.simple s) <
      csA1A1.length (csA1A1.wordProd t)) :
    (t = [0] ∧ s = 0) ∨ (t = [1] ∧ s = 1) ∨ (t = [0, 1] ∧ s = 0) ∨ (t = [0, 1] ∧ s = 1) ∨
      (t = [1, 0] ∧ s = 0) ∨ (t = [1, 0] ∧ s = 1) := by
  have hlen : t.length ≤ 2 := (show csA1A1.length (csA1A1.wordProd t) = t.length from ht) ▸
    length_le_two _
  have h01 := simple_zero_ne_one
  match t, hlen with
  | [], _ => simp at hs
  | [a], _ =>
    rw [show csA1A1.length (csA1A1.wordProd [a]) = 1 from ht, Nat.lt_one_iff,
      csA1A1.length_eq_zero_iff] at hs
    have key : csA1A1.simple a = csA1A1.simple s := by
      have := congrArg (· * csA1A1.simple s) hs
      simp only [wordProd_cons, wordProd_nil, mul_one, one_mul] at this
      rwa [mul_assoc, csA1A1.simple_mul_simple_self, mul_one] at this
    fin_cases a <;> fin_cases s
    · simp
    · exact absurd key h01
    · exact absurd key.symm h01
    · simp
  | [a, b], _ =>
    fin_cases a <;> fin_cases b <;> fin_cases s <;> simp_all
    all_goals
      have := ht
      simp [CoxeterSystem.IsReduced, wordProd_cons, simple_sq] at this

/-- The `4`-valent vertices: the swap, in both orders. -/
def vertexA1A1 : (s t : Fin 2) → s ≠ t → mA1A1 s t ≠ 0 →
    (((braidWord mA1A1 s t).map fun _ ↦ ModuleCat.of ℚ (Fin 2 → ℚ)).foldr (· ⊗ ·)
        (𝟙_ (ModuleCat ℚ)) ⟶
      ((braidWord mA1A1 t s).map fun _ ↦ ModuleCat.of ℚ (Fin 2 → ℚ)).foldr (· ⊗ ·)
        (𝟙_ (ModuleCat ℚ)))
  | ⟨0, _⟩, ⟨1, _⟩, _, _ => swapV
  | ⟨1, _⟩, ⟨0, _⟩, _, _ => swapV
  | ⟨0, _⟩, ⟨0, _⟩, h, _ => absurd rfl h
  | ⟨1, _⟩, ⟨1, _⟩, h, _ => absurd rfl h

/-- Soergel generators of `A₁ × A₁` in `ModuleCat ℚ`: `B_s = B_r = ℚ²`, the `4`-valent vertex the
swap, boxes by evaluation at `0`, dots and trivalent vertices `0` (only the vertex is exercised
by the path choice). -/
noncomputable def gensA1A1 : realA1A1.SoergelGenerators (ModuleCat.{0} ℚ) where
  obj _ := ModuleCat.of ℚ (Fin 2 → ℚ)
  box := (Algebra.ofId ℚ _).comp (SymmetricAlgebra.lift 0)
  startDot _ := 0
  endDot _ := 0
  merge _ := 0
  split _ := 0
  vertex := vertexA1A1

/-- The vertex `s₀ s₁` of `Rex(s₀ s₁)`. -/
def rex01 : csA1A1.RexGraph (csA1A1.wordProd [0, 1]) := ⟨[0, 1], isReduced_01, rfl⟩

/-- The vertex `s₁ s₀` of `Rex(s₀ s₁)`. -/
def rex10 : csA1A1.RexGraph (csA1A1.wordProd [0, 1]) := ⟨[1, 0], isReduced_10, wordProd_10⟩

/-- The vertex `s₁ s₀` of `Rex(s₁ s₀)`. -/
def rex10' : csA1A1.RexGraph (csA1A1.wordProd [1, 0]) := ⟨[1, 0], isReduced_10, rfl⟩

/-- The vertex `s₀ s₁` of `Rex(s₁ s₀)`. -/
def rex01' : csA1A1.RexGraph (csA1A1.wordProd [1, 0]) :=
  ⟨[0, 1], isReduced_01, wordProd_10.symm⟩

/-- The braid move `s₀ s₁ ↦ s₁ s₀` (the `4`-valent vertex), an arrow of `Rex(s₀ s₁)`. -/
def arrow01 : rex01 ⟶ rex10 := ⟨⟨[], 0, 1, [], by decide, by decide⟩, by decide, by decide⟩

/-- The braid move `s₁ s₀ ↦ s₀ s₁`, an arrow of `Rex(s₁ s₀)`. -/
def arrow10 : rex10' ⟶ rex01' := ⟨⟨[], 1, 0, [], by decide, by decide⟩, by decide, by decide⟩

/-- The chosen morphism `B_t → B_{r s}` for `r = t` minus the letter `s`: the path morphism of the
one-edge path at `t = (s₀, s₁)`, `s = s₀` and at `t = (s₁, s₀)`, `s = s₁`; the identity when `t`
already ends in `s`; `0` elsewhere (never a descent). -/
noncomputable def pathHomA1A1 : (t : List (Fin 2)) → (s : Fin 2) →
    gensA1A1.wordObj t ⟶ gensA1A1.wordObj (t.erase s ++ [s])
  | [0, 1], 0 => gensA1A1.pathMorphism arrow01.toPath
  | [1, 0], 1 => gensA1A1.pathMorphism arrow10.toPath
  | t, s => if h : t.erase s ++ [s] = t then eqToHom (congrArg _ h.symm) else 0

/-- The path choice for `T_s` in type `A₁ × A₁`: `r = t` minus the letter `s`; at the descent
`t = (s₀, s₁)` of `s₀` (and `(s₁, s₀)` of `s₁`) the one-edge path through the `4`-valent vertex.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §6.4, unnumbered.
Catalogue: rt-con-tree-ts-bott-samelson-bimodules. -/
noncomputable def pathChoiceA1A1 : gensA1A1.PathChoice csA1A1 where
  word t s := t.erase s
  hom := pathHomA1A1
  reduced t s ht hs := by
    rcases descent_cases t s ht hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first | exact ht | exact isReduced_01 | exact isReduced_10
  prod t s ht hs := by
    rcases descent_cases t s ht hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first | rfl | exact wordProd_10 | exact wordProd_10.symm
  isPath t s ht hs := by
    rcases descent_cases t s ht hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, .nil, rfl⟩
    · exact ⟨rfl, .nil, rfl⟩
    · exact ⟨rfl, arrow01.toPath, rfl⟩
    · exact ⟨rfl, .nil, rfl⟩
    · exact ⟨rfl, .nil, rfl⟩
    · exact ⟨rfl, arrow10.toPath, rfl⟩

/-- Non-degeneracy of `pathChoiceA1A1`: at the descent `t = (s₀, s₁)` of `s₀` the expression is
`r = (s₁)` and the chosen morphism is the path morphism of the non-empty path `(s₀, s₁) → (s₁, s₀)`
of `Rex(s₀ s₁)`, whose `4`-valent vertex is not the identity.
Catalogue: rt-con-tree-ts-bott-samelson-bimodules. -/
theorem pathChoiceA1A1_descent :
    pathChoiceA1A1.word [0, 1] 0 = [1] ∧
      pathChoiceA1A1.hom [0, 1] 0 = gensA1A1.pathMorphism arrow01.toPath ∧
      gensA1A1.vertex 0 1 (by decide) (by decide) ≠ 𝟙 _ :=
  ⟨rfl, rfl, swapV_ne_id⟩

end CoxeterSystem.A1A1Model

namespace MvPolynomial

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The two two-term forms of the StartDot image agree in `B_i`:
`x_i ⊗ 1 - 1 ⊗ x_{i+1} = 1 ⊗ x_i - x_{i+1} ⊗ 1`.
Catalogue: rt-con-cupcap-trick. -/
theorem startDotImage_eq (i : Fin n) :
    startDotImage k n i = Ideal.Quotient.mk _ (1 ⊗ₜ[k] X i.castSucc - X i.succ ⊗ₜ[k] 1) := by
  rw [startDotImage, Ideal.Quotient.eq]
  refine Ideal.subset_span ⟨X i.castSucc + X i.succ, ?_, ?_⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := hg
    rw [Set.mem_singleton_iff] at hj
    subst hj
    simp [add_comm]
  · simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel

/-- Multiplication `B_i → R`, `f ⊗ g ↦ fg` (the cap side of the trick), on the quotient. -/
def parabolicMul (i : Fin n) : ParabolicTensor k n {i} →+* MvPolynomial (Fin (n + 1)) k :=
  Ideal.Quotient.lift _ (Algebra.TensorProduct.lmul' k).toRingHom fun a ha ↦ by
    refine (Ideal.span_le (I := RingHom.ker _)).mpr ?_ ha
    rintro _ ⟨f, -, rfl⟩
    simp [Algebra.TensorProduct.lmul'_apply_tmul]

/-- The StartDot image followed by multiplication is the barbell `α_i = x_i - x_{i+1}`.
Catalogue: rt-con-cupcap-trick. -/
theorem parabolicMul_startDotImage (i : Fin n) :
    parabolicMul k n i (startDotImage k n i) = X i.castSucc - X i.succ := by
  simp [parabolicMul, startDotImage, Algebra.TensorProduct.lmul'_apply_tmul]

end MvPolynomial
