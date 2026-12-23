import Canon.RepresentationTheory.Soergel.Diagrammatic.OneColor
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

universe u

open CategoryTheory MonoidalCategory IsotopyGraph

noncomputable section

namespace OneColorSanity

open CoxeterMatrix.Realization.DiagrammaticHeckeModel

/-- The cup of colour `()`. -/
def cupL : Layer Unit Empty := ⟨[], .cup (), []⟩

/-- The circle: a cup, then a cap. -/
def circle : List (Layer Unit Empty) := [cupL, ⟨[], .cap (), []⟩]

/-- Two nested circles. -/
def nested : List (Layer Unit Empty) :=
  [cupL, ⟨[()], .cup (), [()]⟩, ⟨[()], .cap (), [()]⟩, ⟨[], .cap (), []⟩]

/-- The snake `(cup ⊗ id) ≫ (id ⊗ cap)` on one strand. -/
def snake : Rep (L := Empty) (fun _ ↦ True) [()] [()] :=
  ⟨[⟨[], .cup (), [()]⟩, ⟨[()], .cap (), []⟩], .cons _ (.cons _ (.nil _)), by simp⟩

/-- The empty word on `m` strands. -/
def idRep {B : Type u} (A : Gen B Empty → Prop) (x : List B) : Rep A x x :=
  ⟨[], .nil _, by simp⟩

/-- The start dot. -/
def dotL : Layer Unit Empty := ⟨[], .vertex [] [()], []⟩

/-- A needle whose stem ends in a start dot. -/
def dottedNeedle : Rep (Gen.IsOneColor (L := Empty) ()) [] [] :=
  ⟨[dotL, ⟨[], .vertex [()] [(), ()], []⟩, ⟨[], .cap (), []⟩],
    .cons _ (.cons _ (.cons _ (.nil _))), by simp [Gen.IsOneColor, dotL]⟩

/-- The double dot. -/
def doubleDot : Rep (Gen.IsOneColor (L := Empty) ()) [] [] :=
  ⟨[dotL, ⟨[], .vertex [()] [], []⟩], .cons _ (.cons _ (.nil _)), by simp [Gen.IsOneColor, dotL]⟩

/-- The layer `id_t ⊗ (merge of colour s) ⊗ id_t` for `S = {s, t} = Fin 2` (type `A₂`), with
polynomial decoration labels: a trivalent vertex with two bottom legs and one top leg of colour
`s = 0`, between strands of colour `t = 1`. Elias–Williamson, *Soergel calculus*, Definition 4.1
and §5.1. -/
def mergeLayerA2 : Layer (Fin 2) (MvPolynomial (Fin 2) ℚ) := ⟨[1], .vertex [0, 0] [0], [1]⟩

/-- The merge layer goes from `t s s t` to `t s t`. -/
theorem mergeLayerA2_ends : mergeLayerA2.ends = ([1, 0, 0, 1], [1, 0, 1]) := rfl

/-- The associativity move of colour `s = 0` of `S = Fin 2` (type `A₂`), in `DC_1` (no
decorations): two merges on three strands, left-nested, replaced by the right-nested pair.
Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1 and Definition 4.3. -/
def associativityMoveA2 : LocalMove (Fin 2) Empty :=
  ⟨[0, 0, 0], [⟨[], .vertex [0, 0] [0], [0]⟩, ⟨[], .vertex [0, 0] [0], []⟩],
    {[⟨[0], .vertex [0, 0] [0], []⟩, ⟨[], .vertex [0, 0] [0], []⟩]}⟩

/-- It is the basic associativity move of colour `0`. -/
theorem associativityMoveA2_eq : associativityMoveA2 = BasicMove.associativity.toLocalMove 0 :=
  rfl

/-- The associativity move is not the trivial move: its start is not among its finishes. -/
theorem associativityMoveA2_start_not_mem :
    associativityMoveA2.start ∉ associativityMoveA2.finish := by
  simp [associativityMoveA2]

lemma segGraph_nil : segGraph ([] : List (Layer Unit Empty)) = ⊥ := by
  ext u v; simp [segGraph]

section Diagram

variable {B : Type u} {L : Type*}

/-- The boxes of a string diagram whose pieces are the generators `Gen B L`, typed by their ends. -/
abbrev GenBox (B : Type u) (L : Type*) (s t : List B) : Type _ := {g : Gen B L // g.ends = (s, t)}

/-- The string diagram of a word that chains from `x` to `y`. -/
def toDiagram : (ls : List (Layer B L)) → (x y : List B) → Chain ls x y →
    StringDiagram (GenBox B L) x y
  | [], x, _, hc => StringDiagram.cast rfl (by cases hc; rfl) (.id x)
  | a :: ls, _, y, hc =>
    StringDiagram.cast (by cases hc; simp [Layer.ends]) rfl
      (.layer a.left (s := a.gen.ends.1) (t := a.gen.ends.2) ⟨a.gen, rfl⟩ a.right
        (StringDiagram.cast (by simp [Layer.ends]) rfl
          (toDiagram ls a.ends.2 y (by cases hc; assumption))))

/-- Prepending a generator layer to a word from its top boundary. -/
theorem chain_cons_genBox {l r s t c : List B} (g : GenBox B L s t) {ls : List (Layer B L)}
    (h : Chain ls (l ++ t ++ r) c) : Chain (⟨l, g.1, r⟩ :: ls) (l ++ s ++ r) c := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hg
  have := Chain.cons ⟨l, g, r⟩ (by simpa [Layer.ends] using h)
  simpa [Layer.ends] using this

/-- The word of a string diagram of generators, with its chain. -/
def fromDiagram : {x y : List B} → StringDiagram (GenBox B L) x y →
    {ls : List (Layer B L) // Chain ls x y}
  | _, _, .id a => ⟨[], .nil a⟩
  | _, _, .layer l f r rest => ⟨⟨l, f.1, r⟩ :: (fromDiagram rest).1,
      chain_cons_genBox f (fromDiagram rest).2⟩

theorem fromDiagram_cast {x y x' y' : List B} (ha : x = x') (hb : y = y')
    (d : StringDiagram (GenBox B L) x y) :
    (fromDiagram (StringDiagram.cast ha hb d)).1 = (fromDiagram d).1 := by
  subst ha hb; rfl

theorem cast_toDiagram (ls : List (Layer B L)) {x x' y : List B} (ha : x = x') (h : Chain ls x y) :
    StringDiagram.cast ha rfl (toDiagram ls x y h) = toDiagram ls x' y (ha ▸ h) := by
  subst ha; rfl

theorem fromDiagram_toDiagram (ls : List (Layer B L)) (x y : List B) (h : Chain ls x y) :
    (fromDiagram (toDiagram ls x y h)).1 = ls := by
  induction ls generalizing x with
  | nil => cases h; rfl
  | cons a ls ih =>
    cases h with
    | cons _ h' =>
      simp only [toDiagram, fromDiagram_cast]
      simp only [fromDiagram]
      exact congrArg (List.cons a) ((fromDiagram_cast _ _ _).trans (ih _ _))

theorem toDiagram_fromDiagram {x y : List B} (d : StringDiagram (GenBox B L) x y)
    (h : Chain (fromDiagram d).1 x y) : toDiagram _ x y h = d := by
  induction d with
  | id a => rfl
  | layer l f r rest ih =>
    obtain ⟨g, hg⟩ := f
    obtain ⟨hs, ht⟩ := Prod.ext_iff.1 hg
    subst hs ht
    simp only [fromDiagram, toDiagram]
    erw [cast_toDiagram, ih]
    rfl

/-- A word chaining from `x` to `y` is the same thing as a `CategoryTheory.StringDiagram`
from `x` to `y` whose boxes are the generators `Gen B L`, typed by their ends. -/
def chainEquivStringDiagram (x y : List B) :
    {ls : List (Layer B L) // Chain ls x y} ≃ StringDiagram (GenBox B L) x y where
  toFun p := toDiagram p.1 x y p.2
  invFun := fromDiagram
  left_inv p := Subtype.ext (fromDiagram_toDiagram p.1 x y p.2)
  right_inv d := toDiagram_fromDiagram d _

end Diagram

/-- The cup has bottom boundary `[]` and top boundary `[(), ()]`. -/
theorem chain_cup : Chain [cupL] [] [(), ()] := .cons _ (.nil _)

/-- The cup does not have top boundary a single point. -/
theorem not_chain_cup : ¬ Chain [cupL] [] [()] := by
  intro h; cases h with | cons _ h' => cases h'

/-- The zigzag: the snake is isotopic to the identity strand. -/
theorem snake_eq_id :
    (Quot.mk _ snake : IsotopyGraph Unit Empty (fun _ ↦ True) [()] [()]) = Quot.mk _ (idRep _ _) :=
  Quot.sound ⟨[], [], _, _, .zigzagRight [] [] (), rfl, rfl⟩

/-- The circle as a closed walk `cup → left arc → cap → right arc → cup` of `segGraph`. -/
def circleWalk : (segGraph circle).Walk (.inr 0) (.inr 0) :=
  .cons ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inr ⟨0, _, rfl, Or.inr (Or.inr (Or.inr ⟨0, by decide, rfl, rfl⟩))⟩⟩) <|
  .cons (v := .inr 1) ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inl ⟨1, _, rfl, Or.inr (Or.inr (Or.inl ⟨0, by decide, rfl, rfl⟩))⟩⟩) <|
  .cons (v := .inl (1, 1)) ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inr ⟨1, _, rfl, Or.inr (Or.inr (Or.inl ⟨1, by decide, rfl, rfl⟩))⟩⟩) <|
  .cons ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inl ⟨0, _, rfl, Or.inr (Or.inr (Or.inr ⟨1, by decide, rfl, rfl⟩))⟩⟩) .nil

/-- The empty circle is a minimal cycle, and its inside is the single gap inside the cup. -/
theorem circle_isMinimalCycle : IsMinimalCycle [] circle circleWalk ∧
    cycleInside [] circle circleWalk = {(1, 1)} := by
  have key : cycleInside [] circle circleWalk = {(1, 1)} := by
    ext ⟨i, p⟩
    rw [Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hi, hp, hodd⟩
      have hi' : i ≤ 2 := hi
      have hp' : p ≤ 2 := by
        interval_cases i <;> simp [levelLen, circle, cupL, Layer.ends, Gen.ends] at hp <;> omega
      interval_cases i <;> interval_cases p <;>
        first | exact ⟨rfl, rfl⟩ | (exfalso; revert hodd; decide)
    · rintro ⟨rfl, rfl⟩; exact ⟨by decide, by decide, by decide⟩
  refine ⟨⟨?_, ?_⟩, key⟩
  · exact by
      rw [circleWalk, SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
      refine ⟨by decide, fun h ↦ ?_, by decide⟩
      cases h
  rw [key]; rintro g rfl g' rfl; rfl

/-- The outer circle of two nested circles. -/
def outerWalk : (segGraph nested).Walk (.inr 0) (.inr 0) :=
  .cons ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inr ⟨0, _, rfl, Or.inr (Or.inr (Or.inr ⟨0, by decide, rfl, rfl⟩))⟩⟩) <|
  .cons (v := .inl (2, 0)) ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inl ⟨1, _, rfl, Or.inl ⟨0, by decide, rfl, rfl⟩⟩⟩) <|
  .cons (v := .inl (3, 0)) ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inl ⟨2, _, rfl, Or.inl ⟨0, by decide, rfl, rfl⟩⟩⟩) <|
  .cons (v := .inr 3) ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inl ⟨3, _, rfl, Or.inr (Or.inr (Or.inl ⟨0, by decide, rfl, rfl⟩))⟩⟩) <|
  .cons (v := .inl (3, 1)) ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inr ⟨3, _, rfl, Or.inr (Or.inr (Or.inl ⟨1, by decide, rfl, rfl⟩))⟩⟩) <|
  .cons (v := .inl (2, 3)) ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inr ⟨2, _, rfl, Or.inr (Or.inl ⟨0, by decide, rfl, rfl⟩)⟩⟩) <|
  .cons (v := .inl (1, 1)) ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inr ⟨1, _, rfl, Or.inr (Or.inl ⟨0, by decide, rfl, rfl⟩)⟩⟩) <|
  .cons ((SimpleGraph.fromRel_adj _ _ _).2 ⟨by simp,
      Or.inl ⟨0, _, rfl, Or.inr (Or.inr (Or.inr ⟨1, by decide, rfl, rfl⟩))⟩⟩) .nil

/-- The outer of two nested circles is a cycle but not minimal: the annulus gap `(2, 1)` and the
inner disc gap `(2, 2)` are both inside it and lie in different regions. -/
theorem outer_not_isMinimalCycle : outerWalk.IsCycle ∧ ¬ IsMinimalCycle [] nested outerWalk := by
  refine ⟨?_, fun ⟨_, h⟩ ↦ ?_⟩
  · exact by
      rw [outerWalk, SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
      refine ⟨by decide, fun h ↦ ?_, by decide⟩
      cases h
  have key : ∀ v, ¬ (regionGraph nested).Adj (2, 2) v := by
    intro v hv
    rw [regionGraph, SimpleGraph.fromRel_adj] at hv
    obtain ⟨-, ⟨i, a, hi, ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩⟩ |
      ⟨i, a, hi, ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩⟩⟩ := hv <;>
    rcases i with _ | _ | _ | _ | i <;> simp [nested, cupL] at hi <;> subst hi <;>
      simp [Gen.ends, Prod.ext_iff] at hp h1 h2 <;> omega
  obtain ⟨w⟩ := (h (2, 1) ⟨by decide, by decide, by decide⟩ (2, 2)
    ⟨by decide, by decide, by decide⟩).symm
  cases w with
  | cons hadj _ => exact key _ hadj

/-- For `m = 2` boundary lines the simple tree is a single strand with no vertex. -/
theorem strand_isSimpleTree :
    OneColorIsotopyGraph.IsSimpleTree (Quot.mk _ (idRep _ _) : OneColorIsotopyGraph () 1 1) := by
  refine ⟨idRep _ _, rfl, ?_⟩
  simp only [IsSimpleTreeRep, idRep, List.length_replicate, segGraph_nil]
  refine ⟨by simp, ?_, SimpleGraph.isAcyclic_bot⟩
  rintro (⟨i, p⟩ | i) (⟨j, q⟩ | j) hu hv <;> simp [levelLen] at hu hv
  obtain ⟨rfl, hp⟩ := hu; obtain ⟨rfl, hq⟩ := hv
  simp at hp hq; subst hp hq; exact SimpleGraph.Reachable.refl _

/-- Two parallel strands (four boundary lines) are not a simple tree: they are disconnected. -/
theorem two_strands_not_simpleTree :
    ¬ IsSimpleTreeRep [(), ()] [(), ()] ([] : List (Layer Unit Empty)) := by
  rintro ⟨-, hconn, -⟩
  have := hconn (.inl (0, 0)) (.inl (0, 1)) (by simp [levelLen]) (by simp [levelLen])
  simp [segGraph_nil] at this

/-- A strand with a dot attached by a trivalent vertex (two boundary lines) is not a simple tree:
its dot is not trivalent. -/
theorem dotted_strand_not_simpleTree : ¬ IsSimpleTreeRep [()] [()]
    ([⟨[], .vertex [] [()], [()]⟩, ⟨[], .vertex [(), ()] [()], []⟩] : List (Layer Unit Empty)) := by
  rintro ⟨htri, -, -⟩
  have := htri _ (List.mem_cons_self ..) [] [()] rfl
  simp at this

/-- With no boundary the simple tree is empty: the circle is not one. -/
theorem circle_not_simpleTree : ¬ IsSimpleTreeRep [] [] circle := by
  simp [IsSimpleTreeRep, circle]

/-- The needle move applied to a needle with a dot at the bottom of its stem gives exactly
the double dot. -/
theorem needle_dottedNeedle : (BasicMove.needle.toLocalMove ()).IsResult
    (Quot.mk _ dottedNeedle : OneColorIsotopyGraph () 0 0) {Quot.mk _ doubleDot} := by
  refine ⟨[dotL], [], [], [], .cons _ (.nil _), ⟨dottedNeedle, rfl, rfl⟩, ?_⟩
  ext Γ
  constructor
  · intro hΓ
    obtain rfl : Γ = Quot.mk _ (doubleDot) := hΓ
    exact ⟨_, rfl, doubleDot, rfl, rfl⟩
  · rintro ⟨f, hf, ρ, rfl, hρ⟩
    obtain rfl := hf
    exact congrArg (Quot.mk _) (Subtype.ext hρ : ρ = doubleDot)

/-- Double dot removal applied to the double dot gives exactly the empty graph. -/
theorem doubleDotRemoval_doubleDot : (BasicMove.doubleDotRemoval.toLocalMove ()).IsResult
    (Quot.mk _ doubleDot : OneColorIsotopyGraph () 0 0) {Quot.mk _ (idRep _ _)} := by
  refine ⟨[], [], [], [], .nil _, ⟨doubleDot, rfl, rfl⟩, ?_⟩
  ext Γ
  constructor
  · intro hΓ
    obtain rfl : Γ = Quot.mk _ (idRep _ _) := hΓ
    exact ⟨_, rfl, idRep _ _, rfl, rfl⟩
  · rintro ⟨f, hf, ρ, rfl, hρ⟩
    obtain rfl := hf
    exact congrArg (Quot.mk _) (Subtype.ext hρ : ρ = idRep _ _)

/-- A broken version breaks at least one edge: the Start of weak associativity is not among its
Finishes (breaking lengthens the word, so no chain of breaks returns it). -/
theorem start_not_mem_weakAssociativity :
    (BasicMove.associativity.toLocalMove ()).start ∉
      (WeakBasicMove.weakAssociativity.toLocalMove ()).finish := by
  simp only [WeakBasicMove.toLocalMove, LocalMove.weaken, Set.mem_union, Set.mem_ofPred_eq,
    not_or]
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun w : List (Layer Unit Empty) ↦ w.head?.map Layer.left) h
    simp [BasicMove.toLocalMove] at this
  · intro h
    have hl := h.lift List.length (p := (· < ·)) (by
      rintro a b ⟨pre, post, l, r, rfl, rfl⟩
      show _ < _
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)
    rw [Relation.transGen_eq_self] at hl
    exact lt_irrefl _ hl

/-- Weak dot contraction may return its Start with the dot's edge broken. -/
theorem weakDotContraction_broken :
    [⟨[], .vertex [] [()], [()]⟩, ⟨[], .vertex [()] [], [()]⟩, ⟨[], .vertex [] [()], [()]⟩,
      ⟨[], .vertex [(), ()] [()], []⟩] ∈ (WeakBasicMove.weakDotContraction.toLocalMove ()).finish :=
  Or.inr (.single ⟨[⟨[], .vertex [] [()], [()]⟩], [⟨[], .vertex [(), ()] [()], []⟩], [], [()],
    rfl, rfl⟩)

section Category

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W} (D : P.DiagrammaticHeckeModel cs) (s : B)

/-- The empty set underlies the zero morphism (linear combinations, not single graphs). -/
theorem underlies_empty_zero (m n : ℕ) : D.Underlies s (∅ : Set (OneColorIsotopyGraph s m n)) 0 :=
  Submodule.zero_mem _

/-- The empty word on `m` strands gives the identity of `B_{s^m}`. -/
theorem isGivenBy_id (m : ℕ) :
    D.IsGivenBy s (Quot.mk _ (idRep _ _) : OneColorIsotopyGraph s m m) (𝟙 _) :=
  ⟨_, rfl, [], .id _, rfl, .nil _, by
    simp only [evalDiagram, CoxeterMatrix.PlanarGraph.eval, StringDiagram.eval, Category.id_comp]
    erw [eqToHom_trans, eqToHom_refl]⟩

/-- The empty graph underlies every polynomial box `f : 𝟙 → 𝟙` (polynomials in regions). -/
theorem underlies_box (f : SymmetricAlgebra k (Module.Dual k h)) :
    D.Underlies s {(Quot.mk _ (idRep _ _) : OneColorIsotopyGraph s 0 0)}
      (D.gens.box f : D.word [] ⟶ D.word []) := by
  apply Submodule.subset_span
  refine ⟨_, rfl, idRep _ _, rfl, [⟨[], .deco f, []⟩], _, rfl, .cons _ (.deco f) (.nil _), ?_⟩
  simp [evalDiagram, CoxeterMatrix.PlanarGraph.eval, StringDiagram.eval,
    StringDiagram.whiskerLeft, StringDiagram.whiskerRight, StringDiagram.comp,
    StringDiagram.cast, StringDiagram.layerHom, StringDiagram.tensorWordAppend,
    CoxeterMatrix.GraphPiece.eval, word, StringDiagram.tensorWord, unitors_equal,
    unitors_inv_equal]
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A graph reduces to any set containing it. -/
theorem reducesTo_insert {m n : ℕ} (Γ : OneColorIsotopyGraph s m n)
    (S : Set (OneColorIsotopyGraph s m n)) :
    D.ReducesTo s Γ (insert Γ S) := by
  intro φ hφ
  refine Submodule.span_mono ?_ hφ
  rintro ψ ⟨Γ', hΓ', hψ⟩
  rw [Set.mem_singleton_iff] at hΓ'
  exact ⟨Γ', hΓ' ▸ Set.mem_insert _ _, hψ⟩

/-- Reduction is transitive. -/
theorem reducesTo_trans {m n : ℕ} {Γ : OneColorIsotopyGraph s m n}
    {S S' : Set (OneColorIsotopyGraph s m n)}
    (h : D.ReducesTo s Γ S) (h' : ∀ Γ' ∈ S, D.ReducesTo s Γ' S') : D.ReducesTo s Γ S' := by
  intro φ hφ
  refine Submodule.span_le.2 ?_ (h φ hφ)
  rintro ψ ⟨Γ', hΓ', hψ⟩
  have hψ' : ψ ∈ {ψ | ∃ Γ ∈ ({Γ'} : Set (OneColorIsotopyGraph s m n)), D.IsGivenBy s Γ ψ} :=
    ⟨Γ', rfl, hψ⟩
  exact h' Γ' hΓ' ψ (Submodule.subset_span hψ')

/-- The trivial move (Finish = Start) is a reduction move. -/
theorem isReductionMove_trivial (src : List B) (m : List (Layer B Empty)) :
    D.IsReductionMove s ⟨src, m, {m}⟩ := by
  rintro a b Γ T ⟨pre, post, l, q, -, ⟨ρ, hρ, hρ'⟩, rfl⟩ φ hφ
  refine Submodule.span_mono ?_ hφ
  rintro ψ ⟨Γ', hΓ', hψ⟩
  refine ⟨Γ', ?_, hψ⟩
  rw [Set.mem_singleton_iff.1 hΓ']
  exact ⟨m, rfl, ρ, hρ, hρ'⟩

/-- The deleting move (empty Start, no Finish) is not a reduction move in a `D` whose empty word
has non-zero identity: the empty graph gives `𝟙`, which the empty set does not underlie. -/
theorem not_isReductionMove_deleting (h0 : (𝟙 (D.word []) : D.word [] ⟶ D.word []) ≠ 0) :
    ¬ D.IsReductionMove s (⟨[], [], ∅⟩ : LocalMove B Empty) := by
  intro hμ
  have hres : (⟨[], [], ∅⟩ : LocalMove B Empty).IsResult
      (Quot.mk _ (idRep _ _) : OneColorIsotopyGraph s 0 0) ∅ :=
    ⟨[], [], [], [], .nil _, ⟨idRep _ _, rfl, rfl⟩, Set.ext fun _ ↦ by simp; exact fun h ↦ h⟩
  have h := hμ 0 0 _ _ hres (𝟙 _) (Submodule.subset_span ⟨_, rfl, isGivenBy_id D s 0⟩)
  refine h0 ?_
  simpa [Underlies] using h

end Category

end OneColorSanity

end

