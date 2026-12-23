/-
Checks of the signatures of B2 webs.
-/
import Canon.Skein.Spider.B2Signature
import Canon.Skein.Spider.B2Web
import Canon.Skein.Spider.RankTwo
import Canon.Lemmas.Skein.Spider.B2.Corners

/-!
# The signatures of B2 webs: examples and the parity of single strands

A vertex joins two single strands and a double one in each of its positions, the tetravalent one
four single strands.  Every web keeps the parity of the number of single strands, so no web joins
nothing to a single and a double strand.  The combination that the tetravalent shape stands for is
the same read from each of its four legs, which is why turning fixes the shape, and it satisfies
the source's relation for two such vertices on a common pair of arcs.  The trivalent vertices are
the generator of `Kuperberg.b2Spider` in its positions.
-/

namespace Skein.B2.SignatureSanity

open PlanarWebSignature PresentedBicategory

/-- The strands are unoriented and of two kinds. -/
theorem dual_eq : (∀ c : signature.Colour, signature.dual c = c) ∧
    Strand.single ≠ Strand.double ∧ (∀ c : signature.Colour, c = .single ∨ c = .double) := by
  decide

/-- The three positions of the vertex, each the turn of the one before. -/
theorem vertex_web :
    signature.IsWeb [] [.single, .single, .double] [([], .vertex (0 : Fin 3), [])] ∧
      signature.IsWeb [] [.single, .double, .single] [([], .vertex (1 : Fin 3), [])] ∧
        signature.IsWeb [] [.double, .single, .single] [([], .vertex (2 : Fin 3), [])] := by
  refine ⟨?_, ?_, ?_⟩ <;> (repeat' constructor)

/-- There are no other vertices: three positions of one trivalent vertex, told apart by their legs
and each a turn of the next, and with them, in the pictures of basis webs, one tetravalent
vertex. -/
theorem vertex_census :
    Fintype.card signature.Vertex = 3 ∧
      (∀ i : signature.Vertex, signature.legs i = [.single, .single, .double] ∨
        signature.legs i = [.single, .double, .single] ∨
          signature.legs i = [.double, .single, .single]) ∧
        (∀ i j : signature.Vertex, signature.legs i = signature.legs j → i = j) ∧
          (∀ i j : signature.Vertex, signature.turn i = j ∨
            signature.turn (signature.turn i) = j ∨ i = j) ∧
            Fintype.card extendedSignature.Vertex = 4 := by
  decide

/-- A position of the trivalent vertex is known from its legs. -/
theorem legs_injective (i j : signature.Vertex) (h : signature.legs i = signature.legs j) :
    i = j :=
  vertex_census.2.2.1 i j h

/-- The tetravalent vertex has four single legs, and the trivalent ones are those of the webs. -/
theorem extended_legs :
    extendedSignature.legs none = [.single, .single, .single, .single] ∧
      (∀ i : Fin 3, extendedSignature.legs (some i) = signature.legs i) ∧
        extendedSignature.turn none = none := by
  decide

/-- A tetravalent vertex with its four legs upwards, its turn by bending the first leg over to the
last place, and two trivalent vertices whose double edge is closed, all with the same four single
ends. -/
theorem cross_web :
    extendedSignature.IsWeb [] [.single, .single, .single, .single]
        [([], .vertex none, [])] ∧
      extendedSignature.IsWeb [] [.single, .single, .single, .single]
          [([], .cup .single, []), ([.single], .vertex none, [.single]),
            ([], .cap .single, [.single, .single, .single, .single])] ∧
        extendedSignature.IsWeb [] [.single, .single, .single, .single]
          [([], .vertex (some 0), []), ([.single, .single, .double], .vertex (some 2), []),
            ([.single, .single], .cap .double, [.single, .single])] := by
  refine ⟨?_, ?_, ?_⟩ <;> (repeat' constructor)

/-- The number of single strands in a word, modulo two. -/
def parity (s : List Strand) : Bool :=
  s.foldr (fun c b => xor (!c) b) false

/-- The parity of a concatenation. -/
theorem parity_append (s t : List Strand) : parity (s ++ t) = xor (parity s) (parity t) := by
  induction s with
  | nil => simp [parity]
  | cons c s ih => simp_all [parity]

/-- A web keeps the parity of the number of single strands. -/
theorem parity_eq {s t : List extendedSignature.Colour} {d : List extendedSignature.Layer}
    (h : extendedSignature.IsWeb s t d) : parity s = parity t := by
  induction d generalizing s with
  | nil => rw [isDiag_nil_iff.1 h]
  | cons x d ih =>
    obtain ⟨l, p, r⟩ := x
    obtain ⟨-, -, hs, hd⟩ := h
    refine Eq.trans ?_ (ih hd)
    subst hs
    have hp : parity p.dom = parity p.cod := by
      rcases p with c | c | (_ | i)
      · cases c <;> rfl
      · cases c <;> rfl
      · rfl
      · fin_cases i <;> rfl
    simp [parity_append, hp]

/-- No web joins nothing to a single and a double strand. -/
theorem not_isWeb_pair (d : List extendedSignature.Layer) :
    ¬ extendedSignature.IsWeb [] [Strand.single, Strand.double] d := fun h =>
  absurd (parity_eq h) (by decide)

open QuantumGroup

variable {K : Type} [CommRing K] (v : Kˣ)

/-- The cup at which a combination is turned. -/
theorem turnCup_mem : layer (S := signature) K [] (.cup Strand.single) [] ∈
    webSpan K (S := signature) [] [Strand.single, Strand.single] :=
  PlanarWebCategory.layer_mem_webSpan rfl rfl

/-- The cap at which a combination is turned. -/
theorem turnCap_mem : layer (S := signature) K [] (.cap Strand.single)
      [Strand.single, Strand.single, Strand.single, Strand.single] ∈
    webSpan K (S := signature)
      [Strand.single, Strand.single, Strand.single, Strand.single, Strand.single, Strand.single]
      [Strand.single, Strand.single, Strand.single, Strand.single] :=
  PlanarWebCategory.layer_mem_webSpan rfl rfl

/-- A combination on four single legs stays one when its first end is bent over. -/
theorem rotated_mem {m : signature.Diagram K}
    (h : m ∈ webSpan K (S := signature) []
      [Strand.single, Strand.single, Strand.single, Strand.single]) :
    rotated K m ∈
      webSpan K (S := signature) [] [Strand.single, Strand.single, Strand.single, Strand.single] := by
  have hw := whisk_mem_cells (a := ()) [Strand.single] [Strand.single] h
  exact mul_mem_cells (mul_mem_cells (turnCup_mem (K := K)) hw) (turnCap_mem (K := K))

/-- Turning respects equality in the spider. -/
theorem rotated_diagEq {m n : signature.Diagram K}
    (h : PlanarWebCategory.DiagEq (relations v) []
      [Strand.single, Strand.single, Strand.single, Strand.single] m n) :
    PlanarWebCategory.DiagEq (relations v) []
      [Strand.single, Strand.single, Strand.single, Strand.single] (rotated K m) (rotated K n) := by
  have hw := h.whisk [Strand.single] [Strand.single]
  exact ((PlanarWebCategory.DiagEq.refl (turnCup_mem (K := K))).mul hw).mul
    (PlanarWebCategory.DiagEq.refl (turnCap_mem (K := K)))

/-- **Turning may fix the tetravalent shape.**  Bending the first leg of the combination that the
shape `none` stands for over to the last place gives, in the spider, the combination of the turned
shape. -/
theorem shape_turn_value :
    PlanarWebCategory.DiagEq (relations v) [] [.single, .single, .single, .single]
      (rotated K (expandPiece K (.vertex none)))
      (expandPiece K (.vertex (extendedSignature.turn none))) := by
  refine PlanarWebCategory.diagEq_of_rel ?_ (rotated_mem (expandPiece_mem (K := K) (.vertex none)))
    (expandPiece_mem (K := K) (.vertex none))
  exact Relation.flip

/-- The value of the shape is the same from each of its four legs. -/
theorem shape_turns_value : ∀ i : ℕ,
    PlanarWebCategory.DiagEq (relations v) [] [.single, .single, .single, .single]
      ((rotated K)^[i] (expandPiece K (.vertex none)))
      (expandPiece K (.vertex (extendedSignature.turn^[i] none)))
  | 0 => PlanarWebCategory.DiagEq.refl (expandPiece_mem (K := K) (.vertex none))
  | i + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_fixed (show extendedSignature.turn none =
      none from rfl)]
    have h := shape_turns_value i
    rw [Function.iterate_fixed (show extendedSignature.turn none = none from rfl)] at h
    exact (rotated_diagEq v h).trans (shape_turn_value v)

/-- Two tetravalent shapes joined by two arcs are, as on p.15 with `q = v ^ 2`, `-[2]²` times one
shape less `q² + 2q + 2 + 2q⁻¹ + q⁻²` times two arcs, the last number being `[2]²` less the value
of a single loop. -/
theorem shape_bigon :
    PlanarWebCategory.DiagEq (relations v) [] [.single, .single, .single, .single]
      (expand K (bigonFaceLayers true true))
      (-(qInt v 2 ^ 2) • expandPiece K (.vertex none) -
        (qInt v 2 ^ 2 + loopValue v) • layerProd K aLayers) := by
  have e : expand K (bigonFaceLayers true true) = face K [Strand.single, Strand.single]
      [Strand.single, Strand.single] (crossWeb K) (crossWeb K)
      (slab K [] (.cap Strand.single) []) := by
    simp [expand, expandPiece, bigonFaceLayers, cornerVertex, cornerOuter, face, layer,
      whisk_whisk, map_mul]
  rw [e]
  exact crossWeb_bigon v

end Skein.B2.SignatureSanity

namespace ComplementaryLemmas.B2Signature

open Skein.B2

/-- The vertices of B2 webs are the generator of `Kuperberg.b2Spider` in its positions: a word is
the legs of a vertex exactly when a rotation of it is the string of that generator. -/
theorem exists_legs_eq_iff (s : List Strand) :
    (∃ i, signature.legs i = s) ↔ ∃ n, Nonempty (Kuperberg.B2Vertex (FreeMonoid.ofList
      ((s.rotate n).map fun c => if c = .single then .one else .two))) := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    exacts [⟨0, ⟨⟨rfl⟩⟩⟩, ⟨2, ⟨⟨rfl⟩⟩⟩, ⟨1, ⟨⟨rfl⟩⟩⟩]
  · rintro ⟨n, ⟨⟨h⟩⟩⟩
    have hc : Function.Injective fun c : Strand =>
        if c = .single then Kuperberg.B2G2Label.one else .two := by decide
    have hs : s.rotate n = [.single, .single, .double] :=
      List.map_injective_iff.2 hc (FreeMonoid.ofList.injective h)
    obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.1 (List.IsRotated.symm ⟨n, hs⟩)
    change k ≤ 3 at hk
    interval_cases k
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩]

end ComplementaryLemmas.B2Signature
