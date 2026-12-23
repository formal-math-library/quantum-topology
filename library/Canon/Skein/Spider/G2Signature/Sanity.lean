/-
Checks of the signature of G2 webs.
-/
import Canon.Skein.Spider.G2Signature
import Canon.Skein.Spider.G2Web
import Canon.Lemmas.Skein.Spider.G2.Classification
import Canon.Lemmas.Skein.Spider.G2.Assembly
import Canon.Lemmas.WebCategory.Invariants
import Mathlib.Analysis.Complex.Basic

/-!
# The signatures of G2 webs: examples

All webs have two kinds of unoriented strands, the vertex on three single strands without
distinguished leg and the vertex with one double strand in its three positions.  The webs of single
strands have one kind of strand and one vertex.  A square
and a theta web are built; in every web the numbers of ends and of vertices have an even sum,
which is the handshake count of trivalent graphs.
The webs on one strand type without loops and without faces of fewer than six sides, and so the
webs that are left when the double edges have been removed, are counted: with `k = 0, …, 6` ends
they are `1, 0, 1, 1, 4, 10, 35`, the dimensions of the invariants of the tensor powers of the
seven-dimensional module.
-/

namespace Skein.G2.SignatureSanity

open PlanarWebSignature PresentedBicategory QuantumGroup

/-- A vertex is a web from nothing to three strands, a cup one to two. -/
theorem vertex_web :
    singleSignature.IsWeb [] [(), (), ()] [([], .vertex (), [])] ∧
      singleSignature.IsWeb [] [(), ()] [([], .cup (), [])] := by
  constructor <;> (repeat' constructor)

/-- The strand is its own dual and the vertex has no first leg. -/
theorem dual_turn : (∀ c : singleSignature.Colour, singleSignature.dual c = c) ∧
    (∀ w : singleSignature.Vertex, singleSignature.turn w = w ∧ (singleSignature.legs w).length = 3) :=
  ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The word of `k` strands has `k` letters. -/
theorem length_strands (k : ℕ) : (strands k).length = k := List.length_replicate

/-- There is only one kind of strand and only one kind of vertex. -/
theorem one_kind : (∀ c c' : singleSignature.Colour, c = c') ∧ ∀ w w' : singleSignature.Vertex, w = w' :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The two trivalent vertices of a theta web close up without ends, and a square carries one
leg at each of its four corners. -/
theorem theta_square_web :
    singleSignature.IsWeb [] [] [([], .vertex (), []), (strands 3, .vertex (), []),
        (strands 2, .cap (), strands 2), ([()], .cap (), [()]), ([], .cap (), [])] ∧
      singleSignature.IsWeb [] (strands 4) [([], .vertex (), []), (strands 3, .vertex (), []),
        (strands 2, .cap (), strands 2), (strands 2, .vertex (), strands 2),
        ([()], .cap (), strands 4), (strands 3, .vertex (), strands 2),
        (strands 2, .cap (), strands 4), (strands 3, .cap (), [()])] := by
  constructor <;> (repeat' constructor)

/-- In a web of trivalent vertices the ends and the vertices together are even in number. -/
theorem ends_add_vertexCount_even : ∀ (d : List singleSignature.Layer) {s t : List singleSignature.Colour},
    singleSignature.IsWeb s t d → Even (s.length + t.length + vertexCount d)
  | [], s, t, h => by
    obtain rfl := isDiag_nil_iff.1 h
    exact ⟨s.length, by simp [vertexCount]⟩
  | (a, p, b) :: d, s, t, h => by
    obtain ⟨hs, hd⟩ : s = a ++ p.dom ++ b ∧ singleSignature.IsWeb (a ++ p.cod ++ b) t d := by
      simpa [isDiag_cons_iff] using h
    obtain ⟨k, hk⟩ := ends_add_vertexCount_even d hd
    subst hs
    rcases p with c | c | w
    · refine ⟨k - 1, ?_⟩
      simp [vertexCount, Piece.vertexNumber, Piece.dom, Piece.cod] at hk ⊢
      omega
    · refine ⟨k + 1, ?_⟩
      simp [vertexCount, Piece.vertexNumber, Piece.dom, Piece.cod] at hk ⊢
      omega
    · refine ⟨k - 1, ?_⟩
      simp [vertexCount, Piece.vertexNumber, Piece.dom, Piece.cod] at hk ⊢
      omega

/-- No web has an odd number of ends and no vertex, and a single vertex needs an odd number. -/
theorem no_strand_end : ¬ singleSignature.IsWeb [] (strands 3) [] ∧
    ∀ d, singleSignature.IsWeb [] (strands 3) d → Odd (vertexCount d) := by
  refine ⟨fun h => by simpa using isDiag_nil_iff.1 h, fun d h => ?_⟩
  obtain ⟨k, hk⟩ := ends_add_vertexCount_even d h
  simp at hk
  exact ⟨k - 2, by omega⟩

/-- **One layer.**  Exactly one web of one layer has two ends above and none below, the cup, and
exactly one has three, the vertex; none has another number of ends.  Vertices of two or four
legs, two kinds of vertex or oriented strands would each change this. -/
theorem one_layer_webs :
    (∃! x, singleSignature.IsWeb [] (strands 2) [x]) ∧ (∃! x, singleSignature.IsWeb [] (strands 3) [x]) ∧
      ∀ k, k ≠ 2 → k ≠ 3 → ∀ x, ¬ singleSignature.IsWeb [] (strands k) [x] := by
  have key : ∀ (k : ℕ) (x : singleSignature.Layer), singleSignature.IsWeb [] (strands k) [x] →
      (k = 2 ∧ x = ([], .cup (), [])) ∨ (k = 3 ∧ x = ([], .vertex (), [])) := by
    rintro k ⟨a, p, b⟩ h
    obtain ⟨hs, hd⟩ : [] = a ++ p.dom ++ b ∧ singleSignature.IsWeb (a ++ p.cod ++ b) (strands k) [] := by
      simpa [isDiag_cons_iff] using h
    obtain ⟨⟨rfl, hp⟩, rfl⟩ := (by simpa [List.append_eq_nil_iff, and_assoc] using hs.symm :
      (a = [] ∧ p.dom = []) ∧ b = [])
    have hk := congrArg List.length (isDiag_nil_iff.1 hd)
    rcases p with c | c | w
    · simp [Piece.cod] at hk
      exact Or.inl ⟨by omega, rfl⟩
    · simp [Piece.dom] at hp
    · simp [Piece.cod] at hk
      exact Or.inr ⟨by omega, rfl⟩
  refine ⟨⟨([], .cup (), []), by repeat' constructor, fun x hx => ?_⟩,
    ⟨([], .vertex (), []), by repeat' constructor, fun x hx => ?_⟩, fun k h2 h3 x hx => ?_⟩
  · rcases key 2 x hx with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · omega
  · rcases key 3 x hx with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  · rcases key k x hx with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- The weight paths with `k` steps from `w` back to zero. -/
def returns : ℕ → ℤ × ℤ → List (List Label)
  | 0, w => if w = 0 then [[]] else []
  | k + 1, w => (List.finRange 7).flatMap fun e =>
      if 0 ≤ w + wt e ∧ (e = 3 → 0 < w.1) then (returns k (w + wt e)).map (e :: ·) else []

/-- The list holds exactly the paths. -/
theorem mem_returns : ∀ (k : ℕ) (w : ℤ × ℤ) (π : List Label),
    π ∈ returns k w ↔ Fits w π 0 ∧ π.length = k
  | 0, w, π => by
    rcases π with _ | ⟨e, π⟩ <;> by_cases hw : w = 0 <;> simp [returns, Fits, hw]
  | k + 1, w, [] => by
    simp only [returns, List.mem_flatMap, List.length_nil]
    constructor
    · rintro ⟨e, -, h⟩
      split at h <;> simp at h
    · exact fun h => absurd h.2 k.succ_ne_zero.symm
  | k + 1, w, e :: π => by
    simp only [returns, List.mem_flatMap, List.mem_finRange, true_and, List.length_cons,
      Nat.add_right_cancel_iff, Fits]
    constructor
    · rintro ⟨e', h⟩
      split at h
      · next hc =>
        obtain ⟨π', hπ, heq⟩ := List.mem_map.1 h
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        obtain ⟨h₁, h₂⟩ := (mem_returns k _ _).1 hπ
        exact ⟨⟨hc.1, hc.2, h₁⟩, h₂⟩
      · simp at h
    · rintro ⟨⟨h₁, h₂, h₃⟩, hl⟩
      refine ⟨e, ?_⟩
      rw [if_pos ⟨h₁, h₂⟩]
      exact List.mem_map.2 ⟨π, (mem_returns k _ _).2 ⟨h₃, hl⟩, rfl⟩

/-- There are as many webs on one strand type without loop and without a face of fewer than six
sides as weight paths of the seven-dimensional module back to zero: none is lost with the double
edges. -/
theorem card_nonElliptic (k : ℕ) :
    Nat.card {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} =
      (returns k 0).toFinset.card := by
  have := finite_nonElliptic k
  cases nonempty_fintype {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c}
  have hcard := card_nonElliptic_le k
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨-, hli, hsp⟩ := bijective_mapLin_of_span (genericParameter ℂ) k
    (nonEllipticWeb (genericParameter ℂ) k)
    (span_nonElliptic_eq_top (genericParameter ℂ) [] (strands k)) hcard
  rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge),
    finrank_invariants (genericParameter ℂ) k, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun π => by
    simp [mem_returns, IsReturn])

/-- **Kuperberg's counts.**  The basis webs on one strand type with `k = 0, …, 6` ends number
`1, 0, 1, 1, 4, 10, 35`, the dimensions of the invariants of `V^{⊗k}` for the seven-dimensional
module `V`; with a vertex of two or four legs or with oriented strands they would not. -/
theorem card_nonElliptic_values :
    (List.range 7).map (fun k =>
      Nat.card {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c}) =
        [1, 0, 1, 1, 4, 10, 35] := by
  rw [List.map_congr_left (g := fun k => (returns k 0).toFinset.card)
    fun k _ => card_nonElliptic k]
  decide +kernel

/-- The basis webs on single strands are as many as the dimension of the invariants of `V^{⊗k}`,
`V` the seven-dimensional module at a generic parameter. -/
theorem card_nonElliptic_finrank (k : ℕ) :
    Nat.card {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} =
      Module.finrank (RatFunc ℂ)
        (CategoryTheory.MonoidalCategoryStruct.tensorUnit
            (Hopf.FDRep (RatFunc ℂ) (Uq (RatFunc ℂ) (genericParameter ℂ)
              (RootDatum.rootLattice CartanDatum.typeG2))) ⟶
          tensorWord (fun _ => G2Fundamental.V (genericParameter ℂ)) (strands k)) := by
  rw [finrank_invariants (genericParameter ℂ) k, card_nonElliptic k, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun π => by simp [mem_returns, IsReturn])

open Strand in
/-- A word of strands is the legs of a vertex exactly when it has three letters, at most one of
them double, and then of one vertex only. -/
theorem allWebs_legs :
    (∀ l : List Strand, (∃ w, signature.legs w = l) ↔ l.length = 3 ∧ l.count double ≤ 1) ∧
      signature.legs.Injective := by
  refine ⟨fun l => ⟨?_, ?_⟩, fun w w' => ?_⟩
  · rintro ⟨w, rfl⟩
    revert w
    decide
  · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, l⟩⟩⟩⟩ <;> try (simp; done)
    revert a b c
    decide
  · revert w w'
    decide

/-- Every vertex has two single legs at least, and the readings with a double leg are three,
each turned into another one, while the vertex on three single strands has no first leg. -/
theorem allWebs_turn :
    (∀ w : signature.Vertex, 2 ≤ (signature.legs w).count Strand.single ∧
      (signature.turn w = w ↔ (signature.legs w).count Strand.double = 0) ∧
      signature.turn (signature.turn (signature.turn w)) = w) ∧
      ∀ c : signature.Colour, signature.dual c = c := by
  decide

/-- The single strand and its vertex are those of all G2 webs: the legs agree, and so do dual and
turn. -/
theorem singleSignature_sub :
    (∀ w, (singleSignature.legs w).map (fun _ => Strand.single) = signature.legs none) ∧
      signature.turn none = none ∧ ∀ w : signature.Vertex,
        Strand.double ∉ signature.legs w → w = none := by
  decide

/-- A double edge runs between two vertices, and a loop of a double strand closes without any. -/
theorem allWebs_webs :
    signature.IsWeb [] [Strand.single, Strand.single, Strand.single, Strand.single]
        [([], .vertex (some 0), []),
          ([Strand.single, Strand.single, Strand.double], .vertex (some 2), []),
          ([Strand.single, Strand.single], .cap Strand.double, [Strand.single, Strand.single])] ∧
      signature.IsWeb [] [] [([], .cup Strand.double, []), ([], .cap Strand.double, [])] := by
  constructor <;> (repeat' constructor)

/-- No web of one layer ends in two double strands and one single one. -/
theorem allWebs_no_double_double (x : signature.Layer) :
    ¬ signature.IsWeb [] [Strand.single, Strand.double, Strand.double] [x] := by
  rintro ⟨-, -, hs, hd⟩
  obtain ⟨a, p, b⟩ := x
  obtain ⟨⟨rfl, hp⟩, rfl⟩ := (by simpa [List.append_eq_nil_iff, and_assoc] using hs.symm :
    (a = [] ∧ p.dom = []) ∧ b = [])
  rcases p with c | c | w
  · simp [Piece.cod, isDiag_nil_iff] at hd
  · simp [Piece.dom] at hp
  · revert hd
    simp only [Piece.cod, List.nil_append, List.append_nil, isDiag_nil_iff]
    revert w
    decide

end Skein.G2.SignatureSanity
