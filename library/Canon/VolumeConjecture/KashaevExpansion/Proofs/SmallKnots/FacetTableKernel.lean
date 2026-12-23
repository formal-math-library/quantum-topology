/-
A check of facet tables on packed numbers, quick in the kernel.
-/
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Check
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.OfFacets

/-!
# Checking facet tables on packed numbers

`checkFacets` reads the vertices and the faces of a facet by walking down lists, which costs the
kernel the length of the list at each reading.  Here the vertices, the table and the facets at
each vertex are packed in three numbers, read by a shift and a mask, and the packings are
compared with the lists once.

## Main definitions

* `VolumeConjecture.Expansion.FacetKernel.checkFacetsPacked`: the check.

## Main results

* `VolumeConjecture.Expansion.FacetKernel.checkFacets_of_packed`: it implies `checkFacets`.
-/

noncomputable section

namespace VolumeConjecture.Expansion.FacetKernel

open Canon.GluedTetrahedra Canon.FacetComplex

/-- The field of width `w` at the position `i` of a packed number. -/
def field (w P i : ℕ) : ℕ := Nat.land (Nat.shiftRight P (Nat.mul w i)) (Nat.sub (Nat.pow 2 w) 1)

/-- The bit of a number, by a shift and a mask. -/
def testBit' (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

/-- A row of fields put before a packed number. -/
def packRow (w : ℕ) (l : List ℕ) (r : ℕ) : ℕ :=
  List.rec r (fun a _ s => Nat.lor a (Nat.shiftLeft s w)) l

/-- The five numbers of a tetrahedron. -/
def cellRow (X : Cell) : List ℕ :=
  Cell.rec (fun a b c d e => [a, b, c, d, e]) X

/-- The four vertices of a facet. -/
def vertexRow (l : List ℕ) : List ℕ :=
  [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0]

/-- The vertices of all facets, four fields of width `16` each. -/
def packVertices (V : List (List ℕ)) : ℕ :=
  List.rec 0 (fun l _ r => packRow 16 (vertexRow l) r) V

/-- The table, five fields of width `32` for each tetrahedron. -/
def packTable (T : Table) : ℕ :=
  List.rec 0 (fun X _ r => packRow 32 (cellRow X) r) T

/-- The fields from a position on are the given numbers. -/
def agreesRow (w P : ℕ) : List ℕ → ℕ → Bool :=
  fun l => List.rec (fun _ => true) (fun a _ r k => Nat.beq (field w P k) a && r (k + 1)) l

/-- The packed vertices are those of the lists from an index on. -/
def agreesVertices (P : ℕ) : List (List ℕ) → ℕ → Bool :=
  fun V => List.rec (fun _ => true)
    (fun l _ r i => agreesRow 16 P (vertexRow l) (Nat.mul 4 i) && r (i + 1)) V

/-- The packed table is the table from an index on. -/
def agreesTable (P : ℕ) : Table → ℕ → Bool :=
  fun T => List.rec (fun _ => true)
    (fun X _ r i => agreesRow 32 P (cellRow X) (Nat.mul 5 i) && r (i + 1)) T

/-- A vertex of a facet, read from the packing. -/
def vert (PV i b : ℕ) : ℕ := field 16 PV (Nat.add (Nat.mul 4 i) b)

/-- An entry of the table, read from the packing. -/
def face (PT i a : ℕ) : ℕ := field 32 PT (Nat.add (Nat.mul 5 i) a)

/-- The image of a corner under the map of an entry. -/
def corner (z b : ℕ) : ℕ := Nat.mod (Nat.shiftRight z (Nat.mul 2 b)) 4

/-- For each vertex the facets at it, as fields of width `n`. -/
def incidence (n PV : ℕ) : ℕ :=
  Nat.rec 0 (fun i P =>
    Nat.lor (Nat.pow 2 (Nat.add (Nat.mul n (vert PV i 0)) i))
      (Nat.lor (Nat.pow 2 (Nat.add (Nat.mul n (vert PV i 1)) i))
        (Nat.lor (Nat.pow 2 (Nat.add (Nat.mul n (vert PV i 2)) i))
          (Nat.lor (Nat.pow 2 (Nat.add (Nat.mul n (vert PV i 3)) i)) P)))) n

/-- The facet across a face that contains `M`, put before a list. -/
def push (M PV PT u a : ℕ) (l : List ℕ) : List ℕ :=
  cond (testBit' M (vert PV u a)) l (Nat.div (face PT u a) 256 :: l)

/-- The facets reached across faces that contain `M`, on packed numbers. -/
def reach (M PV PT fuel : ℕ) : List ℕ → ℕ → ℕ :=
  Nat.rec (fun _ s => s) (fun _ r todo s => List.rec s (fun u rest _ =>
    cond (testBit' s u) (r rest s)
      (forceNat (Nat.lor s (Nat.pow 2 u)) fun s' =>
        r (push M PV PT u 0 (push M PV PT u 1 (push M PV PT u 2 (push M PV PT u 3 rest)))) s'))
      todo) fuel

/-- The conditions on one face. -/
def checkFace (n v PV PT i a : ℕ) : Bool :=
  forceNat (face PT i a) fun z =>
  Nat.blt (Nat.div z 256) n &&
    (!Nat.beq (corner z 0) (corner z 1) && !Nat.beq (corner z 0) (corner z 2) &&
      !Nat.beq (corner z 0) (corner z 3) && !Nat.beq (corner z 1) (corner z 2) &&
      !Nat.beq (corner z 1) (corner z 3) && !Nat.beq (corner z 2) (corner z 3)) &&
    (Nat.beq 0 a || Nat.beq (vert PV (Nat.div z 256) (corner z 0)) (vert PV i 0)) &&
    (Nat.beq 1 a || Nat.beq (vert PV (Nat.div z 256) (corner z 1)) (vert PV i 1)) &&
    (Nat.beq 2 a || Nat.beq (vert PV (Nat.div z 256) (corner z 2)) (vert PV i 2)) &&
    (Nat.beq 3 a || Nat.beq (vert PV (Nat.div z 256) (corner z 3)) (vert PV i 3)) &&
    (testBit' (face PT i 4) a == Nat.beq (vert PV i a) v)

/-- The condition at one face of a facet, first or not of the facets there. -/
def checkStar (n v PV PT PF i : ℕ) (l : List ℕ) : Bool :=
  forceNat (List.rec 0 (fun p _ r => Nat.lor (Nat.pow 2 p) r) l) fun M =>
  Nat.beq M 0 || Nat.beq M (Nat.pow 2 v) ||
    forceNat (List.rec (Nat.sub (Nat.pow 2 n) 1) (fun p _ r => Nat.land (field n PF p) r) l)
        fun W =>
      !Nat.beq (Nat.land W (Nat.sub (Nat.pow 2 i) 1)) 0 ||
        Nat.beq (Nat.land W (reach M PV PT (Nat.add (Nat.mul 4 n) 1) [i] 0)) W

/-- The sublists of four vertices. -/
def sublistsFour (a b c d : ℕ) : List (List ℕ) :=
  [[], [a], [b], [a, b], [c], [a, c], [b, c], [a, b, c],
    [d], [a, d], [b, d], [a, b, d], [c, d], [a, c, d], [b, c, d], [a, b, c, d]]

/-- The conditions on one facet. -/
def checkFacet (N v n PV PT PF i t : ℕ) : Bool :=
  forceNat (vert PV i 0) fun a => forceNat (vert PV i 1) fun b =>
  forceNat (vert PV i 2) fun c => forceNat (vert PV i 3) fun d =>
  Nat.blt a N && Nat.blt b N && Nat.blt c N && Nat.blt d N &&
    (!Nat.beq a b && !Nat.beq a c && !Nat.beq a d && !Nat.beq b c && !Nat.beq b d &&
      !Nat.beq c d) &&
    Nat.beq (Nat.lor (Nat.pow 2 a) (Nat.lor (Nat.pow 2 b) (Nat.lor (Nat.pow 2 c) (Nat.pow 2 d))))
      t &&
    checkFace n v PV PT i 0 && checkFace n v PV PT i 1 && checkFace n v PV PT i 2 &&
    checkFace n v PV PT i 3 &&
    List.rec true (fun l _ r => checkStar n v PV PT PF i l && r) (sublistsFour a b c d)

/-- The conditions on a facet table, computed on packed numbers. -/
def checkFacetsPacked (N v : ℕ) (L : List ℕ) (V : List (List ℕ)) (T : Table) : Bool :=
  Nat.blt v N && Nat.beq V.length L.length && Nat.beq T.length L.length &&
  forceNat L.length fun n => forceNat (packVertices V) fun PV => forceNat (packTable T) fun PT =>
    agreesVertices PV V 0 && agreesTable PT T 0 &&
    forceNat (incidence n PV) fun PF =>
      List.rec (fun _ => true) (fun t _ r i => checkFacet N v n PV PT PF i t && r (i + 1)) L 0

/-- The bit read by a shift and a mask. -/
theorem testBit'_eq (m i : ℕ) : testBit' m i = m.testBit i := by
  rw [testBit', show Nat.land (Nat.shiftRight m i) 1 = (m >>> i) &&& 1 from rfl, Nat.testBit,
    Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with h | h <;> rw [h] <;> rfl

/-- The bits of a field. -/
theorem testBit_field (w P i j : ℕ) :
    (field w P i).testBit j = (decide (j < w) && P.testBit (w * i + j)) := by
  rw [field, show Nat.land (Nat.shiftRight P (Nat.mul w i)) (Nat.sub (Nat.pow 2 w) 1) =
    (P >>> (w * i)) &&& (2 ^ w - 1) from rfl, Nat.testBit_land, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, Bool.and_comm]

/-- The fields of a checked row. -/
theorem field_of_agreesRow {w P : ℕ} : ∀ {l : List ℕ} {k : ℕ}, agreesRow w P l k = true →
    ∀ j, j < l.length → field w P (k + j) = l.getD j 0
  | [], _, _, _, hj => absurd hj (by simp)
  | a :: l, k, h, j, hj => by
    simp only [agreesRow, Bool.and_eq_true, Nat.beq_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      rw [List.getD_cons_succ, ← field_of_agreesRow (l := l) h.2 j (by simpa using hj)]
      congr 1
      omega

/-- The vertices of checked packed facets. -/
theorem vert_of_agreesVertices {P : ℕ} : ∀ {V : List (List ℕ)} {i : ℕ},
    agreesVertices P V i = true → ∀ k, k < V.length → ∀ b : Fin 4,
      vert P (i + k) b = vertexAt V k b
  | [], _, _, _, hk, _ => absurd hk (by simp)
  | l :: V, i, h, k, hk, b => by
    simp only [agreesVertices, Bool.and_eq_true] at h
    cases k with
    | zero =>
      have hb := field_of_agreesRow h.1 b (by simp [vertexRow])
      rw [vert, vertexAt, List.getD_cons_zero, show Nat.add (Nat.mul 4 (i + 0)) b =
        Nat.mul 4 i + b from rfl, hb]
      fin_cases b <;> rfl
    | succ k =>
      have := vert_of_agreesVertices (V := V) h.2 k (by simpa using hk) b
      rw [show i + (k + 1) = i + 1 + k by omega, this, vertexAt, vertexAt, List.getD_cons_succ]

/-- The entries of a checked packed table. -/
theorem face_of_agreesTable {P : ℕ} : ∀ {T : Table} {i : ℕ}, agreesTable P T i = true →
    ∀ k, k < T.length → (∀ a : Fin 4, face P (i + k) a = (T.getD k default).face a) ∧
      face P (i + k) 4 = (T.getD k default).ideal
  | [], _, _, _, hk => absurd hk (by simp)
  | X :: T, i, h, k, hk => by
    simp only [agreesTable, Bool.and_eq_true] at h
    cases k with
    | zero =>
      have hb := fun j hj => field_of_agreesRow h.1 j hj
      obtain ⟨a₀, a₁, a₂, a₃, m⟩ := X
      refine ⟨fun a => ?_, hb 4 (by simp [cellRow])⟩
      rw [face, List.getD_cons_zero]
      exact (hb a (by simp [cellRow]; omega)).trans (by fin_cases a <;> rfl)
    | succ k =>
      have := face_of_agreesTable (T := T) h.2 k (by simpa using hk)
      rw [List.getD_cons_succ, show i + (k + 1) = i + 1 + k by omega]
      exact this

/-- The bits of the packed incidences of the first facets. -/
theorem testBit_incidence_go (n PV : ℕ) : ∀ k m,
    (Nat.rec 0 (fun i P =>
      Nat.lor (Nat.pow 2 (Nat.add (Nat.mul n (vert PV i 0)) i))
        (Nat.lor (Nat.pow 2 (Nat.add (Nat.mul n (vert PV i 1)) i))
          (Nat.lor (Nat.pow 2 (Nat.add (Nat.mul n (vert PV i 2)) i))
            (Nat.lor (Nat.pow 2 (Nat.add (Nat.mul n (vert PV i 3)) i)) P)))) k : ℕ).testBit m ↔
      ∃ i < k, ∃ b : Fin 4, n * vert PV i b + i = m
  | 0, m => by simp
  | k + 1, m => by
    show (2 ^ (n * vert PV k 0 + k) ||| (2 ^ (n * vert PV k 1 + k) |||
      (2 ^ (n * vert PV k 2 + k) ||| (2 ^ (n * vert PV k 3 + k) ||| _)))).testBit m = true ↔ _
    simp only [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff,
      testBit_incidence_go n PV k m]
    constructor
    · rintro (h | h | h | h | ⟨i, hi, b, h⟩)
      exacts [⟨k, by omega, 0, h⟩, ⟨k, by omega, 1, h⟩, ⟨k, by omega, 2, h⟩, ⟨k, by omega, 3, h⟩,
        ⟨i, by omega, b, h⟩]
    · rintro ⟨i, hi, b, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact .inr (.inr (.inr (.inr ⟨i, hi, b, h⟩)))
      · fin_cases b <;> simp_all

variable {N v : ℕ} {L : List ℕ} {V : List (List ℕ)} {T : Table} {n PV PT : ℕ}

/-- The facets at a vertex, read from the packing. -/
theorem testBit_field_incidence {p j : ℕ} :
    (field n (incidence n PV) p).testBit j ↔ j < n ∧ ∃ b : Fin 4, vert PV j b = p := by
  rw [testBit_field, Bool.and_eq_true, decide_eq_true_iff, incidence, testBit_incidence_go]
  refine and_congr_right fun hj => ⟨fun ⟨i, hi, b, h⟩ => ?_, fun ⟨b, h⟩ => ⟨j, hj, b, by rw [h]⟩⟩
  have hp : vert PV i b = p := by
    rcases Nat.lt_trichotomy (vert PV i b) p with h' | h' | h'
    · have := Nat.mul_le_mul_left n (show vert PV i b + 1 ≤ p by omega)
      rw [Nat.mul_succ] at this
      omega
    · exact h'
    · have := Nat.mul_le_mul_left n (show p + 1 ≤ vert PV i b by omega)
      rw [Nat.mul_succ] at this
      omega
  obtain rfl : i = j := by rw [hp] at h; omega
  exact ⟨b, hp⟩

/-- The corners of an entry. -/
theorem corner_eq (z : ℕ) (b : Fin 4) : corner z b = (permOf (z % 256) b).val := by
  simp only [corner, permOf]
  show (z >>> (2 * b.val)) % 4 = _
  rw [Nat.shiftRight_eq_div_pow]
  fin_cases b <;> simp <;> omega

variable (hV : ∀ i < n, ∀ b : Fin 4, vert PV i b = vertexAt V i b)
  (hT : ∀ i < n, (∀ a : Fin 4, face PT i a = (T.getD i default).face a) ∧
    face PT i 4 = (T.getD i default).ideal)
include hV hT

/-- The two searches agree on facets of the complex. -/
theorem reach_eq (hlt : ∀ i < n, ∀ a, target T i a < n) (M : ℕ) : ∀ fuel todo s,
    (∀ u ∈ todo, u < n) → reach M PV PT fuel todo s = reachFacets V T M fuel todo s
  | 0, _, _, _ => by simp [reach, reachFacets]
  | fuel + 1, [], _, _ => by simp [reach, reachFacets]
  | fuel + 1, u :: rest, s, h => by
    have hu : u < n := h u List.mem_cons_self
    have hrest : ∀ w ∈ rest, w < n := fun w hw => h w (List.mem_cons_of_mem _ hw)
    show cond (testBit' s u) (reach M PV PT fuel rest s) (forceNat (Nat.lor s (Nat.pow 2 u))
      fun s' => reach M PV PT fuel
        (push M PV PT u 0 (push M PV PT u 1 (push M PV PT u 2 (push M PV PT u 3 rest)))) s') = _
    rw [reachFacets, forceNat_eq, testBit'_eq]
    cases s.testBit u
    · have hmem : ∀ w ∈ nextFacets V T M u ++ rest, w < n := fun w hw => by
        rcases List.mem_append.1 hw with hw | hw
        · obtain ⟨a, -, ha⟩ := List.mem_filterMap.1 hw
          split_ifs at ha
          exact Option.some.inj ha ▸ hlt u hu a
        · exact hrest w hw
      have hpush : push M PV PT u 0 (push M PV PT u 1 (push M PV PT u 2 (push M PV PT u 3 rest))) =
          nextFacets V T M u ++ rest := by
        have hp : ∀ (a : Fin 4) (l : List ℕ), push M PV PT u a l =
            (if M.testBit (vertexAt V u a) then [] else [target T u a]) ++ l := fun a l => by
          rw [push, testBit'_eq, hV u hu a, (hT u hu).1 a]
          cases M.testBit (vertexAt V u a) <;> rfl
        refine (hp 0 _).trans ?_
        rw [show push M PV PT u 1 _ = _ from hp 1 _, show push M PV PT u 2 _ = _ from hp 2 _,
          show push M PV PT u 3 _ = _ from hp 3 _, nextFacets,
          show List.finRange 4 = [0, 1, 2, 3] from rfl]
        simp only [List.filterMap_cons, List.filterMap_nil]
        cases M.testBit (vertexAt V u 0) <;> cases M.testBit (vertexAt V u 1) <;>
          cases M.testBit (vertexAt V u 2) <;> cases M.testBit (vertexAt V u 3) <;> rfl
      rw [hpush]
      exact reach_eq hlt M fuel _ _ hmem
    · exact reach_eq hlt M fuel rest s hrest

/-- What the check of a face gives. -/
theorem of_checkFace {i : ℕ} (hi : i < n) {a : Fin 4}
    (h : checkFace n v PV PT i a = true) :
    target T i a < n ∧ (List.ofFn (across T i a)).Nodup ∧
      (∀ b : Fin 4, b = a ∨
        vertexAt V (target T i a) (across T i a b) = vertexAt V i b) ∧
      isIdeal T i a = (vertexAt V i a == v) := by
  simp only [checkFace, forceNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq,
    Bool.not_eq_true', beq_iff_eq, testBit'_eq, (hT i hi).2, hV i hi a, (hT i hi).1 a,
    Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hlt, hd⟩, h0⟩, h1⟩, h2⟩, h3⟩, hid⟩ := h
  have hc : ∀ b : Fin 4, corner ((T.getD i default).face a) b = (across T i a b).val :=
    corner_eq _
  refine ⟨hlt, ?_, fun b => ?_, ?_⟩
  · rw [List.nodup_ofFn]
    have hne : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by simp [e] at h
    obtain ⟨⟨⟨⟨⟨e01, e02⟩, e03⟩, e12⟩, e13⟩, e23⟩ := hd
    intro b c e
    have := congrArg Fin.val e
    rw [← hc, ← hc] at this
    fin_cases b <;> fin_cases c <;> first
      | rfl
      | exact absurd this (hne ‹_›)
      | exact absurd this.symm (hne ‹_›)
  · have hb : (b : ℕ) = a ∨
        vert PV (target T i a) (across T i a b) = vert PV i b := by
      rw [← hc]
      fin_cases b
      exacts [h0, h1, h2, h3]
    refine hb.imp (fun h => Fin.ext h) fun h => ?_
    rwa [hV (target T i a) hlt, hV i hi] at h
  · rw [isIdeal, hid, Bool.eq_iff_iff]
    simp

omit hT in
/-- The common facets, read from the packing. -/
theorem commonFacets_eq (hn : L.length = n)
    (hL : ∀ (j : ℕ) (hj : j < L.length), L[j] = maskOf (List.ofFn (vertexAt V j)))
    (l : List ℕ) (hl : ∀ p ∈ l, p < N) :
    List.rec (Nat.sub (Nat.pow 2 n) 1)
      (fun p _ r => Nat.land (field n (incidence n PV) p) r) l = commonFacets N L l := by
  refine Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 ?_
  rw [testBit_commonFacets hl]
  clear hl
  induction l with
  | nil => simp [Nat.testBit_two_pow_sub_one, hn]
  | cons p l ih =>
    show (field n (incidence n PV) p &&& _).testBit j = true ↔ _
    rw [Nat.testBit_land, Bool.and_eq_true, testBit_field_incidence, ih]
    constructor
    · rintro ⟨⟨-, b, hb⟩, hj, h⟩
      refine ⟨hj, List.forall_mem_cons.2 ⟨?_, h⟩⟩
      rw [hL j hj, testBit_maskOf, List.mem_ofFn]
      exact ⟨b, by rw [← hV j (hn ▸ hj), hb]⟩
    · rintro ⟨hj, h⟩
      obtain ⟨hp, h⟩ := List.forall_mem_cons.1 h
      rw [hL j hj, testBit_maskOf, List.mem_ofFn] at hp
      obtain ⟨b, hb⟩ := hp
      exact ⟨⟨hn ▸ hj, b, by rw [hV j (hn ▸ hj), hb]⟩, hj, h⟩

omit hV hT in
/-- The check of the list gives that of each facet. -/
theorem checkFacet_list {PF : ℕ} : ∀ {l : List ℕ} {i : ℕ},
    List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun t _ r i => checkFacet N v n PV PT PF i t && r (i + 1)) l i = true →
    ∀ (k : ℕ) (hk : k < l.length), checkFacet N v n PV PT PF (i + k) l[k] = true
  | [], _, _, _, hk => absurd hk (by simp)
  | t :: l, i, h, k, hk => by
    simp only [Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      simpa [show i + (k + 1) = i + 1 + k by omega] using
        checkFacet_list (l := l) h.2 k (by simpa using hk)

omit hV hT in
/-- **The check on packed numbers implies the check of the table.** -/
theorem checkFacets_of_packed (h : checkFacetsPacked N v L V T = true) :
    checkFacets N v L V T = true := by
  simp only [checkFacetsPacked, forceNat_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨hv, hVl⟩, hTl⟩, ⟨hPV, hPT⟩, hall⟩ := h
  set n := L.length with hn
  set PV := packVertices V
  set PT := packTable T
  have hV : ∀ i < n, ∀ b : Fin 4, vert PV i b = vertexAt V i b := fun i hi b => by
    simpa using vert_of_agreesVertices hPV i (by omega) b
  have hT : ∀ i < n, (∀ a : Fin 4, face PT i a = (T.getD i default).face a) ∧
      face PT i 4 = (T.getD i default).ideal := fun i hi => by
    simpa using face_of_agreesTable hPT i (by omega)
  have key : ∀ (i : ℕ) (hi : i < n), _ := fun i hi => by
    have h := checkFacet_list hall i hi
    rw [Nat.zero_add] at h
    simp only [checkFacet, forceNat_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    rw [show vert PV i 0 = _ from hV i hi 0, show vert PV i 1 = _ from hV i hi 1,
      show vert PV i 2 = _ from hV i hi 2, show vert PV i 3 = _ from hV i hi 3] at h
    exact h
  have hof : ∀ i, List.ofFn (vertexAt V i) =
      [vertexAt V i 0, vertexAt V i 1, vertexAt V i 2, vertexAt V i 3] := fun i => by
    simp [List.ofFn_succ]
  have hvN : ∀ i < n, ∀ b : Fin 4, vertexAt V i b < N := fun i hi b => by
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := key i hi
    fin_cases b <;> assumption
  have hmask : ∀ (i : ℕ) (hi : i < L.length), L[i] = maskOf (List.ofFn (vertexAt V i)) :=
    fun i hi => by
      obtain ⟨⟨⟨⟨⟨⟨-, hm⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := key i hi
      rw [hof, ← Nat.eq_of_beq_eq_true hm]
      simp [maskOf]
  have hface : ∀ i < n, ∀ a : Fin 4, checkFace n v PV PT i a = true := fun i hi a => by
    obtain ⟨⟨⟨⟨⟨-, f0⟩, f1⟩, f2⟩, f3⟩, -⟩ := key i hi
    fin_cases a <;> assumption
  have hlt : ∀ i < n, ∀ a, target T i a < n := fun i hi a =>
    (of_checkFace hV hT hi (hface i hi a)).1
  simp only [checkFacets, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  refine ⟨⟨hv, hTl⟩, fun t ht => ?_⟩
  obtain ⟨t, i⟩ := t
  rw [List.mem_zipIdx_iff_getElem?] at ht
  dsimp only at ht ⊢
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ht
  refine ⟨⟨⟨⟨fun p hp => ?_, ?_⟩, (hmask i hi).symm⟩, fun a _ => ?_⟩, fun l hl => ?_⟩
  · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hp
    exact hvN i hi b
  · obtain ⟨⟨⟨⟨⟨⟨⟨-, hd⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := key i hi
    obtain ⟨⟨⟨⟨⟨e01, e02⟩, e03⟩, e12⟩, e13⟩, e23⟩ := hd
    have hne : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by simp [e] at h
    rw [hof]
    simp [hne e01, hne e02, hne e03, hne e12, hne e13, hne e23]
  · obtain ⟨h1, h2, h3, h4⟩ := of_checkFace hV hT hi (hface i hi a)
    exact ⟨⟨⟨hTl.symm ▸ h1, h2⟩, fun b _ => h3 b⟩, h4⟩
  · have hl' := List.mem_sublists.1 hl
    have hmem : l ∈ sublistsFour (vertexAt V i 0) (vertexAt V i 1) (vertexAt V i 2)
        (vertexAt V i 3) := by
      rw [hof] at hl
      exact hl
    obtain ⟨-, hs⟩ := key i hi
    have hrec : ∀ {ls : List (List ℕ)}, List.rec (motive := fun _ => Bool) true
        (fun l _ r => checkStar n v PV PT (incidence n PV) i l && r) ls = true →
        ∀ l ∈ ls, checkStar n v PV PT (incidence n PV) i l = true := fun {ls} h => by
      induction ls with
      | nil => simp
      | cons x ls ih =>
        simp only [Bool.and_eq_true] at h
        exact List.forall_mem_cons.2 ⟨h.1, ih h.2⟩
    have hlN : ∀ p ∈ l, p < N := fun p hp => by
      obtain ⟨b, rfl⟩ := List.mem_ofFn.1 (hl'.subset hp)
      exact hvN i hi b
    have hm : ∀ l : List ℕ, List.rec 0 (fun p _ r => Nat.lor (Nat.pow 2 p) r) l = maskOf l := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih => simp only [ih]; rfl
    have h := hrec hs l hmem
    rw [checkStar, forceNat_eq, hm, forceNat_eq, commonFacets_eq hV rfl hmask l hlN,
      reach_eq hV hT hlt _ _ _ _ (by simpa using hi)] at h
    simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    rcases h with (h | h) | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · refine .inr (.inl fun e => ?_)
      replace e : Nat.land (commonFacets N L l) (Nat.sub (Nat.pow 2 i) 1) = 0 := e
      rw [e] at h
      exact absurd h (by simp)
    · exact .inr (.inr h)

end VolumeConjecture.Expansion.FacetKernel

end
