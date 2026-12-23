/-
Tests of `TangleB.QDiagram.ChordSpace` and `TangleB.QDiagram.chordProduct`, the space of chord
diagrams of a q-tangle diagram and its stacking product: which sets of chords are chord diagrams;
the classes of the diagrams span the space and none of them is zero; the number of chords and
the number of feet are read off the class; sliding a foot does not
change the class; on a strand all diagrams with one chord have the same class, two chords side by
side and two nested chords have the same class by the four-term relation, and two chords that
cross have another class; the space does not depend on the words; the product of the classes of
two diagrams is the class of their chords put together, which for one chord on each of two
strands is the class of two chords side by side.
-/
import Canon.Tangle.QTangleChord
import Canon.Lemmas.Tangle.ChordStrand

namespace TangleB.QTangleChordSanity

open Set Finsupp ChordStrand

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-! ### Chord diagrams on a tangle -/

/-- The empty set of chords is a chord diagram on every tangle. -/
theorem isChordDiagram_empty (T : TangleB a c) : T.IsChordDiagram ∅ :=
  ⟨fun s hs => absurd hs (Finset.notMem_empty s), fun s hs => absurd hs (Finset.notMem_empty s)⟩

/-- One chord between two different points of a vertical strand, off its end points, is a chord
diagram. -/
theorem isChordDiagram_single {T : TangleB 1 0} (hT : IsStrand T) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) T.height) (hy : y ∈ Ioo (0 : ℝ) T.height) (hxy : x ≠ y) :
    T.IsChordDiagram {s(pt x, pt y)} :=
  hT.chords_single hx hy hxy

/-- Two chords between four different points of a vertical strand, off its end points, form a
chord diagram. -/
theorem isChordDiagram_pair {T : TangleB 1 0} (hT : IsStrand T) {w x y z : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) T.height) (hx : x ∈ Ioo (0 : ℝ) T.height)
    (hy : y ∈ Ioo (0 : ℝ) T.height) (hz : z ∈ Ioo (0 : ℝ) T.height)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    T.IsChordDiagram {s(pt w, pt x), s(pt y, pt z)} :=
  hT.chords_pair hw hx hy hz hwx hwy hwz hxy hxz hyz

/-- The feet of the chords of a chord diagram are points of the tangle strictly between the
bottom face and the top face of the box: they are not end points of the tangle. -/
theorem foot_mem {T : TangleB a c} (D : T.ChordDiagram) {s : Sym2 (ℝ × ℝ × ℝ)} (hs : s ∈ D.1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ s) : p ∈ T.carrier ∧ 0 < p.2.2 ∧ p.2.2 < T.height :=
  (D.2.1 s hs).2 p hp

/-- A chord that ends at the top end point of a strand does not belong to a chord diagram. -/
theorem not_isChordDiagram_top {T : TangleB 1 0} (y : ℝ) :
    ¬ T.IsChordDiagram {s(pt T.height, pt y)} := fun h =>
  lt_irrefl _ ((h.1 _ (Finset.mem_singleton_self _)).2 _ (Sym2.mem_mk_left _ _)).2.2

/-- A chord that ends at the bottom end point of a strand does not belong to a chord diagram. -/
theorem not_isChordDiagram_bot {T : TangleB 1 0} (y : ℝ) :
    ¬ T.IsChordDiagram {s(pt 0, pt y)} := fun h =>
  lt_irrefl _ ((h.1 _ (Finset.mem_singleton_self _)).2 _ (Sym2.mem_mk_left _ _)).2.1

/-- A chord that ends off the tangle does not belong to a chord diagram: here a chord from a
point of a vertical strand to a point beside it. -/
theorem not_isChordDiagram_off {T : TangleB 1 0} (hT : IsStrand T) (y z : ℝ) :
    ¬ T.IsChordDiagram {s(((3 : ℝ), (0 : ℝ), z), pt y)} := by
  intro h
  obtain ⟨z', -, e⟩ := hT.mem_carrier_iff.1
    ((h.1 _ (Finset.mem_singleton_self _)).2 _ (Sym2.mem_mk_left _ _)).1
  have e' : (3 : ℝ) = 1 / 2 := congrArg Prod.fst e
  norm_num at e'

/-- A pair of a point with itself is not a chord of a chord diagram. -/
theorem not_isChordDiagram_diag {T : TangleB a c} (p : ℝ × ℝ × ℝ) :
    ¬ T.IsChordDiagram {s(p, p)} := fun h =>
  (h.1 _ (Finset.mem_singleton_self _)).1 (Sym2.mk_isDiag_iff.2 rfl)

/-- Two different chords of a chord diagram do not share a foot. -/
theorem not_isChordDiagram_shared {T : TangleB a c} (p q q' : ℝ × ℝ × ℝ) (h : q ≠ q') :
    ¬ T.IsChordDiagram {s(p, q), s(p, q')} := by
  intro hC
  have e := hC.2 s(p, q) (by simp) s(p, q') (by simp) p (Sym2.mem_mk_left _ _)
    (Sym2.mem_mk_left _ _)
  rcases Sym2.eq_iff.1 e with ⟨-, e'⟩ | ⟨e₁, e₂⟩
  · exact h e'
  · exact h (e₂.trans e₁)

/-- A chord diagram with `n` chords has `2 n` feet. -/
theorem card_feet {T : TangleB a c} (D : T.ChordDiagram) :
    (D.1.biUnion Sym2.toFinset).card = 2 * D.1.card := by
  rw [Finset.card_biUnion fun s hs s' hs' hne => Finset.disjoint_left.2 fun p hp hp' =>
    hne (D.2.2 s hs s' hs' p (Sym2.mem_toFinset.1 hp) (Sym2.mem_toFinset.1 hp')),
    Finset.sum_congr rfl fun s hs => Sym2.card_toFinset_of_not_isDiag s (D.2.1 s hs).1]
  simp [mul_comm]

/-! ### The space: generators, slides -/

/-- Over the complex numbers the space of chord diagrams of a q-tangle diagram is a complex
vector space, as in the source. -/
noncomputable example (D : QDiagram a c) : Module ℂ (D.ChordSpace ℂ) :=
  inferInstance

/-- The classes of the chord diagrams span the space of chord diagrams of a q-tangle diagram. -/
theorem span_range_of (R : Type*) [CommRing R] (D : QDiagram a c) :
    Submodule.span R (Set.range (QDiagram.ChordSpace.of R D)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro x -
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (D.tangle.chordRelations R) x
  induction y using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add y y' hy hy' =>
    rw [map_add]
    exact Submodule.add_mem _ hy hy'
  | single C r =>
    have e : (D.tangle.chordRelations R).mkQ (single C r) = r • QDiagram.ChordSpace.of R D C := by
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, mul_one]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)

/-- The space of chord diagrams of a q-tangle diagram is that of its tangle: two q-tangle
diagrams on the same tangle, whatever their non-associative words, have the same space. -/
theorem chordSpace_mk (R : Type*) [CommRing R] (T : TangleB a c) (u v u' v' : NonAssocWord Bool)
    (h : IsQDiagram T u v) (h' : IsQDiagram T u' v') :
    QDiagram.ChordSpace R (⟨(T, u, v), h⟩ : QDiagram a c) =
      QDiagram.ChordSpace R (⟨(T, u', v'), h'⟩ : QDiagram a c) :=
  rfl

/-- Two chord diagrams of which one is obtained from the other by sliding a foot along the tangle
have the same class. -/
theorem of_eq_of_isSlide (R : Type*) [CommRing R] (D : QDiagram a c)
    {C C' : D.tangle.ChordDiagram} (h : D.tangle.IsSlide C.1 C'.1) :
    QDiagram.ChordSpace.of R D C = QDiagram.ChordSpace.of R D C' :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl ⟨C, C', h, rfl⟩))

/-- On a strand, a chord of which one foot is moved without passing the other foot keeps its
class. -/
theorem of_single_eq_of_single (R : Type*) [CommRing R] {D : QDiagram 1 0}
    (hT : IsStrand D.tangle) {x x' y : ℝ} (hx : x ∈ Ioo (0 : ℝ) D.tangle.height)
    (hx' : x' ∈ Ioo (0 : ℝ) D.tangle.height) (hy : y ∉ uIcc x x')
    (C C' : D.tangle.ChordDiagram) (e : C.1 = {s(pt x, pt y)}) (e' : C'.1 = {s(pt x', pt y)}) :
    QDiagram.ChordSpace.of R D C = QDiagram.ChordSpace.of R D C' := by
  obtain ⟨γ, hγ, h0, h1, hmem⟩ := hT.exists_slide C.1 hx hx' (fun s hs z hz hin => by
    rw [e, Finset.mem_singleton] at hs
    rw [hs] at hin
    rcases Sym2.mem_iff.1 hin with k | k
    · exact pt_injective k
    · exact (hy (pt_injective k ▸ hz)).elim)
  refine of_eq_of_isSlide R D ⟨pt x, pt y, pt x', γ, by rw [e]; exact Finset.mem_singleton_self _,
    ?_, hγ, h0, h1, hmem⟩
  rw [e', e, Finset.erase_singleton, Finset.insert_empty]

/-- On a strand all chord diagrams with one chord have the same class. -/
theorem of_single_eq (R : Type*) [CommRing R] {D : QDiagram 1 0} (hT : IsStrand D.tangle)
    (C C' : D.tangle.ChordDiagram) (h : C.1.card = 1) (h' : C'.1.card = 1) :
    QDiagram.ChordSpace.of R D C = QDiagram.ChordSpace.of R D C' := by
  -- the feet of a diagram with one chord, the upper one first
  have key : ∀ C : D.tangle.ChordDiagram, C.1.card = 1 →
      ∃ x y : ℝ, y < x ∧ x ∈ Ioo (0 : ℝ) D.tangle.height ∧ y ∈ Ioo (0 : ℝ) D.tangle.height ∧
        C.1 = {s(pt x, pt y)} := by
    intro C h
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h
    have hs' : s ∈ C.1 := hs ▸ Finset.mem_singleton_self s
    obtain ⟨hd, hin⟩ := C.2.1 s hs'
    induction s using Sym2.ind with | _ u v =>
    obtain ⟨hu, hu0, hu1⟩ := hin u (Sym2.mem_mk_left u v)
    obtain ⟨hv, hv0, hv1⟩ := hin v (Sym2.mem_mk_right u v)
    obtain ⟨x, -, rfl⟩ := hT.mem_carrier_iff.1 hu
    obtain ⟨y, -, rfl⟩ := hT.mem_carrier_iff.1 hv
    rcases lt_trichotomy x y with k | rfl | k
    · exact ⟨y, x, k, ⟨hv0, hv1⟩, ⟨hu0, hu1⟩, by rw [hs, Sym2.eq_swap]⟩
    · exact (hd (Sym2.mk_isDiag_iff.2 rfl)).elim
    · exact ⟨x, y, k, ⟨hu0, hu1⟩, ⟨hv0, hv1⟩, hs⟩
  -- moving the upper foot, and moving the lower foot
  have up : ∀ (x x' y : ℝ) (C C' : D.tangle.ChordDiagram), y < x → y < x' →
      x ∈ Ioo (0 : ℝ) D.tangle.height → x' ∈ Ioo (0 : ℝ) D.tangle.height →
      C.1 = {s(pt x, pt y)} → C'.1 = {s(pt x', pt y)} →
      QDiagram.ChordSpace.of R D C = QDiagram.ChordSpace.of R D C' :=
    fun x x' y C C' k k' hx hx' e e' => of_single_eq_of_single R hT (y := y) hx hx' (fun hy => by
      have := hy.1
      rcases min_le_iff.1 this with j | j <;> linarith) C C' e e'
  have down : ∀ (x y y' : ℝ) (C C' : D.tangle.ChordDiagram), y < x → y' < x →
      y ∈ Ioo (0 : ℝ) D.tangle.height → y' ∈ Ioo (0 : ℝ) D.tangle.height →
      C.1 = {s(pt x, pt y)} → C'.1 = {s(pt x, pt y')} →
      QDiagram.ChordSpace.of R D C = QDiagram.ChordSpace.of R D C' :=
    fun x y y' C C' k k' hy hy' e e' => of_single_eq_of_single R hT (y := x) hy hy' (fun hx => by
      have := hx.2
      rcases le_max_iff.1 this with j | j <;> linarith) C C' (by rw [e, Sym2.eq_swap])
      (by rw [e', Sym2.eq_swap])
  obtain ⟨x, y, hxy, hx, hy, e⟩ := key C h
  obtain ⟨x', y', hxy', hx', hy', e'⟩ := key C' h'
  rcases lt_or_ge y x' with k | k
  · exact (up x x' y C ⟨_, hT.chords_single hx' hy k.ne'⟩ hxy k hx hx' e rfl).trans
      (down x' y y' _ C' k hxy' hy hy' rfl e')
  · exact (down x y y' C ⟨_, hT.chords_single hx hy' (by linarith : y' < x).ne'⟩ hxy
      (by linarith) hy hy' e rfl).trans (up x x' y' _ C' (by linarith) hxy' hx hx' rfl e')

/-! ### The space: the number of chords -/

/-- The number of chords is defined on the space of chord diagrams: for every function `g` of it
there is a linear functional that takes the value `g n` on the class of every diagram with `n`
chords. -/
theorem exists_card_functional (R : Type*) [CommRing R] (D : QDiagram a c) (g : ℕ → R) :
    ∃ φ : D.ChordSpace R →ₗ[R] R, ∀ C : D.tangle.ChordDiagram,
      φ (QDiagram.ChordSpace.of R D C) = g C.1.card := by
  refine exists_linearMap_quotient_span _ (fun C : D.tangle.ChordDiagram => g C.1.card) ?_
  rintro z (⟨C, C', ⟨p, q, p', γ, hpq, e, -, -, h1, hmem⟩, rfl⟩ |
    ⟨E, p, q, r, x₁, x₂, x₃, x₄, C₁, C₂, C₃, C₄, hpq, ⟨γ, -, hinj, h0, h2, h1, hav⟩,
      ⟨γ', -, hinj', h0', h2', h1', hav'⟩, e₁, e₂, e₃, e₄, rfl⟩)
  · have k : C'.1.card = C.1.card := by
      rw [e]
      exact card_slide hpq h1 hmem
    rw [map_sub, lift_single_one, lift_single_one, k, sub_self]
  · have n₁ := notMem_marked_of_around hinj h2 hav
    have n₂ := notMem_marked_of_around hinj' h2' hav'
    rw [h0, h1] at n₁
    rw [h0', h1'] at n₂
    have k₁ : C₁.1.card = E.card + 1 := by rw [e₁]; exact card_insert_chord n₁.1
    have k₂ : C₂.1.card = E.card + 1 := by rw [e₂]; exact card_insert_chord n₁.2
    have k₃ : C₃.1.card = E.card + 1 := by rw [e₃]; exact card_insert_chord n₂.1
    have k₄ : C₄.1.card = E.card + 1 := by rw [e₄]; exact card_insert_chord n₂.2
    simp only [map_sub, map_add, lift_single_one, k₁, k₂, k₃, k₄]
    ring

/-- The number of feet of a chord diagram, twice the number of its chords, is defined on the
space of chord diagrams: a linear functional takes on the class of every diagram the number of
the points that are feet of its chords. -/
theorem exists_feet_functional (R : Type*) [CommRing R] (D : QDiagram a c) :
    ∃ φ : D.ChordSpace R →ₗ[R] R, ∀ C : D.tangle.ChordDiagram,
      φ (QDiagram.ChordSpace.of R D C) = ((C.1.biUnion Sym2.toFinset).card : R) := by
  obtain ⟨φ, hφ⟩ := exists_card_functional R D fun n => ((2 * n : ℕ) : R)
  exact ⟨φ, fun C => by rw [card_feet, hφ C]⟩

/-- The class of a chord diagram is not zero. -/
theorem of_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (D : QDiagram a c)
    (C : D.tangle.ChordDiagram) : QDiagram.ChordSpace.of R D C ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_card_functional R D fun _ => 1
  intro h
  have k := hφ C
  rw [h, map_zero] at k
  exact zero_ne_one k

/-- Chord diagrams with different numbers of chords have different classes. -/
theorem of_ne_of_of_card_ne (R : Type*) [CommRing R] [Nontrivial R] (D : QDiagram a c)
    {C C' : D.tangle.ChordDiagram} (h : C.1.card ≠ C'.1.card) :
    QDiagram.ChordSpace.of R D C ≠ QDiagram.ChordSpace.of R D C' := by
  obtain ⟨φ, hφ⟩ := exists_card_functional R D fun n => if n = C.1.card then 1 else 0
  intro e
  have k := hφ C
  have k' := hφ C'
  rw [if_pos rfl] at k
  rw [← e, k, if_neg (Ne.symm h)] at k'
  exact one_ne_zero k'

/-! ### The space: which sets of chords have a class -/

/-- The set `S` of chords is a chord diagram on the tangle of the q-tangle diagram `D`, and `x` is
its class in the space of chord diagrams of `D`. -/
def IsClassOf (R : Type*) [CommRing R] (D : QDiagram a c) (S : Finset (Sym2 (ℝ × ℝ × ℝ)))
    (x : D.ChordSpace R) : Prop :=
  ∃ C : D.tangle.ChordDiagram, C.1 = S ∧ QDiagram.ChordSpace.of R D C = x

/-- A set of chords has at most one class. -/
theorem isClassOf_unique (R : Type*) [CommRing R] (D : QDiagram a c)
    {S : Finset (Sym2 (ℝ × ℝ × ℝ))} {x x' : D.ChordSpace R} (h : IsClassOf R D S x)
    (h' : IsClassOf R D S x') : x = x' := by
  obtain ⟨C, e, rfl⟩ := h
  obtain ⟨C', e', rfl⟩ := h'
  rw [Subtype.ext (e.trans e'.symm)]

/-- The diagram without chords is a chord diagram on every q-tangle diagram, and its class is not
zero. -/
theorem exists_isClassOf_empty (R : Type*) [CommRing R] [Nontrivial R] (D : QDiagram a c) :
    ∃ x : D.ChordSpace R, x ≠ 0 ∧ IsClassOf R D ∅ x :=
  ⟨_, of_ne_zero R D ⟨∅, isChordDiagram_empty D.tangle⟩, ⟨∅, isChordDiagram_empty D.tangle⟩, rfl,
    rfl⟩

/-- One chord between two different points of a strand, off its end points, is a chord diagram,
and its class is not zero. -/
theorem exists_isClassOf_single (R : Type*) [CommRing R] [Nontrivial R] {D : QDiagram 1 0}
    (hT : IsStrand D.tangle) {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) D.tangle.height)
    (hy : y ∈ Ioo (0 : ℝ) D.tangle.height) (hxy : x ≠ y) :
    ∃ z : D.ChordSpace R, z ≠ 0 ∧ IsClassOf R D {s(pt x, pt y)} z :=
  ⟨_, of_ne_zero R D ⟨_, isChordDiagram_single hT hx hy hxy⟩,
    ⟨_, isChordDiagram_single hT hx hy hxy⟩, rfl, rfl⟩

/-- Two chords between four different points of a strand, off its end points, form a chord
diagram, and its class is not zero. -/
theorem exists_isClassOf_pair (R : Type*) [CommRing R] [Nontrivial R] {D : QDiagram 1 0}
    (hT : IsStrand D.tangle) {w x y z : ℝ} (hw : w ∈ Ioo (0 : ℝ) D.tangle.height)
    (hx : x ∈ Ioo (0 : ℝ) D.tangle.height) (hy : y ∈ Ioo (0 : ℝ) D.tangle.height)
    (hz : z ∈ Ioo (0 : ℝ) D.tangle.height) (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ u : D.ChordSpace R, u ≠ 0 ∧ IsClassOf R D {s(pt w, pt x), s(pt y, pt z)} u :=
  ⟨_, of_ne_zero R D ⟨_, isChordDiagram_pair hT hw hx hy hz hwx hwy hwz hxy hxz hyz⟩,
    ⟨_, isChordDiagram_pair hT hw hx hy hz hwx hwy hwz hxy hxz hyz⟩, rfl, rfl⟩

/-- A set with a chord that ends at the top end point or at the bottom end point of a strand, or
at a point beside the strand, has no class: it is not a chord diagram. -/
theorem not_isClassOf_end (R : Type*) [CommRing R] {D : QDiagram 1 0} (hT : IsStrand D.tangle)
    (y z : ℝ) (x : D.ChordSpace R) :
    ¬ IsClassOf R D {s(pt D.tangle.height, pt y)} x ∧ ¬ IsClassOf R D {s(pt 0, pt y)} x ∧
      ¬ IsClassOf R D {s(((3 : ℝ), (0 : ℝ), z), pt y)} x :=
  ⟨fun ⟨C, e, _⟩ => not_isChordDiagram_top y (e ▸ C.2),
    fun ⟨C, e, _⟩ => not_isChordDiagram_bot y (e ▸ C.2),
    fun ⟨C, e, _⟩ => not_isChordDiagram_off hT y z (e ▸ C.2)⟩

/-- A set with a chord from a point to itself, and a set with two different chords that share a
foot, have no class: they are not chord diagrams. -/
theorem not_isClassOf_shared (R : Type*) [CommRing R] (D : QDiagram a c) (p q q' : ℝ × ℝ × ℝ)
    (h : q ≠ q') (x : D.ChordSpace R) :
    ¬ IsClassOf R D {s(p, p)} x ∧ ¬ IsClassOf R D {s(p, q), s(p, q')} x :=
  ⟨fun ⟨C, e, _⟩ => not_isChordDiagram_diag p (e ▸ C.2),
    fun ⟨C, e, _⟩ => not_isChordDiagram_shared p q q' h (e ▸ C.2)⟩

/-! ### The space: two chords on a strand -/

/-- The four-term relation on a strand: a chord between the heights `q + 2d` and `q` with a
second chord from a point above both to a point just above the upper foot, and the same chord
with a second chord from that point to a point just below the lower foot, have the same class.
Two chords side by side and two nested chords are the same element. -/
theorem of_above_eq_of_below (R : Type*) [CommRing R] {D : QDiagram 1 0}
    (hT : IsStrand D.tangle) {q d r : ℝ} (hd : 0 < d) (hq : 0 < q - d) (hr : q + 3 * d < r)
    (hrT : r < D.tangle.height) (C₁ C₄ : D.tangle.ChordDiagram)
    (e₁ : C₁.1 = {s(pt r, pt (q + 3 * d)), s(pt (q + 2 * d), pt q)})
    (e₄ : C₄.1 = {s(pt r, pt (q - d)), s(pt (q + 2 * d), pt q)}) :
    QDiagram.ChordSpace.of R D C₁ = QDiagram.ChordSpace.of R D C₄ := by
  obtain ⟨hA, hB⟩ := hT.exists_around_pair hd hq.le hr hrT.le
  obtain ⟨C₂, e₂⟩ : ∃ C₂ : D.tangle.ChordDiagram,
      C₂.1 = {s(pt r, pt (q + d)), s(pt (q + 2 * d), pt q)} :=
    ⟨⟨_, hT.chords_family hd hq hr hrT (Or.inr (Or.inl rfl))⟩, rfl⟩
  have k : single C₁ (1 : R) - single C₂ 1 + single C₂ 1 - single C₄ 1 ∈
      D.tangle.chordRelations R :=
    Submodule.subset_span (Or.inr ⟨{s(pt (q + 2 * d), pt q)}, pt (q + 2 * d), pt q, pt r,
      pt (q + 3 * d), pt (q + d), pt (q + d), pt (q - d), C₁, C₂, C₂, C₄,
      Finset.mem_singleton_self _, hA, hB, e₁, e₂, e₂, e₄, rfl⟩)
  rw [sub_add_cancel] at k
  exact (Submodule.Quotient.eq _).2 k

/-- On a strand the number of crossings of a diagram with two chords is defined on the space of
chord diagrams: a linear functional takes the value `1` on the classes of two chords that cross
and vanishes on the classes of all other diagrams. -/
theorem exists_crossing_functional (R : Type*) [CommRing R] {D : QDiagram 1 0}
    (hT : IsStrand D.tangle) :
    ∃ φ : D.ChordSpace R →ₗ[R] R, ∀ C : D.tangle.ChordDiagram,
      (Crossed C.1 → φ (QDiagram.ChordSpace.of R D C) = 1) ∧
        (¬ Crossed C.1 → φ (QDiagram.ChordSpace.of R D C) = 0) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_linearMap_quotient_span
    ({z | ∃ C C' : D.tangle.ChordDiagram, D.tangle.IsSlide C.1 C'.1 ∧
      z = single C 1 - single C' 1} ∪ D.tangle.fourTerm R)
    (fun C : D.tangle.ChordDiagram => if Crossed C.1 then (1 : R) else 0) (by
    rintro z (⟨C, C', ⟨p, q, p', γ, hpq, e, hγ, h0, h1, hmem⟩, rfl⟩ |
      ⟨E, p, q, r, x₁, x₂, x₃, x₄, C₁, C₂, C₃, C₄, hpq, hA, hB, e₁, e₂, e₃, e₄, rfl⟩)
    · have k : Crossed C'.1 ↔ Crossed C.1 := by
        rw [e]
        exact hT.crossed_slide (fun s hs u hu => ((C.2.1 s hs).2 u hu).1) C.2.2 hpq hγ h0 h1 hmem
      rw [map_sub, lift_single_one, lift_single_one]
      simp only [k, sub_self]
    · have hpqC : s(p, q) ∈ C₁.1 := by
        rw [e₁]
        exact Finset.mem_insert_of_mem hpq
      have hne : p ≠ q := fun h => (C₁.2.1 _ hpqC).1 (Sym2.mk_isDiag_iff.2 h)
      obtain ⟨k₁, k₂⟩ := hT.crossed_fourTerm hpq hne
        ((C₁.2.1 _ hpqC).2 p (Sym2.mem_mk_left p q)).1
        ((C₁.2.1 _ hpqC).2 q (Sym2.mem_mk_right p q)).1 hA hB
      rw [← e₁, ← e₄] at k₁
      rw [← e₂, ← e₃] at k₂
      simp only [map_sub, map_add, lift_single_one, k₁, k₂]
      ring)
  refine ⟨φ, fun C => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (hφ C).trans (if_pos h)
  · exact (hφ C).trans (if_neg h)

/-- On a strand two chords that cross and a diagram that does not consist of two crossing chords
have different classes. -/
theorem of_ne_of_of_crossed (R : Type*) [CommRing R] [Nontrivial R] {D : QDiagram 1 0}
    (hT : IsStrand D.tangle) {C C' : D.tangle.ChordDiagram} (h : Crossed C.1)
    (h' : ¬ Crossed C'.1) : QDiagram.ChordSpace.of R D C ≠ QDiagram.ChordSpace.of R D C' := by
  obtain ⟨φ, hφ⟩ := exists_crossing_functional R hT
  intro e
  have k := (hφ C).1 h
  rw [e, (hφ C').2 h'] at k
  exact zero_ne_one k

/-- On a strand two chords that cross do not have the class of two chords side by side: the
chord between the heights `q + 2d` and `q` with a chord from above that ends between its feet,
against the same chord with a chord that ends above both feet. -/
theorem of_between_ne_of_above (R : Type*) [CommRing R] [Nontrivial R] {D : QDiagram 1 0}
    (hT : IsStrand D.tangle) {q d r : ℝ} (hd : 0 < d) (hr : q + 3 * d < r)
    (C₁ C₂ : D.tangle.ChordDiagram)
    (e₁ : C₁.1 = {s(pt r, pt (q + 3 * d)), s(pt (q + 2 * d), pt q)})
    (e₂ : C₂.1 = {s(pt r, pt (q + d)), s(pt (q + 2 * d), pt q)}) :
    QDiagram.ChordSpace.of R D C₂ ≠ QDiagram.ChordSpace.of R D C₁ :=
  of_ne_of_of_crossed R hT
    (e₂ ▸ crossed_of_lt (by linarith) (by linarith) (by linarith))
    (e₁ ▸ not_crossed_of_lt (by linarith) (by linarith) (by linarith) (by linarith))

/-! ### The product -/

/-- The chords of a chord diagram on the upper factor of a product, moved up with it, and the
chords of a chord diagram on the lower factor form a chord diagram on the product. -/
theorem exists_stacked {D₁ : QDiagram a₁ c₁} {D₂ : QDiagram a₂ c₂} {D : QDiagram a c}
    (h : D₁.IsProduct D₂ D) (C₁ : D₁.tangle.ChordDiagram) (C₂ : D₂.tangle.ChordDiagram) :
    ∃ C : D.tangle.ChordDiagram, ∀ s, s ∈ C.1 ↔
      s ∈ C₂.1 ∨ ∃ s₁ ∈ C₁.1, Sym2.map (fun p : ℝ × ℝ × ℝ => p + (0, 0, D₂.tangle.height)) s₁ = s :=
  ⟨C₁.stack h.2.1 C₂, fun _ => mem_stackChords⟩

/-- The product of the classes of two chord diagrams is the class of the diagram on the product
that consists of the chords of the lower one and of the chords of the upper one moved up by the
height of the lower factor. -/
theorem chordProduct_of_of (R : Type*) [CommRing R] {D₁ : QDiagram a₁ c₁} {D₂ : QDiagram a₂ c₂}
    {D : QDiagram a c} (h : D₁.IsProduct D₂ D) (C₁ : D₁.tangle.ChordDiagram)
    (C₂ : D₂.tangle.ChordDiagram) (C : D.tangle.ChordDiagram)
    (hC : ∀ s, s ∈ C.1 ↔ s ∈ C₂.1 ∨
      ∃ s₁ ∈ C₁.1, Sym2.map (fun p : ℝ × ℝ × ℝ => p + (0, 0, D₂.tangle.height)) s₁ = s) :
    QDiagram.chordProduct R h (QDiagram.ChordSpace.of R D₁ C₁) (QDiagram.ChordSpace.of R D₂ C₂) =
      QDiagram.ChordSpace.of R D C := by
  have e : C₁.stack h.2.1 C₂ = C :=
    Subtype.ext (Finset.ext fun s => mem_stackChords.trans (hC s).symm)
  rw [← e]
  exact ChordSpace.stack_of_of R h.2.1 C₁ C₂

/-- The product of the classes of two chord diagrams is the class of a chord diagram on the
product: the one whose chords are the chords of the lower diagram and the chords of the upper
diagram moved up by the height of the lower factor. -/
theorem exists_chordProduct_eq (R : Type*) [CommRing R] {D₁ : QDiagram a₁ c₁}
    {D₂ : QDiagram a₂ c₂} {D : QDiagram a c} (h : D₁.IsProduct D₂ D)
    (C₁ : D₁.tangle.ChordDiagram) (C₂ : D₂.tangle.ChordDiagram) :
    ∃ C : D.tangle.ChordDiagram,
      (∀ s, s ∈ C.1 ↔ s ∈ C₂.1 ∨
        ∃ s₁ ∈ C₁.1, Sym2.map (fun p : ℝ × ℝ × ℝ => p + (0, 0, D₂.tangle.height)) s₁ = s) ∧
      QDiagram.chordProduct R h (QDiagram.ChordSpace.of R D₁ C₁)
        (QDiagram.ChordSpace.of R D₂ C₂) = QDiagram.ChordSpace.of R D C := by
  obtain ⟨C, hC⟩ := exists_stacked h C₁ C₂
  exact ⟨C, hC, chordProduct_of_of R h C₁ C₂ C hC⟩

/-- On the strand of height `2`, a product of the strand of height `1` with itself: the product
of the class of one chord and the class of one chord is the class of the two chords, the first
moved up by `1`. -/
theorem chordProduct_strand (R : Type*) [CommRing R] {w x y z : ℝ}
    (C₁ C₂ : strandQ.tangle.ChordDiagram) (C : tallStrandQ.tangle.ChordDiagram)
    (e₁ : C₁.1 = {s(pt w, pt x)}) (e₂ : C₂.1 = {s(pt y, pt z)})
    (e : C.1 = {s(pt (w + 1), pt (x + 1)), s(pt y, pt z)}) :
    QDiagram.chordProduct R isProduct_strandQ (QDiagram.ChordSpace.of R strandQ C₁)
        (QDiagram.ChordSpace.of R strandQ C₂) =
      QDiagram.ChordSpace.of R tallStrandQ C := by
  refine chordProduct_of_of R isProduct_strandQ C₁ C₂ C fun s => ?_
  rw [e, e₁, e₂]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_left, Sym2.map_mk,
    strandQ_tangle, strands_height, pt_add]
  constructor
  · rintro (k | k)
    · exact Or.inr k.symm
    · exact Or.inl k
  · rintro (k | k)
    · exact Or.inr k
    · exact Or.inl k.symm

/-- The product of the classes of one chord on each of two strands is not the class of two chords
that cross: the two chords lie side by side. -/
theorem chordProduct_strand_ne_of_crossed (R : Type*) [CommRing R] [Nontrivial R] {w x y z : ℝ}
    (C₁ C₂ : strandQ.tangle.ChordDiagram) (e₁ : C₁.1 = {s(pt w, pt x)})
    (e₂ : C₂.1 = {s(pt y, pt z)}) (X : tallStrandQ.tangle.ChordDiagram) (hX : Crossed X.1) :
    QDiagram.chordProduct R isProduct_strandQ (QDiagram.ChordSpace.of R strandQ C₁)
        (QDiagram.ChordSpace.of R strandQ C₂) ≠
      QDiagram.ChordSpace.of R tallStrandQ X := by
  have hw := foot_mem C₁ (e₁ ▸ Finset.mem_singleton_self _) (Sym2.mem_mk_left (pt w) (pt x))
  have hx := foot_mem C₁ (e₁ ▸ Finset.mem_singleton_self _) (Sym2.mem_mk_right (pt w) (pt x))
  have hy := foot_mem C₂ (e₂ ▸ Finset.mem_singleton_self _) (Sym2.mem_mk_left (pt y) (pt z))
  have hz := foot_mem C₂ (e₂ ▸ Finset.mem_singleton_self _) (Sym2.mem_mk_right (pt y) (pt z))
  have hw0 : 0 < w := hw.2.1
  have hx0 : 0 < x := hx.2.1
  have hy1 : y < 1 := hy.2.2
  have hz1 : z < 1 := hz.2.2
  obtain ⟨C, hC⟩ := exists_stacked isProduct_strandQ C₁ C₂
  have e : C.1 = {s(pt (w + 1), pt (x + 1)), s(pt y, pt z)} := by
    ext s
    rw [hC, e₁, e₂]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_left, Sym2.map_mk,
      strandQ_tangle, strands_height, pt_add]
    constructor
    · rintro (k | k)
      · exact Or.inr k
      · exact Or.inl k.symm
    · rintro (k | k)
      · exact Or.inr k.symm
      · exact Or.inl k
  rw [chordProduct_strand R C₁ C₂ C e₁ e₂ e]
  exact (of_ne_of_of_crossed R (D := tallStrandQ) isStrand_tallStrand hX
    (e ▸ not_crossed_of_lt (by linarith) (by linarith) (by linarith) (by linarith))).symm

end TangleB.QTangleChordSanity
