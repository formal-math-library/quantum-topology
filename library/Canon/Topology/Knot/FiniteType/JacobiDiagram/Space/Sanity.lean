import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

open JacobiDiagram JacobiDiagram.HalfEdge
open scoped TensorProduct

namespace JacobiDiagram.Sanity

/-- The empty skeleton. -/
abbrev Nil : TangleSkeleton := .twist 0
/-- The directed line. -/
abbrev Line : TangleSkeleton := .twist 1
/-- The circle. -/
abbrev Circ : TangleSkeleton := (TangleSkeleton.twist 0).withCircles 1

/-- The component of the line. -/
def l : Fin Line.circles ⊕ Fin Line.arcs := .inr ⟨0, by decide⟩

theorem line_comp (j : Fin Line.circles ⊕ Fin Line.arcs) : j = l := by
  rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
  · change j < 0 at hj; omega
  · change j < 1 at hj; obtain rfl : j = 0 := by omega
    rfl

instance : Subsingleton (Fin Line.circles ⊕ Fin Line.arcs) :=
  ⟨fun a b => (line_comp a).trans (line_comp b).symm⟩

@[simp] theorem line_eq (j : Fin Line.circles ⊕ Fin Line.arcs) : (j = l) = True :=
  eq_true (line_comp j)

@[simp] theorem line_eq' (j : Fin Line.circles ⊕ Fin Line.arcs) : (l = j) = True :=
  eq_true (line_comp j).symm

/-- Split a half-edge into the finitely many named ones and the rest. -/
macro "he_cases" : tactic => `(tactic| (intro e; rcases e with ⟨_ | _ | _, k⟩ | ⟨y, _ | _ | _⟩ |
  ⟨j, _ | _ | _ | _ | _⟩ <;> (try fin_cases k) <;> (try contradiction)))

/-- The empty diagram. -/
def emptyD (X : TangleSkeleton) (Y : Type*) : JacobiDiagram X Y :=
  ⟨∅, id, fun _ => rfl, fun _ => by simp, fun _ _ _ h => by simp at h⟩

/-- The pairing of the vacuum theta graph. -/
def thetaPair {X : TangleSkeleton} {Y : Type*} : HalfEdge X Y → HalfEdge X Y
  | .inner 0 k => .inner 1 k
  | .inner 1 k => .inner 0 k
  | e => e

/-- The vacuum theta graph (two trivalent vertices joined by three edges). -/
def theta (X : TangleSkeleton) (Y : Type*) [DecidableEq Y] : JacobiDiagram X Y where
  ends := {inner 0 0, inner 0 1, inner 0 2, inner 1 0, inner 1 1, inner 1 2}
  pair := thetaPair
  pair_pair := by rintro (⟨_ | _ | v, k⟩ | _ | _) <;> rfl
  pair_eq_self := by
    rintro (⟨_ | _ | v, k⟩ | _ | _) <;> (try fin_cases k) <;> simp [thetaPair]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The pairing of the strut. -/
def strutPair : HalfEdge Nil Unit → HalfEdge Nil Unit
  | .leg _ 0 => .leg () 1
  | .leg _ 1 => .leg () 0
  | e => e

/-- The strut: one edge between two legs. -/
def strut : JacobiDiagram Nil Unit where
  ends := {leg () 0, leg () 1}
  pair := strutPair
  pair_pair := by rintro (_ | ⟨_, _ | _ | n⟩ | _) <;> rfl
  pair_eq_self := by rintro (_ | ⟨_, _ | _ | n⟩ | _) <;> simp [strutPair]
  inner_mem := by simp

/-- The pairing of the lollipop. -/
def lolliPair (e : HalfEdge Nil Unit) : HalfEdge Nil Unit :=
  if e = inner 0 0 then leg () 0 else if e = leg () 0 then inner 0 0 else
  if e = inner 0 1 then inner 0 2 else if e = inner 0 2 then inner 0 1 else e

/-- The lollipop: a leg on a trivalent vertex carrying a loop. -/
def lollipop : JacobiDiagram Nil Unit where
  ends := {inner 0 0, inner 0 1, inner 0 2, leg () 0}
  pair := lolliPair
  pair_pair := by he_cases <;> simp [lolliPair]
  pair_eq_self := by he_cases <;> simp [lolliPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The pairing of the tripod on the line: slots `2, 0, 1` at the feet `0, 1, 3`. -/
def tripodPair (e : HalfEdge Line Empty) : HalfEdge Line Empty :=
  if e = inner 0 0 then foot l 1 else if e = foot l 1 then inner 0 0 else
  if e = inner 0 1 then foot l 3 else if e = foot l 3 then inner 0 1 else
  if e = inner 0 2 then foot l 0 else if e = foot l 0 then inner 0 2 else e

/-- The tripod `S` on the line. -/
def tripod : JacobiDiagram Line Empty where
  ends := {inner 0 0, inner 0 1, inner 0 2, foot l 0, foot l 1, foot l 3}
  pair := tripodPair
  pair_pair := by he_cases <;> simp [tripodPair]
  pair_eq_self := by he_cases <;> simp [tripodPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The pairing `{0, 1}, {2, 3}`. -/
def seqPair (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else if i = 3 then 2 else i

/-- Two parallel chords `{0, 1}, {2, 3}`. -/
def seqCD : LinearChordDiagram where
  degree := 2
  pair := seqPair
  pair_pair i := by
    by_cases h : i < 4
    · interval_cases i <;> decide
    · have hi : seqPair i = i := by unfold seqPair; split_ifs <;> omega
      rw [hi, hi]
  pair_eq_self i := by show seqPair i = i ↔ 2 * 2 ≤ i; unfold seqPair; split_ifs <;> omega

/-- The pairing `{0, 2}, {1, 3}`. -/
def crossPair (i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 2 then 0 else if i = 1 then 3 else if i = 3 then 1 else i

/-- Two crossed chords `{0, 2}, {1, 3}`. -/
def crossCD : LinearChordDiagram where
  degree := 2
  pair := crossPair
  pair_pair i := by
    by_cases h : i < 4
    · interval_cases i <;> decide
    · have hi : crossPair i = i := by unfold crossPair; split_ifs <;> omega
      rw [hi, hi]
  pair_eq_self i := by show crossPair i = i ↔ 2 * 2 ≤ i; unfold crossPair; split_ifs <;> omega

/-- The class of a diagram in `A_f(X ∪ Y)` over `ℚ`. -/
noncomputable def jmk {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    JacobiSpace ℚ X Y :=
  Submodule.Quotient.mk (Finsupp.single D 1)

/-- The class of a diagram in `JacobiAlgebra ℚ L`. -/
noncomputable def amk {L : Type*} (D : JacobiDiagram Nil L) : JacobiAlgebra ℚ L :=
  RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ D)

theorem pair_mem {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (e : HalfEdge X Y)
    (he : e ∈ D.ends) : D.pair e ∈ D.ends := by
  by_contra hn
  exact (D.pair_eq_self e).1 (by simpa [D.pair_pair] using ((D.pair_eq_self _).2 hn).symm) he

theorem restrict_of_eq_ends {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (S h)
    (hS : ∀ e, e ∈ S ↔ e ∈ D.ends) : D.restrict S h = D := by
  obtain rfl : S = D.ends := Finset.ext hS
  refine JacobiDiagram.ext rfl (funext fun e => ?_)
  simp only [JacobiDiagram.restrict]
  split_ifs with he
  · rfl
  · exact ((D.pair_eq_self e).2 he).symm

theorem restrict_of_eq_empty {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (S h)
    (hS : ∀ e, e ∉ S) : D.restrict S h = emptyD X Y := by
  obtain rfl : S = ∅ := Finset.ext fun e => by simp [hS e]
  exact JacobiDiagram.ext rfl (funext fun e => by simp [JacobiDiagram.restrict, emptyD])

open Classical in
theorem restrict_sdiff_self {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (h) :
    D.restrict (D.ends \ D.ends) h = emptyD X Y :=
  restrict_of_eq_empty _ _ _ fun e he => by simp at he

/-- A chord diagram with `n` chords is a Jacobi diagram of degree `n` without trivalent
vertices, connected to the skeleton (on the circle: a Chinese character diagram). -/
theorem toJacobiDiagram_test {X : TangleSkeleton} (C : LinearChordDiagram)
    (j : Fin X.circles ⊕ Fin X.arcs) : (C.toJacobiDiagram j).degree = C.degree ∧
    (∀ e ∈ (C.toJacobiDiagram j).ends, e.isInner = false) ∧
    (C.toJacobiDiagram j).IsBoundaryConnected := by
  have hi : ∀ e ∈ (C.toJacobiDiagram j).ends, e.isInner = false := by
    simp [LinearChordDiagram.toJacobiDiagram, HalfEdge.isInner]
  refine ⟨?_, hi, fun e he => ⟨e, hi e he, .refl⟩⟩
  have h1 : (C.toJacobiDiagram j).ends.filter (·.isInner) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun e he => by simp [hi e he]
  have h2 : (C.toJacobiDiagram j).ends.filter (!·.isInner) = (C.toJacobiDiagram j).ends :=
    Finset.filter_true_of_mem fun e he => by simp [hi e he]
  have hinj : Function.Injective (HalfEdge.foot (X := X) (Y := Empty) j) :=
    fun a b h => (HalfEdge.foot.inj h).2
  have h3 : (C.toJacobiDiagram j).ends.card = 2 * C.degree := by
    simp [LinearChordDiagram.toJacobiDiagram, Finset.card_image_of_injective _ hinj]
  simp only [JacobiDiagram.degree, h1, h2, h3, Finset.card_empty]
  omega

/-- The tripod (one trivalent and three univalent vertices) has degree `2`. -/
theorem tripod_degree : tripod.degree = 2 := by decide

theorem theta_not_isBoundaryConnected (X : TangleSkeleton) (Y : Type*) [DecidableEq Y] :
    ¬ (theta X Y).IsBoundaryConnected := by
  intro h
  obtain ⟨e', he', hr⟩ := h (inner 0 0) (by simp [theta])
  suffices ∀ e, Relation.ReflTransGen (fun a b => b = (theta X Y).pair a ∨
      ∃ v k k', a = inner v k ∧ b = inner v k') (inner 0 0) e → e.isInner = true by
    simp [this e' hr] at he'
  intro e hr
  induction hr with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
    · rcases b with ⟨_ | _ | v, k⟩ | _ | _ <;> simp_all [theta, thetaPair, HalfEdge.isInner]
    · rfl

/-- Non-instance: the vacuum theta graph (no circle) is not a Chinese character diagram. -/
theorem chineseCharacterDiagram_ne_theta (D : NamedChineseCharacterDiagram) :
    D.1 ≠ theta Circ Empty := fun h => theta_not_isBoundaryConnected Circ Empty (h ▸ D.2)

/-- The strut is boundary connected: its legs count as boundary. -/
theorem strut_isBoundaryConnected : strut.IsBoundaryConnected := fun e he =>
  ⟨e, by simp [strut] at he; rcases he with rfl | rfl <;> rfl, .refl⟩

theorem tripod_isBoundaryConnected : tripod.IsBoundaryConnected := by
  intro e he
  simp only [tripod, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨_, by decide, .refl⟩ | exact ⟨_, by decide, .single (Or.inl rfl)⟩

theorem strut_not_isStrutless : ¬ strut.IsStrutless := fun h => by
  have := h (leg () 0) (by simp [strut]) rfl
  simp [strut, strutPair, HalfEdge.isInner] at this

theorem lollipop_isStrutless : lollipop.IsStrutless := by
  unfold IsStrutless; decide

/-- A nonempty chord diagram is not strutless: each chord is an edge between univalent vertices. -/
theorem chord_not_isStrutless {X : TangleSkeleton} (C : LinearChordDiagram)
    (j : Fin X.circles ⊕ Fin X.arcs) (hC : 0 < C.degree) : ¬ (C.toJacobiDiagram j).IsStrutless :=
  fun h => by
    have := h (.foot j 0) (by
      simp only [LinearChordDiagram.toJacobiDiagram, Finset.mem_image, Finset.mem_range]
      exact ⟨0, by omega, rfl⟩) rfl
    simp [LinearChordDiagram.toJacobiDiagram, HalfEdge.isInner] at this

theorem isAS_lollipop : IsAS lollipop lollipop :=
  ⟨0, by simp [lollipop], by he_cases <;> simp [lollipop, lolliPair, Equiv.swap_apply_def]⟩

/-- The antisymmetry relator of the lollipop: the diagram plus its reversal at the vertex. -/
theorem relator_lollipop_add_self :
    Relator ℚ true (Finsupp.single lollipop 1 + Finsupp.single lollipop 1) :=
  Relator.as rfl isAS_lollipop

/-- AS: the lollipop is its own AS-reversal, so its class is `2`-torsion. -/
theorem lollipop_add_self : jmk lollipop + jmk lollipop = 0 := by
  rw [jmk, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Relator.as rfl isAS_lollipop)

theorem isSTU_tripod :
    IsSTU tripod (seqCD.toJacobiDiagram l) (crossCD.toJacobiDiagram l) := by
  refine ⟨0, l, 1, 2, by decide, by decide, fun s h1 h2 => ?_, ?_, ?_⟩
  · obtain rfl : s = 2 := by omega
    decide
  · he_cases <;>
      simp [LinearChordDiagram.toJacobiDiagram, seqCD, crossCD, seqPair, crossPair,
        Equiv.swap_apply_def]
  · he_cases <;>
      simp [LinearChordDiagram.toJacobiDiagram, seqCD, seqPair, tripod, tripodPair]

/-- STU with the sign `S = T - U`: the tripod is parallel minus crossed chords. -/
theorem stu_tripod :
    jmk tripod = jmk (seqCD.toJacobiDiagram l) - jmk (crossCD.toJacobiDiagram l) := by
  rw [jmk, jmk, jmk, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
  have h : Finsupp.single tripod (1 : ℚ) - (Finsupp.single (seqCD.toJacobiDiagram l) 1 -
      Finsupp.single (crossCD.toJacobiDiagram l) 1) = Finsupp.single tripod 1 -
      Finsupp.single (seqCD.toJacobiDiagram l) 1 +
        Finsupp.single (crossCD.toJacobiDiagram l) 1 := by
    abel
  rw [h]
  exact Submodule.subset_span (Relator.stu isSTU_tripod)

/-- STU in `A^l`: the long tripod is parallel minus crossed chords. -/
theorem long_stu_tripod :
    (Submodule.Quotient.mk (Finsupp.single ⟨tripod, tripod_isBoundaryConnected⟩ 1) :
      LongJacobiSpace ℚ) =
    Submodule.Quotient.mk (Finsupp.single ⟨_, (toJacobiDiagram_test seqCD l).2.2⟩ 1) -
      Submodule.Quotient.mk (Finsupp.single ⟨_, (toJacobiDiagram_test crossCD l).2.2⟩ 1) := by
  rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
  apply Submodule.subset_span
  show Relator ℚ false (Finsupp.lmapDomain ℚ ℚ Subtype.val _)
  simp only [map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  convert Relator.stu (R := ℚ) (asihx := false) isSTU_tripod using 1
  abel

/-- Non-instance: the vacuum theta graph is not a long Jacobi diagram. -/
theorem longJacobiDiagram_ne_theta (D : NamedLongJacobiDiagram) : D.1 ≠ theta Line Empty :=
  fun h => theta_not_isBoundaryConnected Line Empty (h ▸ D.2)

/-- The pairing of the tadpole on the line: a loop at slots `1, 2`, slot `0` at the foot `0`. -/
def tadPair (e : HalfEdge Line Empty) : HalfEdge Line Empty :=
  if e = inner 0 0 then foot l 0 else if e = foot l 0 then inner 0 0 else
  if e = inner 0 1 then inner 0 2 else if e = inner 0 2 then inner 0 1 else e

/-- The tadpole on the line: a trivalent vertex with a loop, its third edge ending on the line. -/
def tadpole : JacobiDiagram Line Empty where
  ends := {inner 0 0, inner 0 1, inner 0 2, foot l 0}
  pair := tadPair
  pair_pair := by he_cases <;> simp [tadPair]
  pair_eq_self := by he_cases <;> simp [tadPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

theorem tadpole_isBoundaryConnected : tadpole.IsBoundaryConnected := by
  intro e he
  have hf : HalfEdge.foot l 0 = tadpole.pair (inner 0 0) := by simp [tadpole, tadPair]
  refine ⟨foot l 0, rfl, ?_⟩
  simp only [tadpole, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact .single (Or.inl hf)
  · exact (Relation.ReflTransGen.single (r := fun a b => b = tadpole.pair a ∨
      ∃ v k k', a = inner v k ∧ b = inner v k') (Or.inr ⟨0, 1, 0, rfl, rfl⟩)).tail (Or.inl hf)
  · exact (Relation.ReflTransGen.single (r := fun a b => b = tadpole.pair a ∨
      ∃ v k k', a = inner v k ∧ b = inner v k') (Or.inr ⟨0, 2, 0, rfl, rfl⟩)).tail (Or.inl hf)
  · exact .refl

/-- The pairing `{0, 1}`. -/
def chordPair (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i

/-- One chord `{0, 1}`. -/
def chordCD : LinearChordDiagram where
  degree := 1
  pair := chordPair
  pair_pair i := by
    by_cases h : i < 2
    · interval_cases i <;> decide
    · have hi : chordPair i = i := by unfold chordPair; split_ifs <;> omega
      rw [hi, hi]
  pair_eq_self i := by show chordPair i = i ↔ 2 * 1 ≤ i; unfold chordPair; split_ifs <;> omega

/-- STU on the tadpole (loop case): `T = U` is the chord `{0, 1}`. -/
theorem isSTU_tadpole :
    IsSTU tadpole (chordCD.toJacobiDiagram l) (chordCD.toJacobiDiagram l) := by
  refine ⟨0, l, 0, 1, by decide, by decide, fun s h1 h2 => ?_, ?_, ?_⟩
  · obtain rfl : s = 1 := by omega
    decide
  · he_cases <;>
      simp [LinearChordDiagram.toJacobiDiagram, chordCD, chordPair, Equiv.swap_apply_def]
  · he_cases <;>
      simp [LinearChordDiagram.toJacobiDiagram, chordCD, chordPair, tadpole, tadPair]

/-- STU's loop case in `A^l`: the tadpole on the line is `T - U = 0` (`A^l_1` is spanned by the
isolated chord). -/
theorem long_tadpole_eq_zero :
    (Submodule.Quotient.mk (Finsupp.single ⟨tadpole, tadpole_isBoundaryConnected⟩ 1) :
      LongJacobiSpace ℚ) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  apply Submodule.subset_span
  show Relator ℚ false (Finsupp.lmapDomain ℚ ℚ Subtype.val _)
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  convert Relator.stu (R := ℚ) (asihx := false) isSTU_tadpole using 1
  rw [sub_add_cancel]

/-- STU's loop case over `ℤ` (no `1/2`, so AS alone would only give `2 • tadpole = 0`): the
tadpole on the line is `0` in `A_f(↑)`. -/
theorem tadpole_eq_zero_int :
    (Submodule.Quotient.mk (Finsupp.single tadpole 1) : JacobiSpace ℤ Line Empty) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  apply Submodule.subset_span
  show Relator ℤ true _
  convert Relator.stu (R := ℤ) (asihx := true) isSTU_tadpole using 1
  rw [sub_add_cancel]

theorem isDisjUnion_emptyD {L : Type*} (D : JacobiDiagram Nil L) :
    IsDisjUnion (emptyD Nil L) D D :=
  ⟨by simp [emptyD], by simp [emptyD], by simp [emptyD], fun _ _ => rfl⟩

/-- The empty diagram is the unit of `B`. -/
theorem open_empty_eq_one : amk (emptyD Nil Unit) = 1 := by
  simpa [amk] using RingQuot.mkAlgHom_rel ℚ (AlgRel.empty (R := ℚ) (D := emptyD Nil Unit) rfl)

/-- The product of the empty diagram with `D` is `D` (by disjoint union alone). -/
theorem open_empty_mul (D : JacobiDiagram Nil Unit) : amk (emptyD Nil Unit) * amk D = amk D := by
  simpa [amk] using RingQuot.mkAlgHom_rel ℚ (AlgRel.union (R := ℚ) (isDisjUnion_emptyD D))

/-- `B` is commutative on two diagrams whose names overlap (both use the leg `0`), so that neither
is the disjoint union of the other with anything: the strut and the lollipop. -/
theorem open_mul_comm :
    (JacobiAlgebra.toCompletion ℚ Unit (amk strut) : OpenJacobiAlgebra ℚ) *
        JacobiAlgebra.toCompletion ℚ Unit (amk lollipop) =
      JacobiAlgebra.toCompletion ℚ Unit (amk lollipop) *
        JacobiAlgebra.toCompletion ℚ Unit (amk strut) :=
  mul_comm _ _

/-- Test in `B = OpenJacobiAlgebra`: the product of the empty diagram with `D` is `D`. -/
theorem openJacobiAlgebra_empty_mul (D : JacobiDiagram Nil Unit) :
    (JacobiAlgebra.toCompletion ℚ Unit (amk (emptyD Nil Unit)) : OpenJacobiAlgebra ℚ) *
        JacobiAlgebra.toCompletion ℚ Unit (amk D) = JacobiAlgebra.toCompletion ℚ Unit (amk D) := by
  rw [← map_mul, open_empty_mul]

/-- Degenerate: the empty vacuum diagram is the unit of `A(∅)`. -/
theorem vacuum_empty_eq_one : amk (emptyD Nil Empty) = (1 : JacobiAlgebra ℚ Empty) := by
  simpa [amk] using RingQuot.mkAlgHom_rel ℚ (AlgRel.empty (R := ℚ) (D := emptyD Nil Empty) rfl)

/-- The pairing of the vacuum dumbbell. -/
def dumbPair (e : HalfEdge Nil Empty) : HalfEdge Nil Empty :=
  if e = inner 0 0 then inner 1 0 else if e = inner 1 0 then inner 0 0 else
  if e = inner 0 1 then inner 0 2 else if e = inner 0 2 then inner 0 1 else
  if e = inner 1 1 then inner 1 2 else if e = inner 1 2 then inner 1 1 else e

/-- The vacuum dumbbell: two trivalent vertices, each with a loop, joined by an edge. -/
def dumbbell : JacobiDiagram Nil Empty where
  ends := {inner 0 0, inner 0 1, inner 0 2, inner 1 0, inner 1 1, inner 1 2}
  pair := dumbPair
  pair_pair := by he_cases <;> simp [dumbPair]
  pair_eq_self := by he_cases <;> simp [dumbPair]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all

/-- `A(∅)` is commutative on two vacuum diagrams whose names overlap (both use the vertices `0`
and `1`): the theta graph and the dumbbell. -/
theorem vacuum_mul_comm :
    (JacobiAlgebra.toCompletion ℚ Empty (amk (theta Nil Empty)) : VacuumJacobiAlgebra ℚ) *
        JacobiAlgebra.toCompletion ℚ Empty (amk dumbbell) =
      JacobiAlgebra.toCompletion ℚ Empty (amk dumbbell) *
        JacobiAlgebra.toCompletion ℚ Empty (amk (theta Nil Empty)) :=
  mul_comm _ _

section Aug

variable {X : TangleSkeleton} {Y : Type*}

theorem ends_eq_empty_iff (D : JacobiDiagram X Y) : D.ends = ∅ ↔ ∀ e, D.pair e = e := by
  simp [Finset.eq_empty_iff_forall_notMem, D.pair_eq_self]

theorem mem_ends_of_pair_ne {D : JacobiDiagram X Y} {e : HalfEdge X Y} (h : D.pair e ≠ e) :
    e ∈ D.ends := by
  by_contra hn
  exact h ((D.pair_eq_self e).mpr hn)

theorem relabel_empty {σ : Equiv.Perm (HalfEdge X Y)} {D E : JacobiDiagram X Y}
    (h : IsRelabel σ D E) : D.ends = ∅ ↔ E.ends = ∅ := by
  rw [ends_eq_empty_iff, ends_eq_empty_iff]
  constructor
  · intro hD e
    have := h (σ.symm e)
    rwa [hD, Equiv.apply_symm_apply] at this
  · intro hE e
    have := h e
    rw [hE] at this
    exact σ.injective this.symm

/-- The indicator of the empty diagram. -/
noncomputable def emptyInd (D : JacobiDiagram X Y) : ℚ := by
  classical exact if D.ends = ∅ then 1 else 0

theorem emptyInd_of_ne {D : JacobiDiagram X Y} (h : D.ends ≠ ∅) : emptyInd D = 0 := by
  simp [emptyInd, h]

/-- The degree-zero functional: the total coefficient of the empty diagrams. -/
noncomputable def augL (X : TangleSkeleton) (Y : Type*) : (JacobiDiagram X Y →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ emptyInd

theorem augL_single (D : JacobiDiagram X Y) : augL X Y (Finsupp.single D 1) = emptyInd D := by
  simp [augL]

/-- Every relator has total coefficient zero on the empty diagrams. -/
theorem augL_relator {b : Bool} {r : JacobiDiagram X Y →₀ ℚ} (hr : Relator ℚ b r) :
    augL X Y r = 0 := by
  cases hr
  next D D' h =>
    obtain ⟨σ, hσ, -⟩ := h
    by_cases hD : D.ends = ∅
    · simp [augL_single, emptyInd, hD, (relabel_empty hσ).mp hD]
    · have hD' : D'.ends ≠ ∅ := fun h => hD ((relabel_empty hσ).mpr h)
      simp [augL_single, emptyInd_of_ne hD, emptyInd_of_ne hD']
  next D D' _ h =>
    obtain ⟨v, hv, hσ⟩ := h
    have h1 := Finset.ne_empty_of_mem hv
    have h2 : D'.ends ≠ ∅ := fun h => h1 ((relabel_empty hσ).mpr h)
    simp [augL_single, emptyInd_of_ne h1, emptyInd_of_ne h2]
  next D₁ D₂ D₃ _ h =>
    obtain ⟨u, w, huw, hp, h12, h23⟩ := h
    have h1 : D₁.ends ≠ ∅ :=
      Finset.ne_empty_of_mem (mem_ends_of_pair_ne (by rw [hp]; simp [huw.symm]))
    have h2 : D₂.ends ≠ ∅ := fun h => h1 ((relabel_empty h12).mpr h)
    have h3 : D₃.ends ≠ ∅ := fun h => h2 ((relabel_empty h23).mpr h)
    simp [augL_single, emptyInd_of_ne h1, emptyInd_of_ne h2, emptyInd_of_ne h3]
  next S T U h =>
    obtain ⟨v, j, t, t', htt, hp, -, hTU, hT⟩ := h
    have h1 : S.ends ≠ ∅ := Finset.ne_empty_of_mem (mem_ends_of_pair_ne (by rw [hp]; simp))
    have hne : S.pair (HalfEdge.inner v 2) ≠ HalfEdge.foot j t := by
      intro heq
      have := congrArg S.pair (heq.trans hp.symm)
      rw [S.pair_pair, S.pair_pair] at this
      simp at this
    have h2 : T.ends ≠ ∅ := Finset.ne_empty_of_mem (a := HalfEdge.foot j t)
      (mem_ends_of_pair_ne (by
        rw [hT, if_pos rfl]
        split_ifs
        · simp only [ne_eq, HalfEdge.foot.injEq, true_and]; omega
        · simpa using hne))
    have h3 : U.ends ≠ ∅ := fun h => h2 ((relabel_empty hTU).mpr h)
    simp [augL_single, emptyInd_of_ne h1, emptyInd_of_ne h2, emptyInd_of_ne h3]

theorem span_le_ker (b : Bool) :
    Submodule.span ℚ {r | Relator ℚ b r} ≤ LinearMap.ker (augL X Y) := by
  rw [Submodule.span_le]
  intro r hr
  exact augL_relator hr

end Aug

/-- Degenerate: the empty diagram is a nonzero element of degree `0` of `A_f(X ∪ Y)`. -/
theorem empty_mem_gradedPart_zero (X : TangleSkeleton) (Y : Type*) :
    jmk (emptyD X Y) ∈ JacobiSpace.gradedPart ℚ X Y 0 ∧ jmk (emptyD X Y) ≠ 0 := by
  refine ⟨Submodule.subset_span ⟨emptyD X Y, by simp [JacobiDiagram.degree, emptyD], rfl⟩,
    fun h => ?_⟩
  rw [jmk, Submodule.Quotient.mk_eq_zero] at h
  have := span_le_ker true h
  simp [LinearMap.mem_ker, augL_single, emptyInd, emptyD] at this

/-- The strut (two univalent vertices) lies in degree `1`. -/
theorem strut_mem_gradedPart_one : jmk strut ∈ JacobiSpace.gradedPart ℚ Nil Unit 1 :=
  Submodule.subset_span ⟨strut, by decide, rfl⟩

/-- The renaming of the tripod: vertex `0` renumbered `1` and rotated by one slot, the foot at
`3` moved to `2`. -/
def renameTripod : HalfEdge Line Empty → HalfEdge Line Empty
  | .inner 0 k => .inner 1 (k + 1)
  | .inner 1 k => .inner 0 (k + 2)
  | .foot j 2 => .foot j 3
  | .foot j 3 => .foot j 2
  | e => e

theorem renameTripod_involutive : Function.Involutive renameTripod := by
  he_cases <;> rfl

/-- The pairing of the renamed tripod. -/
def tripod2Pair (e : HalfEdge Line Empty) : HalfEdge Line Empty :=
  if e = inner 1 1 then foot l 1 else if e = foot l 1 then inner 1 1 else
  if e = inner 1 2 then foot l 2 else if e = foot l 2 then inner 1 2 else
  if e = inner 1 0 then foot l 0 else if e = foot l 0 then inner 1 0 else e

/-- The renamed tripod: vertex `1`, feet `0, 1, 2`. -/
def tripod2 : JacobiDiagram Line Empty where
  ends := {inner 1 0, inner 1 1, inner 1 2, foot l 0, foot l 1, foot l 2}
  pair := tripod2Pair
  pair_pair := by he_cases <;> simp [tripod2Pair]
  pair_eq_self := by he_cases <;> simp [tripod2Pair]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all

/-- Renaming: the tripod and the tripod with a renumbered, rotated vertex and a moved foot are
isomorphic. -/
theorem isIso_tripod : IsIso tripod tripod2 := by
  refine ⟨Function.Involutive.toPerm _ renameTripod_involutive, ?_, ?_, fun y => y.elim,
    fun _ t => if t = 2 then 3 else if t = 3 then 2 else t, ?_, ?_, ?_⟩
  · he_cases <;> simp [Function.Involutive.coe_toPerm, renameTripod, tripod, tripod2,
      tripodPair, tripod2Pair]
  · rintro (_ | _ | v)
    · exact ⟨1, 1, fun k => rfl⟩
    · exact ⟨0, 2, fun k => rfl⟩
    · exact ⟨v + 2, 0, fun k => by simp [Function.Involutive.coe_toPerm, renameTripod]⟩
  · intro j t
    rcases t with _ | _ | _ | _ | t <;> rfl
  · intro a s t hs ht hst
    simp [tripod] at hs ht
    dsimp only
    split_ifs <;> omega
  · intro j s t u hs ht hu h1 h2
    simp [tripod] at hs ht hu
    dsimp only
    split_ifs <;> omega

/-- Renaming: the two tripods have the same class in `A_f`. -/
theorem jmk_tripod_rename : jmk tripod = jmk tripod2 := by
  rw [jmk, jmk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Relator.iso isIso_tripod)

/-- Split a half-edge of a diagram on the empty skeleton with four legs. -/
macro "he_cases4" : tactic => `(tactic| (intro e; rcases e with ⟨_ | _ | _, k⟩ |
  ⟨y, _ | _ | _ | _ | _⟩ | ⟨j, t⟩ <;> (try fin_cases k)))

/-- The pairing of an `H` diagram: the edge `u₀ w₀` between the vertices `0` and `1`, the legs
`0, 1, 2` at `a, b, c`, the leg `3` at `w₂`. -/
def hPair (a b c e : HalfEdge Nil Unit) : HalfEdge Nil Unit :=
  if e = inner 0 0 then inner 1 0 else if e = inner 1 0 then inner 0 0 else
  if e = a then leg () 0 else if e = leg () 0 then a else
  if e = b then leg () 1 else if e = leg () 1 then b else
  if e = c then leg () 2 else if e = leg () 2 then c else
  if e = inner 1 2 then leg () 3 else if e = leg () 3 then inner 1 2 else e

/-- The `H` diagram on four legs. -/
def hD1 : JacobiDiagram Nil Unit where
  ends := {inner 0 0, inner 0 1, inner 0 2, inner 1 0, inner 1 1, inner 1 2,
    leg () 0, leg () 1, leg () 2, leg () 3}
  pair := hPair (inner 0 1) (inner 0 2) (inner 1 1)
  pair_pair := by he_cases4 <;> simp [hPair]
  pair_eq_self := by he_cases4 <;> simp [hPair]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The `H` diagram with the ends at `u₁, u₂, w₁` moved once. -/
def hD2 : JacobiDiagram Nil Unit where
  ends := {inner 0 0, inner 0 1, inner 0 2, inner 1 0, inner 1 1, inner 1 2,
    leg () 0, leg () 1, leg () 2, leg () 3}
  pair := hPair (inner 0 2) (inner 1 1) (inner 0 1)
  pair_pair := by he_cases4 <;> simp [hPair]
  pair_eq_self := by he_cases4 <;> simp [hPair]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The `H` diagram with the ends at `u₁, u₂, w₁` moved twice. -/
def hD3 : JacobiDiagram Nil Unit where
  ends := {inner 0 0, inner 0 1, inner 0 2, inner 1 0, inner 1 1, inner 1 2,
    leg () 0, leg () 1, leg () 2, leg () 3}
  pair := hPair (inner 1 1) (inner 0 1) (inner 0 2)
  pair_pair := by he_cases4 <;> simp [hPair]
  pair_eq_self := by he_cases4 <;> simp [hPair]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all

/-- An IHX triple exists: the three placements of the legs around the internal edge of `H`. -/
theorem isIHX_h : IsIHX hD1 hD2 hD3 := by
  refine ⟨0, 1, by decide, rfl, ?_, ?_⟩ <;>
    he_cases4 <;> simp [hD1, hD2, hD3, hPair, Equiv.swap_apply_def, Equiv.Perm.mul_apply]

/-- IHX: the sum of the three `H` diagrams vanishes in `A_f`. -/
theorem ihx_h : jmk hD1 + jmk hD2 + jmk hD3 = 0 := by
  rw [jmk, jmk, jmk, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Relator.ihx rfl isIHX_h)

/-- A chord diagram on the circle is a Chinese character diagram of the same degree. -/
theorem chineseCharacterDiagram_of_chord_degree (C : LinearChordDiagram) :
    (ChineseCharacterDiagram.mk ⟨C.toJacobiDiagram (.inl ⟨0, by decide⟩),
      (toJacobiDiagram_test C _).2.2⟩).degree = C.degree :=
  (toJacobiDiagram_test C _).1

theorem tripod2_isBoundaryConnected : tripod2.IsBoundaryConnected := by
  intro e he
  simp only [tripod2, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨_, by decide, .refl⟩ | exact ⟨_, by decide, .single (Or.inl rfl)⟩

/-- Renaming in `D^l`: the two tripods are one long Jacobi diagram. -/
theorem longJacobiDiagram_mk_tripod :
    LongJacobiDiagram.mk ⟨tripod, tripod_isBoundaryConnected⟩ =
      LongJacobiDiagram.mk ⟨tripod2, tripod2_isBoundaryConnected⟩ :=
  Quotient.sound isIso_tripod

/-- Renaming in `A^l`: the two tripods have the same class. -/
theorem long_tripod_rename :
    (Submodule.Quotient.mk (Finsupp.single ⟨tripod, tripod_isBoundaryConnected⟩ 1) :
      LongJacobiSpace ℚ) =
    Submodule.Quotient.mk (Finsupp.single ⟨tripod2, tripod2_isBoundaryConnected⟩ 1) := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  apply Submodule.subset_span
  show Relator ℚ false (Finsupp.lmapDomain ℚ ℚ Subtype.val _)
  simp only [map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact Relator.iso isIso_tripod

/-- The bare line, as a long Jacobi diagram. -/
def emptyLong : NamedLongJacobiDiagram := ⟨emptyD Line Empty, fun e he => by simp [emptyD] at he⟩

/-- Degenerate: the empty long diagram is nonzero in `A^l` (the degree-0 functional kills every
relator). -/
theorem long_empty_ne_zero :
    (Submodule.Quotient.mk (Finsupp.single emptyLong 1) : LongJacobiSpace ℚ) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have hle : Submodule.span ℚ {r : NamedLongJacobiDiagram →₀ ℚ |
      Relator ℚ false (r.mapDomain Subtype.val)} ≤
      LinearMap.ker ((augL Line Empty).comp (Finsupp.lmapDomain ℚ ℚ Subtype.val)) := by
    rw [Submodule.span_le]
    intro r hr
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
      Finsupp.lmapDomain_apply]
    exact augL_relator hr
  have := hle h
  simp [LinearMap.mem_ker, Finsupp.mapDomain_single, augL_single, emptyInd, emptyLong,
    emptyD] at this

/-- The augmentation `A_f(∅ ∪ L) → ℚ`: the empty diagram to `1`, every other diagram to `0`. -/
noncomputable def aug (L : Type*) : JacobiAlgebra ℚ L →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ emptyInd, by
    intro x y h
    cases h
    next D E F hDEF =>
      obtain ⟨-, hF, -, -⟩ := hDEF
      have hF' : F.ends = ∅ ↔ D.ends = ∅ ∧ E.ends = ∅ := by
        simp only [Finset.eq_empty_iff_forall_notMem, hF, not_or]
        exact ⟨fun h => ⟨fun e => (h e).1, fun e => (h e).2⟩, fun h e => ⟨h.1 e, h.2 e⟩⟩
      simp only [map_mul, FreeAlgebra.lift_ι_apply, emptyInd, hF']
      split_ifs <;> simp_all
    next D hD => simp [emptyInd, hD]
    next r hr =>
      have h1 := Finsupp.apply_linearCombination ℚ (FreeAlgebra.lift ℚ emptyInd).toLinearMap
        (FreeAlgebra.ι ℚ) r
      simp only [AlgHom.toLinearMap_apply] at h1
      rw [map_zero, h1]
      have h2 : (FreeAlgebra.lift ℚ emptyInd).toLinearMap ∘ FreeAlgebra.ι ℚ =
          (emptyInd : JacobiDiagram (TangleSkeleton.twist 0) L → ℚ) :=
        funext fun D => by simp
      rw [h2]
      exact augL_relator hr⟩

theorem aug_amk {L : Type*} (D : JacobiDiagram Nil L) : aug L (amk D) = emptyInd D := by
  simp [aug, amk, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- Degenerate: the degree-completed `A(∅)` is not the zero ring (its degree-`0` truncation is
`ℚ`, through the augmentation). -/
theorem vacuum_one_ne_zero : (1 : VacuumJacobiAlgebra ℚ) ≠ 0 := by
  intro h
  have h1 : (1 : JacobiAlgebra ℚ Empty ⧸ JacobiAlgebra.degreeIdeal ℚ Empty 1) = 0 :=
    congrArg (fun x : VacuumJacobiAlgebra ℚ => x.1 1) h
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem] at h1
  have hle : JacobiAlgebra.degreeIdeal ℚ Empty 1 ≤
      RingHom.ker (aug Empty : JacobiAlgebra ℚ Empty →+* ℚ) := by
    rw [JacobiAlgebra.degreeIdeal, Ideal.span_le]
    rintro _ ⟨D, hD, rfl⟩
    have hne : D.ends ≠ ∅ := fun he => by
      simp [JacobiDiagram.degree, he] at hD
    have := aug_amk D
    rw [emptyInd_of_ne hne] at this
    exact this
  have := hle h1
  simp at this

theorem one_notMem_degreeIdeal_one :
    (1 : JacobiAlgebra ℚ Empty) ∉ JacobiAlgebra.degreeIdeal ℚ Empty 1 := by
  intro h1
  have hle : JacobiAlgebra.degreeIdeal ℚ Empty 1 ≤
      RingHom.ker (aug Empty : JacobiAlgebra ℚ Empty →+* ℚ) := by
    rw [JacobiAlgebra.degreeIdeal, Ideal.span_le]
    rintro _ ⟨D, hD, rfl⟩
    have hne : D.ends ≠ ∅ := fun he => by
      simp [JacobiDiagram.degree, he] at hD
    have := aug_amk D
    rw [emptyInd_of_ne hne] at this
    exact this
  have := hle h1
  simp at this

/-- In the completed `A(∅)`, the theta graph (degree `1`) is not the unit (the empty diagram):
their degree-`0` truncations differ. -/
theorem vacuum_theta_ne_one :
    (JacobiAlgebra.toCompletion ℚ Empty (amk (theta Nil Empty)) : VacuumJacobiAlgebra ℚ) ≠ 1 := by
  intro h
  have h1 : Ideal.Quotient.mk (JacobiAlgebra.degreeIdeal ℚ Empty 1) (amk (theta Nil Empty)) = 1 :=
    congrArg (fun x : VacuumJacobiAlgebra ℚ => x.1 1) h
  have h2 : amk (theta Nil Empty) ∈ JacobiAlgebra.degreeIdeal ℚ Empty 1 :=
    Ideal.subset_span ⟨theta Nil Empty, (by decide : 1 ≤ (theta Nil Empty).degree), rfl⟩
  rw [Ideal.Quotient.eq_zero_iff_mem.2 h2] at h1
  exact one_notMem_degreeIdeal_one (Ideal.Quotient.eq_zero_iff_mem.1 h1.symm)

/-- Test in the completed `A(∅)`: the empty diagram times the theta graph is the theta graph. -/
theorem vacuum_empty_mul_theta :
    (JacobiAlgebra.toCompletion ℚ Empty (amk (emptyD Nil Empty)) : VacuumJacobiAlgebra ℚ) *
        JacobiAlgebra.toCompletion ℚ Empty (amk (theta Nil Empty)) =
      JacobiAlgebra.toCompletion ℚ Empty (amk (theta Nil Empty)) := by
  rw [vacuum_empty_eq_one, map_one, one_mul]

theorem isUnionOfComponents_ends {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    D.IsUnionOfComponents D.ends := ⟨subset_rfl, pair_mem D, D.inner_mem⟩

theorem isUnionOfComponents_empty {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) :
    D.IsUnionOfComponents ∅ := ⟨by simp, by simp, by simp⟩

/-- Degenerate: `Δ(∅) = ∅ ⊗ ∅`. -/
theorem coproduct_empty : coproduct ℚ (emptyD Nil Unit) =
    .single (emptyD Nil Unit) 1 ⊗ₜ .single (emptyD Nil Unit) 1 := by
  have he : (emptyD Nil Unit).ends = ∅ := rfl
  rw [coproduct, Finset.sum_eq_single_of_mem ∅ (by simp [he]) (fun b hb hne => by simp_all)]
  simp [dif_pos (isUnionOfComponents_empty _), restrict_of_eq_empty, he]

/-- The strut is connected, hence primitive: `Δ(strut) = 1 ⊗ strut + strut ⊗ 1`. -/
theorem coproduct_strut : coproduct ℚ strut = .single (emptyD Nil Unit) 1 ⊗ₜ .single strut 1 +
    .single strut 1 ⊗ₜ .single (emptyD Nil Unit) 1 := by
  rw [coproduct, Finset.sum_eq_add_of_mem ∅ strut.ends (Finset.empty_mem_powerset _)
    (Finset.mem_powerset_self _)
    (Finset.nonempty_iff_ne_empty.1 ⟨leg () 0, by simp [strut]⟩).symm ?_]
  · simp only [dif_pos (isUnionOfComponents_empty strut), dif_pos (isUnionOfComponents_ends strut)]
    simp [restrict_of_eq_empty, restrict_of_eq_ends]
  · intro c _ ⟨h1, h2⟩
    try simp only []
    rw [dif_neg]
    intro hcl
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 h1
    have ha : leg () 0 ∈ c ∧ leg () 1 ∈ c := by
      have hp := hcl.2.1 e he
      rcases (by simpa [strut] using hcl.1 he : e = leg () 0 ∨ e = leg () 1) with rfl | rfl
      · exact ⟨he, hp⟩
      · exact ⟨hp, he⟩
    exact h2 (Finset.Subset.antisymm hcl.1 (by simp [strut, Finset.insert_subset_iff, ha.1, ha.2]))

/-- Degenerate, on `A_f`: the descended coproduct sends the class of the empty diagram to
`[∅] ⊗ [∅]`. -/
theorem jacobiSpace_coproduct_empty :
    JacobiSpace.coproduct ℚ Nil Unit (jmk (emptyD Nil Unit)) =
      jmk (emptyD Nil Unit) ⊗ₜ jmk (emptyD Nil Unit) := by
  rw [jmk, JacobiSpace.coproduct, Submodule.liftQ_apply, LinearMap.comp_apply,
    JacobiDiagram.linearCoproduct, Finsupp.linearCombination_single, one_smul, coproduct_empty,
    TensorProduct.map_tmul]
  rfl

/-- Test, on `A_f`: the class of the strut is primitive for the descended coproduct,
`Δ[strut] = [∅] ⊗ [strut] + [strut] ⊗ [∅]`. -/
theorem jacobiSpace_coproduct_strut :
    JacobiSpace.coproduct ℚ Nil Unit (jmk strut) =
      jmk (emptyD Nil Unit) ⊗ₜ jmk strut + jmk strut ⊗ₜ jmk (emptyD Nil Unit) := by
  rw [jmk, JacobiSpace.coproduct, Submodule.liftQ_apply, LinearMap.comp_apply,
    JacobiDiagram.linearCoproduct, Finsupp.linearCombination_single, one_smul, coproduct_strut,
    map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
  rfl

/-- Split a half-edge of a diagram on the line with the vertices `0, …, 3` and the feet `0, …, 3`
named. -/
macro "he_cases4" : tactic => `(tactic| (intro e; rcases e with ⟨_ | _ | _ | _ | _, k⟩ | ⟨y, _⟩ |
  ⟨j, _ | _ | _ | _ | _⟩ <;> (try fin_cases k) <;> (try contradiction)))

/-- The pairing of the theta graph (vertices `1, 3`) beside the tripod (vertex `0`). -/
def thetaTripodPair (e : HalfEdge Line Empty) : HalfEdge Line Empty :=
  if e = inner 1 0 then inner 3 0 else if e = inner 3 0 then inner 1 0 else
  if e = inner 1 1 then inner 3 1 else if e = inner 3 1 then inner 1 1 else
  if e = inner 1 2 then inner 3 2 else if e = inner 3 2 then inner 1 2 else tripodPair e

/-- The theta graph (vertices `1, 3`) beside the tripod `S` on the line (vertex `0`). -/
def thetaTripod : JacobiDiagram Line Empty where
  ends := {inner 0 0, inner 0 1, inner 0 2, foot l 0, foot l 1, foot l 3,
    inner 1 0, inner 1 1, inner 1 2, inner 3 0, inner 3 1, inner 3 2}
  pair := thetaTripodPair
  pair_pair := by he_cases4 <;> simp [thetaTripodPair, tripodPair]
  pair_eq_self := by he_cases4 <;> simp [thetaTripodPair, tripodPair]
  inner_mem := by rintro (_ | _ | _ | _ | v) k k' h <;> fin_cases k' <;> simp_all

theorem eq_of_ends {X : TangleSkeleton} {Y : Type*} {D D' : JacobiDiagram X Y}
    (h : D.ends = D'.ends) (hp : ∀ e ∈ D'.ends, D.pair e = D'.pair e) : D = D' := by
  ext1
  · exact h
  · funext e
    by_cases he : e ∈ D'.ends
    · exact hp e he
    · rw [(D.pair_eq_self e).2 (h ▸ he), (D'.pair_eq_self e).2 he]

/-- The disjoint union of the theta graph with the tripod `S`: the theta graph sits on the vertices
`1, 3` and the tripod on the vertex `0`. -/
theorem vacuumUnion_theta_tripod : vacuumUnion (theta Nil Empty) tripod = thetaTripod := by
  refine eq_of_ends (by decide) fun e he => ?_
  simp only [thetaTripod, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The component of the circle. -/
def o : Fin Circ.circles ⊕ Fin Circ.arcs := .inl ⟨0, by decide⟩

theorem circ_comp (j : Fin Circ.circles ⊕ Fin Circ.arcs) : j = o := by
  rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
  · change j < 1 at hj; obtain rfl : j = 0 := by omega
    rfl
  · change j < 0 at hj; omega

instance : Subsingleton (Fin Circ.circles ⊕ Fin Circ.arcs) :=
  ⟨fun a b => (circ_comp a).trans (circ_comp b).symm⟩

@[simp] theorem circ_eq (j : Fin Circ.circles ⊕ Fin Circ.arcs) : (j = o) = True :=
  eq_true (circ_comp j)

@[simp] theorem circ_eq' (j : Fin Circ.circles ⊕ Fin Circ.arcs) : (o = j) = True :=
  eq_true (circ_comp j).symm

/-- Split a half-edge with `Bool` labels into the finitely many named ones and the rest. -/
macro "he_casesB" : tactic => `(tactic| (intro e; rcases e with ⟨_ | _ | _, k⟩ |
  ⟨_ | _, _ | _ | _⟩ | ⟨j, _ | _ | _ | _ | _⟩ <;> (try fin_cases k) <;> (try contradiction)))

/-- The pairing of the tripod on the circle: slots `2, 0, 1` at the feet `0, 1, 3`. -/
def tripodCircPair (e : HalfEdge Circ Bool) : HalfEdge Circ Bool :=
  if e = inner 0 0 then foot o 1 else if e = foot o 1 then inner 0 0 else
  if e = inner 0 1 then foot o 3 else if e = foot o 3 then inner 0 1 else
  if e = inner 0 2 then foot o 0 else if e = foot o 0 then inner 0 2 else e

/-- The tripod on the circle: one internal (trivalent) vertex joined to three external vertices
at the positions `0, 1, 3` of the circle — a Chinese character diagram of degree `2`.
See more: Bar-Natan, On the Vassiliev knot invariants, Definition 1.8 (the smallest CCD with an
internal vertex; Figure 2 draws a larger one). -/
def tripodCirc : JacobiDiagram Circ Bool where
  ends := {inner 0 0, inner 0 1, inner 0 2, foot o 0, foot o 1, foot o 3}
  pair := tripodCircPair
  pair_pair := by he_casesB <;> simp [tripodCircPair]
  pair_eq_self := by he_casesB <;> simp [tripodCircPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The tripod on the circle has degree `2` (four vertices). -/
theorem tripodCirc_degree : tripodCirc.degree = 2 := by decide

/-- The pairing of two parallel chords `{0, 1}, {2, 3}` on the circle. -/
def circTPair (e : HalfEdge Circ Bool) : HalfEdge Circ Bool :=
  if e = foot o 0 then foot o 1 else if e = foot o 1 then foot o 0 else
  if e = foot o 2 then foot o 3 else if e = foot o 3 then foot o 2 else e

/-- Two parallel chords `{0, 1}, {2, 3}` on the circle: the `T` of the STU relation. -/
def circT : JacobiDiagram Circ Bool where
  ends := {foot o 0, foot o 1, foot o 2, foot o 3}
  pair := circTPair
  pair_pair := by he_casesB <;> simp [circTPair]
  pair_eq_self := by he_casesB <;> simp [circTPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The pairing of two crossed chords `{0, 2}, {1, 3}` on the circle. -/
def circUPair (e : HalfEdge Circ Bool) : HalfEdge Circ Bool :=
  if e = foot o 0 then foot o 2 else if e = foot o 2 then foot o 0 else
  if e = foot o 1 then foot o 3 else if e = foot o 3 then foot o 1 else e

/-- Two crossed chords `{0, 2}, {1, 3}` on the circle: the `U` of the STU relation. -/
def circU : JacobiDiagram Circ Bool where
  ends := {foot o 0, foot o 1, foot o 2, foot o 3}
  pair := circUPair
  pair_pair := by he_casesB <;> simp [circUPair]
  pair_eq_self := by he_casesB <;> simp [circUPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The source's first theorem about CCDs (Bar-Natan, Theorem 6, `A^t ≅ A^c` through STU) in the
model: the tripod on the circle is the `S` of an STU relation with `T = circT`, `U = circU`. -/
theorem isSTU_tripodCirc : IsSTU tripodCirc circT circU := by
  refine ⟨0, o, 1, 2, by decide, by decide, fun s h1 h2 => ?_, ?_, ?_⟩
  · obtain rfl : s = 2 := by omega
    decide
  · he_casesB <;> simp [circT, circU, circTPair, circUPair, Equiv.swap_apply_def]
  · he_casesB <;> simp [circT, circTPair, tripodCirc, tripodCircPair]

/-- STU on the circle with the sign `S = T - U`: the tripod is parallel minus crossed chords. -/
theorem stu_tripodCirc : jmk tripodCirc = jmk circT - jmk circU := by
  rw [jmk, jmk, jmk, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
  have h : Finsupp.single tripodCirc (1 : ℚ) - (Finsupp.single circT 1 - Finsupp.single circU 1) =
      Finsupp.single tripodCirc 1 - Finsupp.single circT 1 + Finsupp.single circU 1 := by
    abel
  rw [h]
  exact Submodule.subset_span (Relator.stu isSTU_tripodCirc)

/-- The pairing of the `Y` diagram on the line: slot `0` at the foot `0`, slots `1, 2` at the
legs labelled `false`, `true`. -/
def yPair (e : HalfEdge Line Bool) : HalfEdge Line Bool :=
  if e = inner 0 0 then foot l 0 else if e = foot l 0 then inner 0 0 else
  if e = inner 0 1 then leg false 0 else if e = leg false 0 then inner 0 1 else
  if e = inner 0 2 then leg true 0 else if e = leg true 0 then inner 0 2 else e

/-- The `Y` diagram on the line with two labelled legs: one trivalent vertex with its slot `0` at
the foot `0` on the line and its slots `1, 2` at legs labelled `false` and `true` — a Jacobi
diagram on `X ∪ Y` with `X` the line and both labels of `Y = Bool` in use (degree `2`). -/
def yDiagram : JacobiDiagram Line Bool where
  ends := {inner 0 0, inner 0 1, inner 0 2, foot l 0, leg false 0, leg true 0}
  pair := yPair
  pair_pair := by he_casesB <;> simp [yPair]
  pair_eq_self := by he_casesB <;> simp [yPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The `Y` diagram has degree `2`. -/
theorem yDiagram_degree : yDiagram.degree = 2 := by decide

/-- The `Y` diagram is strutless: each univalent vertex is joined to the trivalent one. -/
theorem yDiagram_isStrutless : yDiagram.IsStrutless := by
  intro e he h
  simp only [yDiagram, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | simp [HalfEdge.isInner] at h

/-- The coproduct of `A_f(∅ ∪ {∗})` sends the class of an empty diagram `[∅]` to `[∅] ⊗ [∅]`: its
set of components is empty and its one splitting is `∅ = ∅ ⊔ ∅`. The defect it catches: a reduced coproduct `x ↦ Δx - [∅] ⊗ x - x ⊗ [∅]` in place of `Δ`
gives `-[∅] ⊗ [∅]`, detected by the degree-`0` functional on both factors.
Catalogue: qt-def-coproduct-on-the-space-of-jacobi-diagrams. -/
theorem jacobiSpace_coproduct_of_ends_eq_empty :
    ∀ D : JacobiDiagram (.twist 0) Unit, D.ends = ∅ →
      JacobiSpace.coproduct ℚ (.twist 0) Unit (Submodule.Quotient.mk (Finsupp.single D 1)) =
        (Submodule.Quotient.mk (Finsupp.single D 1) : JacobiSpace ℚ (.twist 0) Unit) ⊗ₜ
          (Submodule.Quotient.mk (Finsupp.single D 1) : JacobiSpace ℚ (.twist 0) Unit) := by
  intro D hD
  obtain rfl : D = emptyD Nil Unit :=
    JacobiDiagram.ext hD (funext fun e => (D.pair_eq_self e).2 (by simp [hD]))
  exact jacobiSpace_coproduct_empty

/-- In `A_f(∅ ∪ L)` the product of the classes of two diagrams is the class of a diagram: a
renamed copy of the first, apart from the second, beside the second. -/
theorem algebra_exists_mul_eq (R : Type*) [CommRing R] (L : Type*)
    (D E : JacobiDiagram (.twist 0) L) :
    ∃ F : JacobiDiagram (.twist 0) L,
      RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) *
          RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R E) =
        RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R F) := by
  classical
  let mk := RingQuot.mkAlgHom R (AlgRel R L)
  have hnofoot : ∀ j : Fin (TangleSkeleton.twist 0).circles ⊕ Fin (TangleSkeleton.twist 0).arcs,
      False := fun j => j.elim (fun i => i.elim0) (fun i => i.elim0)
  let idx : HalfEdge (.twist 0) L → ℕ
    | .inner v _ => v
    | .leg _ n => n
    | .foot _ t => t
  obtain ⟨τ, hτ, hτN⟩ : ∃ τ : ℕ → ℕ, (∀ v, τ (τ v) = v) ∧
      ∀ v, v < (D.ends ∪ E.ends).sup idx + 1 → (D.ends ∪ E.ends).sup idx + 1 ≤ τ v := by
    refine ⟨fun v => if v < (D.ends ∪ E.ends).sup idx + 1 then
      v + ((D.ends ∪ E.ends).sup idx + 1) else
      if v < 2 * ((D.ends ∪ E.ends).sup idx + 1) then v - ((D.ends ∪ E.ends).sup idx + 1)
      else v, fun v => ?_, fun v hv => ?_⟩
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs; omega
  have hidx : ∀ e ∈ D.ends ∪ E.ends, idx e < (D.ends ∪ E.ends).sup idx + 1 :=
    fun e he => Nat.lt_succ_of_le (Finset.le_sup he)
  let s : HalfEdge (.twist 0) L → HalfEdge (.twist 0) L
    | .inner v k => .inner (τ v) k
    | .leg y n => .leg y (τ n)
    | .foot j t => .foot j t
  have hs : Function.Involutive s := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> simp only [s, hτ]
  let σ := Function.Involutive.toPerm s hs
  have hσσ : ∀ e, σ (σ e) = e := hs
  let D' : JacobiDiagram (.twist 0) L :=
    { ends := D.ends.map σ.toEmbedding
      pair := fun e => σ (D.pair (σ e))
      pair_pair := fun e => by simp only [hσσ, D.pair_pair]
      pair_eq_self := fun e => by
        rw [Finset.mem_map_equiv, ← D.pair_eq_self]
        change _ ↔ D.pair (σ e) = σ e
        exact ⟨fun h => by have := congrArg σ h; rwa [hσσ] at this, fun h => by
          rw [h, hσσ]⟩
      inner_mem := fun v k k' h => by
        rw [Finset.mem_map_equiv] at h ⊢
        exact D.inner_mem (τ v) k k' h }
  have hiso : IsIso D D' := ⟨σ, fun e => by
      change σ (D.pair (σ (σ e))) = σ (D.pair e); rw [hσσ],
    fun v => ⟨τ v, 0, fun k => by rw [add_zero]; rfl⟩, fun y n => ⟨τ n, rfl⟩,
    fun _ t => t, fun _ _ => rfl, fun _ _ _ _ _ h => h,
    fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩
  have hdisj : Disjoint D'.ends E.ends := by
    rw [Finset.disjoint_left]
    intro a ha haE
    have ha' : σ a ∈ D.ends := (Finset.mem_map_equiv).1 ha
    have h1 := hidx _ (Finset.mem_union_left _ ha')
    have h2 := hidx _ (Finset.mem_union_right _ haE)
    rcases a with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · have := hτN v h2; change τ v < _ at h1; omega
    · have := hτN n h2; change τ n < _ at h1; omega
    · exact hnofoot j
  have hD'p : ∀ e ∈ D'.ends, D'.pair e ∈ D'.ends := fun e he => by
    by_contra hn
    exact (D'.pair_eq_self e).1 (by rw [← (D'.pair_eq_self _).2 hn, D'.pair_pair]) he
  have hEp : ∀ e ∈ E.ends, E.pair e ∈ E.ends := fun e he => by
    by_contra hn
    exact (E.pair_eq_self e).1 (by rw [← (E.pair_eq_self _).2 hn, E.pair_pair]) he
  let F : JacobiDiagram (.twist 0) L :=
    { ends := D'.ends ∪ E.ends
      pair := fun e => if e ∈ D'.ends then D'.pair e else E.pair e
      pair_pair := fun e => by
        by_cases he : e ∈ D'.ends
        · simp only [he, if_true, hD'p e he, D'.pair_pair]
        · by_cases hE : e ∈ E.ends
          · have : E.pair e ∉ D'.ends := Finset.disjoint_right.1 hdisj (hEp e hE)
            simp only [he, if_false, this, E.pair_pair]
          · have h' := (E.pair_eq_self e).2 hE
            simp only [he, if_false, h']
      pair_eq_self := fun e => by
        by_cases he : e ∈ D'.ends
        · simp only [he, if_true, Finset.mem_union, true_or, not_true_eq_false,
            iff_false]
          exact fun h => (D'.pair_eq_self e).1 h he
        · simp only [he, if_false, Finset.mem_union, false_or, E.pair_eq_self]
      inner_mem := fun v k k' h => by
        rw [Finset.mem_union] at h ⊢
        exact h.imp (D'.inner_mem v k k') (E.inner_mem v k k') }
  have hu1 : IsDisjUnion D' E F := ⟨hdisj, fun e => Finset.mem_union,
    fun e he => if_pos he, fun e he => if_neg (Finset.disjoint_right.1 hdisj he)⟩
  have hDD' : mk (FreeAlgebra.ι R D) = mk (FreeAlgebra.ι R D') := by
    have := RingQuot.mkAlgHom_rel R (AlgRel.relator (R := R) (L := L) (Relator.iso hiso))
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, map_zero] at this
    exact sub_eq_zero.1 this
  have h1 := RingQuot.mkAlgHom_rel R (AlgRel.union (R := R) hu1)
  rw [map_mul] at h1
  exact ⟨F, by rw [hDD']; exact h1⟩

/-- Every element of `A_f(∅ ∪ L)` is a linear combination of classes of diagrams: the unit is
the class of the empty diagram, and a product of classes is a class. -/
theorem algebra_mem_span_diagrams (R : Type*) [CommRing R] (L : Type*)
    (x : JacobiAlgebra R L) :
    x ∈ Submodule.span R (Set.range fun D : JacobiDiagram (.twist 0) L =>
      RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) := by
  set T := Submodule.span R (Set.range fun D : JacobiDiagram (.twist 0) L =>
      RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D))
  have hone : (1 : JacobiAlgebra R L) ∈ T := by
    let Z : JacobiDiagram (.twist 0) L :=
      ⟨∅, id, fun _ => rfl, fun _ => by simp, fun _ _ _ h => by simp at h⟩
    have := RingQuot.mkAlgHom_rel R (AlgRel.empty (R := R) (D := Z) rfl)
    rw [map_one] at this
    rw [← this]
    exact Submodule.subset_span ⟨Z, rfl⟩
  have hmul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, rfl⟩ := hy
      induction hb using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨E, rfl⟩ := hz
        obtain ⟨F, hF⟩ := algebra_exists_mul_eq R L D E
        rw [hF]; exact Submodule.subset_span ⟨F, rfl⟩
      | zero => rw [mul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (AlgRel R L) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r hone
  | grade1 D => exact Submodule.subset_span ⟨D, rfl⟩
  | mul a b ha hb => rw [map_mul]; exact hmul _ ha _ hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-! ### The diagram itself: valence, orientation, vacuum components, relabelling -/

section Structure

variable {X : TangleSkeleton} {Y : Type*}

open Classical in
/-- Trivalence: a trivalent vertex in use has exactly three half-edges in use. -/
theorem card_filter_inner (D : JacobiDiagram X Y) (v : ℕ) (h : HalfEdge.inner v 0 ∈ D.ends) :
    (D.ends.filter fun e => ∃ k, e = HalfEdge.inner v k).card = 3 := by
  have h3 : (D.ends.filter fun e => ∃ k, e = HalfEdge.inner v k) =
      (Finset.univ : Finset (Fin 3)).image (HalfEdge.inner v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, k, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨D.inner_mem v 0 k h, k, rfl⟩
  rw [h3, Finset.card_image_of_injective _ fun a b hab => (HalfEdge.inner.inj hab).2]
  rfl

/-- The edges of a diagram pair its half-edges: their number is even (it is twice the number of
edges). -/
theorem card_ends_even (D : JacobiDiagram X Y) : Even D.ends.card := by
  classical
  have hmem : ∀ e ∈ D.ends, D.pair e ∈ D.ends := fun e he => pair_mem D e he
  have key : ∑ _e ∈ D.ends, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun e _ => D.pair e) (fun e _ => CharTwo.add_self_eq_zero 1)
      (fun e he _ h => (D.pair_eq_self e).1 h he) hmem (fun e _ => D.pair_pair e)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at key
  exact (ZMod.natCast_eq_zero_iff_even).1 key

open Classical in
/-- The half-edges at the trivalent vertices come in threes: their number is three times the
number of trivalent vertices. -/
theorem three_dvd_card_inner (D : JacobiDiagram X Y) :
    3 ∣ (D.ends.filter (·.isInner)).card := by
  let vtx : HalfEdge X Y → ℕ := fun e => match e with
    | .inner v _ => v
    | _ => 0
  rw [Finset.card_eq_sum_card_image vtx]
  refine Finset.dvd_sum fun v hv => ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
  rw [Finset.mem_filter] at he
  rcases e with ⟨w, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · have h0 : HalfEdge.inner w 0 ∈ D.ends := D.inner_mem w k 0 he.1
    have : ((D.ends.filter (·.isInner)).filter fun x => vtx x = vtx (.inner w k)) =
        D.ends.filter fun e => ∃ k, e = HalfEdge.inner w k := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, hi⟩, hv⟩
        rcases x with ⟨w', k'⟩ | ⟨y, n⟩ | ⟨j, t⟩
        · exact ⟨hx, k', by cases hv; rfl⟩
        · cases hi
        · cases hi
      · rintro ⟨hx, k', rfl⟩
        exact ⟨⟨hx, rfl⟩, rfl⟩
    rw [this, card_filter_inner D w h0]
  · cases he.2
  · cases he.2

/-- The degree is half the number of vertices of the dashed graph, trivalent and univalent, and
this number is even. -/
theorem two_mul_degree (D : JacobiDiagram X Y) :
    2 * D.degree = (D.ends.filter (·.isInner)).card / 3 + (D.ends.filter (!·.isInner)).card := by
  classical
  obtain ⟨m, hm⟩ := three_dvd_card_inner D
  have hsplit : D.ends.card =
      (D.ends.filter (·.isInner)).card + (D.ends.filter (!·.isInner)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      cases e.isInner <;> simp
    · rw [Finset.disjoint_filter]
      intro e _ h1 h2
      rw [h1] at h2
      cases h2
  obtain ⟨r, hr⟩ := card_ends_even D
  rw [JacobiDiagram.degree, hm]
  rw [hm] at hsplit
  omega


/-- Loops are allowed: in the lollipop an edge joins two half-edges of one trivalent vertex. -/
theorem exists_loop : ∃ D : JacobiDiagram Nil Unit,
    HalfEdge.inner 0 1 ∈ D.ends ∧ D.pair (.inner 0 1) = .inner 0 2 :=
  ⟨lollipop, by simp [lollipop], by simp [lollipop, lolliPair]⟩

/-- Multiple edges are allowed, and a diagram on the empty skeleton without labels need not be
empty: in the theta graph two trivalent vertices are joined by three edges. -/
theorem exists_triple_edge : ∃ D : JacobiDiagram Nil Empty, D.degree = 1 ∧
    ∀ k, D.pair (.inner 0 k) = .inner 1 k :=
  ⟨theta Nil Empty, by decide, fun k => rfl⟩

/-- A diagram with a trivalent vertex: the tripod on the line has one trivalent vertex, three
legs attached to the line, and degree `2`. -/
theorem exists_tripod : ∃ D : JacobiDiagram Line Empty, D.degree = 2 ∧
    HalfEdge.inner 0 0 ∈ D.ends ∧ ∀ k, ∃ t, D.pair (.inner 0 k) = .foot l t :=
  ⟨tripod, tripod_degree, by simp [tripod], fun k => by
    fin_cases k
    · exact ⟨1, by simp [tripod, tripodPair]⟩
    · exact ⟨3, by simp [tripod, tripodPair]⟩
    · exact ⟨0, by simp [tripod, tripodPair]⟩⟩

/-- The strut has two univalent vertices and degree `1`. -/
theorem strut_degree : strut.degree = 1 := by decide

/-- The lollipop has one trivalent and one univalent vertex, and degree `1`. -/
theorem lollipop_degree : lollipop.degree = 1 := by decide

/-- A vertex cannot be in use with fewer than three half-edges. -/
theorem not_exists_bivalent : ¬ ∃ D : JacobiDiagram X Y,
    HalfEdge.inner 0 0 ∈ D.ends ∧ HalfEdge.inner 0 1 ∈ D.ends ∧ HalfEdge.inner 0 2 ∉ D.ends :=
  fun ⟨D, h0, _, h2⟩ => h2 (D.inner_mem 0 0 2 h0)

/-- A half-edge in use is never glued to itself, and its partner is in use. -/
theorem pair_ne_self (D : JacobiDiagram X Y) {e : HalfEdge X Y} (he : e ∈ D.ends) :
    D.pair e ≠ e ∧ D.pair e ∈ D.ends :=
  ⟨fun h => (D.pair_eq_self e).1 h he, pair_mem D e he⟩


end Structure

/-- The pairing of the tripod with the other orientation of its vertex: the half-edges `1` and
`2` of the vertex have exchanged their feet. -/
def tripodFlipPair (e : HalfEdge Line Empty) : HalfEdge Line Empty :=
  if e = inner 0 0 then foot l 1 else if e = foot l 1 then inner 0 0 else
  if e = inner 0 2 then foot l 3 else if e = foot l 3 then inner 0 2 else
  if e = inner 0 1 then foot l 0 else if e = foot l 0 then inner 0 1 else e

/-- The tripod on the line with the other orientation of its trivalent vertex. -/
def tripodFlip : JacobiDiagram Line Empty where
  ends := {inner 0 0, inner 0 1, inner 0 2, foot l 0, foot l 1, foot l 3}
  pair := tripodFlipPair
  pair_pair := by he_cases <;> simp [tripodFlipPair]
  pair_eq_self := by he_cases <;> simp [tripodFlipPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The orientation of a trivalent vertex is part of a diagram: the tripod on the line and the
tripod with the other cyclic order at its vertex, attached at the same three points, are not
isomorphic. -/
theorem not_isIso_tripodFlip : ¬ IsIso tripod tripodFlip := by
  rintro ⟨σ, hσ, hv, -, φ, hf, harc, -⟩
  have hmem : ∀ e, σ e ∈ tripodFlip.ends ↔ e ∈ tripod.ends := fun e => by
    rw [← not_iff_not, ← tripodFlip.pair_eq_self, ← tripod.pair_eq_self, hσ, σ.apply_eq_iff_eq]
  have m0 : foot l 0 ∈ tripod.ends := by simp [tripod]
  have m1 : foot l 1 ∈ tripod.ends := by simp [tripod]
  have m3 : foot l 3 ∈ tripod.ends := by simp [tripod]
  have f0 := (hmem _).2 m0
  have f1 := (hmem _).2 m1
  have f3 := (hmem _).2 m3
  rw [hf] at f0 f1 f3
  simp only [tripodFlip, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
    HalfEdge.foot.injEq, true_and] at f0 f1 f3
  have h01 := harc ⟨0, by decide⟩ 0 1 m0 m1 (by omega)
  have h13 := harc ⟨0, by decide⟩ 1 3 m1 m3 (by omega)
  change φ l 0 < φ l 1 at h01
  change φ l 1 < φ l 3 at h13
  have e1 : φ l 1 = 1 := by omega
  have e3 : φ l 3 = 3 := by omega
  obtain ⟨w, r, hw⟩ := hv 0
  have hw0 : w = 0 := by
    have := (hmem (inner 0 0)).2 (by simp [tripod])
    rw [hw] at this
    simp only [tripodFlip, Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq,
      reduceCtorEq, or_false] at this
    rcases this with h | h | h <;> exact h.1
  subst hw0
  have a0 := hσ (inner 0 0)
  have a1 := hσ (inner 0 1)
  rw [hw] at a0 a1
  have p0 : tripod.pair (inner 0 0) = foot l 1 := by simp [tripod, tripodPair]
  have p1 : tripod.pair (inner 0 1) = foot l 3 := by simp [tripod, tripodPair]
  rw [p0, hf, e1] at a0
  rw [p1, hf, e3] at a1
  fin_cases r <;> simp [tripodFlip, tripodFlipPair] at a0 a1

section Structure

variable {X : TangleSkeleton} {Y : Type*}

open Classical in
/-- The source's diagrams: every diagram is the disjoint union of a diagram in which every
component of the dashed graph has a leg or a foot, and of a vacuum diagram, which has neither
legs nor feet. -/
theorem exists_isBoundaryConnected_restrict (D : JacobiDiagram X Y) :
    ∃ (S : Finset (HalfEdge X Y)) (h : D.IsUnionOfComponents S),
      (D.restrict S h).IsBoundaryConnected ∧ ∀ e ∈ D.ends, e ∉ S → e.isInner = true := by
  let R : HalfEdge X Y → HalfEdge X Y → Prop := fun a b =>
    b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k'
  let S := D.ends.filter fun e => ∃ e', e'.isInner = false ∧ Relation.ReflTransGen R e e'
  have hS : ∀ e, e ∈ S ↔ e ∈ D.ends ∧ ∃ e', e'.isInner = false ∧ Relation.ReflTransGen R e e' :=
    fun e => Finset.mem_filter
  have hc : D.IsUnionOfComponents S := by
    refine ⟨Finset.filter_subset _ _, fun e he => ?_, fun v k k' hv => ?_⟩
    · obtain ⟨he, e', he', hr⟩ := (hS e).1 he
      exact (hS _).2 ⟨pair_mem D e he, e', he',
        Relation.ReflTransGen.head (Or.inl (D.pair_pair e).symm) hr⟩
    · obtain ⟨he, e', he', hr⟩ := (hS _).1 hv
      exact (hS _).2 ⟨D.inner_mem v k k' he, e', he',
        Relation.ReflTransGen.head (Or.inr ⟨v, k', k, rfl, rfl⟩) hr⟩
  refine ⟨S, hc, fun e he => ?_, fun e he hn => ?_⟩
  · change e ∈ S at he
    obtain ⟨-, e', he', hr⟩ := (hS e).1 he
    refine ⟨e', he', ?_⟩
    have key : ∀ a b, Relation.ReflTransGen R a b → a ∈ S → b ∈ S ∧
        Relation.ReflTransGen (fun a b => b = (D.restrict S hc).pair a ∨
          ∃ v k k', a = .inner v k ∧ b = .inner v k') a b := by
      intro a b hab
      induction hab with
      | refl => exact fun ha => ⟨ha, .refl⟩
      | @tail b c _ hbc ih =>
        intro ha
        obtain ⟨hb, hpath⟩ := ih ha
        rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
        · exact ⟨hc.2.1 b hb, hpath.tail (Or.inl (by simp [JacobiDiagram.restrict, hb]))⟩
        · exact ⟨hc.2.2 v k k' hb, hpath.tail (Or.inr ⟨v, k, k', rfl, rfl⟩)⟩
    exact (key e e' hr he).2
  · by_contra hi
    exact hn ((hS e).2 ⟨he, e, by simpa using hi, .refl⟩)

/-- The identity is a relabelling of every diagram to itself. -/
theorem isRelabel_one (D : JacobiDiagram X Y) : IsRelabel 1 D D := fun _ => rfl

/-- A relabelling carries the half-edges in use onto the half-edges in use. -/
theorem mem_ends_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (e : HalfEdge X Y) : σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- A relabelling keeps the number of half-edges in use. -/
theorem card_ends_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') : D'.ends.card = D.ends.card := by
  have : D'.ends = D.ends.map σ.toEmbedding := Finset.ext fun e => by
    rw [Finset.mem_map_equiv, ← mem_ends_of_isRelabel h, Equiv.apply_symm_apply]
  rw [this, Finset.card_map]

/-- The relabelled diagram is determined by the diagram and the bijection. -/
theorem eq_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' D'' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (h' : IsRelabel σ D D'') : D' = D'' := by
  refine JacobiDiagram.ext (Finset.ext fun e => ?_) (funext fun e => ?_)
  · rw [← σ.apply_symm_apply e, mem_ends_of_isRelabel h, mem_ends_of_isRelabel h']
  · rw [← σ.apply_symm_apply e, h, h']

/-- Relabellings compose. -/
theorem isRelabel_mul {σ τ : Equiv.Perm (HalfEdge X Y)} {D D' D'' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (h' : IsRelabel τ D' D'') : IsRelabel (τ * σ) D D'' := fun e => by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h', h]

/-- The inverse bijection relabels back. -/
theorem isRelabel_inv {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') : IsRelabel σ⁻¹ D' D := fun e => by
  have := h (σ⁻¹ e)
  rw [show σ (σ⁻¹ e) = e from σ.apply_symm_apply e] at this
  rw [this]
  exact (σ.symm_apply_apply _).symm

/-- Isomorphic diagrams have the same degree. -/
theorem degree_eq_of_isIso {D D' : JacobiDiagram X Y} (h : IsIso D D') : D.degree = D'.degree :=
  _root_.JacobiDiagram.degree_eq_of_isIso h

end Structure

/-- Exchanging two half-edges of the vertex of the tripod is not a symmetry of the tripod. -/
theorem not_isRelabel_swap_tripod :
    ¬ IsRelabel (Equiv.swap (inner 0 1) (inner 0 2)) tripod tripod := fun h => by
  have := h (inner 0 1)
  simp [tripod, tripodPair, Equiv.swap_apply_def] at this

/-- Exchanging two half-edges of the vertex of the tripod gives the tripod with the other
orientation. -/
theorem isRelabel_swap_tripod :
    IsRelabel (Equiv.swap (inner 0 1) (inner 0 2)) tripod tripodFlip := by
  he_cases <;> simp [tripod, tripodFlip, tripodPair, tripodFlipPair, Equiv.swap_apply_def]

/-- Antisymmetry: the two orientations of the vertex of the tripod give opposite classes. -/
theorem tripod_add_tripodFlip : jmk tripod + jmk tripodFlip = 0 := by
  rw [jmk, jmk, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Relator.as rfl ⟨0, by simp [tripod], by
    he_cases <;> simp [tripod, tripodFlip, tripodPair, tripodFlipPair, Equiv.swap_apply_def]⟩)

/-! ### Disjoint union, the relations of the algebra, the degree filtration and the completion -/

section Algebra

variable {X : TangleSkeleton} {Y : Type*}

/-- A diagram with ends is not the disjoint union of itself with itself: the two parts of a
disjoint union share no half-edge. -/
theorem not_isDisjUnion_strut_self : ¬ IsDisjUnion strut strut strut := fun h =>
  Finset.disjoint_left.1 h.1 (show leg () 0 ∈ strut.ends by simp [strut]) (by simp [strut])

/-- The two parts of a disjoint union can be exchanged. -/
theorem isDisjUnion_comm {D E F : JacobiDiagram X Y} (h : IsDisjUnion D E F) :
    IsDisjUnion E D F :=
  ⟨h.1.symm, fun e => (h.2.1 e).trans or_comm, h.2.2.2, h.2.2.1⟩

/-- A disjoint union is determined by its two parts. -/
theorem isDisjUnion_unique {D E F F' : JacobiDiagram X Y} (h : IsDisjUnion D E F)
    (h' : IsDisjUnion D E F') : F = F' := by
  have hends : F.ends = F'.ends := Finset.ext fun e => (h.2.1 e).trans (h'.2.1 e).symm
  refine JacobiDiagram.ext hends (funext fun e => ?_)
  by_cases he : e ∈ F.ends
  · rcases (h.2.1 e).1 he with hD | hE
    · rw [h.2.2.1 e hD, h'.2.2.1 e hD]
    · rw [h.2.2.2 e hE, h'.2.2.2 e hE]
  · rw [(F.pair_eq_self e).2 he, (F'.pair_eq_self e).2 (hends ▸ he)]

/-- The half-edges in use of a disjoint union are counted by those of its parts. -/
theorem isDisjUnion_card_ends {D E F : JacobiDiagram X Y} (h : IsDisjUnion D E F) :
    F.ends.card = D.ends.card + E.ends.card := by
  classical
  rw [← Finset.card_union_of_disjoint h.1]
  exact congrArg Finset.card (Finset.ext fun e => (h.2.1 e).trans Finset.mem_union.symm)

/-- The strut is not the disjoint union of the empty diagram with the empty diagram. -/
theorem not_isDisjUnion_empty_empty_strut :
    ¬ IsDisjUnion (emptyD Nil Unit) (emptyD Nil Unit) strut := fun h => by
  have := isDisjUnion_card_ends h
  simp [emptyD, strut] at this

/-- The relation that makes the empty diagram the unit of the algebra. -/
theorem algRel_empty : AlgRel ℚ Unit (FreeAlgebra.ι ℚ (emptyD Nil Unit)) 1 :=
  AlgRel.empty rfl

/-- The relation that makes disjoint union the product: the empty diagram times a diagram `D`. -/
theorem algRel_union_empty (D : JacobiDiagram Nil Unit) :
    AlgRel ℚ Unit (FreeAlgebra.ι ℚ (emptyD Nil Unit) * FreeAlgebra.ι ℚ D) (FreeAlgebra.ι ℚ D) :=
  AlgRel.union (isDisjUnion_emptyD D)

/-- The empty diagram is not `0` in `B`: it is the unit, and the augmentation takes it to `1`. -/
theorem open_empty_ne_zero : amk (emptyD Nil Unit) ≠ 0 := fun h => by
  have h1 := aug_amk (emptyD Nil Unit)
  rw [h, map_zero] at h1
  simp [emptyInd, emptyD] at h1

/-- The antisymmetry relator of the lollipop, read in the algebra: twice the lollipop is `0`. -/
theorem algRel_relator_lollipop :
    AlgRel ℚ Unit (FreeAlgebra.ι ℚ lollipop + FreeAlgebra.ι ℚ lollipop) 0 := by
  have h := AlgRel.relator (R := ℚ) (L := Unit) (Relator.as rfl isAS_lollipop)
  simpa using h

/-- The ideal of degree `0` is the whole algebra: the empty diagram, of degree `0`, is the unit. -/
theorem degreeIdeal_zero : JacobiAlgebra.degreeIdeal ℚ Unit 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← open_empty_eq_one]
  exact Ideal.subset_span ⟨emptyD Nil Unit, Nat.zero_le _, rfl⟩

/-- The class of a diagram lies in the ideal of its degree. -/
theorem amk_mem_degreeIdeal {L : Type*} (D : JacobiDiagram Nil L) :
    amk D ∈ JacobiAlgebra.degreeIdeal ℚ L D.degree :=
  Ideal.subset_span ⟨D, le_refl D.degree, rfl⟩

/-- The strut, of degree `1`, lies in the first ideal of the filtration. -/
theorem strut_mem_degreeIdeal_one : amk strut ∈ JacobiAlgebra.degreeIdeal ℚ Unit 1 := by
  have h := amk_mem_degreeIdeal strut
  rwa [show strut.degree = 1 by decide] at h

/-- A family that jumps from `0` to `1` between the levels `1` and `2`. -/
def jumpFamily : ∀ n : ℕ, JacobiAlgebra ℚ Empty ⧸ JacobiAlgebra.degreeIdeal ℚ Empty n :=
  fun n => if n < 2 then 0 else 1

/-- A family that is not compatible is not in the completion: the family above is `1` at the level
`2` and `0` at the level `1`, and `1` is not `0` modulo the first ideal. -/
theorem jumpFamily_notMem_completionSubalgebra :
    jumpFamily ∉ JacobiAlgebra.completionSubalgebra ℚ Empty := fun h => by
  have h12 := h 1 2 (by norm_num)
  simp only [jumpFamily, show ¬ (2 < 2) by norm_num, show (1 : ℕ) < 2 by norm_num, if_true,
    if_false, map_one] at h12
  exact one_notMem_degreeIdeal_one (Ideal.Quotient.eq_zero_iff_mem.1 h12)

/-- The classes of one element modulo the ideals of the filtration form a compatible family. -/
theorem mk_mem_completionSubalgebra (a : JacobiAlgebra ℚ Empty) :
    (fun n => Ideal.Quotient.mk (JacobiAlgebra.degreeIdeal ℚ Empty n) a) ∈
      JacobiAlgebra.completionSubalgebra ℚ Empty := fun m n h => by
  rw [Ideal.Quotient.factor_mk]

/-- The setoid of isomorphism relates the tripod and its renaming. -/
theorem isoSetoid_tripod : (isoSetoid Line Empty).r tripod tripod2 :=
  isIso_tripod

/-- The setoid of isomorphism does not relate the strut and the empty diagram: their degrees
differ. -/
theorem not_isoSetoid_strut_empty : ¬ (isoSetoid Nil Unit).r strut (emptyD Nil Unit) := fun h =>
  absurd (_root_.JacobiDiagram.degree_eq_of_isIso h) (by decide)

/-- The linear extension of the coproduct takes the strut to `1 ⊗ strut + strut ⊗ 1`. -/
theorem linearCoproduct_strut : linearCoproduct ℚ (Finsupp.single strut 1) =
    .single (emptyD Nil Unit) 1 ⊗ₜ .single strut 1 +
      .single strut 1 ⊗ₜ .single (emptyD Nil Unit) 1 := by
  rw [linearCoproduct, Finsupp.linearCombination_single, one_smul, coproduct_strut]

end Algebra

/-! ## The space, its graded parts and its completion, through linear forms -/

section Forms

variable {X : TangleSkeleton} {Y : Type*}

/-- `D` has no trivalent vertex and exactly `m` ends: a union of chords and struts. -/
def IsStruts (D : JacobiDiagram X Y) (m : ℕ) : Prop :=
  (∀ e ∈ D.ends, e.isInner = false) ∧ D.ends.card = m

/-- A relabelling that keeps the kind of every half-edge keeps the unions of chords and
struts. -/
theorem isStruts_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (hi : ∀ e, (σ e).isInner = e.isInner) (m : ℕ) :
    IsStruts D' m ↔ IsStruts D m := by
  rw [IsStruts, IsStruts, card_ends_of_isRelabel h]
  refine and_congr_left fun _ => ⟨fun hD' e he => ?_, fun hD e he => ?_⟩
  · rw [← hi]
    exact hD' _ ((mem_ends_of_isRelabel h e).2 he)
  · obtain ⟨x, rfl⟩ := σ.surjective e
    rw [hi]
    exact hD _ ((mem_ends_of_isRelabel h x).1 he)

/-- A transposition of two half-edges of the same kind keeps the kind of every half-edge, for
any decision procedure of equality (the relations use the classical one). -/
theorem isInner_swap (inst : DecidableEq (HalfEdge X Y)) (a b : HalfEdge X Y)
    (hab : a.isInner = b.isInner) (e : HalfEdge X Y) :
    (@Equiv.swap _ inst a b e).isInner = e.isInner := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hab]
  · rw [h2, hab]
  · rfl

/-- The relabelling of the IHX relation keeps the kind of every half-edge. -/
theorem isInner_ihx (inst : DecidableEq (HalfEdge X Y)) (u w : ℕ) (e : HalfEdge X Y) :
    ((@Equiv.swap _ inst (.inner u 1) (.inner u 2) *
      @Equiv.swap _ inst (.inner u 2) (.inner w 1)) e).isInner = e.isInner := by
  rw [Equiv.Perm.mul_apply, isInner_swap inst (.inner u 1) (.inner u 2) rfl,
    isInner_swap inst (.inner u 2) (.inner w 1) rfl]

/-- The indicator of the unions of chords and struts with exactly `m` ends. -/
noncomputable def strutInd (m : ℕ) (D : JacobiDiagram X Y) : ℚ := by
  classical exact if IsStruts D m then 1 else 0

theorem strutInd_of_isStruts {D : JacobiDiagram X Y} {m : ℕ} (h : IsStruts D m) :
    strutInd m D = 1 := by
  simp [strutInd, h]

theorem strutInd_of_not {D : JacobiDiagram X Y} {m : ℕ} (h : ¬ IsStruts D m) :
    strutInd m D = 0 := by
  simp [strutInd, h]

theorem strutInd_of_mem {D : JacobiDiagram X Y} {v : ℕ} {k : Fin 3}
    (h : HalfEdge.inner v k ∈ D.ends) (m : ℕ) : strutInd m D = 0 :=
  strutInd_of_not fun hD => Bool.noConfusion (hD.1 _ h)

theorem strutInd_congr {D D' : JacobiDiagram X Y} {m : ℕ} (h : IsStruts D' m ↔ IsStruts D m) :
    strutInd m D' = strutInd m D := by
  by_cases hD : IsStruts D m
  · rw [strutInd_of_isStruts hD, strutInd_of_isStruts (h.2 hD)]
  · rw [strutInd_of_not hD, strutInd_of_not fun hD' => hD (h.1 hD')]

/-- The strut form of order `m` on combinations of diagrams: the total coefficient of the
unions of chords and struts with `m` ends. -/
noncomputable def strutL (X : TangleSkeleton) (Y : Type*) (m : ℕ) :
    (JacobiDiagram X Y →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (strutInd m)

theorem strutL_single (m : ℕ) (D : JacobiDiagram X Y) :
    strutL X Y m (Finsupp.single D 1) = strutInd m D := by
  simp [strutL]

/-- The strut forms vanish on every relator: an isomorphism keeps the unions of chords and
struts, the diagrams of an AS or IHX relation have a trivalent vertex, and in an STU relation
`S` has a trivalent vertex while `T` and `U` differ by the exchange of two feet. -/
theorem strutL_relator (m : ℕ) {b : Bool} {r : JacobiDiagram X Y →₀ ℚ} (hr : Relator ℚ b r) :
    strutL X Y m r = 0 := by
  cases hr
  next D D' h =>
    obtain ⟨σ, hσ, hv, hl, φ, hf, -, -⟩ := h
    have hi : ∀ e, (σ e).isInner = e.isInner := by
      rintro (⟨u, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
      · obtain ⟨w, r, hw⟩ := hv u
        rw [hw]; rfl
      · obtain ⟨n', hn'⟩ := hl y n
        rw [hn']; rfl
      · rw [hf]; rfl
    rw [map_sub, strutL_single, strutL_single, strutInd_congr (isStruts_of_isRelabel hσ hi m),
      sub_self]
  next D D' _ h =>
    obtain ⟨v, hv, hσ⟩ := h
    have hD' : ¬ IsStruts D' m := fun hs =>
      Bool.noConfusion (((isStruts_of_isRelabel hσ (isInner_swap _ _ _ rfl) m).1 hs).1 _ hv)
    rw [map_add, strutL_single, strutL_single, strutInd_of_mem hv, strutInd_of_not hD', add_zero]
  next D₁ D₂ D₃ _ h =>
    obtain ⟨u, w, huw, hp, h12, h23⟩ := h
    have hv : HalfEdge.inner u 0 ∈ D₁.ends := mem_ends_of_pair_ne (by rw [hp]; simp [huw.symm])
    have h2 : ¬ IsStruts D₂ m := fun hs =>
      Bool.noConfusion (((isStruts_of_isRelabel h12 (isInner_ihx _ u w) m).1 hs).1 _ hv)
    have h3 : ¬ IsStruts D₃ m := fun hs =>
      h2 ((isStruts_of_isRelabel h23 (isInner_ihx _ u w) m).1 hs)
    rw [map_add, map_add, strutL_single, strutL_single, strutL_single, strutInd_of_mem hv,
      strutInd_of_not h2, strutInd_of_not h3, add_zero, add_zero]
  next S T U h =>
    obtain ⟨v, j, t, t', -, hp, -, hTU, -⟩ := h
    have hv : HalfEdge.inner v 0 ∈ S.ends := mem_ends_of_pair_ne (by rw [hp]; simp)
    rw [map_add, map_sub, strutL_single, strutL_single, strutL_single, strutInd_of_mem hv,
      strutInd_congr (isStruts_of_isRelabel hTU (isInner_swap _ _ _ rfl) m), zero_sub,
      neg_add_cancel]

/-- The strut form of order `m` on the space of diagrams: the class of a diagram goes to `1`
if the diagram is a union of chords and struts with `m` ends, and to `0` otherwise. -/
noncomputable def strutForm (X : TangleSkeleton) (Y : Type*) (m : ℕ) :
    JacobiSpace ℚ X Y →ₗ[ℚ] ℚ :=
  Submodule.liftQ _ (strutL X Y m) (Submodule.span_le.2 fun _ hr => strutL_relator m hr)

theorem strutForm_mk (m : ℕ) (D : JacobiDiagram X Y) :
    strutForm X Y m (Submodule.Quotient.mk (Finsupp.single D 1)) = strutInd m D := by
  rw [strutForm, Submodule.liftQ_apply, strutL_single]

/-! ### The space -/

/-- The space is not trivial, on any skeleton and with any labels. -/
theorem jacobiSpace_nontrivial :
    ∀ (X : TangleSkeleton) (Y : Type), Nontrivial (JacobiSpace ℚ X Y) := fun X Y =>
  ⟨⟨jmk (emptyD X Y), 0, (empty_mem_gradedPart_zero X Y).2⟩⟩

/-- AS: the classes of the two diagrams of an antisymmetry relation add up to zero. -/
theorem jacobiSpace_mk_add_mk_of_isAS :
    ∀ (X : TangleSkeleton) (Y : Type) (D D' : JacobiDiagram X Y), IsAS D D' →
      Submodule.Quotient.mk (Finsupp.single D 1) + Submodule.Quotient.mk (Finsupp.single D' 1) =
        (0 : JacobiSpace ℚ X Y) := fun _ _ D D' h => by
  rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Relator.as rfl h)

/-! ### The antisymmetry relation is imposed -/

/-- Without skeleton there is no STU relation: with the antisymmetry and IHX relations left
out, a relator is the difference of two isomorphic diagrams, and the sum of the coefficients
vanishes on it. -/
theorem sum_relator_false {r : JacobiDiagram Nil Unit →₀ ℚ} (hr : Relator ℚ false r) :
    Finsupp.linearCombination ℚ (fun _ : JacobiDiagram Nil Unit => (1 : ℚ)) r = 0 := by
  cases hr with
  | iso h => simp
  | as hb _ => exact absurd hb (by decide)
  | ihx hb _ => exact absurd hb (by decide)
  | stu h =>
    obtain ⟨v, j, -⟩ := h
    rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
    · change j < 0 at hj; omega
    · change j < 0 at hj; omega

/-- The lollipop lies in the span of the relators exactly when the antisymmetry relation is one
of them: it is its own reversal at its vertex, so twice the lollipop is an antisymmetry
relator, and without the antisymmetry relation the sum of the coefficients tells it from the
span. -/
@[simp] theorem single_lollipop_mem_span_relator_iff (b : Bool) :
    Finsupp.single lollipop 1 ∈
      Submodule.span ℚ {r : JacobiDiagram Nil Unit →₀ ℚ | Relator ℚ b r} ↔ b = true := by
  cases b
  · refine iff_of_false (fun h => ?_) (by decide)
    have h1 := (Submodule.span_le.2 fun r hr => sum_relator_false hr :
      Submodule.span ℚ {r : JacobiDiagram Nil Unit →₀ ℚ | Relator ℚ false r} ≤
        LinearMap.ker (Finsupp.linearCombination ℚ fun _ : JacobiDiagram Nil Unit => (1 : ℚ))) h
    rw [LinearMap.mem_ker, Finsupp.linearCombination_single] at h1
    norm_num at h1
  · refine iff_of_true ?_ rfl
    have h2 := Submodule.smul_mem _ (2⁻¹ : ℚ) (Submodule.subset_span relator_lollipop_add_self)
    rwa [smul_add, ← add_smul, Finsupp.smul_single, smul_eq_mul,
      show (2⁻¹ + 2⁻¹ : ℚ) * 1 = 1 by norm_num] at h2

/-- The lollipop is zero in the space: the antisymmetry relation at its vertex is imposed. -/
theorem jacobiSpace_lollipop_eq_zero :
    Submodule.Quotient.mk (Finsupp.single lollipop 1) = (0 : JacobiSpace ℚ Nil Unit) :=
  (Submodule.Quotient.mk_eq_zero _).2 ((single_lollipop_mem_span_relator_iff true).2 rfl)

/-- The universal property of the space: a function on diagrams with values in a rational
vector space that is constant on isomorphism classes and satisfies the AS, IHX and STU
relations extends in exactly one way to a linear map on the space. -/
theorem jacobiSpace_lift_existsUnique :
    ∀ (X : TangleSkeleton) (Y M : Type) [AddCommGroup M] [Module ℚ M] (f : JacobiDiagram X Y → M),
      (∀ D D', IsIso D D' → f D = f D') → (∀ D D', IsAS D D' → f D + f D' = 0) →
      (∀ D₁ D₂ D₃, IsIHX D₁ D₂ D₃ → f D₁ + f D₂ + f D₃ = 0) →
      (∀ S T U, IsSTU S T U → f S = f T - f U) →
      ∃! F : JacobiSpace ℚ X Y →ₗ[ℚ] M,
        ∀ D, F (Submodule.Quotient.mk (Finsupp.single D 1)) = f D := by
  intro X Y M _ _ f hiso has hihx hstu
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination ℚ f) (Submodule.span_le.2 ?_), ?_, ?_⟩
  · intro r hr
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    cases hr with
    | iso h =>
      rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
        one_smul, hiso _ _ h, sub_self]
    | as _ h =>
      rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
        one_smul, has _ _ h]
    | ihx _ h =>
      rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, one_smul, hihx _ _ _ h]
    | stu h =>
      rw [map_add, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, one_smul, hstu _ _ _ h]
      abel
  · intro D
    rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
  · intro G hG
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction y using Finsupp.induction_linear with
    | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
    | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
    | single D c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul,
        map_smul, map_smul, hG, Submodule.liftQ_apply, Finsupp.linearCombination_single,
        one_smul]

/-- A diagram without trivalent vertices is not zero, on every skeleton: the relations do not
kill chord diagrams or unions of struts. -/
theorem jacobiSpace_mk_ne_zero_of_vertexFree :
    ∀ (X : TangleSkeleton) (Y : Type) (D : JacobiDiagram X Y),
      (∀ e ∈ D.ends, e.isInner = false) →
        Submodule.Quotient.mk (Finsupp.single D 1) ≠ (0 : JacobiSpace ℚ X Y) := fun X Y D hD h => by
  have h1 := congrArg (strutForm X Y D.ends.card) h
  rw [strutForm_mk, strutInd_of_isStruts ⟨hD, rfl⟩, map_zero] at h1
  exact one_ne_zero h1

/-- Two diagrams without trivalent vertices and with different numbers of ends have different
classes. -/
theorem jacobiSpace_mk_ne_mk_of_card_ne :
    ∀ (X : TangleSkeleton) (Y : Type) (D D' : JacobiDiagram X Y),
      (∀ e ∈ D.ends, e.isInner = false) → D'.ends.card ≠ D.ends.card →
        Submodule.Quotient.mk (Finsupp.single D 1) ≠
          (Submodule.Quotient.mk (Finsupp.single D' 1) : JacobiSpace ℚ X Y) :=
    fun X Y D D' hD hc h => by
  have h1 := congrArg (strutForm X Y D.ends.card) h
  rw [strutForm_mk, strutForm_mk, strutInd_of_isStruts ⟨hD, rfl⟩,
    strutInd_of_not fun hs => hc hs.2] at h1
  exact one_ne_zero h1

/-! ### The graded parts -/

theorem isStruts_degree {D : JacobiDiagram X Y} {m : ℕ} (h : IsStruts D m) : D.degree = m / 2 := by
  have h1 : D.ends.filter (·.isInner) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun e he => by rw [h.1 e he]; simp
  have h2 : D.ends.filter (!·.isInner) = D.ends :=
    Finset.filter_eq_self.2 fun e he => by rw [h.1 e he]; rfl
  rw [JacobiDiagram.degree, h1, h2, h.2]
  simp

/-- The class of every diagram lies in the graded part of its degree. -/
theorem gradedPart_mk_mem :
    ∀ (X : TangleSkeleton) (Y : Type) (D : JacobiDiagram X Y),
      Submodule.Quotient.mk (Finsupp.single D 1) ∈ JacobiSpace.gradedPart ℚ X Y D.degree :=
  fun _ _ D => Submodule.subset_span ⟨D, rfl, rfl⟩

/-- A diagram without trivalent vertices lies in one graded part only, the one of half its
number of ends: the empty diagram is not in positive degree, the strut only in degree `1`. -/
theorem gradedPart_notMem_of_vertexFree :
    ∀ (X : TangleSkeleton) (Y : Type) (D : JacobiDiagram X Y),
      (∀ e ∈ D.ends, e.isInner = false) → ∀ n, n ≠ D.ends.card / 2 →
        Submodule.Quotient.mk (Finsupp.single D 1) ∉ JacobiSpace.gradedPart ℚ X Y n := by
  intro X Y D hD n hn hmem
  have hker : JacobiSpace.gradedPart ℚ X Y n ≤ LinearMap.ker (strutForm X Y D.ends.card) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨E, hE, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, strutForm_mk]
    exact strutInd_of_not fun hs => hn (by rw [← isStruts_degree hs, ← hE])
  have h1 := hker hmem
  rw [LinearMap.mem_ker, strutForm_mk, strutInd_of_isStruts ⟨hD, rfl⟩] at h1
  exact one_ne_zero h1

/-- The strut lies in the graded part of degree `1` and in no other one. -/
theorem strut_mem_gradedPart_iff (n : ℕ) :
    jmk strut ∈ JacobiSpace.gradedPart ℚ Nil Unit n ↔ n = 1 :=
  ⟨fun h => by
    by_contra hn
    exact gradedPart_notMem_of_vertexFree Nil Unit strut (by decide) n hn h,
    fun h => h ▸ strut_mem_gradedPart_one⟩

/-- The graded parts span the space. -/
theorem iSup_gradedPart_eq_top :
    ∀ (X : TangleSkeleton) (Y : Type), ⨆ n, JacobiSpace.gradedPart ℚ X Y n = ⊤ := by
  intro X Y
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | single D c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ c
      (Submodule.mem_iSup_of_mem D.degree (gradedPart_mk_mem X Y D))

/-! ### The degree is a grading -/

/-- A relabelling that keeps the kind of every half-edge keeps the degree. -/
theorem degree_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (hi : ∀ e, (σ e).isInner = e.isInner) : D'.degree = D.degree := by
  have he : D'.ends = D.ends.map σ.toEmbedding := Finset.ext fun e => by
    rw [Finset.mem_map_equiv, ← mem_ends_of_isRelabel h, Equiv.apply_symm_apply]
  simp only [JacobiDiagram.degree, he, Finset.filter_map, Finset.card_map, Function.comp_def,
    Equiv.coe_toEmbedding, hi]

open Classical in
/-- In an STU relation the half-edges of `T` are those of `S` away from the resolved vertex,
and one new foot. -/
theorem stu_ends {S T U : JacobiDiagram X Y} (h : IsSTU S T U) :
    ∃ v j t', HalfEdge.inner v 0 ∈ S.ends ∧ HalfEdge.foot j t' ∉ S.ends ∧
      ∀ e, e ∈ T.ends ↔ e = .foot j t' ∨ (e ∈ S.ends ∧ ∀ k, e ≠ .inner v k) := by
  obtain ⟨v, j, t, t', htt, hS0, hgap, -, hT⟩ := h
  have hv0 : HalfEdge.inner v 0 ∈ S.ends := mem_ends_of_pair_ne (by rw [hS0]; simp)
  have hSt : S.pair (.foot j t) = .inner v 0 := by rw [← hS0, S.pair_pair]
  have ht : HalfEdge.foot j t ∈ S.ends := mem_ends_of_pair_ne (by rw [hSt]; simp)
  have ht' : HalfEdge.foot j t' ∉ S.ends := hgap t' htt le_rfl
  have hft : (HalfEdge.foot j t : HalfEdge X Y) ≠ .foot j t' := fun e =>
    (ne_of_lt htt) (HalfEdge.foot.inj e).2
  have ha : S.pair (.inner v 1) ∈ S.ends := pair_mem S _ (S.inner_mem v 0 1 hv0)
  have hb : S.pair (.inner v 2) ∈ S.ends := pair_mem S _ (S.inner_mem v 0 2 hv0)
  have hbt : S.pair (.inner v 2) ≠ .foot j t := fun e => by
    have h1 := congrArg S.pair e
    rw [S.pair_pair, hSt] at h1
    exact absurd (HalfEdge.inner.inj h1).2 (by decide)
  have hT1 : T.pair (.foot j t) ≠ .foot j t := by
    rw [hT, if_pos rfl]
    split_ifs
    · exact hft.symm
    · exact hbt
  have hT2 : T.pair (.foot j t') ≠ .foot j t' := by
    rw [hT, if_neg hft.symm, if_pos rfl]
    split_ifs
    · exact hft
    · exact fun e => ht' (e ▸ ha)
  refine ⟨v, j, t', hv0, ht', fun e => ?_⟩
  by_cases h1 : e = .foot j t
  · subst h1
    exact iff_of_true (mem_ends_of_pair_ne hT1) (Or.inr ⟨ht, fun k h => by cases h⟩)
  by_cases h2 : e = .foot j t'
  · subst h2
    exact iff_of_true (mem_ends_of_pair_ne hT2) (Or.inl rfl)
  by_cases h3 : ∃ k, e = .inner v k
  · have hp : T.pair e = e := by rw [hT, if_neg h1, if_neg h2, if_pos h3]
    refine iff_of_false ((T.pair_eq_self e).1 hp) ?_
    rintro (h | ⟨-, h⟩)
    · exact h2 h
    · obtain ⟨k, rfl⟩ := h3
      exact h k rfl
  have h3' : ∀ k, e ≠ .inner v k := fun k hk => h3 ⟨k, hk⟩
  by_cases h4 : e = S.pair (.inner v 1)
  · have hp : T.pair e = .foot j t' := by
      rw [hT, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
    exact iff_of_true (mem_ends_of_pair_ne (by rw [hp]; exact Ne.symm h2))
      (Or.inr ⟨h4 ▸ ha, h3'⟩)
  by_cases h5 : e = S.pair (.inner v 2)
  · have hp : T.pair e = .foot j t := by
      rw [hT, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    exact iff_of_true (mem_ends_of_pair_ne (by rw [hp]; exact Ne.symm h1))
      (Or.inr ⟨h5 ▸ hb, h3'⟩)
  have hp : T.pair e = S.pair e := by
    rw [hT, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  rw [← not_iff_not, ← T.pair_eq_self, hp, S.pair_eq_self]
  exact ⟨fun hn h => h.elim h2 fun h' => hn h'.1, fun hn h => hn (Or.inr ⟨h, h3'⟩)⟩

/-- The three diagrams of an STU relation have the same degree: `S` has one trivalent vertex
more and one foot less than `T` and `U`. -/
theorem stu_degree {S T U : JacobiDiagram X Y} (h : IsSTU S T U) :
    T.degree = S.degree ∧ U.degree = S.degree := by
  classical
  have hU : U.degree = T.degree := by
    obtain ⟨v, j, t, t', -, -, -, hTU, -⟩ := h
    exact degree_of_isRelabel hTU (isInner_swap _ _ _ rfl)
  obtain ⟨v, j, t', hv0, ht', hmem⟩ := stu_ends h
  have hV : (Finset.univ.image fun k : Fin 3 => (HalfEdge.inner v k : HalfEdge X Y)) ⊆
      S.ends.filter (·.isInner) := fun e he => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 he
    exact Finset.mem_filter.2 ⟨S.inner_mem v 0 k hv0, rfl⟩
  have hcard : (Finset.univ.image fun k : Fin 3 => (HalfEdge.inner v k : HalfEdge X Y)).card =
      3 := by
    rw [Finset.card_image_of_injective _ fun a b hab => (HalfEdge.inner.inj hab).2]
    rfl
  have hTi : T.ends.filter (·.isInner) = S.ends.filter (·.isInner) \
      Finset.univ.image fun k : Fin 3 => (HalfEdge.inner v k : HalfEdge X Y) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
      hmem e, not_exists]
    constructor
    · rintro ⟨rfl | ⟨he, hk⟩, hin⟩
      · cases hin
      · exact ⟨⟨he, hin⟩, fun k hk' => hk k hk'.symm⟩
    · rintro ⟨⟨he, hin⟩, hk⟩
      exact ⟨Or.inr ⟨he, fun k hk' => hk k hk'.symm⟩, hin⟩
  have hTo : T.ends.filter (!·.isInner) =
      insert (HalfEdge.foot j t') (S.ends.filter (!·.isInner)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, hmem e]
    constructor
    · rintro ⟨h | ⟨he, -⟩, hin⟩
      · exact Or.inl h
      · exact Or.inr ⟨he, hin⟩
    · rintro (rfl | ⟨he, hin⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · refine ⟨Or.inr ⟨he, ?_⟩, hin⟩
        rintro k rfl
        cases hin
  have h1 := Finset.card_sdiff_add_card_eq_card hV
  have h2 : (T.ends.filter (!·.isInner)).card = (S.ends.filter (!·.isInner)).card + 1 := by
    rw [hTo, Finset.card_insert_of_notMem fun h => ht' (Finset.mem_filter.1 h).1]
  have hT : T.degree = S.degree := by
    simp only [JacobiDiagram.degree, hTi, h2]
    omega
  exact ⟨hT, hU.trans hT⟩

/-- The part of degree `n` of a combination of diagrams: the diagrams of degree `n` keep their
coefficients, the others are dropped. -/
noncomputable def degPart (X : TangleSkeleton) (Y : Type*) (n : ℕ) :
    (JacobiDiagram X Y →₀ ℚ) →ₗ[ℚ] JacobiDiagram X Y →₀ ℚ :=
  Finsupp.linearCombination ℚ fun D => if D.degree = n then Finsupp.single D 1 else 0

theorem degPart_single (n : ℕ) (D : JacobiDiagram X Y) :
    degPart X Y n (Finsupp.single D 1) = if D.degree = n then Finsupp.single D 1 else 0 := by
  rw [degPart, Finsupp.linearCombination_single, one_smul]

/-- The relations are homogeneous: the part of degree `n` of a relator is the relator or
zero. -/
theorem degPart_relator {b : Bool} {r : JacobiDiagram X Y →₀ ℚ} (hr : Relator ℚ b r) (n : ℕ) :
    degPart X Y n r = r ∨ degPart X Y n r = 0 := by
  cases hr with
  | @iso D D' h =>
    simp only [map_sub, degPart_single, ← degree_eq_of_isIso h]
    by_cases hn : D.degree = n
    · exact Or.inl (by rw [if_pos hn, if_pos hn])
    · exact Or.inr (by rw [if_neg hn, if_neg hn, sub_self])
  | @as D D' _ h =>
    obtain ⟨v, -, hσ⟩ := h
    simp only [map_add, degPart_single, degree_of_isRelabel hσ (isInner_swap _ _ _ rfl)]
    by_cases hn : D.degree = n
    · exact Or.inl (by rw [if_pos hn, if_pos hn])
    · exact Or.inr (by rw [if_neg hn, if_neg hn, add_zero])
  | @ihx D₁ D₂ D₃ _ h =>
    obtain ⟨u, w, -, -, h12, h23⟩ := h
    have e2 := degree_of_isRelabel h12 (isInner_ihx _ u w)
    have e3 := (degree_of_isRelabel h23 (isInner_ihx _ u w)).trans e2
    simp only [map_add, degPart_single, e2, e3]
    by_cases hn : D₁.degree = n
    · exact Or.inl (by rw [if_pos hn, if_pos hn, if_pos hn])
    · exact Or.inr (by rw [if_neg hn, if_neg hn, if_neg hn, add_zero, add_zero])
  | @stu S T U h =>
    simp only [map_add, map_sub, degPart_single, (stu_degree h).1, (stu_degree h).2]
    by_cases hn : S.degree = n
    · exact Or.inl (by rw [if_pos hn, if_pos hn, if_pos hn])
    · exact Or.inr (by rw [if_neg hn, if_neg hn, if_neg hn, sub_self, zero_add])

/-- The projection of the space onto its part of degree `n`. -/
noncomputable def degProj (X : TangleSkeleton) (Y : Type*) (n : ℕ) :
    JacobiSpace ℚ X Y →ₗ[ℚ] JacobiSpace ℚ X Y :=
  Submodule.mapQ _ _ (degPart X Y n) (Submodule.span_le.2 fun r hr => by
    rw [SetLike.mem_coe, Submodule.mem_comap]
    rcases degPart_relator hr n with h | h
    · rw [h]
      exact Submodule.subset_span hr
    · rw [h]
      exact Submodule.zero_mem _)

theorem degProj_mk (n : ℕ) (D : JacobiDiagram X Y) :
    degProj X Y n (Submodule.Quotient.mk (Finsupp.single D 1)) =
      if D.degree = n then Submodule.Quotient.mk (Finsupp.single D 1) else 0 := by
  rw [degProj, Submodule.mapQ_apply, degPart_single]
  split_ifs <;> rfl

/-- On the part of degree `m` the projection onto the part of degree `n` is the identity if
`m = n` and zero if not. -/
theorem degProj_of_mem {m : ℕ} {x : JacobiSpace ℚ X Y}
    (hx : x ∈ JacobiSpace.gradedPart ℚ X Y m) (n : ℕ) :
    degProj X Y n x = if m = n then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [degProj_mk, show D.degree = m from hD]
  | zero => rw [map_zero, ite_self]
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy]
    split_ifs
    · rfl
    · rw [add_zero]
  | smul a x _ hx =>
    rw [map_smul, hx]
    split_ifs
    · rfl
    · rw [smul_zero]

/-- The graded parts of two different degrees meet in zero. -/
theorem gradedPart_inf_gradedPart_eq_bot :
    ∀ (X : TangleSkeleton) (Y : Type) (m n : ℕ), m ≠ n →
      JacobiSpace.gradedPart ℚ X Y m ⊓ JacobiSpace.gradedPart ℚ X Y n = ⊥ := by
  intro X Y m n h
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have h1 := degProj_of_mem hx.2 n
  have h2 := degProj_of_mem hx.1 n
  rw [if_pos rfl] at h1
  rw [if_neg h] at h2
  exact h1.symm.trans h2

/-- The degree is a grading: the space is the direct sum of its graded parts. -/
theorem gradedPart_isInternal :
    ∀ (X : TangleSkeleton) (Y : Type), DirectSum.IsInternal (JacobiSpace.gradedPart ℚ X Y) := by
  intro X Y
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_)
    (iSup_gradedPart_eq_top X Y)
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  have hle : (⨆ (m : ℕ) (_ : m ≠ n), JacobiSpace.gradedPart ℚ X Y m) ≤
      LinearMap.ker (degProj X Y n) :=
    iSup₂_le fun m hm y hy => LinearMap.mem_ker.2 (by rw [degProj_of_mem hy, if_neg hm])
  have h1 := degProj_of_mem hx n
  rw [if_pos rfl] at h1
  rw [← h1]
  exact LinearMap.mem_ker.1 (hle hx')

/-- The class of a diagram lies in the graded part of degree `n` exactly when the diagram has
degree `n` or its class is zero. -/
theorem gradedPart_mk_mem_iff :
    ∀ (X : TangleSkeleton) (Y : Type) (D : JacobiDiagram X Y) (n : ℕ),
      Submodule.Quotient.mk (Finsupp.single D 1) ∈ JacobiSpace.gradedPart ℚ X Y n ↔
        D.degree = n ∨ Submodule.Quotient.mk (Finsupp.single D 1) = (0 : JacobiSpace ℚ X Y) := by
  intro X Y D n
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hD : D.degree = n
    · exact Or.inl hD
    · have h1 := degProj_of_mem h n
      rw [degProj_mk, if_neg hD, if_pos rfl] at h1
      exact Or.inr h1.symm
  · rintro (h | h)
    · exact h ▸ gradedPart_mk_mem X Y D
    · rw [h]
      exact Submodule.zero_mem _

/-! ### The completion -/

/-- The component of degree `1` of an element of the completion is never the class of the empty
diagram: the components are indexed by the degree, starting with degree `0`. -/
theorem completion_apply_one_ne_empty :
    ∀ (D : JacobiDiagram (.twist 0) Unit), D.ends = ∅ →
      ∀ x : JacobiSpace.Completion ℚ (.twist 0) Unit,
        (x 1 : JacobiSpace ℚ (.twist 0) Unit) ≠ Submodule.Quotient.mk (Finsupp.single D 1) := by
  intro D hD x h
  refine gradedPart_notMem_of_vertexFree (.twist 0) Unit D (by simp [hD]) 1 (by simp [hD]) ?_
  rw [← h]
  exact (x 1).2

/-- No element of a graded part of positive degree is the class of the empty diagram. -/
@[simp] theorem coe_ne_jmk_emptyD (n : ℕ+) (y : JacobiSpace.gradedPart ℚ Nil Unit n) :
    (y : JacobiSpace ℚ Nil Unit) ≠ jmk (emptyD Nil Unit) := fun h =>
  gradedPart_notMem_of_vertexFree Nil Unit (emptyD Nil Unit) (by simp [emptyD]) n
    (by simp [emptyD]) (show jmk (emptyD Nil Unit) ∈ _ from h ▸ y.2)

/-- The completion has a part of degree `0`: the class of the empty diagram is a component of
one of its elements. -/
theorem completion_exists_apply_eq_empty :
    ∃ x : JacobiSpace.Completion ℚ Nil Unit, ∃ n,
      (x n : JacobiSpace ℚ Nil Unit) = jmk (emptyD Nil Unit) :=
  ⟨Pi.single 0 ⟨jmk (emptyD Nil Unit), (empty_mem_gradedPart_zero Nil Unit).1⟩, 0, by
    rw [Pi.single_eq_same]⟩

/-- The pairing of `n` struts: the legs `2 i` and `2 i + 1` are joined for `i < n`. -/
def strutsPair (n : ℕ) : HalfEdge Nil Unit → HalfEdge Nil Unit
  | .leg _ i => if i < 2 * n then (if i % 2 = 0 then .leg () (i + 1) else .leg () (i - 1))
      else .leg () i
  | e => e

/-- The union of `n` struts. -/
def struts (n : ℕ) : JacobiDiagram Nil Unit where
  ends := (Finset.range (2 * n)).image (HalfEdge.leg ())
  pair := strutsPair n
  pair_pair := by
    rintro (_ | ⟨_, i⟩ | _) <;> try rfl
    simp only [strutsPair]
    by_cases h : i < 2 * n
    · by_cases h2 : i % 2 = 0
      · rw [if_pos h, if_pos h2]
        dsimp only
        rw [if_pos (by omega), if_neg (by omega)]
        rfl
      · rw [if_pos h, if_neg h2]
        dsimp only
        rw [if_pos (by omega), if_pos (by omega)]
        congr 1
        omega
    · rw [if_neg h]
      dsimp only
      rw [if_neg h]
  pair_eq_self := by
    rintro (_ | ⟨_, i⟩ | _)
    · simp [strutsPair]
    · have hm : HalfEdge.leg () i ∈ (Finset.range (2 * n)).image (HalfEdge.leg (X := Nil) ()) ↔
          i < 2 * n := by simp
      rw [hm]
      simp only [strutsPair]
      by_cases h : i < 2 * n
      · by_cases h2 : i % 2 = 0
        · rw [if_pos h, if_pos h2]; simp [h]
        · rw [if_pos h, if_neg h2]; simp [h]; omega
      · rw [if_neg h]; simp [h]
    · simp [strutsPair]
  inner_mem := by simp

theorem struts_isStruts (n : ℕ) : IsStruts (struts n) (2 * n) :=
  ⟨fun e he => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rfl, by
    rw [struts, Finset.card_image_of_injective _ fun a b h => by simpa using h,
      Finset.card_range]⟩

theorem struts_degree (n : ℕ) : (struts n).degree = n := by
  rw [isStruts_degree (struts_isStruts n), Nat.mul_div_cancel_left n two_pos]

/-- The completion holds infinite sums: the series of the unions of `n` struts, one in each
degree, has no zero component. -/
theorem completion_exists_forall_ne_zero :
    ∃ x : JacobiSpace.Completion ℚ (.twist 0) Unit,
      ∀ n, (x n : JacobiSpace ℚ (.twist 0) Unit) ≠ 0 :=
  ⟨fun n => ⟨jmk (struts n), Submodule.subset_span ⟨struts n, struts_degree n, rfl⟩⟩,
    fun n => jacobiSpace_mk_ne_zero_of_vertexFree Nil Unit (struts n) (struts_isStruts n).1⟩

/-- The projection onto the part of degree `n` takes its values in the part of degree `n`. -/
theorem degProj_mem (n : ℕ) (x : JacobiSpace ℚ X Y) :
    degProj X Y n x ∈ JacobiSpace.gradedPart ℚ X Y n := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction f using Finsupp.induction_linear with
  | zero => exact (map_zero (degProj X Y n)).symm ▸ Submodule.zero_mem _
  | add f g hf hg =>
    rw [Submodule.Quotient.mk_add, map_add]
    exact Submodule.add_mem _ hf hg
  | single D a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul, map_smul,
      degProj_mk]
    refine Submodule.smul_mem _ a ?_
    split_ifs with hD
    · exact hD ▸ Submodule.subset_span ⟨D, rfl, rfl⟩
    · exact Submodule.zero_mem _

/-- An element of the space has finitely many components that are not zero. -/
theorem finite_setOf_degProj_ne_zero (x : JacobiSpace ℚ X Y) :
    {n : ℕ | degProj X Y n x ≠ 0}.Finite := by
  classical
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (f.support.image JacobiDiagram.degree).finite_toSet.subset fun n hn => ?_
  by_contra hmem
  refine hn ?_
  have h0 : degPart X Y n f = 0 := by
    rw [degPart, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun D hD => ?_
    rw [if_neg fun h => hmem (Finset.mem_coe.2 (Finset.mem_image.2 ⟨D, hD, h⟩)), smul_zero]
  rw [degProj, Submodule.mapQ_apply, h0, Submodule.Quotient.mk_zero]

/-- An element of the space is the sum of its components. -/
theorem finsum_degProj (x : JacobiSpace ℚ X Y) : ∑ᶠ n, degProj X Y n x = x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction f using Finsupp.induction_linear with
  | zero => simp only [Submodule.Quotient.mk_zero, map_zero, finsum_zero]
  | add f g hf hg =>
    simp only [Submodule.Quotient.mk_add, map_add]
    rw [finsum_add_distrib (finite_setOf_degProj_ne_zero _) (finite_setOf_degProj_ne_zero _),
      hf, hg]
  | single D a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul]
    simp only [map_smul, degProj_mk]
    rw [finsum_eq_single _ D.degree fun n hn => by rw [if_neg hn.symm, smul_zero], if_pos rfl]

/-- The components of an element of the space, as an element of the completion. -/
noncomputable def toCompl (X : TangleSkeleton) (Y : Type*) :
    JacobiSpace ℚ X Y →ₗ[ℚ] JacobiSpace.Completion ℚ X Y :=
  LinearMap.pi fun n =>
    (degProj X Y n).codRestrict (JacobiSpace.gradedPart ℚ X Y n) (degProj_mem n)

/-- Exactly one linear map from the space to its completion sends the class of every diagram
to the family with this class in the degree of the diagram and zero in the other degrees. -/
theorem completion_embedding_existsUnique :
    ∀ (X : TangleSkeleton) (Y : Type),
      ∃! ι : JacobiSpace ℚ X Y →ₗ[ℚ] JacobiSpace.Completion ℚ X Y,
        ∀ (D : JacobiDiagram X Y) (n : ℕ),
          (ι (Submodule.Quotient.mk (Finsupp.single D 1)) n : JacobiSpace ℚ X Y) =
            if D.degree = n then Submodule.Quotient.mk (Finsupp.single D 1) else 0 := by
  intro X Y
  refine ⟨toCompl X Y, fun D n => degProj_mk n D, fun ι hι => ?_⟩
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
  | add a b ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
  | single D c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul,
      map_smul, map_smul]
    congr 1
    funext n
    exact Subtype.ext ((hι D n).trans (degProj_mk n D).symm)

/-- The space lies in its completion: this map is injective. -/
theorem completion_embedding_injective :
    ∀ (X : TangleSkeleton) (Y : Type)
      (ι : JacobiSpace ℚ X Y →ₗ[ℚ] JacobiSpace.Completion ℚ X Y),
      (∀ (D : JacobiDiagram X Y) (n : ℕ),
        (ι (Submodule.Quotient.mk (Finsupp.single D 1)) n : JacobiSpace ℚ X Y) =
          if D.degree = n then Submodule.Quotient.mk (Finsupp.single D 1) else 0) →
      Function.Injective ι := by
  intro X Y ι hι
  obtain rfl : ι = toCompl X Y :=
    (completion_embedding_existsUnique X Y).unique hι fun D n => degProj_mk n D
  intro x y h
  rw [← finsum_degProj x, ← finsum_degProj y]
  exact finsum_congr fun n => congrArg Subtype.val (congrFun h n)

/-- The completion is bigger than the space: this map does not reach the series of the unions
of `n` struts, an element of the space having finitely many components that are not zero. -/
theorem completion_embedding_not_surjective :
    ∀ ι : JacobiSpace ℚ (.twist 0) Unit →ₗ[ℚ] JacobiSpace.Completion ℚ (.twist 0) Unit,
      (∀ (D : JacobiDiagram (.twist 0) Unit) (n : ℕ),
        (ι (Submodule.Quotient.mk (Finsupp.single D 1)) n : JacobiSpace ℚ (.twist 0) Unit) =
          if D.degree = n then Submodule.Quotient.mk (Finsupp.single D 1) else 0) →
      ¬ Function.Surjective ι := by
  intro ι hι hs
  obtain rfl : ι = toCompl Nil Unit :=
    (completion_embedding_existsUnique Nil Unit).unique hι fun D n => degProj_mk n D
  obtain ⟨x, hx⟩ := completion_exists_forall_ne_zero
  obtain ⟨y, hy⟩ := hs x
  refine Set.infinite_univ (α := ℕ) ((finite_setOf_degProj_ne_zero y).subset fun n _ => ?_)
  have h := congrArg Subtype.val (congrFun hy n)
  rw [Set.mem_ofPred_eq]
  exact fun h0 => hx n (h.symm.trans h0)

/-- The completion is uncountable: every set of degrees is the set of the nonzero components of
one of its elements. -/
theorem completion_uncountable : Uncountable (JacobiSpace.Completion ℚ (.twist 0) Unit) := by
  classical
  obtain ⟨x, hx⟩ := completion_exists_forall_ne_zero
  refine ⟨fun hc => ?_⟩
  obtain ⟨f, hf⟩ := hc
  refine Function.cantor_injective
    (fun s : Set ℕ => f fun n => if n ∈ s then x n else 0) fun s t hst => ?_
  ext n
  have h := congrFun (hf hst) n
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp only [hs, ht, if_true, if_false] at h
  · exact iff_of_true hs ht
  · exact absurd (congrArg Subtype.val h) (hx n)
  · exact absurd (congrArg Subtype.val h).symm (hx n)
  · exact iff_of_false hs ht

end Forms

/-! ### The half-edges: how many there are at a vertex, on the skeleton and for a label -/

/-- A trivalent vertex has exactly three half-edges. -/
theorem card_inner_slots :
    ∀ (X : TangleSkeleton) (Y : Type) (v : ℕ),
      Nat.card {e : HalfEdge X Y // ∃ k, e = HalfEdge.inner v k} = 3 := by
  intro X Y v
  have e : Fin 3 ≃ {e : HalfEdge X Y // ∃ k, e = HalfEdge.inner v k} :=
    Equiv.ofBijective (fun k => ⟨HalfEdge.inner v k, k, rfl⟩)
      ⟨fun a b h => (HalfEdge.inner.inj (Subtype.ext_iff.1 h)).2,
        fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On the skeleton that is one arc, without labels, a dashed line can end on the arc: there is
a half-edge that is not at a trivalent vertex. -/
theorem exists_not_isInner_on_arc :
    ∃ e : HalfEdge (TangleSkeleton.twist 1) Empty, e.isInner = false :=
  ⟨.foot (.inr (0 : Fin 1)) 0, rfl⟩

/-- On the skeleton that is one circle, without labels, a dashed line can end on the circle. -/
theorem exists_not_isInner_on_circle :
    ∃ e : HalfEdge ((TangleSkeleton.twist 0).withCircles 1) Empty, e.isInner = false :=
  ⟨.foot (.inl (0 : Fin 1)) 0, rfl⟩

/-- The source's setting, one oriented circle and no labels: a half-edge is one of the three at
an internal vertex, or it ends on the circle. -/
theorem inner_or_foot_on_circle :
    ∀ e : HalfEdge ((TangleSkeleton.twist 0).withCircles 1) Empty,
      (∃ v k, e = .inner v k) ∨ ∃ t, e = .foot (.inl (0 : Fin 1)) t := by
  rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j | j, t⟩)
  · exact Or.inl ⟨v, k, rfl⟩
  · exact y.elim
  · exact Or.inr ⟨t, by rw [Subsingleton.elim (α := Fin 1) j 0]⟩
  · exact j.elim0

/-- On one circle without labels the half-edges that are not at an internal vertex are those
that end on the circle, at the external vertices. -/
theorem isInner_eq_false_iff_on_circle :
    ∀ e : HalfEdge ((TangleSkeleton.twist 0).withCircles 1) Empty,
      e.isInner = false ↔ ∃ t, e = .foot (.inl (0 : Fin 1)) t := by
  rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j | j, t⟩)
  · exact ⟨fun h => Bool.noConfusion h, fun ⟨t, h⟩ => by cases h⟩
  · exact y.elim
  · exact ⟨fun _ => ⟨t, by rw [Subsingleton.elim (α := Fin 1) j 0]⟩, fun _ => rfl⟩
  · exact j.elim0

/-- The source's example, the tripod on the circle: the half-edges at internal vertices are the
three of one vertex, and three half-edges end on the circle, at the three external vertices. -/
theorem tripodCirc_vertices :
    tripodCirc.ends.filter (·.isInner) = {inner 0 0, inner 0 1, inner 0 2} ∧
      tripodCirc.ends.filter (!·.isInner) = {foot o 0, foot o 1, foot o 3} := by
  decide

/-- Without skeleton and without labels every half-edge is at a trivalent vertex. -/
theorem isInner_of_empty :
    ∀ e : HalfEdge (TangleSkeleton.twist 0) Empty, e.isInner = true := by
  rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
  · rfl
  · exact y.elim
  · exact j.elim Fin.elim0 Fin.elim0

/-- One label may be carried by several legs: without skeleton and with one label there are
two different half-edges that are not at a trivalent vertex. -/
theorem exists_two_legs_same_label :
    ∃ a b : HalfEdge (TangleSkeleton.twist 0) Unit,
      a ≠ b ∧ a.isInner = false ∧ b.isInner = false :=
  ⟨.leg () 0, .leg () 1, by simp, rfl, rfl⟩

/-- The attaching points on a component of the skeleton are not bounded in number: on one arc,
for every `n` there are `n` different half-edges that are not at a trivalent vertex. -/
theorem exists_injective_not_isInner :
    ∀ n : ℕ, ∃ f : Fin n → HalfEdge (TangleSkeleton.twist 1) Empty,
      Function.Injective f ∧ ∀ i, (f i).isInner = false := fun _ =>
  ⟨fun i => .foot (.inr (0 : Fin 1)) i, fun _ _ h => Fin.ext (HalfEdge.foot.inj h).2,
    fun _ => rfl⟩

/-! ### The diagrams: labels that do not occur, edges between two legs, the degree -/

/-- A label need not occur: the theta graph is a diagram whatever the labels are, and none of
its half-edges is a leg. -/
theorem exists_label_not_used :
    ∃ D : JacobiDiagram (TangleSkeleton.twist 0) Unit,
      D.ends.Nonempty ∧ ∀ n, leg () n ∉ D.ends :=
  ⟨theta _ Unit, ⟨inner 0 0, by simp [theta]⟩, fun n => by simp [theta]⟩

/-- A dashed line may join two univalent vertices: in the strut an edge joins two legs. -/
theorem exists_edge_between_legs :
    ∃ D : JacobiDiagram (TangleSkeleton.twist 0) Unit, ∃ e ∈ D.ends,
      e.isInner = false ∧ (D.pair e).isInner = false :=
  ⟨strut, leg () 0, by simp [strut], rfl, rfl⟩

/-- A diagram without skeleton and without labels that has six half-edges has two trivalent
vertices and nothing else, so its degree is one. -/
theorem degree_of_card_six :
    ∀ D : JacobiDiagram (TangleSkeleton.twist 0) Empty, D.ends.card = 6 → D.degree = 1 := by
  intro D h
  have h1 : D.ends.filter (·.isInner) = D.ends :=
    Finset.filter_true_of_mem fun e _ => isInner_of_empty e
  have h2 : D.ends.filter (!·.isInner) = ∅ :=
    Finset.filter_false_of_mem fun e _ => by simp [isInner_of_empty e]
  rw [JacobiDiagram.degree, h1, h2, h]
  rfl

/-- A diagram without skeleton that consists of two legs has two univalent vertices and
nothing else, so its degree is one. -/
theorem degree_of_two_legs :
    ∀ D : JacobiDiagram (TangleSkeleton.twist 0) Unit, D.ends = {leg () 0, leg () 1} →
      D.degree = 1 := by
  intro D h
  rw [JacobiDiagram.degree, h]
  rfl

/-! ### Relabellings, isomorphisms and the antisymmetry relation

A relabelling by a permutation `σ` of the half-edges carries the first diagram onto the second; an
isomorphism is a relabelling that keeps the cyclic order at every trivalent vertex, the colour of
every leg, the component of every foot and the order of the feet along it (linear on an arc, cyclic
on a circle); the antisymmetry relation exchanges two edges at one trivalent vertex. -/

section RelabelIso

/-- The pairing of the relabelled diagram is the conjugate of the pairing. -/
theorem pair_eq_of_isRelabel {X : TangleSkeleton} {Y : Type*}
    {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D')
    (e : HalfEdge X Y) : D'.pair e = σ (D.pair (σ.symm e)) := by
  rw [← h, σ.apply_symm_apply]

/-- The strut with legs in the places `a`, `b`. -/
def strutAt (a b : ℕ) (hab : a ≠ b) : JacobiDiagram Nil Unit where
  ends := {leg () a, leg () b}
  pair e := if e = leg () a then leg () b else if e = leg () b then leg () a else e
  pair_pair e := by
    by_cases h1 : e = leg () a
    · subst h1; simp
    · by_cases h2 : e = leg () b
      · subst h2; simp [hab.symm]
      · simp [h1, h2]
  pair_eq_self e := by
    by_cases h1 : e = leg () a
    · subst h1; simp [hab, hab.symm]
    · by_cases h2 : e = leg () b
      · subst h2; simp [hab, hab.symm]
      · simp [h1, h2]
  inner_mem := by simp

/-- The cyclic permutation `0 → 1 → 2 → 0` of the first three places of a leg. -/
def legCycle : Equiv.Perm (HalfEdge Nil Unit) :=
  Equiv.swap (leg () 0) (leg () 1) * Equiv.swap (leg () 1) (leg () 2)

theorem legCycle_apply_leg (n : ℕ) : legCycle (leg () n) =
    leg () (if n = 0 then 1 else if n = 1 then 2 else if n = 2 then 0 else n) := by
  unfold legCycle
  rw [Equiv.Perm.mul_apply]
  rcases n with _ | _ | _ | n <;> simp [Equiv.swap_apply_def]

theorem legCycle_apply_of_ne_leg (e : HalfEdge Nil Unit) (h : ∀ n, e ≠ leg () n) :
    legCycle e = e := by
  unfold legCycle
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h 1) (h 2),
    Equiv.swap_apply_of_ne_of_ne (h 0) (h 1)]

/-- Moving the legs one place on carries the strut `{0, 1}` to the strut `{1, 2}`. -/
theorem isRelabel_legCycle_strutAt :
    IsRelabel legCycle (strutAt 0 1 (by decide)) (strutAt 1 2 (by decide)) := by
  intro e
  rcases e with ⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩
  · rw [legCycle_apply_of_ne_leg _ (by simp)]
    simp [strutAt, legCycle_apply_of_ne_leg]
  · rw [legCycle_apply_leg]
    rcases n with _ | _ | _ | n <;> simp [strutAt, legCycle_apply_leg]
  · rw [legCycle_apply_of_ne_leg _ (by simp)]
    simp [strutAt, legCycle_apply_of_ne_leg]

/-- A relabelling has a direction: the same permutation does not carry the strut `{1, 2}` back to
the strut `{0, 1}`. -/
theorem not_isRelabel_legCycle_strutAt :
    ¬ IsRelabel legCycle (strutAt 1 2 (by decide)) (strutAt 0 1 (by decide)) := by
  intro h
  have := h (leg () 0)
  rw [legCycle_apply_leg] at this
  simp [strutAt, legCycle_apply_leg] at this

/-- The feet of the diagram of a chord diagram with `n` chords are the first `2 n` places of its
component; no other component carries a foot. -/
theorem foot_mem_ends_toJacobiDiagram {X : TangleSkeleton} (C : LinearChordDiagram)
    (j j' : Fin X.circles ⊕ Fin X.arcs) (t : ℕ) :
    foot j' t ∈ (C.toJacobiDiagram j).ends ↔ j' = j ∧ t < 2 * C.degree := by
  simp only [LinearChordDiagram.toJacobiDiagram, Finset.mem_image, Finset.mem_range,
    HalfEdge.foot.injEq]
  exact ⟨fun ⟨s, hs, hj, hst⟩ => ⟨hj.symm, hst ▸ hs⟩, fun ⟨hj, ht⟩ => ⟨t, ht, hj.symm, rfl⟩⟩

/-- An isomorphism between the diagrams of two chord diagrams on the component `j` is a renumbering
`φ` of the places along `j` that carries chords to chords and keeps the cyclic order of the feet;
on an arc it keeps their linear order. -/
theorem exists_of_isIso_toJacobiDiagram {X : TangleSkeleton} {C C' : LinearChordDiagram}
    {j : Fin X.circles ⊕ Fin X.arcs} (h : IsIso (C.toJacobiDiagram j) (C'.toJacobiDiagram j)) :
    ∃ φ : ℕ → ℕ, Function.Injective φ ∧ (∀ t, C'.pair (φ t) = φ (C.pair t)) ∧
      (∀ t, φ t < 2 * C'.degree ↔ t < 2 * C.degree) ∧
      ((∃ a, j = .inr a) → ∀ s t, s < t → t < 2 * C.degree → φ s < φ t) ∧
      ∀ s t u, s < t → t < u → u < 2 * C.degree →
        φ s < φ t ∧ φ t < φ u ∨ φ t < φ u ∧ φ u < φ s ∨ φ u < φ s ∧ φ s < φ t := by
  obtain ⟨σ, hσ, -, -, φ, hφ, harc, hcyc⟩ := h
  have hmem : ∀ {C : LinearChordDiagram} {t : ℕ},
      (foot j t : HalfEdge X Empty) ∈ (C.toJacobiDiagram j).ends ↔ t < 2 * C.degree :=
    (foot_mem_ends_toJacobiDiagram _ j j _).trans (and_iff_right rfl)
  refine ⟨φ j, fun s t hst => ?_, fun t => ?_, fun t => ?_, ?_, fun s t u hst htu hu => ?_⟩
  · have : σ (foot j s) = σ (foot j t) := by rw [hφ, hφ, hst]
    exact (HalfEdge.foot.inj (σ.injective this)).2
  · have := hσ (foot j t)
    rw [hφ] at this
    simpa [LinearChordDiagram.toJacobiDiagram, hφ] using this
  · rw [← hmem, ← hφ, mem_ends_of_isRelabel hσ, hmem]
  · rintro ⟨a, rfl⟩ s t hst ht
    exact harc a s t (hmem.2 (hst.trans ht)) (hmem.2 ht) hst
  · exact hcyc j s t u (hmem.2 (hst.trans (htu.trans hu))) (hmem.2 (htu.trans hu)) (hmem.2 hu)
      hst htu

/-- The pairing `{0, 3}, {1, 2}`. -/
def nestPair (i : ℕ) : ℕ :=
  if i = 0 then 3 else if i = 3 then 0 else if i = 1 then 2 else if i = 2 then 1 else i

/-- Two nested chords `{0, 3}, {1, 2}`. -/
def nestCD : LinearChordDiagram where
  degree := 2
  pair := nestPair
  pair_pair i := by
    by_cases h : i < 4
    · interval_cases i <;> decide
    · have hi : nestPair i = i := by unfold nestPair; split_ifs <;> omega
      rw [hi, hi]
  pair_eq_self i := by show nestPair i = i ↔ 2 * 2 ≤ i; unfold nestPair; split_ifs <;> omega

/-- On the line the order of the feet counts: two chords side by side are not isomorphic to two
nested chords. -/
theorem not_isIso_seq_nest_line :
    ¬ IsIso (seqCD.toJacobiDiagram l) (nestCD.toJacobiDiagram l) := by
  intro h
  obtain ⟨φ, -, hp, hlt, harc, -⟩ := exists_of_isIso_toJacobiDiagram h
  have h01 := harc ⟨_, rfl⟩ 0 1 (by decide) (by decide)
  have h12 := harc ⟨_, rfl⟩ 1 2 (by decide) (by decide)
  have h23 := harc ⟨_, rfl⟩ 2 3 (by decide) (by decide)
  have h3 := (hlt 3).2 (by decide)
  have e0 : φ 0 = 0 := by change φ 3 < 4 at h3; omega
  have e1 : φ 1 = 1 := by change φ 3 < 4 at h3; omega
  have := hp 0
  rw [e0] at this
  change (3 : ℕ) = φ 1 at this
  omega

/-- On an arc the diagram of a chord diagram determines it: chord diagrams with isomorphic
diagrams are equal. -/
theorem eq_of_isIso_toJacobiDiagram_arc {X : TangleSkeleton} {C C' : LinearChordDiagram}
    (a : Fin X.arcs) (h : IsIso (C.toJacobiDiagram (.inr a)) (C'.toJacobiDiagram (.inr a))) :
    C = C' := by
  have key : ∀ {A B : LinearChordDiagram},
      IsIso (A.toJacobiDiagram (X := X) (.inr a)) (B.toJacobiDiagram (.inr a)) →
      ∃ φ : ℕ → ℕ, (∀ t, B.pair (φ t) = φ (A.pair t)) ∧
        (∀ t, φ t < 2 * B.degree ↔ t < 2 * A.degree) ∧
        ∀ s t, s < t → t < 2 * A.degree → φ s < φ t := fun h => by
    obtain ⟨φ, -, hp, hlt, harc, -⟩ := exists_of_isIso_toJacobiDiagram h
    exact ⟨φ, hp, hlt, harc ⟨a, rfl⟩⟩
  have hge : ∀ {A : LinearChordDiagram} {φ : ℕ → ℕ},
      (∀ s t, s < t → t < 2 * A.degree → φ s < φ t) → ∀ t, t < 2 * A.degree → t ≤ φ t :=
    fun hmono t => by
      induction t with
      | zero => exact fun _ => Nat.zero_le _
      | succ t ih =>
        intro ht
        have := hmono t (t + 1) (Nat.lt_succ_self t) ht
        have := ih (by omega)
        omega
  have le : ∀ {A B : LinearChordDiagram},
      IsIso (A.toJacobiDiagram (X := X) (.inr a)) (B.toJacobiDiagram (.inr a)) →
      2 * A.degree ≤ 2 * B.degree := @fun A B h => by
    obtain ⟨φ, -, hlt, hmono⟩ := key h
    by_contra hn
    have h1 := hge hmono (2 * B.degree) (by omega)
    have h2 := (hlt (2 * B.degree)).2 (by omega)
    omega
  have hdeg : 2 * C.degree = 2 * C'.degree :=
    le_antisymm (le h) (le ((isoSetoid X Empty).iseqv.symm h))
  obtain ⟨φ, hp, hlt, hmono⟩ := key h
  have hadd : ∀ k t, t + k < 2 * C.degree → φ t + k ≤ φ (t + k) := fun k => by
    induction k with
    | zero => exact fun t _ => le_rfl
    | succ k ih =>
      intro t ht
      have := hmono (t + k) (t + (k + 1)) (by omega) ht
      have := ih t (by omega)
      omega
  have hid : ∀ t, t < 2 * C.degree → φ t = t := fun t ht => by
    have h1 := hge hmono t ht
    have h2 := hadd (2 * C.degree - 1 - t) t (by omega)
    have h3 := (hlt (t + (2 * C.degree - 1 - t))).2 (by omega)
    omega
  have hpair : ∀ t, C'.pair t = C.pair t := fun t => by
    by_cases ht : t < 2 * C.degree
    · have hpt : C.pair t < 2 * C.degree := by
        by_contra hn
        have := (C.pair_eq_self (C.pair t)).2 (by omega)
        rw [C.pair_pair] at this
        omega
      have := hp t
      rwa [hid t ht, hid _ hpt] at this
    · rw [(C.pair_eq_self t).2 (by omega), (C'.pair_eq_self t).2 (by omega)]
  obtain ⟨d, p, _, _⟩ := C
  obtain ⟨d', p', _, _⟩ := C'
  obtain rfl : d = d' := by simpa using hdeg
  obtain rfl : p = p' := funext fun t => (hpair t).symm
  rfl

/-- Two chords side by side and two crossed chords are different long Jacobi diagrams. -/
theorem longJacobiDiagram_mk_seq_ne_cross :
    LongJacobiDiagram.mk ⟨seqCD.toJacobiDiagram l, (toJacobiDiagram_test seqCD l).2.2⟩ ≠
      LongJacobiDiagram.mk ⟨crossCD.toJacobiDiagram l, (toJacobiDiagram_test crossCD l).2.2⟩ :=
  fun h => by
    have := congrArg (fun C => C.pair 0) (eq_of_isIso_toJacobiDiagram_arc _ (Quotient.exact h))
    simp [seqCD, crossCD, seqPair, crossPair] at this

/-- On the circle only the cyclic order of the feet counts: turning the circle by one place carries
two chords side by side to two nested chords. -/
theorem isIso_seq_nest_circle :
    IsIso (seqCD.toJacobiDiagram o) (nestCD.toJacobiDiagram o) := by
  refine ⟨Equiv.swap (foot o 0) (foot o 1) * Equiv.swap (foot o 1) (foot o 2) *
      Equiv.swap (foot o 2) (foot o 3), ?_, fun v => ⟨v, 0, fun k => ?_⟩, fun y => y.elim,
    fun _ t =>
      if t = 0 then 1 else if t = 1 then 2 else if t = 2 then 3 else if t = 3 then 0 else t,
    fun j t => ?_, fun a => ?_, fun j s t u hs ht hu hst htu => ?_⟩
  · rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
    · simp [LinearChordDiagram.toJacobiDiagram, Equiv.swap_apply_def]
    · exact y.elim
    · obtain rfl := circ_comp j
      rcases t with _ | _ | _ | _ | t <;>
        simp [LinearChordDiagram.toJacobiDiagram, Equiv.swap_apply_def, seqCD, nestCD, seqPair,
          nestPair]
  · simp [Equiv.swap_apply_def]
  · obtain rfl := circ_comp j
    rcases t with _ | _ | _ | _ | t <;> simp [Equiv.swap_apply_def]
  · exact absurd a.2 (by change ¬ (a : ℕ) < 0; omega)
  · simp only [LinearChordDiagram.toJacobiDiagram, Finset.mem_image, Finset.mem_range,
      HalfEdge.foot.injEq, exists_eq_right_right] at hs ht hu
    have hu' : u < 4 := hu.1
    interval_cases u <;> interval_cases t <;> interval_cases s <;> simp_all

/-- On the circle two chords side by side are not isomorphic to two crossed chords. -/
theorem not_isIso_seq_cross_circle :
    ¬ IsIso (seqCD.toJacobiDiagram o) (crossCD.toJacobiDiagram o) := by
  intro h
  obtain ⟨φ, hinj, hp, hlt, -, hcyc⟩ := exists_of_isIso_toJacobiDiagram h
  have h0 : φ 0 < 4 := (hlt 0).2 (by decide)
  have h2 : φ 2 < 4 := (hlt 2).2 (by decide)
  have p0 : crossPair (φ 0) = φ 1 := hp 0
  have p2 : crossPair (φ 2) = φ 3 := hp 2
  have c012 := hcyc 0 1 2 (by decide) (by decide) (by decide)
  have c013 := hcyc 0 1 3 (by decide) (by decide) (by decide)
  have c023 := hcyc 0 2 3 (by decide) (by decide) (by decide)
  have c123 := hcyc 1 2 3 (by decide) (by decide) (by decide)
  rw [← p0] at c012 c013 c123
  rw [← p2] at c013 c023 c123
  generalize φ 0 = a at *
  generalize φ 2 = b at *
  interval_cases a <;> interval_cases b <;> simp [crossPair] at c012 c013 c023 c123

/-- The empty skeleton has no component. -/
theorem nil_comp (j : Fin Nil.circles ⊕ Fin Nil.arcs) : False := by
  rcases j with ⟨j, hj⟩ | ⟨j, hj⟩ <;> (change j < 0 at hj; omega)

/-- The tripod whose edge in the slot `k` of its vertex ends in the leg of colour `τ k`. -/
def tripodOf (τ : Equiv.Perm (Fin 3)) : JacobiDiagram Nil (Fin 3) where
  ends := {inner 0 0, inner 0 1, inner 0 2, leg 0 0, leg 1 0, leg 2 0}
  pair
    | .inner 0 k => .leg (τ k) 0
    | .leg y 0 => .inner 0 (τ⁻¹ y)
    | e => e
  pair_pair := by rintro (⟨_ | v, k⟩ | ⟨y, _ | n⟩ | ⟨j, t⟩) <;> simp
  pair_eq_self := by
    rintro (⟨_ | v, k⟩ | ⟨y, _ | n⟩ | ⟨j, t⟩)
    · fin_cases k <;> simp
    · simp
    · fin_cases y <;> simp
    · simp
    · simp
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The tripod with the legs `0, 1, 2` in the cyclic order of its vertex. -/
abbrev tripodY : JacobiDiagram Nil (Fin 3) := tripodOf 1

/-- The tripod with the legs `0, 2, 1` in the cyclic order of its vertex. -/
abbrev tripodYFlip : JacobiDiagram Nil (Fin 3) := tripodOf (Equiv.swap 1 2)

/-- The two tripods differ by the exchange of two edges at the vertex. -/
theorem isAS_tripodY : IsAS tripodY tripodYFlip := by
  refine ⟨0, by simp [tripodOf], ?_⟩
  rintro (⟨_ | v, k⟩ | ⟨y, _ | n⟩ | ⟨j, t⟩)
  · fin_cases k <;> simp [tripodOf, Equiv.swap_apply_def]
  · simp [tripodOf, Equiv.swap_apply_def]
  · fin_cases y <;> simp [tripodOf, Equiv.swap_apply_def]
  · simp [tripodOf, Equiv.swap_apply_def]
  · simp [tripodOf, Equiv.swap_apply_def]

/-- The antisymmetry relation is symmetric: exchanging the same two edges again gives the first
diagram back. -/
theorem isAS_symm {X : TangleSkeleton} {Y : Type*} {D D' : JacobiDiagram X Y} (h : IsAS D D') :
    IsAS D' D := by
  classical
  obtain ⟨v, hv, hσ⟩ := h
  refine ⟨v, ?_, fun e => ?_⟩
  · have := (mem_ends_of_isRelabel hσ (inner v 0)).2 hv
    rwa [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at this
  · have := hσ (Equiv.swap (inner v 1) (inner v 2) e)
    rw [Equiv.swap_apply_self] at this
    rw [this, Equiv.swap_apply_self]

/-- An isomorphism of tripods with coloured legs keeps each leg. -/
theorem apply_leg_of_isRelabel_tripodOf {τ τ' : Equiv.Perm (Fin 3)}
    {σ : Equiv.Perm (HalfEdge Nil (Fin 3))} (hσ : IsRelabel σ (tripodOf τ) (tripodOf τ'))
    (hl : ∀ y n, ∃ m, σ (leg y n) = leg y m) (y : Fin 3) : σ (leg y 0) = leg y 0 := by
  obtain ⟨m, hm⟩ := hl y 0
  have h := (mem_ends_of_isRelabel hσ (leg y 0)).2 (by fin_cases y <;> simp [tripodOf])
  rw [hm] at h
  have : m = 0 := by fin_cases y <;> simpa [tripodOf] using h
  rw [hm, this]

/-- The cyclic order at the vertex is part of the diagram: the tripod with the legs `0, 1, 2` is
not isomorphic to the tripod with the legs `0, 2, 1`. -/
theorem not_isIso_tripodY_flip : ¬ IsIso tripodY tripodYFlip := by
  rintro ⟨σ, hσ, hv, hl, -⟩
  obtain ⟨w, r, hw⟩ := hv 0
  have hw0 : w = 0 := by
    have h := (mem_ends_of_isRelabel hσ (inner 0 0)).2 (by simp [tripodOf])
    rw [hw] at h
    simp only [tripodOf, Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq,
      reduceCtorEq, or_false] at h
    tauto
  subst hw0
  have key : ∀ k : Fin 3, (Equiv.swap (1 : Fin 3) 2) (k + r) = k := fun k => by
    have h := hσ (inner 0 k)
    rw [hw] at h
    simpa [tripodOf, apply_leg_of_isRelabel_tripodOf hσ hl] using h
  have h0 := key 0
  have h1 := key 1
  fin_cases r <;> simp [Equiv.swap_apply_def] at h0 h1

/-- Only the cyclic order at the vertex counts: the tripods with the legs `0, 1, 2` and `1, 2, 0`
in the slots of the vertex are isomorphic, by a rotation of the slots. -/
theorem isIso_tripodY_rotate : IsIso tripodY (tripodOf (Equiv.addRight 1)) := by
  refine ⟨Equiv.swap (inner 0 0) (inner 0 1) * Equiv.swap (inner 0 0) (inner 0 2), ?_,
    fun v => ?_, fun y n => ⟨n, by simp [Equiv.swap_apply_def]⟩, fun _ t => t,
    fun j t => by simp [Equiv.swap_apply_def], fun a => (nil_comp (.inr a)).elim,
    fun j => (nil_comp j).elim⟩
  · rintro (⟨_ | v, k⟩ | ⟨y, _ | n⟩ | ⟨j, t⟩)
    · fin_cases k <;> simp [tripodOf, Equiv.swap_apply_def]
    · simp [tripodOf, Equiv.swap_apply_def]
    · fin_cases y <;> simp [tripodOf, Equiv.swap_apply_def] <;> decide
    · simp [tripodOf, Equiv.swap_apply_def]
    · simp [tripodOf, Equiv.swap_apply_def]
  · by_cases hv : v = 0
    · subst hv
      exact ⟨0, 2, fun k => by fin_cases k <;> simp [Equiv.swap_apply_def]⟩
    · exact ⟨v, 0, fun k => by simp [Equiv.swap_apply_def, hv]⟩

/-- Up to isomorphism the tripods with the legs `0, 1, 2` and `1, 2, 0` in the slots of the vertex
are one diagram, and the tripod with the legs `0, 2, 1` is another one. -/
theorem isoSetoid_tripodY :
    (isoSetoid Nil (Fin 3)).r tripodY (tripodOf (Equiv.addRight 1)) ∧
      ¬ (isoSetoid Nil (Fin 3)).r tripodY tripodYFlip :=
  ⟨isIso_tripodY_rotate, not_isIso_tripodY_flip⟩

/-- The strut with one leg of each colour. -/
def strutMixed : JacobiDiagram Nil Bool where
  ends := {leg true 0, leg false 0}
  pair
    | .leg y 0 => .leg (!y) 0
    | e => e
  pair_pair := by rintro (⟨v, k⟩ | ⟨y, _ | n⟩ | ⟨j, t⟩) <;> simp
  pair_eq_self := by rintro (⟨v, k⟩ | ⟨_ | _, _ | n⟩ | ⟨j, t⟩) <;> simp
  inner_mem := by simp

/-- The strut with both legs of the colour `true`. -/
def strutTrue : JacobiDiagram Nil Bool where
  ends := {leg true 0, leg true 1}
  pair
    | .leg true 0 => .leg true 1
    | .leg true 1 => .leg true 0
    | e => e
  pair_pair := by rintro (⟨v, k⟩ | ⟨_ | _, _ | _ | n⟩ | ⟨j, t⟩) <;> rfl
  pair_eq_self := by rintro (⟨v, k⟩ | ⟨_ | _, _ | _ | n⟩ | ⟨j, t⟩) <;> simp
  inner_mem := by simp

/-- An isomorphism keeps the colours of the legs. -/
theorem not_isIso_strutTrue_strutMixed : ¬ IsIso strutTrue strutMixed := by
  rintro ⟨σ, hσ, -, hl, -⟩
  have h : ∀ n, n < 2 → σ (leg true n) = leg true 0 := fun n hn => by
    obtain ⟨m, hm⟩ := hl true n
    have h := (mem_ends_of_isRelabel hσ (leg true n)).2
      (by interval_cases n <;> simp [strutTrue])
    rw [hm] at h
    have : m = 0 := by simpa [strutMixed] using h
    rw [hm, this]
  have := σ.injective ((h 0 (by decide)).trans (h 1 (by decide)).symm)
  simp at this

/-- The antisymmetry relation needs a trivalent vertex. -/
theorem not_isAS_of_forall_isInner_eq_false {X : TangleSkeleton} {Y : Type*}
    {D D' : JacobiDiagram X Y} (h : ∀ e ∈ D.ends, e.isInner = false) : ¬ IsAS D D' := by
  rintro ⟨v, hv, -⟩
  simpa [HalfEdge.isInner] using h _ hv

/-- A strut is not its own AS-reversal. -/
theorem not_isAS_strutTrue : ¬ IsAS strutTrue strutTrue :=
  not_isAS_of_forall_isInner_eq_false fun e he => by
    simp only [strutTrue, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rfl

end RelabelIso

end JacobiDiagram.Sanity
namespace JacobiDiagram.Sanity

/-! ### The `so(3)` weight system

The state sum of the Lie algebra `so(3)`: colour the edges by three colours, take the structure
constant of the colours of its three half-edges at every trivalent vertex, and sum over the
colourings. It is constant on isomorphism classes, changes sign under AS, satisfies IHX (the
Jacobi identity) and vanishes on diagrams with a univalent vertex, so it is a linear form on
`A_f(X ∪ Y)`; it is multiplicative for disjoint unions. The theta graph has weight `6`. -/

section SoThree

variable {X : TangleSkeleton} {Y : Type*}

/-- The structure constants of `so(3)`: `1` on the cyclic triples `(a, a + 1, a + 2)`, `-1` on
the triples `(a, a + 2, a + 1)` and `0` on the triples with a repeated colour. -/
def leviCivita (a b c : Fin 3) : ℤ :=
  if b = a + 1 ∧ c = a + 2 then 1 else if b = a + 2 ∧ c = a + 1 then -1 else 0

/-- The weight of a trivalent vertex whose half-edges in the slots `0, 1, 2` carry the colours
`a, b, c`: the product of the structure constants read from each of the three slots. -/
def vertexWeight (a b c : Fin 3) : ℤ :=
  leviCivita a b c * leviCivita b c a * leviCivita c a b

/-- Exchanging two half-edges at a vertex changes the sign of its weight. -/
theorem vertexWeight_swap : ∀ a b c : Fin 3, vertexWeight a c b = -vertexWeight a b c := by
  decide

/-- The Jacobi identity of `so(3)`, summed over the colour of the edge of an IHX relation. -/
theorem sum_vertexWeight_jacobi : ∀ p p₁ p₂ q₁ q₂ : Fin 3,
    ∑ a : Fin 3, (vertexWeight (p + a) p₁ p₂ * vertexWeight (p + a) q₁ q₂ +
      vertexWeight (p + a) q₁ p₁ * vertexWeight (p + a) p₂ q₂ +
      vertexWeight (p + a) p₂ q₁ * vertexWeight (p + a) p₁ q₂) = 0 := by
  decide

/-- The factor of a half-edge in the state sum of a colouring `c`: at a trivalent vertex the
structure constant of the colours of the three half-edges at the vertex, read from this
half-edge on; `0` at a univalent vertex. -/
def vertexFactor (c : HalfEdge X Y → Fin 3) : HalfEdge X Y → ℤ
  | .inner v k => leviCivita (c (.inner v k)) (c (.inner v (k + 1))) (c (.inner v (k + 2)))
  | _ => 0

/-- The factor of a half-edge depends only on the colours at its vertex. -/
theorem vertexFactor_congr {c d : HalfEdge X Y → Fin 3} {e : HalfEdge X Y}
    (h : ∀ v k, e = .inner v k → ∀ l, c (.inner v l) = d (.inner v l)) :
    vertexFactor c e = vertexFactor d e := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · simp only [vertexFactor, h v k rfl]
  · rfl
  · rfl

open Classical in
/-- The colourings of the edges of a diagram by three colours, as functions on the half-edges:
the two half-edges of an edge have the same colour, the half-edges not in use the colour `0`. -/
noncomputable def colourings (D : JacobiDiagram X Y) : Finset (HalfEdge X Y → Fin 3) :=
  ((Finset.univ : Finset (↥D.ends → Fin 3)).image fun c e =>
    if h : e ∈ D.ends then c ⟨e, h⟩ else 0).filter fun c => ∀ e, c (D.pair e) = c e

/-- A colouring is a function on the half-edges that is constant on the edges and `0` on the
half-edges not in use. -/
theorem mem_colourings {D : JacobiDiagram X Y} {c : HalfEdge X Y → Fin 3} :
    c ∈ colourings D ↔ (∀ e, e ∉ D.ends → c e = 0) ∧ ∀ e, c (D.pair e) = c e := by
  classical
  rw [colourings, Finset.mem_filter, Finset.mem_image]
  refine and_congr_left fun _ => ⟨?_, fun h => ⟨fun e => c e, Finset.mem_univ _, ?_⟩⟩
  · rintro ⟨c', -, rfl⟩ e he
    exact dif_neg he
  · funext e
    by_cases he : e ∈ D.ends
    · exact dif_pos he
    · rw [dif_neg he, h e he]

/-- The `so(3)` weight of a Jacobi diagram: the sum over the colourings of its edges by three
colours of the product of the structure constants at its trivalent vertices. -/
noncomputable def soThreeWeight (D : JacobiDiagram X Y) : ℤ :=
  ∑ c ∈ colourings D, ∏ e ∈ D.ends, vertexFactor c e

/-- A diagram with a univalent vertex has `so(3)` weight zero. -/
theorem soThreeWeight_of_mem {D : JacobiDiagram X Y} {e : HalfEdge X Y} (he : e ∈ D.ends)
    (h : e.isInner = false) : soThreeWeight D = 0 :=
  Finset.sum_eq_zero fun c _ => Finset.prod_eq_zero he (by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · cases h
    · rfl
    · rfl)

/-- Two different half-edges that are paired are both in use. -/
theorem mem_ends_of_pair_eq {D : JacobiDiagram X Y} {e e' : HalfEdge X Y} (h : D.pair e = e')
    (hne : e ≠ e') : e ∈ D.ends ∧ e' ∈ D.ends := by
  have he : e ∈ D.ends := mem_ends_of_pair_ne (by rw [h]; exact hne.symm)
  exact ⟨he, h ▸ pair_mem D e he⟩

/-- A diagram with a loop at a trivalent vertex has `so(3)` weight zero. -/
theorem soThreeWeight_of_loop {D : JacobiDiagram X Y} {v : ℕ} {k l : Fin 3} (hkl : k ≠ l)
    (h : D.pair (.inner v k) = .inner v l) : soThreeWeight D = 0 := by
  refine Finset.sum_eq_zero fun c hc =>
    Finset.prod_eq_zero (mem_ends_of_pair_eq h (by simp [hkl])).1 ?_
  have hc' : c (.inner v l) = c (.inner v k) := by
    rw [← h]
    exact (mem_colourings.1 hc).2 _
  have hl : ∀ k l : Fin 3, k ≠ l → l = k + 1 ∨ l = k + 2 := by decide
  have h0 : ∀ a b : Fin 3, leviCivita a a b = 0 ∧ leviCivita a b a = 0 := by decide
  rcases hl k l hkl with rfl | rfl
  · simp only [vertexFactor, hc', (h0 _ _).1]
  · simp only [vertexFactor, hc', (h0 _ _).2]

/-- The `so(3)` weight of a relabelled diagram, as a sum over the colourings of the first. -/
theorem soThreeWeight_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') :
    soThreeWeight D' = ∑ c ∈ colourings D, ∏ e ∈ D'.ends, vertexFactor (c ∘ σ.symm) e := by
  have key : ∀ (c : HalfEdge X Y → Fin 3) (x : HalfEdge X Y),
      (Equiv.arrowCongr σ (Equiv.refl (Fin 3))) c x = c (σ.symm x) := fun _ _ => rfl
  refine (Finset.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin 3))) (fun c => ?_)
    fun c _ => rfl).symm
  rw [mem_colourings, mem_colourings]
  simp only [key]
  refine and_congr ⟨fun hc e he => ?_, fun hc e he => ?_⟩ ⟨fun hc e => ?_, fun hc e => ?_⟩
  · exact hc _ fun h' => he (by rwa [← mem_ends_of_isRelabel h, σ.apply_symm_apply] at h')
  · have := hc (σ e) fun h' => he ((mem_ends_of_isRelabel h e).1 h')
    rwa [σ.symm_apply_apply] at this
  · have h2 := h (σ.symm e)
    rw [σ.apply_symm_apply] at h2
    rw [h2, σ.symm_apply_apply]
    exact hc (σ.symm e)
  · have := hc (σ e)
    rwa [h, σ.symm_apply_apply, σ.symm_apply_apply] at this

/-- Isomorphic diagrams have the same `so(3)` weight. -/
theorem soThreeWeight_of_isIso {D D' : JacobiDiagram X Y} (h : IsIso D D') :
    soThreeWeight D' = soThreeWeight D := by
  obtain ⟨σ, hσ, hin, hleg, φ, hfoot, -, -⟩ := h
  have hends : D'.ends = D.ends.map σ.toEmbedding := Finset.ext fun e => by
    rw [Finset.mem_map_equiv, ← mem_ends_of_isRelabel hσ, Equiv.apply_symm_apply]
  rw [soThreeWeight_of_isRelabel hσ, soThreeWeight]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hends, Finset.prod_map]
  refine Finset.prod_congr rfl fun e _ => ?_
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · obtain ⟨w, r, hw⟩ := hin v
    have h1 : ∀ l, σ.symm (.inner w (l + r)) = .inner v l := fun l => by
      rw [← hw, σ.symm_apply_apply]
    change vertexFactor (c ∘ σ.symm) (σ (.inner v k)) = _
    rw [hw]
    simp only [vertexFactor, Function.comp_apply, add_right_comm _ r, h1]
  · obtain ⟨m, hm⟩ := hleg y n
    change vertexFactor (c ∘ σ.symm) (σ (.leg y n)) = _
    rw [hm]
    rfl
  · change vertexFactor (c ∘ σ.symm) (σ (.foot j t)) = _
    rw [hfoot]
    rfl

/-- Splitting off the three half-edges at a vertex from a product over a set of half-edges. -/
theorem prod_eq_mul_vertex (s : Finset (HalfEdge X Y)) {v : ℕ}
    [DecidablePred fun e : HalfEdge X Y => ∀ k, e ≠ .inner v k]
    (hv : ∀ k, HalfEdge.inner v k ∈ s) (c : HalfEdge X Y → Fin 3) :
    ∏ e ∈ s, vertexFactor c e = (∏ e ∈ s.filter fun e => ∀ k, e ≠ .inner v k, vertexFactor c e) *
      vertexWeight (c (.inner v 0)) (c (.inner v 1)) (c (.inner v 2)) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not s fun e => ∀ k, e ≠ .inner v k]
  have hs : (s.filter fun e => ¬ ∀ k, e ≠ HalfEdge.inner v k) =
      Finset.univ.image fun k : Fin 3 => (HalfEdge.inner v k : HalfEdge X Y) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_forall,
      not_not]
    constructor
    · rintro ⟨-, k, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨hv k, k, rfl⟩
  rw [hs, Finset.prod_image fun a _ b _ hab => (HalfEdge.inner.inj hab).2, Fin.prod_univ_three]
  rfl

/-- The product of the factors of a colouring `d` that agrees with `c` away from two vertices
(or from one, if `u = w`) is a multiple, independent of `d`, of the weights of the vertices. -/
theorem exists_prod_vertexFactor_eq (s : Finset (HalfEdge X Y)) (c : HalfEdge X Y → Fin 3)
    {u w : ℕ} (hu : ∀ k, HalfEdge.inner u k ∈ s) (hw : ∀ k, HalfEdge.inner w k ∈ s) :
    ∃ r : ℤ, ∀ d : HalfEdge X Y → Fin 3,
      (∀ x, x ≠ u → x ≠ w → ∀ l, d (.inner x l) = c (.inner x l)) →
      ∏ e ∈ s, vertexFactor d e =
        r * (vertexWeight (d (.inner u 0)) (d (.inner u 1)) (d (.inner u 2)) *
          if u = w then 1
          else vertexWeight (d (.inner w 0)) (d (.inner w 1)) (d (.inner w 2))) := by
  classical
  refine ⟨∏ e ∈ (s.filter fun e => ∀ k, e ≠ .inner u k).filter fun e => ∀ k, e ≠ .inner w k,
    vertexFactor c e, fun d hd => ?_⟩
  have hrest : ∀ e ∈ (s.filter fun e => ∀ k, e ≠ .inner u k).filter fun e => ∀ k, e ≠ .inner w k,
      vertexFactor d e = vertexFactor c e := fun e he =>
    vertexFactor_congr fun x k hx l => hd x
      (fun hxu => (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2 k (hxu ▸ hx))
      (fun hxw => (Finset.mem_filter.1 he).2 k (hxw ▸ hx)) l
  rw [prod_eq_mul_vertex s hu]
  by_cases huw : u = w
  · subst huw
    rw [if_pos rfl, mul_one, ← Finset.prod_congr rfl hrest, Finset.filter_filter,
      Finset.filter_congr fun e _ => and_self_iff]
  · rw [if_neg huw, prod_eq_mul_vertex (v := w) _ fun k =>
      Finset.mem_filter.2 ⟨hw k, fun l h => huw (HalfEdge.inner.inj h).1.symm⟩,
      Finset.prod_congr rfl hrest, mul_assoc, mul_comm (vertexWeight _ _ _)]

/-- A relabelling by a permutation that keeps the half-edges in use keeps them. -/
theorem ends_eq_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (hσ : ∀ e, σ e ∈ D.ends ↔ e ∈ D.ends) : D'.ends = D.ends := by
  ext e
  rw [← σ.apply_symm_apply e, mem_ends_of_isRelabel h, hσ]

/-- The values of a transposition, for any decision procedure of equality. -/
theorem swap_values {α : Type*} (inst : DecidableEq α) (a b : α) :
    @Equiv.swap α inst a b a = b ∧ @Equiv.swap α inst a b b = a ∧
      ∀ e, e ≠ a → e ≠ b → @Equiv.swap α inst a b e = e :=
  ⟨Equiv.swap_apply_left a b, Equiv.swap_apply_right a b,
    fun _ => Equiv.swap_apply_of_ne_of_ne⟩

/-- The two diagrams of the antisymmetry relation have the same half-edges in use and opposite
`so(3)` weights: a transposition of two half-edges at a vertex changes the sign. -/
theorem soThreeWeight_of_isAS {D D' : JacobiDiagram X Y} (h : IsAS D D') :
    D'.ends = D.ends ∧ soThreeWeight D + soThreeWeight D' = 0 := by
  obtain ⟨v, hv, hrel⟩ := h
  have key : ∀ σ : Equiv.Perm (HalfEdge X Y), IsRelabel σ D D' →
      σ (.inner v 1) = .inner v 2 → σ (.inner v 2) = .inner v 1 →
      (∀ e, e ≠ .inner v 1 → e ≠ .inner v 2 → σ e = e) →
      D'.ends = D.ends ∧ soThreeWeight D + soThreeWeight D' = 0 := by
    intro σ hσ σ1 σ2 σfix
    have hmem : ∀ k, HalfEdge.inner v k ∈ D.ends := fun k => D.inner_mem v 0 k hv
    have hends : D'.ends = D.ends := ends_eq_of_isRelabel hσ fun e => by
      by_cases e1 : e = .inner v 1
      · subst e1
        rw [σ1]
        exact iff_of_true (hmem 2) (hmem 1)
      by_cases e2 : e = .inner v 2
      · subst e2
        rw [σ2]
        exact iff_of_true (hmem 1) (hmem 2)
      rw [σfix e e1 e2]
    have s1 : σ.symm (.inner v 1) = .inner v 2 := σ.symm_apply_eq.2 σ2.symm
    have s2 : σ.symm (.inner v 2) = .inner v 1 := σ.symm_apply_eq.2 σ1.symm
    have sfix : ∀ e, e ≠ .inner v 1 → e ≠ .inner v 2 → σ.symm e = e := fun e e1 e2 =>
      σ.symm_apply_eq.2 (σfix e e1 e2).symm
    refine ⟨hends, ?_⟩
    rw [soThreeWeight_of_isRelabel hσ, soThreeWeight, ← Finset.sum_add_distrib, hends]
    refine Finset.sum_eq_zero fun c _ => ?_
    obtain ⟨r, hr⟩ := exists_prod_vertexFactor_eq D.ends c hmem hmem
    rw [hr c fun _ _ _ _ => rfl, hr (c ∘ σ.symm) fun x hx _ l => by
      rw [Function.comp_apply, sfix _ (by simp [hx]) (by simp [hx])]]
    simp only [Function.comp_apply, s1, s2, sfix (.inner v 0) (by simp) (by simp), if_true,
      vertexWeight_swap (c (.inner v 0)) (c (.inner v 1)) (c (.inner v 2))]
    ring
  exact key _ hrel (swap_values _ _ _).1 (swap_values _ _ _).2.1 (swap_values _ _ _).2.2

/-- The three diagrams of the IHX relation have the same half-edges in use, and their `so(3)`
weights add up to zero: the Jacobi identity of `so(3)`. -/
theorem soThreeWeight_of_isIHX {D₁ D₂ D₃ : JacobiDiagram X Y} (h : IsIHX D₁ D₂ D₃) :
    D₂.ends = D₁.ends ∧ D₃.ends = D₁.ends ∧
      soThreeWeight D₁ + soThreeWeight D₂ + soThreeWeight D₃ = 0 := by
  obtain ⟨u, w, huw, h₁, hrel₁₂, hrel₂₃⟩ := h
  have key : ∀ τ : Equiv.Perm (HalfEdge X Y), τ (.inner u 1) = .inner u 2 →
      τ (.inner u 2) = .inner w 1 → τ (.inner w 1) = .inner u 1 →
      (∀ e, e ≠ .inner u 1 → e ≠ .inner u 2 → e ≠ .inner w 1 → τ e = e) →
      IsRelabel τ D₁ D₂ → IsRelabel τ D₂ D₃ →
      D₂.ends = D₁.ends ∧ D₃.ends = D₁.ends ∧
        soThreeWeight D₁ + soThreeWeight D₂ + soThreeWeight D₃ = 0 := by
    intro τ τ1 τ2 τ3 τfix h₁₂ h₂₃
    classical
    have hwu : w ≠ u := huw.symm
    have s1 : τ.symm (.inner u 1) = .inner w 1 := τ.symm_apply_eq.2 τ3.symm
    have s2 : τ.symm (.inner u 2) = .inner u 1 := τ.symm_apply_eq.2 τ1.symm
    have s3 : τ.symm (.inner w 1) = .inner u 2 := τ.symm_apply_eq.2 τ2.symm
    have sfix : ∀ e, e ≠ .inner u 1 → e ≠ .inner u 2 → e ≠ .inner w 1 → τ.symm e = e :=
      fun e e1 e2 e3 => τ.symm_apply_eq.2 (τfix e e1 e2 e3).symm
    -- the three diagrams have the same half-edges, and the third is the first relabelled by `τ⁻¹`
    obtain ⟨hu0, hw0⟩ := mem_ends_of_pair_eq h₁ (by simp [huw])
    have hu : ∀ k, HalfEdge.inner u k ∈ D₁.ends := fun k => D₁.inner_mem u 0 k hu0
    have hw : ∀ k, HalfEdge.inner w k ∈ D₁.ends := fun k => D₁.inner_mem w 0 k hw0
    have h₁' : D₁.pair (.inner w 0) = .inner u 0 := by rw [← h₁, D₁.pair_pair]
    have hτ : ∀ (D : JacobiDiagram X Y), D.ends = D₁.ends → ∀ e, τ e ∈ D.ends ↔ e ∈ D.ends := by
      intro D hD e
      rw [hD]
      by_cases e1 : e = .inner u 1
      · subst e1
        rw [τ1]
        exact iff_of_true (hu 2) (hu 1)
      by_cases e2 : e = .inner u 2
      · subst e2
        rw [τ2]
        exact iff_of_true (hw 1) (hu 2)
      by_cases e3 : e = .inner w 1
      · subst e3
        rw [τ3]
        exact iff_of_true (hu 1) (hw 1)
      rw [τfix e e1 e2 e3]
    have hends₂ : D₂.ends = D₁.ends := ends_eq_of_isRelabel h₁₂ (hτ D₁ rfl)
    have hends₃ : D₃.ends = D₁.ends := (ends_eq_of_isRelabel h₂₃ (hτ D₂ hends₂)).trans hends₂
    have hττ : ∀ e, τ (τ e) = τ.symm e := by
      intro e
      by_cases e1 : e = .inner u 1
      · subst e1
        rw [τ1, τ2, s1]
      by_cases e2 : e = .inner u 2
      · subst e2
        rw [τ2, τ3, s2]
      by_cases e3 : e = .inner w 1
      · subst e3
        rw [τ3, τ1, s3]
      rw [τfix e e1 e2 e3, τfix e e1 e2 e3, sfix e e1 e2 e3]
    have h₁₃ : IsRelabel τ.symm D₁ D₃ := fun e => by rw [← hττ, ← hττ, h₂₃, h₁₂]
    refine ⟨hends₂, hends₃, ?_⟩
    rw [soThreeWeight_of_isRelabel h₁₂, soThreeWeight_of_isRelabel h₁₃, soThreeWeight,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hends₂, hends₃, Equiv.symm_symm]
    -- shifting the colour of the edge between the two vertices by `a` permutes the colourings
    set shift : Fin 3 → (HalfEdge X Y → Fin 3) → HalfEdge X Y → Fin 3 := fun a c e =>
      c e + if e = .inner u 0 ∨ e = .inner w 0 then a else 0 with hshift
    have hpair : ∀ e, (D₁.pair e = .inner u 0 ∨ D₁.pair e = .inner w 0) ↔
        (e = .inner u 0 ∨ e = .inner w 0) := by
      intro e
      constructor
      · rintro (h | h)
        · exact Or.inr (by rw [← D₁.pair_pair e, h, h₁])
        · exact Or.inl (by rw [← D₁.pair_pair e, h, h₁'])
      · rintro (rfl | rfl)
        · exact Or.inr h₁
        · exact Or.inl h₁'
    have hmem : ∀ a c, c ∈ colourings D₁ → shift a c ∈ colourings D₁ := by
      intro a c hc
      rw [mem_colourings] at hc ⊢
      refine ⟨fun e he => ?_, fun e => ?_⟩
      · have h0 : ¬ (e = .inner u 0 ∨ e = .inner w 0) := by
          rintro (rfl | rfl)
          · exact he hu0
          · exact he hw0
        simp only [hshift, if_neg h0, add_zero, hc.1 e he]
      · simp only [hshift, hc.2 e, hpair e]
    have hinv : ∀ a c, shift (-a) (shift a c) = c := by
      intro a c
      funext e
      simp only [hshift]
      split_ifs
      · rw [add_neg_cancel_right]
      · rw [add_zero, add_zero]
    set F : (HalfEdge X Y → Fin 3) → ℤ := fun c =>
      ∏ e ∈ D₁.ends, vertexFactor c e + ∏ e ∈ D₁.ends, vertexFactor (c ∘ τ.symm) e +
        ∏ e ∈ D₁.ends, vertexFactor (c ∘ τ) e with hF
    have hsum : ∀ a : Fin 3, ∑ c ∈ colourings D₁, F (shift a c) = ∑ c ∈ colourings D₁, F c :=
      fun a => Finset.sum_nbij' (shift a) (shift (-a)) (fun c hc => hmem a c hc)
        (fun c hc => hmem (-a) c hc) (fun c _ => hinv a c)
        (fun c _ => by simpa using hinv (-a) c) fun c _ => rfl
    -- for a fixed colouring, the sum over the shifts vanishes by the Jacobi identity
    have hzero : ∀ c ∈ colourings D₁, ∑ a : Fin 3, F (shift a c) = 0 := by
      intro c hc
      obtain ⟨r, hr⟩ := exists_prod_vertexFactor_eq D₁.ends c hu hw
      have hcw : c (.inner w 0) = c (.inner u 0) := by
        rw [← h₁]
        exact (mem_colourings.1 hc).2 _
      have e1 : ∀ a, shift a c (.inner u 0) = c (.inner u 0) + a := fun a => by
        simp only [hshift, true_or, if_true]
      have e2 : ∀ a, shift a c (.inner w 0) = c (.inner u 0) + a := fun a => by
        simp only [hshift, or_true, if_true, hcw]
      have e3 : ∀ a (x : ℕ) (l : Fin 3), l ≠ 0 → shift a c (.inner x l) = c (.inner x l) :=
        fun a x l hl => by
          simp only [hshift, HalfEdge.inner.injEq, hl, and_false, or_self, if_false, add_zero]
      have e4 : ∀ a (x : ℕ) (l : Fin 3), x ≠ u → x ≠ w →
          shift a c (.inner x l) = c (.inner x l) := fun a x l hxu hxw => by
        simp only [hshift, HalfEdge.inner.injEq, hxu, hxw, false_and, or_self, if_false, add_zero]
      have key : ∀ a, F (shift a c) = r * (vertexWeight (c (.inner u 0) + a) (c (.inner u 1))
          (c (.inner u 2)) * vertexWeight (c (.inner u 0) + a) (c (.inner w 1)) (c (.inner w 2)) +
          vertexWeight (c (.inner u 0) + a) (c (.inner w 1)) (c (.inner u 1)) *
            vertexWeight (c (.inner u 0) + a) (c (.inner u 2)) (c (.inner w 2)) +
          vertexWeight (c (.inner u 0) + a) (c (.inner u 2)) (c (.inner w 1)) *
            vertexWeight (c (.inner u 0) + a) (c (.inner u 1)) (c (.inner w 2))) := by
        intro a
        simp only [hF]
        rw [hr (shift a c) fun x hxu hxw l => e4 a x l hxu hxw,
          hr (shift a c ∘ τ.symm) fun x hxu hxw l => by
            rw [Function.comp_apply, sfix _ (by simp [hxu]) (by simp [hxu]) (by simp [hxw]),
              e4 a x l hxu hxw],
          hr (shift a c ∘ τ) fun x hxu hxw l => by
            rw [Function.comp_apply, τfix _ (by simp [hxu]) (by simp [hxu]) (by simp [hxw]),
              e4 a x l hxu hxw]]
        simp only [Function.comp_apply, s1, s2, s3, τ1, τ2, τ3, if_neg huw,
          sfix (.inner u 0) (by simp) (by simp) (by simp [huw]),
          sfix (.inner w 0) (by simp [hwu]) (by simp [hwu]) (by simp),
          sfix (.inner w 2) (by simp [hwu]) (by simp [hwu]) (by simp),
          τfix (.inner u 0) (by simp) (by simp) (by simp [huw]),
          τfix (.inner w 0) (by simp [hwu]) (by simp [hwu]) (by simp),
          τfix (.inner w 2) (by simp [hwu]) (by simp [hwu]) (by simp),
          e1, e2, e3 a _ 1 (by decide), e3 a _ 2 (by decide)]
        ring
      simp only [key]
      rw [← Finset.mul_sum, sum_vertexWeight_jacobi, mul_zero]
    have h3 : ∑ a : Fin 3, ∑ c ∈ colourings D₁, F (shift a c) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero hzero
    simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by norm_num)
  have hwu : w ≠ u := huw.symm
  refine key _ ?_ ?_ ?_ ?_ hrel₁₂ hrel₂₃
  · rw [Equiv.Perm.mul_apply, (swap_values _ (HalfEdge.inner u 2) (.inner w 1)).2.2
      (.inner u 1) (by simp) (by simp [huw]), (swap_values _ (HalfEdge.inner u 1) (.inner u 2)).1]
  · rw [Equiv.Perm.mul_apply, (swap_values _ (HalfEdge.inner u 2) (.inner w 1)).1,
      (swap_values _ (HalfEdge.inner u 1) (.inner u 2)).2.2 (.inner w 1) (by simp [hwu])
        (by simp [hwu])]
  · rw [Equiv.Perm.mul_apply, (swap_values _ (HalfEdge.inner u 2) (.inner w 1)).2.1,
      (swap_values _ (HalfEdge.inner u 1) (.inner u 2)).2.1]
  · intro e e1 e2 e3
    rw [Equiv.Perm.mul_apply, (swap_values _ (HalfEdge.inner u 2) (.inner w 1)).2.2 e e2 e3,
      (swap_values _ (HalfEdge.inner u 1) (.inner u 2)).2.2 e e1 e2]

/-- The three diagrams of the STU relation have `so(3)` weight zero: each has a foot. -/
theorem soThreeWeight_of_isSTU {S T U : JacobiDiagram X Y} (h : IsSTU S T U) :
    soThreeWeight S = 0 ∧ soThreeWeight T = 0 ∧ soThreeWeight U = 0 := by
  obtain ⟨v, j, t, t', htt, hS, -, hTU, hT⟩ := h
  have hSt : S.pair (.foot j t) = .inner v 0 := by rw [← hS, S.pair_pair]
  have hne : (HalfEdge.foot j t : HalfEdge X Y) ≠ .foot j t' := fun e =>
    (ne_of_lt htt) (HalfEdge.foot.inj e).2
  have hT1 : HalfEdge.foot j t ∈ T.ends := mem_ends_of_pair_ne (by
    rw [hT, if_pos rfl]
    split_ifs
    · exact hne.symm
    · intro e
      have h1 := congrArg S.pair e
      rw [S.pair_pair, hSt] at h1
      exact absurd (HalfEdge.inner.inj h1).2 (by decide))
  exact ⟨soThreeWeight_of_mem (mem_ends_of_pair_eq hS (by simp)).2 rfl,
    soThreeWeight_of_mem hT1 rfl,
    soThreeWeight_of_mem ((mem_ends_of_isRelabel hTU _).2 hT1) (by
      rw [(swap_values _ (HalfEdge.foot j t : HalfEdge X Y) (.foot j t')).1]
      rfl)⟩

/-- The `so(3)` weight kills the relators of `A_f(X ∪ Y)`. -/
theorem soThreeWeight_relator {r : JacobiDiagram X Y →₀ ℚ} (hr : Relator ℚ true r) :
    Finsupp.linearCombination ℚ (fun D : JacobiDiagram X Y => (soThreeWeight D : ℚ)) r = 0 := by
  cases hr with
  | iso h =>
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      soThreeWeight_of_isIso h, sub_self]
  | as _ h =>
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul, ← Int.cast_add, (soThreeWeight_of_isAS h).2, Int.cast_zero]
  | ihx _ h =>
    rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul, ← Int.cast_add,
      ← Int.cast_add, (soThreeWeight_of_isIHX h).2.2, Int.cast_zero]
  | stu h =>
    obtain ⟨h₁, h₂, h₃⟩ := soThreeWeight_of_isSTU h
    simp only [map_add, map_sub, Finsupp.linearCombination_single, h₁, h₂, h₃, Int.cast_zero,
      smul_zero, sub_zero, add_zero]

/-- The `so(3)` weight system on `A_f(X ∪ Y)`: the class of a diagram goes to its weight. -/
noncomputable def soThreeForm (X : TangleSkeleton) (Y : Type*) : JacobiSpace ℚ X Y →ₗ[ℚ] ℚ :=
  Submodule.liftQ _
    (Finsupp.linearCombination ℚ fun D : JacobiDiagram X Y => (soThreeWeight D : ℚ))
    (Submodule.span_le.2 fun _ hr => soThreeWeight_relator hr)

/-- The `so(3)` weight system takes the class of a diagram to its `so(3)` weight. -/
theorem soThreeForm_jmk (D : JacobiDiagram X Y) : soThreeForm X Y (jmk D) = soThreeWeight D := by
  rw [soThreeForm, jmk, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- The `so(3)` weight of a theta graph, two trivalent vertices joined by three edges that
respect the slots, is `6`: the number of colourings of the three edges by different colours. -/
theorem soThreeWeight_of_theta {D : JacobiDiagram X Y} {u w : ℕ} (huw : u ≠ w)
    (hends : ∀ e, e ∈ D.ends ↔ ∃ k, e = .inner u k ∨ e = .inner w k)
    (hpair : ∀ k, D.pair (.inner u k) = .inner w k) : soThreeWeight D = 6 := by
  have hpair' : ∀ k, D.pair (.inner w k) = .inner u k := fun k => by
    rw [← hpair, D.pair_pair]
  have hu : ∀ k, HalfEdge.inner u k ∈ D.ends := fun k => (hends _).2 ⟨k, Or.inl rfl⟩
  have hw : ∀ k, HalfEdge.inner w k ∈ D.ends := fun k => (hends _).2 ⟨k, Or.inr rfl⟩
  have hprod : ∀ d : HalfEdge X Y → Fin 3, ∏ e ∈ D.ends, vertexFactor d e =
      vertexWeight (d (.inner u 0)) (d (.inner u 1)) (d (.inner u 2)) *
        vertexWeight (d (.inner w 0)) (d (.inner w 1)) (d (.inner w 2)) := by
    classical
    intro d
    rw [prod_eq_mul_vertex D.ends hu, prod_eq_mul_vertex (v := w) _ fun k =>
      Finset.mem_filter.2 ⟨hw k, fun l h => huw (HalfEdge.inner.inj h).1.symm⟩,
      Finset.prod_eq_one, one_mul, mul_comm]
    intro e he
    obtain ⟨he, hew⟩ := Finset.mem_filter.1 he
    obtain ⟨he, heu⟩ := Finset.mem_filter.1 he
    obtain ⟨k, h | h⟩ := (hends e).1 he
    · exact absurd h (heu k)
    · exact absurd h (hew k)
  set g : Fin 3 × Fin 3 × Fin 3 → HalfEdge X Y → Fin 3 := fun a e =>
    match e with
    | .inner x k => if x = u ∨ x = w then ![a.1, a.2.1, a.2.2] k else 0
    | _ => 0 with hg
  have hsum : ∑ a : Fin 3 × Fin 3 × Fin 3, vertexWeight a.1 a.2.1 a.2.2 *
      vertexWeight a.1 a.2.1 a.2.2 = soThreeWeight D := by
    refine Finset.sum_nbij' g
      (fun c => (c (.inner u 0), c (.inner u 1), c (.inner u 2))) (fun a _ => ?_)
      (fun _ _ => Finset.mem_univ _) (fun a _ => ?_) (fun c hc => ?_) fun a _ => ?_
    · rw [mem_colourings]
      refine ⟨fun e he => ?_, fun e => ?_⟩
      · rcases e with ⟨x, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
        · have hx : ¬ (x = u ∨ x = w) := by
            rintro (rfl | rfl)
            · exact he (hu k)
            · exact he (hw k)
          simp only [hg, if_neg hx]
        · rfl
        · rfl
      · by_cases he : e ∈ D.ends
        · obtain ⟨k, rfl | rfl⟩ := (hends e).1 he
          · rw [hpair]
            simp only [hg, true_or, or_true, if_true]
          · rw [hpair']
            simp only [hg, true_or, or_true, if_true]
        · rw [(D.pair_eq_self e).2 he]
    · simp only [hg, true_or, if_true]
      rfl
    · obtain ⟨hc0, hcp⟩ := mem_colourings.1 hc
      funext e
      rcases e with ⟨x, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
      · by_cases hx : x = u ∨ x = w
        · have hk : c (.inner x k) = c (.inner u k) := by
            rcases hx with rfl | rfl
            · rfl
            · rw [← hpair, hcp]
          simp only [hg, if_pos hx, hk]
          fin_cases k <;> rfl
        · simp only [hg, if_neg hx]
          refine (hc0 _ fun h => ?_).symm
          obtain ⟨l, h | h⟩ := (hends _).1 h
          · exact hx (Or.inl (HalfEdge.inner.inj h).1)
          · exact hx (Or.inr (HalfEdge.inner.inj h).1)
      · exact (hc0 _ fun h => by obtain ⟨l, h | h⟩ := (hends _).1 h <;> cases h).symm
      · exact (hc0 _ fun h => by obtain ⟨l, h | h⟩ := (hends _).1 h <;> cases h).symm
    · rw [hprod]
      simp only [hg, true_or, or_true, if_true]
      rfl
  rw [← hsum]
  decide

/-- The `so(3)` weight of a diagram without half-edges is `1`. -/
theorem soThreeWeight_of_ends_eq_empty {D : JacobiDiagram X Y} (h : D.ends = ∅) :
    soThreeWeight D = 1 := by
  have hcol : colourings D = {fun _ => 0} := by
    ext c
    rw [mem_colourings, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, -⟩
      funext e
      exact hc e (by rw [h]; exact Finset.notMem_empty e)
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  rw [soThreeWeight, hcol, Finset.sum_singleton, h, Finset.prod_empty]

/-- The `so(3)` weight is multiplicative for disjoint unions of diagrams. -/
theorem soThreeWeight_of_isDisjUnion {D E F : JacobiDiagram X Y} (h : IsDisjUnion D E F) :
    soThreeWeight F = soThreeWeight D * soThreeWeight E := by
  classical
  obtain ⟨hdisj, hF, hFD, hFE⟩ := h
  have hDE : ∀ e, e ∈ E.ends → e ∉ D.ends := fun e he hd =>
    Finset.disjoint_left.1 hdisj hd he
  have hends : F.ends = D.ends ∪ E.ends := by
    ext e
    rw [Finset.mem_union]
    exact hF e
  rw [soThreeWeight, soThreeWeight, soThreeWeight, Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_nbij' (fun c : (HalfEdge X Y → Fin 3) × (HalfEdge X Y → Fin 3) =>
      fun e => if e ∈ D.ends then c.1 e else c.2 e)
    (fun c => (fun e => if e ∈ D.ends then c e else 0, fun e => if e ∈ E.ends then c e else 0))
    (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) fun c hc => ?_).symm
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hc
    rw [mem_colourings] at h1 h2 ⊢
    refine ⟨fun e he => ?_, fun e => ?_⟩
    · have hd : e ∉ D.ends := fun hd => he ((hF e).2 (Or.inl hd))
      rw [if_neg hd]
      exact h2.1 e fun he' => he ((hF e).2 (Or.inr he'))
    · by_cases hd : e ∈ D.ends
      · rw [hFD e hd, if_pos hd, if_pos (pair_mem D e hd)]
        exact h1.2 e
      · by_cases he : e ∈ E.ends
        · rw [hFE e he, if_neg hd, if_neg (hDE _ (pair_mem E e he))]
          exact h2.2 e
        · rw [(F.pair_eq_self e).2 fun hf => ((hF e).1 hf).elim hd he]
  · rw [mem_colourings] at hc
    refine Finset.mem_product.2 ⟨mem_colourings.2 ⟨fun e he => if_neg he, fun e => ?_⟩,
      mem_colourings.2 ⟨fun e he => if_neg he, fun e => ?_⟩⟩
    · dsimp only
      by_cases hd : e ∈ D.ends
      · rw [if_pos hd, if_pos (pair_mem D e hd), ← hFD e hd]
        exact hc.2 e
      · rw [(D.pair_eq_self e).2 hd]
    · dsimp only
      by_cases he : e ∈ E.ends
      · rw [if_pos he, if_pos (pair_mem E e he), ← hFE e he]
        exact hc.2 e
      · rw [(E.pair_eq_self e).2 he]
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hc
    rw [mem_colourings] at h1 h2
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
    · by_cases hd : e ∈ D.ends
      · simp only [if_pos hd]
      · simp only [if_neg hd, h1.1 e hd]
    · by_cases he : e ∈ E.ends
      · simp only [if_pos he, if_neg (hDE e he)]
      · simp only [if_neg he, h2.1 e he]
  · rw [mem_colourings] at hc
    funext e
    by_cases hd : e ∈ D.ends
    · simp only [if_pos hd]
    · by_cases he : e ∈ E.ends
      · simp only [if_neg hd, if_pos he]
      · simp only [if_neg hd, if_neg he]
        exact (hc.1 e fun hf => ((hF e).1 hf).elim hd he).symm
  · rw [hends, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun e he => vertexFactor_congr fun v k hv l => ?_
      rw [if_pos (D.inner_mem v k l (hv ▸ he))]
    · refine Finset.prod_congr rfl fun e he => vertexFactor_congr fun v k hv l => ?_
      rw [if_neg (hDE _ (E.inner_mem v k l (hv ▸ he)))]

/-- The degree is additive for disjoint unions of diagrams. -/
theorem degree_of_isDisjUnion {D E F : JacobiDiagram X Y} (h : IsDisjUnion D E F) :
    F.degree = D.degree + E.degree := by
  classical
  obtain ⟨hdisj, hF, -, -⟩ := h
  have hends : F.ends = D.ends ∪ E.ends := by
    ext e
    rw [Finset.mem_union]
    exact hF e
  have hi : (F.ends.filter (·.isInner)).card =
      (D.ends.filter (·.isInner)).card + (E.ends.filter (·.isInner)).card := by
    rw [hends, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have ho : (F.ends.filter (!·.isInner)).card =
      (D.ends.filter (!·.isInner)).card + (E.ends.filter (!·.isInner)).card := by
    rw [hends, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  obtain ⟨m, hm⟩ := three_dvd_card_inner D
  obtain ⟨n, hn⟩ := three_dvd_card_inner E
  have hD := two_mul_degree D
  have hE := two_mul_degree E
  have hF' := two_mul_degree F
  rw [hi, ho] at hF'
  omega

/-- The `so(3)` weight of the theta graph is `6`. -/
theorem soThreeWeight_theta (X : TangleSkeleton) (Y : Type*) [DecidableEq Y] :
    soThreeWeight (theta X Y) = 6 :=
  soThreeWeight_of_theta (u := 0) (w := 1) (by decide)
    (fun e => by
      simp only [theta, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        exacts [⟨0, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩, ⟨2, Or.inl rfl⟩, ⟨0, Or.inr rfl⟩,
          ⟨1, Or.inr rfl⟩, ⟨2, Or.inr rfl⟩]
      · rintro ⟨k, rfl | rfl⟩ <;> fin_cases k <;> simp)
    fun k => rfl

/-- The theta graph is not zero in `A_f(X ∪ Y)`: its `so(3)` weight is `6`. -/
theorem jmk_theta_ne_zero (X : TangleSkeleton) (Y : Type*) [DecidableEq Y] :
    jmk (theta X Y) ≠ 0 := fun h => by
  have h1 := soThreeForm_jmk (theta X Y)
  rw [h, map_zero, soThreeWeight_theta] at h1
  norm_num at h1

/-- The pairing of the twisted theta graph. -/
def thetaTwistPair {X : TangleSkeleton} {Y : Type*} : HalfEdge X Y → HalfEdge X Y
  | .inner 0 k => .inner 1 (-k)
  | .inner 1 k => .inner 0 (-k)
  | e => e

/-- The twisted theta graph: the slots `0, 1, 2` of the vertex `0` are joined to the slots
`0, 2, 1` of the vertex `1`. It is the theta graph with the other orientation at one vertex. -/
def thetaTwist (X : TangleSkeleton) (Y : Type*) [DecidableEq Y] : JacobiDiagram X Y where
  ends := {inner 0 0, inner 0 1, inner 0 2, inner 1 0, inner 1 1, inner 1 2}
  pair := thetaTwistPair
  pair_pair := by rintro (⟨_ | _ | v, k⟩ | _ | _) <;> simp [thetaTwistPair]
  pair_eq_self := by
    rintro (⟨_ | _ | v, k⟩ | _ | _) <;> (try fin_cases k) <;> simp [thetaTwistPair]
  inner_mem := by rintro (_ | _ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The twisted theta graph is the AS-reversal of the theta graph at the vertex `1`. -/
theorem isAS_theta_thetaTwist (X : TangleSkeleton) (Y : Type*) [DecidableEq Y] :
    IsAS (theta X Y) (thetaTwist X Y) := by
  refine ⟨1, by simp [theta], ?_⟩
  rintro (⟨_ | _ | v, k⟩ | _ | _) <;> (try fin_cases k) <;>
    simp [theta, thetaTwist, thetaPair, thetaTwistPair, Equiv.swap_apply_def] <;> rfl

/-- The `so(3)` weight of the twisted theta graph is `-6`. -/
theorem soThreeWeight_thetaTwist (X : TangleSkeleton) (Y : Type*) [DecidableEq Y] :
    soThreeWeight (thetaTwist X Y) = -6 := by
  have h := (soThreeWeight_of_isAS (isAS_theta_thetaTwist X Y)).2
  rw [soThreeWeight_theta] at h
  omega

/-- The theta graph and the twisted theta graph are not isomorphic: an isomorphism keeps the
cyclic order of the half-edges at every vertex. -/
theorem not_isIso_theta_thetaTwist (X : TangleSkeleton) (Y : Type*) [DecidableEq Y] :
    ¬ IsIso (theta X Y) (thetaTwist X Y) := fun h => by
  have h1 := soThreeWeight_of_isIso h
  rw [soThreeWeight_theta, soThreeWeight_thetaTwist] at h1
  omega

/-- Antisymmetry: the theta graph and the twisted theta graph have opposite classes, which are
different. -/
theorem jmk_thetaTwist (X : TangleSkeleton) (Y : Type*) [DecidableEq Y] :
    jmk (thetaTwist X Y) = -jmk (theta X Y) ∧ jmk (thetaTwist X Y) ≠ jmk (theta X Y) := by
  have h : jmk (theta X Y) + jmk (thetaTwist X Y) = 0 := by
    rw [jmk, jmk, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Relator.as rfl (isAS_theta_thetaTwist X Y))
  refine ⟨eq_neg_of_add_eq_zero_right h, fun h' => ?_⟩
  have h1 := congrArg (soThreeForm X Y) h'
  rw [soThreeForm_jmk, soThreeForm_jmk, soThreeWeight_theta, soThreeWeight_thetaTwist] at h1
  norm_num at h1

/-- The `so(3)` weight of the dumbbell is `0`: it has a loop. -/
theorem soThreeWeight_dumbbell : soThreeWeight dumbbell = 0 :=
  soThreeWeight_of_loop (v := 0) (k := 1) (l := 2) (by decide) (by simp [dumbbell, dumbPair])

/-- The theta graph and the dumbbell, the two connected vacuum diagrams of degree `1`, are not
isomorphic. -/
theorem not_isIso_theta_dumbbell : ¬ IsIso (theta Nil Empty) dumbbell := fun h => by
  have h1 := soThreeWeight_of_isIso h
  rw [soThreeWeight_theta, soThreeWeight_dumbbell] at h1
  omega

/-- The theta graph is not antisymmetry-related to itself: its `so(3)` weight is not zero. -/
theorem not_isAS_theta_theta (X : TangleSkeleton) (Y : Type*) [DecidableEq Y] :
    ¬ IsAS (theta X Y) (theta X Y) := fun h => by
  have h1 := (soThreeWeight_of_isAS h).2
  rw [soThreeWeight_theta] at h1
  exact absurd h1 (by decide)

end SoThree

section SoThreeAlgebra

open Polynomial

/-- The graded `so(3)` weight of a diagram without skeleton: its `so(3)` weight times the power
of the variable given by its degree. -/
noncomputable def soThreePoly {L : Type*} (D : JacobiDiagram Nil L) : ℚ[X] :=
  C (soThreeWeight D : ℚ) * X ^ D.degree

/-- The graded `so(3)` weight respects the relations of `A_f(∅ ∪ L)`: it is multiplicative for
disjoint unions, `1` on the empty diagram, and kills the relators. -/
theorem lift_soThreePoly_of_algRel {L : Type*} {x y : FreeAlgebra ℚ (JacobiDiagram Nil L)}
    (h : AlgRel ℚ L x y) :
    FreeAlgebra.lift ℚ (soThreePoly (L := L)) x = FreeAlgebra.lift ℚ (soThreePoly (L := L)) y := by
  cases h with
  | @union D E F hu =>
    rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      soThreePoly, soThreePoly, soThreePoly, soThreeWeight_of_isDisjUnion hu,
      degree_of_isDisjUnion hu, Int.cast_mul, C_mul, pow_add]
    ring
  | @empty D hD =>
    have hdeg : D.degree = 0 := by
      rw [JacobiDiagram.degree, hD, Finset.filter_empty, Finset.filter_empty, Finset.card_empty]
    rw [FreeAlgebra.lift_ι_apply, map_one, soThreePoly, soThreeWeight_of_ends_eq_empty hD,
      hdeg, Int.cast_one, C_1, pow_zero, mul_one]
  | @relator r hr =>
    rw [map_zero, ← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
    have hfun : (⇑(FreeAlgebra.lift ℚ (soThreePoly (L := L))).toLinearMap ∘ FreeAlgebra.ι ℚ) =
        soThreePoly (L := L) := funext fun D => by
      simp only [Function.comp_apply, AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]
    rw [hfun]
    cases hr with
    | iso h =>
      rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        soThreePoly, soThreePoly, soThreeWeight_of_isIso h, degree_eq_of_isIso h, sub_self]
    | as _ h =>
      obtain ⟨he, hw⟩ := soThreeWeight_of_isAS h
      rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
        one_smul, soThreePoly, soThreePoly, JacobiDiagram.degree, JacobiDiagram.degree, he,
        ← add_mul, ← C_add, ← Int.cast_add, hw, Int.cast_zero, C_0, zero_mul]
    | ihx _ h =>
      obtain ⟨he₂, he₃, hw⟩ := soThreeWeight_of_isIHX h
      rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, one_smul, soThreePoly,
        soThreePoly, soThreePoly, JacobiDiagram.degree, JacobiDiagram.degree,
        JacobiDiagram.degree, he₂, he₃, ← add_mul, ← add_mul, ← C_add, ← C_add, ← Int.cast_add,
        ← Int.cast_add, hw, Int.cast_zero, C_0, zero_mul]
    | stu h =>
      obtain ⟨h₁, h₂, h₃⟩ := soThreeWeight_of_isSTU h
      simp only [map_add, map_sub, Finsupp.linearCombination_single, soThreePoly, h₁, h₂, h₃,
        Int.cast_zero, C_0, zero_mul, smul_zero, sub_zero, add_zero]

/-- The graded `so(3)` weight system: the algebra map from `A_f(∅ ∪ L)` to the polynomials that
sends a diagram to its `so(3)` weight times the power of the variable given by its degree. -/
noncomputable def soThreeChar (L : Type*) : JacobiAlgebra ℚ L →ₐ[ℚ] ℚ[X] :=
  RingQuot.liftAlgHom ℚ
    ⟨FreeAlgebra.lift ℚ (soThreePoly (L := L)), fun _ _ h => lift_soThreePoly_of_algRel h⟩

/-- The graded `so(3)` weight system takes the class of a diagram to its graded weight. -/
theorem soThreeChar_amk {L : Type*} (D : JacobiDiagram Nil L) :
    soThreeChar L (amk D) = C (soThreeWeight D : ℚ) * X ^ D.degree := by
  rw [soThreeChar, amk, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    soThreePoly]

/-- The graded `so(3)` weight system takes the ideal of the diagrams of degree at least `n`
into the multiples of the `n`-th power of the variable. -/
theorem degreeIdeal_le_comap_soThreeChar (L : Type*) (n : ℕ) :
    JacobiAlgebra.degreeIdeal ℚ L n ≤ (Ideal.span {(X : ℚ[X]) ^ n}).comap (soThreeChar L) := by
  rw [JacobiAlgebra.degreeIdeal, Ideal.span_le]
  rintro _ ⟨D, hD, rfl⟩
  change soThreeChar L (amk D) ∈ Ideal.span {(X : ℚ[X]) ^ n}
  rw [soThreeChar_amk, Ideal.mem_span_singleton]
  exact Dvd.dvd.mul_left (pow_dvd_pow X hD) _

/-- A diagram with non-zero `so(3)` weight does not lie in the ideal of the diagrams of higher
degree. -/
theorem amk_notMem_degreeIdeal_succ {L : Type*} {D : JacobiDiagram Nil L}
    (h : soThreeWeight D ≠ 0) : amk D ∉ JacobiAlgebra.degreeIdeal ℚ L (D.degree + 1) := by
  intro hmem
  have h1 := degreeIdeal_le_comap_soThreeChar L _ hmem
  rw [Ideal.mem_comap, soThreeChar_amk, Ideal.mem_span_singleton, X_pow_dvd_iff] at h1
  have h2 := h1 D.degree (Nat.lt_succ_self _)
  rw [coeff_C_mul_X_pow, if_pos rfl] at h2
  exact h (Int.cast_eq_zero.1 h2)

/-- The theta graph, of degree `1`, does not lie in the ideal of the vacuum diagrams of degree
at least `2`. -/
theorem theta_notMem_degreeIdeal_two :
    amk (theta Nil Empty) ∉ JacobiAlgebra.degreeIdeal ℚ Empty 2 :=
  amk_notMem_degreeIdeal_succ (D := theta Nil Empty) (by rw [soThreeWeight_theta]; decide)

/-- The class of a diagram with non-zero `so(3)` weight is not zero in the degree completion
of the algebra. -/
theorem toCompletion_amk_ne_zero {L : Type*} {D : JacobiDiagram Nil L}
    (h : soThreeWeight D ≠ 0) : JacobiAlgebra.toCompletion ℚ L (amk D) ≠ 0 := by
  intro h0
  refine amk_notMem_degreeIdeal_succ h ?_
  have h1 := congrArg (fun x : JacobiAlgebra.Completion ℚ L => x.1 (D.degree + 1)) h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1

/-- The theta graph is not zero in the completed algebra of vacuum diagrams. -/
theorem vacuum_theta_ne_zero :
    JacobiAlgebra.toCompletion ℚ Empty (amk (theta Nil Empty)) ≠ (0 : VacuumJacobiAlgebra ℚ) :=
  toCompletion_amk_ne_zero (by rw [soThreeWeight_theta]; decide)

/-- The theta graph is not zero in the completed algebra of open diagrams. -/
theorem open_theta_ne_zero :
    JacobiAlgebra.toCompletion ℚ Unit (amk (theta Nil Unit)) ≠ (0 : OpenJacobiAlgebra ℚ) :=
  toCompletion_amk_ne_zero (by rw [soThreeWeight_theta]; decide)

/-- The graded `so(3)` weight of the `n`-th power of the theta graph. -/
theorem soThreeChar_theta_pow (n : ℕ) :
    soThreeChar Empty (amk (theta Nil Empty) ^ n) = C ((6 : ℚ) ^ n) * X ^ n := by
  rw [map_pow, soThreeChar_amk, soThreeWeight_theta, show (theta Nil Empty).degree = 1 by decide,
    pow_one, mul_pow, ← C_pow, Int.cast_ofNat]

/-- The `n`-th power of the theta graph lies in the ideal of the diagrams of degree at least
`n` and not in the next one: the degree filtration is strictly decreasing. -/
theorem theta_pow_mem_degreeIdeal (n : ℕ) :
    amk (theta Nil Empty) ^ n ∈ JacobiAlgebra.degreeIdeal ℚ Empty n ∧
      amk (theta Nil Empty) ^ n ∉ JacobiAlgebra.degreeIdeal ℚ Empty (n + 1) := by
  have h6 : (6 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  constructor
  · have hex : ∀ k, ∃ F : JacobiDiagram Nil Empty, amk (theta Nil Empty) ^ k = amk F := by
      intro k
      induction k with
      | zero => exact ⟨emptyD Nil Empty, by rw [pow_zero, vacuum_empty_eq_one]⟩
      | succ k ih =>
        obtain ⟨F, hF⟩ := ih
        obtain ⟨G, hG⟩ := algebra_exists_mul_eq ℚ Empty F (theta Nil Empty)
        exact ⟨G, by rw [pow_succ, hF]; exact hG⟩
    obtain ⟨F, hF⟩ := hex n
    have h1 := soThreeChar_theta_pow n
    rw [hF, soThreeChar_amk] at h1
    have h2 := congrArg (fun p : ℚ[X] => p.coeff n) h1
    simp only [coeff_C_mul_X_pow] at h2
    have hdeg : n = F.degree := by
      by_contra hne
      rw [if_neg hne] at h2
      exact h6 h2.symm
    rw [hF, hdeg]
    exact amk_mem_degreeIdeal F
  · intro hmem
    have h1 := degreeIdeal_le_comap_soThreeChar Empty _ hmem
    rw [Ideal.mem_comap, soThreeChar_theta_pow, Ideal.mem_span_singleton, X_pow_dvd_iff] at h1
    have h2 := h1 n (Nat.lt_succ_self _)
    rw [coeff_C_mul_X_pow, if_pos rfl] at h2
    exact h6 h2

/-- The partial sums of the powers of the theta graph, read modulo the ideals of the
filtration, are a compatible family. -/
theorem thetaFamily_mem_completionSubalgebra :
    (fun n => Ideal.Quotient.mk (JacobiAlgebra.degreeIdeal ℚ Empty n)
      (∑ k ∈ Finset.range n, amk (theta Nil Empty) ^ k)) ∈
        JacobiAlgebra.completionSubalgebra ℚ Empty := fun m n hmn => by
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← Finset.sum_Ico_eq_sub _ hmn]
  exact Submodule.sum_mem _ fun k hk => JacobiAlgebra.degreeIdeal_le_of_le ℚ Empty
    (Finset.mem_Ico.1 hk).1 (theta_pow_mem_degreeIdeal k).1

/-- The sum of all the powers of the theta graph, an element of the completed algebra of
vacuum diagrams. -/
noncomputable def thetaSeries : VacuumJacobiAlgebra ℚ :=
  ⟨_, thetaFamily_mem_completionSubalgebra⟩

/-- The completion is strictly bigger than the algebra: the sum of all the powers of the theta
graph is not the image of an element of the algebra. -/
theorem thetaSeries_notMem_range :
    thetaSeries ∉ Set.range (JacobiAlgebra.toCompletion ℚ Empty) := by
  rintro ⟨a, ha⟩
  have hcoeff : ∀ j, (soThreeChar Empty a).coeff j = (6 : ℚ) ^ j := by
    intro j
    have h1 : Ideal.Quotient.mk (JacobiAlgebra.degreeIdeal ℚ Empty (j + 1)) a =
        Ideal.Quotient.mk (JacobiAlgebra.degreeIdeal ℚ Empty (j + 1))
          (∑ k ∈ Finset.range (j + 1), amk (theta Nil Empty) ^ k) :=
      congrArg (fun x : VacuumJacobiAlgebra ℚ => x.1 (j + 1)) ha
    have h2 := degreeIdeal_le_comap_soThreeChar Empty _ (Ideal.Quotient.eq.1 h1)
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_pow_dvd_iff] at h2
    have h3 := h2 j (Nat.lt_succ_self j)
    rw [map_sub, coeff_sub, sub_eq_zero, map_sum, finsetSum_coeff] at h3
    rw [h3, Finset.sum_eq_single j]
    · rw [soThreeChar_theta_pow, coeff_C_mul_X_pow, if_pos rfl]
    · intro k _ hkj
      rw [soThreeChar_theta_pow, coeff_C_mul_X_pow, if_neg (Ne.symm hkj)]
    · intro hj
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self j)) hj
  exact pow_ne_zero ((soThreeChar Empty a).natDegree + 1) (by norm_num : (6 : ℚ) ≠ 0)
    ((hcoeff _).symm.trans (coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)))

/-- In the completed algebra of vacuum diagrams `1 - θ` has an inverse: the series of the powers
of the theta graph. -/
theorem vacuum_one_sub_theta_mul_thetaSeries :
    (1 - JacobiAlgebra.toCompletion ℚ Empty (amk (theta Nil Empty))) * thetaSeries = 1 := by
  refine Subtype.ext (funext fun n => ?_)
  change (1 - Ideal.Quotient.mk _ (amk (theta Nil Empty))) *
    Ideal.Quotient.mk _ (∑ k ∈ Finset.range n, amk (theta Nil Empty) ^ k) = 1
  rw [← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_mul, mul_neg_geom_sum, map_sub,
    Ideal.Quotient.eq_zero_iff_mem.2 (theta_pow_mem_degreeIdeal n).1, sub_zero]

end SoThreeAlgebra

/-! ### The flag of the relators, boundary connectedness without labels, Chinese character
diagrams and long diagrams: orientation of the vertices, rotation of the circle, order on the
line -/

section Settings

variable {X : TangleSkeleton} {Y : Type*}

/-- The relators without antisymmetry and IHX are among the relators of the source. -/
theorem relator_true_of_false {R : Type*} [CommRing R] {r : JacobiDiagram X Y →₀ R}
    (h : Relator R false r) : Relator R true r := by
  cases h with
  | iso h => exact .iso h
  | as h _ => cases h
  | ihx h _ => cases h
  | stu h => exact .stu h

/-- The flag matters: without antisymmetry and IHX, twice the lollipop is not in the span of
the relators, although antisymmetry kills it (`lollipop_add_self`). -/
theorem lollipop_add_self_notMem_span_relator_false :
    (Finsupp.single lollipop 1 + Finsupp.single lollipop 1 : JacobiDiagram Nil Unit →₀ ℚ) ∉
      Submodule.span ℚ {r | Relator ℚ false r} := by
  intro h
  have hle : Submodule.span ℚ {r : JacobiDiagram Nil Unit →₀ ℚ | Relator ℚ false r} ≤
      LinearMap.ker (Finsupp.linearCombination ℚ fun _ : JacobiDiagram Nil Unit => (1 : ℚ)) := by
    refine Submodule.span_le.2 fun r hr => ?_
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    cases hr with
    | iso _ => simp
    | as h _ => cases h
    | ihx h _ => cases h
    | stu h =>
      obtain ⟨_, j, _⟩ := h
      exact j.elim (fun i => i.elim0) (fun i => i.elim0)
  have := LinearMap.mem_ker.1 (hle h)
  simp at this

/-- Without labels the condition on the components is the one of the source: the diagram is
boundary connected exactly when from every half-edge in use one reaches a point of the
skeleton. -/
theorem isBoundaryConnected_iff_of_isEmpty [IsEmpty Y] (D : JacobiDiagram X Y) :
    D.IsBoundaryConnected ↔ ∀ e ∈ D.ends, ∃ j t, Relation.ReflTransGen
      (fun a b => b = D.pair a ∨ ∃ v k k', a = inner v k ∧ b = inner v k') e (foot j t) := by
  refine forall₂_congr fun e _ => ⟨?_, fun ⟨j, t, h⟩ => ⟨_, rfl, h⟩⟩
  rintro ⟨e', he', h⟩
  rcases e' with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · cases he'
  · exact isEmptyElim y
  · exact ⟨j, t, h⟩

/-- Diagrams in one class of `isoSetoid` have the same degree. -/
theorem isoSetoid_degree_eq {D D' : JacobiDiagram X Y} (h : (isoSetoid X Y).r D D') :
    D.degree = D'.degree :=
  _root_.JacobiDiagram.degree_eq_of_isIso h

/-- The classes of `isoSetoid` see the orientation of the vertices: the tripod on the line and
the tripod with the other cyclic order at its vertex are in different classes. -/
theorem not_isoSetoid_tripod_tripodFlip : ¬ (isoSetoid Line Empty).r tripod tripodFlip :=
  not_isIso_tripodFlip

/-- The empty diagram is group-like for the coproduct on combinations of diagrams. -/
theorem linearCoproduct_single_empty :
    linearCoproduct ℚ (Finsupp.single (emptyD Nil Unit) 1) =
      .single (emptyD Nil Unit) 1 ⊗ₜ .single (emptyD Nil Unit) 1 := by
  rw [linearCoproduct, Finsupp.linearCombination_single, one_smul, coproduct_empty]

end Settings

/-- The pairing of the tripod on the circle without labels: the half-edges `2`, `0`, `1` of the
vertex end at the points `0`, `1`, `3` of the circle. -/
def tripodCCDPair (e : HalfEdge Circ Empty) : HalfEdge Circ Empty :=
  if e = inner 0 0 then foot o 1 else if e = foot o 1 then inner 0 0 else
  if e = inner 0 1 then foot o 3 else if e = foot o 3 then inner 0 1 else
  if e = inner 0 2 then foot o 0 else if e = foot o 0 then inner 0 2 else e

/-- The tripod on the circle, without labels. -/
def tripodCCD : JacobiDiagram Circ Empty where
  ends := {inner 0 0, inner 0 1, inner 0 2, foot o 0, foot o 1, foot o 3}
  pair := tripodCCDPair
  pair_pair := by he_cases <;> simp [tripodCCDPair]
  pair_eq_self := by he_cases <;> simp [tripodCCDPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The pairing of the tripod on the circle with the other cyclic order at its vertex. -/
def tripodCCDFlipPair (e : HalfEdge Circ Empty) : HalfEdge Circ Empty :=
  if e = inner 0 0 then foot o 1 else if e = foot o 1 then inner 0 0 else
  if e = inner 0 2 then foot o 3 else if e = foot o 3 then inner 0 2 else
  if e = inner 0 1 then foot o 0 else if e = foot o 0 then inner 0 1 else e

/-- The tripod on the circle with the other cyclic order at its vertex. -/
def tripodCCDFlip : JacobiDiagram Circ Empty where
  ends := {inner 0 0, inner 0 1, inner 0 2, foot o 0, foot o 1, foot o 3}
  pair := tripodCCDFlipPair
  pair_pair := by he_cases <;> simp [tripodCCDFlipPair]
  pair_eq_self := by he_cases <;> simp [tripodCCDFlipPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The tripod on the circle is connected through the circle, for either cyclic order at its
vertex. -/
theorem tripodCCD_isBoundaryConnected :
    tripodCCD.IsBoundaryConnected ∧ tripodCCDFlip.IsBoundaryConnected := by
  constructor <;> intro e he <;>
    simp only [tripodCCD, tripodCCDFlip, Finset.mem_insert, Finset.mem_singleton] at he <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨_, by decide, .refl⟩ | exact ⟨_, by decide, .single (Or.inl rfl)⟩

/-- The example of the source: the tripod on the circle, one internal vertex joined to three
points of the circle, is a Chinese character diagram, and its degree is `2`. -/
theorem chineseCharacterDiagram_tripod_degree (h : tripodCCD.IsBoundaryConnected) :
    (ChineseCharacterDiagram.mk ⟨tripodCCD, h⟩).degree = 2 := by
  change tripodCCD.degree = 2
  decide

/-- Two diagrams with named half-edges give the same Chinese character diagram exactly when they
are isomorphic. -/
theorem chineseCharacterDiagram_mk_eq_iff (D D' : NamedChineseCharacterDiagram) :
    ChineseCharacterDiagram.mk D = ChineseCharacterDiagram.mk D' ↔ IsIso D.1 D'.1 :=
  Quotient.eq

/-- The orientation at an internal vertex is part of a Chinese character diagram: the tripod on
the circle and the tripod with the other cyclic order at its vertex are different diagrams of
the same degree. -/
theorem chineseCharacterDiagram_mk_tripod_ne_flip (h : tripodCCD.IsBoundaryConnected)
    (h' : tripodCCDFlip.IsBoundaryConnected) :
    ChineseCharacterDiagram.mk ⟨tripodCCD, h⟩ ≠ ChineseCharacterDiagram.mk ⟨tripodCCDFlip, h'⟩ := by
  intro hmk
  obtain ⟨σ, hσ, hv, -, φ, hf, -, hcyc⟩ := (chineseCharacterDiagram_mk_eq_iff _ _).1 hmk
  change IsRelabel σ tripodCCD tripodCCDFlip at hσ
  have hmem : ∀ e, σ e ∈ tripodCCDFlip.ends ↔ e ∈ tripodCCD.ends := fun e =>
    mem_ends_of_isRelabel hσ e
  have m0 : foot o 0 ∈ tripodCCD.ends := by simp [tripodCCD]
  have m1 : foot o 1 ∈ tripodCCD.ends := by simp [tripodCCD]
  have m3 : foot o 3 ∈ tripodCCD.ends := by simp [tripodCCD]
  have f0 := (hmem _).2 m0
  have f1 := (hmem _).2 m1
  have f3 := (hmem _).2 m3
  rw [hf] at f0 f1 f3
  simp only [tripodCCDFlip, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
    HalfEdge.foot.injEq, true_and] at f0 f1 f3
  have hc := hcyc o 0 1 3 m0 m1 m3 (by omega) (by omega)
  obtain ⟨w, r, hw⟩ := hv 0
  have hw0 : w = 0 := by
    have := (hmem (inner 0 0)).2 (by simp [tripodCCD])
    rw [hw] at this
    simp only [tripodCCDFlip, Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq,
      reduceCtorEq, or_false] at this
    rcases this with h | h | h <;> exact h.1
  subst hw0
  have a0 := hσ (inner 0 0)
  have a1 := hσ (inner 0 1)
  have a2 := hσ (inner 0 2)
  rw [hw] at a0 a1 a2
  have p0 : tripodCCD.pair (inner 0 0) = foot o 1 := by simp [tripodCCD, tripodCCDPair]
  have p1 : tripodCCD.pair (inner 0 1) = foot o 3 := by simp [tripodCCD, tripodCCDPair]
  have p2 : tripodCCD.pair (inner 0 2) = foot o 0 := by simp [tripodCCD, tripodCCDPair]
  rw [p0, hf] at a0
  rw [p1, hf] at a1
  rw [p2, hf] at a2
  fin_cases r <;> simp [tripodCCDFlip, tripodCCDFlipPair] at a0 a1 a2 <;> omega

/-- The example of the source and the chord diagrams on the circle: the relation STU resolves
the internal vertex of the tripod into the parallel chords and the crossed chords. -/
theorem isSTU_tripodCCD_toJacobiDiagram :
    IsSTU tripodCCD (seqCD.toJacobiDiagram o) (crossCD.toJacobiDiagram o) := by
  refine ⟨0, o, 1, 2, by decide, by decide, fun s h1 h2 => ?_, ?_, ?_⟩
  · obtain rfl : s = 2 := by omega
    decide
  · he_cases <;>
      simp [LinearChordDiagram.toJacobiDiagram, seqCD, crossCD, seqPair, crossPair,
        Equiv.swap_apply_def]
  · he_cases <;>
      simp [LinearChordDiagram.toJacobiDiagram, seqCD, seqPair, tripodCCD, tripodCCDPair]

/-- The tripod on the circle, the Chinese character diagram with one internal vertex and three
external vertices, is in the space of diagrams the difference of two chord diagrams: the
parallel chords minus the crossed chords. -/
theorem stu_tripodCCD_toJacobiDiagram :
    jmk tripodCCD = jmk (seqCD.toJacobiDiagram o) - jmk (crossCD.toJacobiDiagram o) := by
  rw [jmk, jmk, jmk, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
  have h : Finsupp.single tripodCCD (1 : ℚ) - (Finsupp.single (seqCD.toJacobiDiagram o) 1 -
      Finsupp.single (crossCD.toJacobiDiagram o) 1) = Finsupp.single tripodCCD 1 -
      Finsupp.single (seqCD.toJacobiDiagram o) 1 +
        Finsupp.single (crossCD.toJacobiDiagram o) 1 := by
    abel
  rw [h]
  exact Submodule.subset_span (Relator.stu isSTU_tripodCCD_toJacobiDiagram)

/-- A diagram with an internal vertex is not the diagram of a chord diagram. -/
theorem not_isIso_toJacobiDiagram_of_inner_mem {X : TangleSkeleton} {D : JacobiDiagram X Empty}
    {v : ℕ} {k : Fin 3} (h : inner v k ∈ D.ends) (C : LinearChordDiagram)
    (j : Fin X.circles ⊕ Fin X.arcs) : ¬ IsIso D (C.toJacobiDiagram j) := by
  rintro ⟨σ, hσ, hv, -⟩
  obtain ⟨w, r, hw⟩ := hv v
  have h' := (mem_ends_of_isRelabel hσ (inner v k)).2 h
  rw [hw] at h'
  simp [LinearChordDiagram.toJacobiDiagram] at h'

/-- The tripod on the circle is not the diagram of a chord diagram: it is a Chinese character
diagram that the chord diagrams do not give. -/
theorem chineseCharacterDiagram_mk_tripod_ne_toJacobiDiagram (C : LinearChordDiagram)
    (h : tripodCCD.IsBoundaryConnected) (h' : (C.toJacobiDiagram o).IsBoundaryConnected) :
    ChineseCharacterDiagram.mk ⟨tripodCCD, h⟩ ≠
      ChineseCharacterDiagram.mk ⟨C.toJacobiDiagram o, h'⟩ := fun hmk =>
  not_isIso_toJacobiDiagram_of_inner_mem (v := 0) (k := 0) (by simp [tripodCCD]) C o
    ((chineseCharacterDiagram_mk_eq_iff _ _).1 hmk)

/-- A rotation round the circle keeps the Chinese character diagram: the parallel chords and the
nested chords are one diagram on the circle. -/
theorem chineseCharacterDiagram_mk_seq_eq_nest (h : (seqCD.toJacobiDiagram o).IsBoundaryConnected)
    (h' : (nestCD.toJacobiDiagram o).IsBoundaryConnected) :
    ChineseCharacterDiagram.mk ⟨seqCD.toJacobiDiagram o, h⟩ =
      ChineseCharacterDiagram.mk ⟨nestCD.toJacobiDiagram o, h'⟩ :=
  Quotient.sound isIso_seq_nest_circle

/-- On the line the order of the points counts: the parallel chords and the nested chords are
different long Jacobi diagrams of the same degree. -/
theorem longJacobiDiagram_mk_seq_ne_nest (h : (seqCD.toJacobiDiagram l).IsBoundaryConnected)
    (h' : (nestCD.toJacobiDiagram l).IsBoundaryConnected) :
    LongJacobiDiagram.mk ⟨seqCD.toJacobiDiagram l, h⟩ ≠
      LongJacobiDiagram.mk ⟨nestCD.toJacobiDiagram l, h'⟩ :=
  fun hmk => not_isIso_seq_nest_line (Quotient.exact hmk)

/-! ### Disjoint unions of nonempty diagrams, products, the degree filtration and the completion -/

section Filtration

/-- The pairing of the strut on the legs `2` and `3`. -/
def strutBPair : HalfEdge Nil Unit → HalfEdge Nil Unit
  | .leg _ 2 => .leg () 3
  | .leg _ 3 => .leg () 2
  | e => e

/-- The strut on the legs `2` and `3`. -/
def strutB : JacobiDiagram Nil Unit where
  ends := {leg () 2, leg () 3}
  pair := strutBPair
  pair_pair := by rintro (_ | ⟨_, _ | _ | _ | _ | n⟩ | _) <;> rfl
  pair_eq_self := by rintro (_ | ⟨_, _ | _ | _ | _ | n⟩ | _) <;> simp [strutBPair]
  inner_mem := by simp

/-- The pairing `{0, 1}`, `{2, 3}` of four legs. -/
def twoStrutsPair : HalfEdge Nil Unit → HalfEdge Nil Unit
  | .leg _ 0 => .leg () 1
  | .leg _ 1 => .leg () 0
  | .leg _ 2 => .leg () 3
  | .leg _ 3 => .leg () 2
  | e => e

/-- Two struts side by side: `{0, 1}` and `{2, 3}`. -/
def twoStruts : JacobiDiagram Nil Unit where
  ends := {leg () 0, leg () 1, leg () 2, leg () 3}
  pair := twoStrutsPair
  pair_pair := by rintro (_ | ⟨_, _ | _ | _ | _ | n⟩ | _) <;> rfl
  pair_eq_self := by rintro (_ | ⟨_, _ | _ | _ | _ | n⟩ | _) <;> simp [twoStrutsPair]
  inner_mem := by simp

/-- The pairing `{0, 2}`, `{1, 3}` of four legs. -/
def crossedStrutsPair : HalfEdge Nil Unit → HalfEdge Nil Unit
  | .leg _ 0 => .leg () 2
  | .leg _ 1 => .leg () 3
  | .leg _ 2 => .leg () 0
  | .leg _ 3 => .leg () 1
  | e => e

/-- Two struts on the same four legs, joined the other way: `{0, 2}` and `{1, 3}`. -/
def crossedStruts : JacobiDiagram Nil Unit where
  ends := {leg () 0, leg () 1, leg () 2, leg () 3}
  pair := crossedStrutsPair
  pair_pair := by rintro (_ | ⟨_, _ | _ | _ | _ | n⟩ | _) <;> rfl
  pair_eq_self := by rintro (_ | ⟨_, _ | _ | _ | _ | n⟩ | _) <;> simp [crossedStrutsPair]
  inner_mem := by simp

/-- A disjoint union of two nonempty diagrams: the two struts side by side. -/
theorem isDisjUnion_strut_strutB : IsDisjUnion strut strutB twoStruts := by
  refine ⟨by decide, fun e => ?_, fun e he => ?_, fun e he => ?_⟩
  · simp [strut, strutB, twoStruts, or_assoc]
  · simp only [strut, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rfl
  · simp only [strutB, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rfl

/-- The union pairs the half-edges as its parts do: the two struts joined the other way are not
the disjoint union of the two struts. -/
theorem not_isDisjUnion_strut_strutB_crossed : ¬ IsDisjUnion strut strutB crossedStruts :=
  fun h => absurd (h.2.2.1 (leg () 0) (by simp [strut])) (by decide)

/-- The same for the second part alone: the empty diagram and the two struts side by side do not
have the two struts joined the other way as their union. -/
theorem not_isDisjUnion_empty_twoStruts_crossed :
    ¬ IsDisjUnion (emptyD Nil Unit) twoStruts crossedStruts :=
  fun h => absurd (h.2.2.2 (leg () 0) (by simp [twoStruts])) (by decide)

/-- The coproduct of two struts side by side has four terms, one for each set of components:
`Δ(D) = ∅ ⊗ D + strut ⊗ strut' + strut' ⊗ strut + D ⊗ ∅`. The two mixed terms tell the sum over
all unions of components from `D ↦ ∅ ⊗ D + D ⊗ ∅`. -/
theorem linearCoproduct_twoStruts : linearCoproduct ℚ (Finsupp.single twoStruts 1) =
    .single (emptyD Nil Unit) 1 ⊗ₜ .single twoStruts 1 +
      .single strut 1 ⊗ₜ .single strutB 1 + .single strutB 1 ⊗ₜ .single strut 1 +
      .single twoStruts 1 ⊗ₜ .single (emptyD Nil Unit) 1 := by
  classical
  have hA : twoStruts.IsUnionOfComponents strut.ends :=
    ⟨by decide, fun e he => by
      simp only [strut, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide, by simp [strut]⟩
  have hB : twoStruts.IsUnionOfComponents strutB.ends :=
    ⟨by decide, fun e he => by
      simp only [strutB, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide, by simp [strutB]⟩
  have hr : ∀ (E : JacobiDiagram Nil Unit) (S h), (∀ e, e ∈ S ↔ e ∈ E.ends) →
      (∀ e ∈ E.ends, E.pair e = twoStruts.pair e) → twoStruts.restrict S h = E := by
    intro E S h hS hp
    obtain rfl : S = E.ends := Finset.ext hS
    refine JacobiDiagram.ext rfl (funext fun e => ?_)
    simp only [JacobiDiagram.restrict]
    split_ifs with he
    · exact (hp e he).symm
    · exact ((E.pair_eq_self e).2 he).symm
  have hpA : ∀ e ∈ strut.ends, strut.pair e = twoStruts.pair e := fun e he => by
    simp only [strut, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rfl
  have hpB : ∀ e ∈ strutB.ends, strutB.pair e = twoStruts.pair e := fun e he => by
    simp only [strutB, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rfl
  have key : ∀ S ∈ twoStruts.ends.powerset,
      S ∉ ({∅, strut.ends, strutB.ends, twoStruts.ends} : Finset (Finset (HalfEdge Nil Unit))) →
      ¬ twoStruts.IsUnionOfComponents S := by
    intro S hS hn ⟨h1, h2, _⟩
    have h01 : leg () 0 ∈ S ↔ leg () 1 ∈ S := ⟨fun h => h2 _ h, fun h => h2 _ h⟩
    have h23 : leg () 2 ∈ S ↔ leg () 3 ∈ S := ⟨fun h => h2 _ h, fun h => h2 _ h⟩
    have hm : ∀ e ∈ S, e = leg () 0 ∨ e = leg () 1 ∨ e = leg () 2 ∨ e = leg () 3 :=
      fun e he => by simpa [twoStruts] using h1 he
    apply hn
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases a : leg () 0 ∈ S <;> by_cases b : leg () 2 ∈ S
    · refine .inr (.inr (.inr (Finset.Subset.antisymm h1 ?_)))
      simp [twoStruts, Finset.insert_subset_iff, a, b, h01.1 a, h23.1 b]
    · refine .inr (.inl (Finset.ext fun e => ⟨fun he => ?_, fun he => ?_⟩))
      · rcases hm e he with rfl | rfl | rfl | rfl
        · simp [strut]
        · simp [strut]
        · exact absurd he b
        · exact absurd (h23.2 he) b
      · simp only [strut, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact a
        · exact h01.1 a
    · refine .inr (.inr (.inl (Finset.ext fun e => ⟨fun he => ?_, fun he => ?_⟩)))
      · rcases hm e he with rfl | rfl | rfl | rfl
        · exact absurd he a
        · exact absurd (h01.2 he) a
        · simp [strutB]
        · simp [strutB]
      · simp only [strutB, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact b
        · exact h23.1 b
    · refine .inl (Finset.eq_empty_of_forall_notMem fun e he => ?_)
      rcases hm e he with rfl | rfl | rfl | rfl
      · exact a he
      · exact a (h01.2 he)
      · exact b he
      · exact b (h23.2 he)
  rw [linearCoproduct, Finsupp.linearCombination_single, one_smul, coproduct,
    ← Finset.sum_subset (s₁ := {∅, strut.ends, strutB.ends, twoStruts.ends})
      (by decide) (fun S hS hn => dif_neg (key S hS hn)),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, dif_pos (isUnionOfComponents_empty _), dif_pos hA, dif_pos hB,
    dif_pos (isUnionOfComponents_ends _), restrict_of_eq_empty _ _ _ (by simp),
    restrict_of_eq_ends _ _ _ (by simp), hr strut _ _ (fun _ => Iff.rfl) hpA,
    hr strutB _ _ (fun _ => Iff.rfl) hpB, restrict_of_eq_ends _ _ _ (fun _ => Iff.rfl),
    restrict_sdiff_self,
    hr strutB _ _ (fun e => by
      simp only [twoStruts, strut, strutB, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h | h, hn⟩ <;> simp_all
      · rintro (rfl | rfl) <;> decide) hpB,
    hr strut _ _ (fun e => by
      simp only [twoStruts, strut, strutB, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h | h, hn⟩ <;> simp_all
      · rintro (rfl | rfl) <;> decide) hpA]
  simp only [add_assoc]

/-- Two diagrams that share no half-edge have a disjoint union. -/
theorem exists_isDisjUnion {X : TangleSkeleton} {Y : Type*} {D E : JacobiDiagram X Y}
    (h : Disjoint D.ends E.ends) :
    ∃ F, IsDisjUnion D E F := by
  classical
  have hE : ∀ e, e ∉ D.ends → E.pair e ∉ D.ends := fun e he => by
    by_cases he' : e ∈ E.ends
    · exact Finset.disjoint_right.1 h (pair_mem E e he')
    · rwa [(E.pair_eq_self e).2 he']
  refine ⟨{ ends := D.ends ∪ E.ends
            pair := fun e => if e ∈ D.ends then D.pair e else E.pair e
            pair_pair := fun e => ?_
            pair_eq_self := fun e => ?_
            inner_mem := fun v k k' hv => ?_ }, h, fun e => Finset.mem_union,
    fun e he => if_pos he, fun e he => if_neg (Finset.disjoint_right.1 h he)⟩
  · by_cases he : e ∈ D.ends
    · simp only [if_pos he, if_pos (pair_mem D e he), D.pair_pair]
    · simp only [if_neg he, if_neg (hE e he), E.pair_pair]
  · by_cases he : e ∈ D.ends
    · rw [if_pos he]
      exact iff_of_false (fun h' => (D.pair_eq_self e).1 h' he)
        fun h' => h' (Finset.mem_union_left _ he)
    · rw [if_neg he, E.pair_eq_self, Finset.mem_union, not_or]
      exact ⟨fun h' => ⟨he, h'⟩, fun h' => h'.2⟩
  · rw [Finset.mem_union] at hv ⊢
    exact hv.imp (D.inner_mem v k k') (E.inner_mem v k k')

/-- A diagram without feet has an isomorphic copy that avoids a given finite set of half-edges:
its trivalent vertices and its legs are renumbered. -/
theorem exists_isIso_disjoint {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (hD : ∀ j t, HalfEdge.foot j t ∉ D.ends) (s : Finset (HalfEdge X Y)) :
    ∃ D', IsIso D D' ∧ Disjoint D'.ends s := by
  classical
  let idx : HalfEdge X Y → ℕ
    | .inner v _ => v
    | .leg _ n => n
    | .foot _ t => t
  set N : ℕ := (D.ends ∪ s).sup idx + 1 with hN
  have hidx : ∀ e ∈ D.ends ∪ s, idx e < N := fun e he => Nat.lt_succ_of_le (Finset.le_sup he)
  let τ : ℕ → ℕ := fun v => if v < N then v + N else if v < 2 * N then v - N else v
  have hτ : ∀ v, τ (τ v) = v := fun v => by
    dsimp only [τ]
    split_ifs <;> omega
  have hτN : ∀ v, v < N → N ≤ τ v := fun v hv => by
    dsimp only [τ]
    rw [if_pos hv]
    omega
  let f : HalfEdge X Y → HalfEdge X Y
    | .inner v k => .inner (τ v) k
    | .leg y n => .leg y (τ n)
    | .foot j t => .foot j t
  have hf : Function.Involutive f := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> simp only [f, hτ]
  let σ : Equiv.Perm (HalfEdge X Y) := hf.toPerm f
  have hσ : ∀ e, σ (σ e) = e := hf
  refine ⟨{ ends := D.ends.map σ.toEmbedding
            pair := fun e => σ (D.pair (σ e))
            pair_pair := fun e => by simp only [hσ, D.pair_pair]
            pair_eq_self := fun e => ?_
            inner_mem := fun v k k' hv => ?_ }, ⟨σ, fun e => ?_, fun v => ⟨τ v, 0, fun k => ?_⟩,
    fun y n => ⟨τ n, rfl⟩, fun _ t => t, fun _ _ => rfl, fun _ _ _ _ _ hst => hst,
    fun _ _ _ _ _ _ _ hst htu => Or.inl ⟨hst, htu⟩⟩, ?_⟩
  · have hmem : e ∈ D.ends.map σ.toEmbedding ↔ σ e ∈ D.ends := by
      rw [Finset.mem_map_equiv]
      rfl
    rw [hmem, ← D.pair_eq_self]
    exact ⟨fun h => by rw [← hσ (D.pair (σ e)), h], fun h => by rw [h, hσ]⟩
  · rw [Finset.mem_map_equiv] at hv ⊢
    exact D.inner_mem (τ v) k k' hv
  · change σ (D.pair (σ (σ e))) = σ (D.pair e)
    rw [hσ]
  · rw [add_zero]
    rfl
  · rw [Finset.disjoint_left]
    intro e he hes
    have he' : σ e ∈ D.ends := Finset.mem_map_equiv.1 he
    have h1 := hidx _ (Finset.mem_union_left _ he')
    have h2 := hidx _ (Finset.mem_union_right _ hes)
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · have h3 := hτN v h2
      change τ v < N at h1
      omega
    · have h3 := hτN n h2
      change τ n < N at h1
      omega
    · exact hD j t he'

/-- Isomorphic diagrams have the same class in the algebra. -/
theorem amk_eq_of_isIso {L : Type*} {D D' : JacobiDiagram Nil L} (h : IsIso D D') :
    amk D = amk D' := by
  have h1 := RingQuot.mkAlgHom_rel ℚ (AlgRel.relator (R := ℚ) (L := L) (Relator.iso h))
  simp only [map_sub, Finsupp.linearCombination_single, one_smul, map_zero] at h1
  exact sub_eq_zero.1 h1

/-- The product of the classes of two diagrams is the class of their disjoint union. -/
theorem amk_mul_of_isDisjUnion {L : Type*} {D E F : JacobiDiagram Nil L}
    (h : IsDisjUnion D E F) : amk D * amk E = amk F := by
  rw [amk, amk, ← map_mul]
  exact RingQuot.mkAlgHom_rel ℚ (AlgRel.union h)

/-- A computed product of two nonempty diagrams: strut times strut is the two struts. -/
theorem amk_strut_mul_strutB : amk strut * amk strutB = amk twoStruts :=
  amk_mul_of_isDisjUnion isDisjUnion_strut_strutB

/-- Antisymmetry holds inside the algebra: twice the lollipop is `0`. -/
theorem amk_lollipop_add_self : amk lollipop + amk lollipop = 0 := by
  have h := RingQuot.mkAlgHom_rel ℚ (AlgRel.relator (R := ℚ) (L := Unit)
    (Relator.as rfl isAS_lollipop))
  simpa [amk] using h

/-- The product of two diagrams is a diagram, and the degrees add up. -/
theorem exists_amk_mul {L : Type*} (D E : JacobiDiagram Nil L) :
    ∃ F : JacobiDiagram Nil L, amk D * amk E = amk F ∧ F.degree = D.degree + E.degree := by
  obtain ⟨D', hiso, hdisj⟩ := exists_isIso_disjoint D
    (fun j _ => j.elim (fun i => i.elim0) fun i => i.elim0) E.ends
  obtain ⟨F, hF⟩ := exists_isDisjUnion hdisj
  exact ⟨F, by rw [amk_eq_of_isIso hiso, amk_mul_of_isDisjUnion hF],
    by rw [degree_of_isDisjUnion hF, degree_eq_of_isIso hiso]⟩

/-- The degree filtration is multiplicative: `I_m I_n ⊆ I_(m + n)`. -/
theorem degreeIdeal_mul_le (L : Type*) (m n : ℕ) :
    JacobiAlgebra.degreeIdeal ℚ L m * JacobiAlgebra.degreeIdeal ℚ L n ≤
      JacobiAlgebra.degreeIdeal ℚ L (m + n) := by
  rw [JacobiAlgebra.degreeIdeal, JacobiAlgebra.degreeIdeal, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨D, hD, rfl⟩, _, ⟨E, hE, rfl⟩, rfl⟩
  obtain ⟨F, hF, hdeg⟩ := exists_amk_mul D E
  change amk D * amk E ∈ JacobiAlgebra.degreeIdeal ℚ L (m + n)
  rw [hF]
  exact Ideal.subset_span ⟨F, show m + n ≤ F.degree from hdeg ▸ Nat.add_le_add hD hE, rfl⟩

/-- The `n`-th power of a diagram of degree `d` lies in the ideal of degree `n * d`. -/
theorem amk_pow_mem_degreeIdeal {L : Type*} (D : JacobiDiagram Nil L) (n : ℕ) :
    amk D ^ n ∈ JacobiAlgebra.degreeIdeal ℚ L (n * D.degree) := by
  induction n with
  | zero =>
    have h1 : amk (emptyD Nil L) = 1 := by
      rw [amk, RingQuot.mkAlgHom_rel ℚ (AlgRel.empty rfl), map_one]
    rw [pow_zero, zero_mul, ← h1]
    exact Ideal.subset_span ⟨_, Nat.zero_le _, rfl⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact degreeIdeal_mul_le L _ _ (Ideal.mul_mem_mul ih
      (Ideal.subset_span ⟨D, show D.degree ≤ D.degree from le_rfl, rfl⟩))

/-- An element goes to zero in the completion exactly when it lies in every ideal of the degree
filtration. -/
theorem toCompletion_eq_zero_iff {L : Type*} (x : JacobiAlgebra ℚ L) :
    JacobiAlgebra.toCompletion ℚ L x = 0 ↔ ∀ n, x ∈ JacobiAlgebra.degreeIdeal ℚ L n := by
  rw [Subtype.ext_iff, funext_iff]
  exact forall_congr' fun n => Ideal.Quotient.eq_zero_iff_mem

open Polynomial in
/-- The leg-counting weight of a diagram without skeleton: the power of the variable given by the
number of its half-edges when the diagram is a union of struts, and `0` when it has a trivalent
vertex. -/
noncomputable def legPoly {L : Type*} (D : JacobiDiagram Nil L) : ℚ[X] := by
  classical exact if ∀ e ∈ D.ends, e.isInner = false then X ^ D.ends.card else 0

open Polynomial in
/-- The coefficients of the leg-counting weight are the strut indicators. -/
theorem coeff_legPoly {L : Type*} (D : JacobiDiagram Nil L) (j : ℕ) :
    (legPoly D).coeff j = strutInd j D := by
  classical
  by_cases h : ∀ e ∈ D.ends, e.isInner = false
  · by_cases hj : D.ends.card = j
    · rw [legPoly, if_pos h, coeff_X_pow, if_pos hj.symm, strutInd_of_isStruts ⟨h, hj⟩]
    · rw [legPoly, if_pos h, coeff_X_pow, if_neg (Ne.symm hj), strutInd_of_not fun hs => hj hs.2]
  · rw [legPoly, if_neg h, coeff_zero, strutInd_of_not fun hs => h hs.1]

open Polynomial in
/-- The leg-counting weight respects the relations of `A_f(∅ ∪ L)`: it is multiplicative for
disjoint unions, `1` on the empty diagram, and it kills the relators. -/
theorem lift_legPoly_of_algRel {L : Type*} {x y : FreeAlgebra ℚ (JacobiDiagram Nil L)}
    (h : AlgRel ℚ L x y) :
    FreeAlgebra.lift ℚ (legPoly (L := L)) x = FreeAlgebra.lift ℚ (legPoly (L := L)) y := by
  classical
  cases h with
  | @union D E F hu =>
    have hF : (∀ e ∈ F.ends, e.isInner = false) ↔
        (∀ e ∈ D.ends, e.isInner = false) ∧ ∀ e ∈ E.ends, e.isInner = false :=
      ⟨fun h => ⟨fun e he => h e ((hu.2.1 e).2 (Or.inl he)),
        fun e he => h e ((hu.2.1 e).2 (Or.inr he))⟩,
        fun h e he => ((hu.2.1 e).1 he).elim (h.1 e) (h.2 e)⟩
    rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      legPoly, legPoly, legPoly, isDisjUnion_card_ends hu, pow_add]
    by_cases hD : ∀ e ∈ D.ends, e.isInner = false
    · by_cases hE : ∀ e ∈ E.ends, e.isInner = false
      · rw [if_pos hD, if_pos hE, if_pos (hF.2 ⟨hD, hE⟩)]
      · rw [if_neg hE, mul_zero, if_neg fun h => hE (hF.1 h).2]
    · rw [if_neg hD, zero_mul, if_neg fun h => hD (hF.1 h).1]
  | @empty D hD =>
    rw [FreeAlgebra.lift_ι_apply, map_one, legPoly, if_pos (by simp [hD]), hD, Finset.card_empty,
      pow_zero]
  | @relator r hr =>
    rw [map_zero, ← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
    have hfun : (⇑(FreeAlgebra.lift ℚ (legPoly (L := L))).toLinearMap ∘ FreeAlgebra.ι ℚ) =
        legPoly (L := L) := funext fun D => by
      simp only [Function.comp_apply, AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]
    rw [hfun]
    ext j
    have hj : ∀ s : JacobiDiagram Nil L →₀ ℚ,
        (Finsupp.linearCombination ℚ (legPoly (L := L)) s).coeff j = strutL Nil L j s := by
      intro s
      induction s using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, coeff_zero]
      | add a b ha hb => rw [map_add, map_add, coeff_add, ha, hb]
      | single D c =>
        rw [Finsupp.linearCombination_single, coeff_smul, coeff_legPoly, strutL,
          Finsupp.linearCombination_single]
    rw [hj, strutL_relator j hr, coeff_zero]

/-- The leg-counting character: the algebra map from `A_f(∅ ∪ L)` to the polynomials that sends
a union of struts to the power of the variable given by the number of its half-edges, and every
diagram with a trivalent vertex to `0`. -/
noncomputable def legChar (L : Type*) : JacobiAlgebra ℚ L →ₐ[ℚ] Polynomial ℚ :=
  RingQuot.liftAlgHom ℚ
    ⟨FreeAlgebra.lift ℚ (legPoly (L := L)), fun _ _ h => lift_legPoly_of_algRel h⟩

/-- The leg-counting character on a diagram is its leg-counting weight. -/
theorem legChar_amk {L : Type*} (D : JacobiDiagram Nil L) : legChar L (amk D) = legPoly D := by
  rw [legChar, amk, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

open Polynomial in
/-- The leg-counting character takes the ideal of the diagrams of degree at least `n` into the
multiples of `X ^ (2 * n)`: a union of struts of degree `n` has `2 * n` half-edges. -/
theorem degreeIdeal_le_comap_legChar (L : Type*) (n : ℕ) :
    JacobiAlgebra.degreeIdeal ℚ L n ≤
      (Ideal.span {(X : ℚ[X]) ^ (2 * n)}).comap (legChar L) := by
  classical
  rw [JacobiAlgebra.degreeIdeal, Ideal.span_le]
  rintro _ ⟨D, hD, rfl⟩
  change legChar L (amk D) ∈ Ideal.span {(X : ℚ[X]) ^ (2 * n)}
  rw [legChar_amk, Ideal.mem_span_singleton, legPoly]
  split_ifs with h
  · have h1 := isStruts_degree (m := D.ends.card) ⟨h, rfl⟩
    have h2 : n ≤ D.ends.card / 2 := h1 ▸ hD
    exact pow_dvd_pow X (by omega)
  · exact dvd_zero _

open Polynomial in
/-- The strut, of degree `1`, does not lie in the ideal of the diagrams of degree at least `2`. -/
theorem strut_notMem_degreeIdeal_two : amk strut ∉ JacobiAlgebra.degreeIdeal ℚ Unit 2 := by
  intro hmem
  have h1 := degreeIdeal_le_comap_legChar Unit 2 hmem
  rw [Ideal.mem_comap, legChar_amk, Ideal.mem_span_singleton, X_pow_dvd_iff] at h1
  have h2 := h1 2 (by norm_num)
  rw [coeff_legPoly, strutInd_of_isStruts ⟨by decide, by decide⟩] at h2
  exact one_ne_zero h2

/-- A nonempty diagram of `B` that is not zero in the algebra: the strut. -/
theorem amk_strut_ne_zero : amk strut ≠ 0 := fun h =>
  strut_notMem_degreeIdeal_two (h ▸ Ideal.zero_mem _)

/-- The strut is not zero in the completed algebra `B` either. -/
theorem open_strut_ne_zero :
    (JacobiAlgebra.toCompletion ℚ Unit (amk strut) : OpenJacobiAlgebra ℚ) ≠ 0 := fun h =>
  strut_notMem_degreeIdeal_two ((toCompletion_eq_zero_iff (amk strut)).1 h 2)

/-- An element of a completed algebra of diagrams without skeleton is the class of a diagram
with `m` half-edges. -/
def IsDiagramClass {L : Type*} (x : JacobiAlgebra.Completion ℚ L) (m : ℕ) : Prop :=
  ∃ D : JacobiDiagram Nil L, x = JacobiAlgebra.toCompletion ℚ L (amk D) ∧ D.ends.card = m

/-- Without labels a diagram without skeleton has trivalent vertices only, an even number of
them: the number of its half-edges is a multiple of six. -/
theorem six_dvd_of_isDiagramClass {L : Type*} [IsEmpty L] {x : JacobiAlgebra.Completion ℚ L}
    {m : ℕ} (h : IsDiagramClass x m) : 6 ∣ m := by
  obtain ⟨D, -, rfl⟩ := h
  have hin : D.ends.filter (·.isInner) = D.ends := Finset.filter_true_of_mem fun e _ => by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · rfl
    · exact isEmptyElim y
    · exact j.elim Fin.elim0 Fin.elim0
  have h3 := three_dvd_card_inner D
  rw [hin] at h3
  have h2 := (card_ends_even D).two_dvd
  omega

/-- Without labels no class comes from a diagram with two half-edges. -/
@[simp] theorem not_isDiagramClass_two {L : Type*} [IsEmpty L]
    (x : JacobiAlgebra.Completion ℚ L) : ¬ IsDiagramClass x 2 := fun h => by
  have := six_dvd_of_isDiagramClass h
  omega

/-- The strut whose two legs carry the label `y`. -/
def labelStrut {L : Type*} [DecidableEq L] (y : L) : JacobiDiagram Nil L where
  ends := {leg y 0, leg y 1}
  pair e := if e = leg y 0 then leg y 1 else if e = leg y 1 then leg y 0 else e
  pair_pair e := by
    by_cases h0 : e = leg y 0
    · simp [h0]
    · by_cases h1 : e = leg y 1
      · simp [h1]
      · simp [h0, h1]
  pair_eq_self e := by
    by_cases h0 : e = leg y 0
    · simp [h0]
    · by_cases h1 : e = leg y 1
      · simp [h1]
      · simp [h0, h1]
  inner_mem := by simp

/-- With a label at hand the class of a diagram may have a number of half-edges that is not a
multiple of six: the strut has two. -/
@[simp high] theorem not_forall_isDiagramClass_six_dvd (L : Type*) [Nonempty L] :
    ¬ ∀ (x : JacobiAlgebra.Completion ℚ L) (m : ℕ), IsDiagramClass x m → 6 ∣ m := by
  classical
  obtain ⟨y⟩ := ‹Nonempty L›
  intro h
  have h2 := h _ 2 ⟨labelStrut y, rfl, Finset.card_pair (by simp)⟩
  omega

/-- `B` has a class of a diagram with two half-edges that is not zero: the strut. -/
theorem open_exists_isDiagramClass_two_ne_zero :
    ∃ x : OpenJacobiAlgebra ℚ, IsDiagramClass x 2 ∧ x ≠ 0 :=
  ⟨_, ⟨strut, rfl, by decide⟩, open_strut_ne_zero⟩

/-- The diagrams of `A(∅)` have trivalent vertices only, an even number of them: the class of a
diagram with `m` half-edges exists only when `m` is a multiple of six. -/
theorem vacuum_six_dvd_of_isDiagramClass (x : VacuumJacobiAlgebra ℚ) (m : ℕ)
    (h : IsDiagramClass x m) : 6 ∣ m :=
  six_dvd_of_isDiagramClass h

/-- `B` is commutative. -/
theorem openJacobiAlgebra_mul_comm (a b : OpenJacobiAlgebra ℚ) : a * b = b * a := mul_comm a b

end Filtration

section StuNeighbours

open Classical in
/-- In an STU relation the diagrams `T` and `U` differ by the exchange of two feet of `T` that
are neighbours on their component of the skeleton: no foot of `T` lies between them. -/
theorem isSTU_exists_neighbours {X : TangleSkeleton} {Y : Type*} {S T U : JacobiDiagram X Y}
    (h : IsSTU S T U) :
    ∃ j t t', t < t' ∧ foot j t ∈ T.ends ∧ foot j t' ∈ T.ends ∧
      (∀ s, t < s → s < t' → foot j s ∉ T.ends) ∧
      IsRelabel (Equiv.swap (foot j t) (foot j t')) T U := by
  obtain ⟨v, j, t, t', htt, hp, hgap, hTU, hT⟩ := h
  have hfree : ∀ s, t < s → s ≤ t' → ∀ k, S.pair (HalfEdge.inner v k) ≠ foot j s := by
    intro s h1 h2 k heq
    refine hgap s h1 h2 (mem_ends_of_pair_ne ?_)
    rw [← heq, S.pair_pair, heq]
    simp
  refine ⟨j, t, t', htt, mem_ends_of_pair_ne ?_, mem_ends_of_pair_ne ?_, fun s h1 h2 => ?_, hTU⟩
  · rw [hT, if_pos rfl]
    split_ifs
    · simp only [ne_eq, HalfEdge.foot.injEq, true_and]; omega
    · intro heq
      have := congrArg S.pair (heq.trans hp.symm)
      rw [S.pair_pair, S.pair_pair] at this
      simp at this
  · have hne : (foot j t' : HalfEdge X Y) ≠ foot j t := by
      simp only [ne_eq, HalfEdge.foot.injEq, true_and]; omega
    rw [hT, if_neg hne, if_pos rfl]
    split_ifs
    · exact hne.symm
    · exact hfree t' htt le_rfl 1
  · have h1' : (foot j s : HalfEdge X Y) ≠ foot j t := by
      simp only [ne_eq, HalfEdge.foot.injEq, true_and]; omega
    have h2' : (foot j s : HalfEdge X Y) ≠ foot j t' := by
      simp only [ne_eq, HalfEdge.foot.injEq, true_and]; omega
    have hS : S.pair (foot j s) = foot j s := (S.pair_eq_self _).2 (hgap s h1 h2.le)
    refine (T.pair_eq_self _).1 ?_
    rw [hT, if_neg h1', if_neg h2', if_neg (by simp), if_neg (hfree s h1 h2.le 1).symm,
      if_neg (hfree s h1 h2.le 2).symm, hS]

/-- The pairing of the tripod on the line with feet at the consecutive points `0, 1, 2`: the
slot `k` at the foot `k`. -/
def tripodLowPair (e : HalfEdge Line Empty) : HalfEdge Line Empty :=
  if e = inner 0 0 then foot l 0 else if e = foot l 0 then inner 0 0 else
  if e = inner 0 1 then foot l 1 else if e = foot l 1 then inner 0 1 else
  if e = inner 0 2 then foot l 2 else if e = foot l 2 then inner 0 2 else e

/-- The tripod on the line whose three feet are the consecutive points `0, 1, 2`. -/
def tripodLow : JacobiDiagram Line Empty where
  ends := {inner 0 0, inner 0 1, inner 0 2, foot l 0, foot l 1, foot l 2}
  pair := tripodLowPair
  pair_pair := by he_cases <;> simp [tripodLowPair]
  pair_eq_self := by he_cases <;> simp [tripodLowPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

/-- The two ends that an STU relation puts on the skeleton are neighbours. The crossed chords
`{0, 2}, {1, 3}` arise from the tripod at `0, 1, 2` by moving the end of its half-edge `0` from
the point `0` to the points `0` and `3`, and the parallel chords are the crossed ones with these
two points exchanged; but the points `1` and `2` lie between `0` and `3`, and the three diagrams
do not form an STU relation. -/
theorem not_isSTU_tripodLow :
    ¬ IsSTU tripodLow (crossCD.toJacobiDiagram l) (seqCD.toJacobiDiagram l) := by
  rintro ⟨v, j, t, t', htt, hp, hgap, -, -⟩
  rcases v with _ | v
  · have h0 : tripodLow.pair (inner 0 0) = foot l 0 := by decide
    rw [h0] at hp
    obtain ⟨rfl, rfl⟩ := HalfEdge.foot.inj hp
    exact hgap 1 (by omega) (by omega) (by decide)
  · have h1 : tripodLow.pair (HalfEdge.inner (v + 1) 0) = HalfEdge.inner (v + 1) 0 := by
      simp [tripodLow, tripodLowPair]
    rw [h1] at hp
    exact absurd hp (by simp)

end StuNeighbours

section IsoComponents

/-- Isomorphic diagrams have their feet on the same components of the skeleton. -/
theorem exists_foot_mem_iff_of_isIso {X : TangleSkeleton} {Y : Type*} {D D' : JacobiDiagram X Y}
    (h : IsIso D D') (j : Fin X.circles ⊕ Fin X.arcs) :
    (∃ t, foot j t ∈ D'.ends) ↔ ∃ t, foot j t ∈ D.ends := by
  have key : ∀ {E E' : JacobiDiagram X Y}, IsIso E E' → (∃ t, foot j t ∈ E.ends) →
      ∃ t, foot j t ∈ E'.ends := by
    rintro E E' ⟨σ, hσ, -, -, φ, hφ, -, -⟩ ⟨t, ht⟩
    exact ⟨φ j t, by rw [← hφ]; exact (mem_ends_of_isRelabel hσ _).2 ht⟩
  exact ⟨key (isIso_equivalence.symm h), key h⟩

/-- An isomorphism keeps every foot on its component of the skeleton: the diagrams of a chord
diagram with at least one chord, put on two different components, are not isomorphic. -/
theorem not_isIso_toJacobiDiagram_of_ne {X : TangleSkeleton} (C : LinearChordDiagram)
    (hC : 0 < C.degree) {j j' : Fin X.circles ⊕ Fin X.arcs} (h : j ≠ j') :
    ¬ IsIso (C.toJacobiDiagram j : JacobiDiagram X Empty) (C.toJacobiDiagram j') := by
  intro hiso
  obtain ⟨t, ht⟩ := (exists_foot_mem_iff_of_isIso hiso j).2
    ⟨0, (foot_mem_ends_toJacobiDiagram C j j 0).2 ⟨rfl, by omega⟩⟩
  exact h ((foot_mem_ends_toJacobiDiagram C j' j t).1 ht).1

/-- Two directed lines. -/
abbrev TwoLines : TangleSkeleton := .twist 2

/-- The first of the two lines. -/
def l₀ : Fin TwoLines.circles ⊕ Fin TwoLines.arcs := .inr ⟨0, by decide⟩

/-- The second of the two lines. -/
def l₁ : Fin TwoLines.circles ⊕ Fin TwoLines.arcs := .inr ⟨1, by decide⟩

/-- On two lines, a chord on the first line is not isomorphic to a chord on the second. -/
theorem not_isIso_chord_twoLines :
    ¬ IsIso (chordCD.toJacobiDiagram l₀) (chordCD.toJacobiDiagram l₁) :=
  not_isIso_toJacobiDiagram_of_ne chordCD (by decide) (by decide)

/-- On two lines, the chord on the line `j` and the chord on the line `j'` are isomorphic exactly
when `j = j'`. -/
theorem isIso_chord_twoLines_iff {j j' : Fin TwoLines.circles ⊕ Fin TwoLines.arcs} :
    IsIso (chordCD.toJacobiDiagram j) (chordCD.toJacobiDiagram j') ↔ j = j' :=
  ⟨fun h => by_contra fun hne => not_isIso_toJacobiDiagram_of_ne chordCD (by decide) hne h,
    fun h => h ▸ isIso_equivalence.refl _⟩

end IsoComponents

section Primitive

open Classical in
/-- The coproduct is cocommutative: the exchange of the two tensor factors carries the term of a
union `S` of components to the term of the other components. -/
theorem comm_linearCoproduct {X : TangleSkeleton} {Y : Type*} (x : JacobiDiagram X Y →₀ ℚ) :
    TensorProduct.comm ℚ _ _ (linearCoproduct ℚ x) = linearCoproduct ℚ x := by
  have hr : ∀ (D : JacobiDiagram X Y) {S S' : Finset (HalfEdge X Y)}
      (h : D.IsUnionOfComponents S) (h' : D.IsUnionOfComponents S'), S = S' →
      D.restrict S h = D.restrict S' h' := by
    rintro D S S' h h' rfl
    rfl
  have hD : ∀ D : JacobiDiagram X Y,
      TensorProduct.comm ℚ _ _ (coproduct ℚ D) = coproduct ℚ D := by
    intro D
    rw [coproduct, map_sum]
    refine Finset.sum_nbij' (fun S => D.ends \ S) (fun S => D.ends \ S)
      (fun S _ => Finset.mem_powerset.2 Finset.sdiff_subset)
      (fun S _ => Finset.mem_powerset.2 Finset.sdiff_subset)
      (fun S hS => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS))
      (fun S hS => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)) fun S hS => ?_
    have hS' : D.ends \ (D.ends \ S) = S := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)
    by_cases h : D.IsUnionOfComponents S
    · rw [dif_pos h, dif_pos h.sdiff, TensorProduct.comm_tmul, hr D h.sdiff.sdiff h hS']
    · have h' : ¬ D.IsUnionOfComponents (D.ends \ S) := fun h' => h (hS' ▸ h'.sdiff)
      rw [dif_neg h, dif_neg h', map_zero]
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single D c =>
    rw [linearCoproduct, Finsupp.linearCombination_single, map_smul, hD]

open Classical in
/-- A diagram that is not empty and whose dashed graph is connected, so that its only unions of
components are the empty set and the set of all its half-edges, is primitive:
`Δ(D) = ∅ ⊗ D + D ⊗ ∅`. -/
theorem linearCoproduct_of_connected {X : TangleSkeleton} {Y : Type*} {D : JacobiDiagram X Y}
    (hne : D.ends ≠ ∅) (hc : ∀ S, D.IsUnionOfComponents S → S = ∅ ∨ S = D.ends) :
    linearCoproduct ℚ (Finsupp.single D 1) =
      .single (emptyD X Y) 1 ⊗ₜ .single D 1 + .single D 1 ⊗ₜ .single (emptyD X Y) 1 := by
  rw [linearCoproduct, Finsupp.linearCombination_single, one_smul, coproduct,
    Finset.sum_eq_add_of_mem ∅ D.ends (Finset.empty_mem_powerset _)
      (Finset.mem_powerset_self _) hne.symm ?_]
  · simp only [dif_pos (isUnionOfComponents_empty D), dif_pos (isUnionOfComponents_ends D)]
    simp [restrict_of_eq_empty, restrict_of_eq_ends]
  · intro c _ ⟨h1, h2⟩
    rw [dif_neg]
    intro hcl
    rcases hc c hcl with h | h
    exacts [h1 h, h2 h]

/-- The theta graph is connected: a union of components of its dashed graph that is not empty
holds all its six half-edges. -/
theorem theta_isUnionOfComponents (X : TangleSkeleton) (Y : Type*) [DecidableEq Y]
    {S : Finset (HalfEdge X Y)} (h : (theta X Y).IsUnionOfComponents S) :
    S = ∅ ∨ S = (theta X Y).ends := by
  by_cases hS : S = ∅
  · exact Or.inl hS
  right
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hS
  have h0 : ∀ k, (inner 0 k : HalfEdge X Y) ∈ S →
      ∀ v k', v < 2 → (inner v k' : HalfEdge X Y) ∈ S := by
    intro k hk v k' hv
    have a : (inner 0 k' : HalfEdge X Y) ∈ S := h.2.2 0 k k' hk
    interval_cases v
    · exact a
    · exact h.2.1 _ a
  have h1 : ∀ k, (inner 1 k : HalfEdge X Y) ∈ S → (inner 0 k : HalfEdge X Y) ∈ S :=
    fun k hk => h.2.1 _ hk
  have hall : ∀ v k', v < 2 → (inner v k' : HalfEdge X Y) ∈ S := by
    have hmem := h.1 he
    simp only [theta, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0 _ he
    · exact h0 _ he
    · exact h0 _ he
    · exact h0 _ (h1 _ he)
    · exact h0 _ (h1 _ he)
    · exact h0 _ (h1 _ he)
  refine Finset.Subset.antisymm h.1 fun x hx => ?_
  simp only [theta, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hall _ _ (by decide)

/-- The theta graph, a connected diagram with trivalent vertices, is primitive:
`Δ(θ) = ∅ ⊗ θ + θ ⊗ ∅`. -/
theorem linearCoproduct_theta : linearCoproduct ℚ (Finsupp.single (theta Nil Empty) 1) =
    .single (emptyD Nil Empty) 1 ⊗ₜ .single (theta Nil Empty) 1 +
      .single (theta Nil Empty) 1 ⊗ₜ .single (emptyD Nil Empty) 1 :=
  linearCoproduct_of_connected (Finset.nonempty_iff_ne_empty.1 ⟨inner 0 0, by simp [theta]⟩)
    fun _ => theta_isUnionOfComponents Nil Empty

end Primitive

section CompletionProjection

/-- The series of the unions of `n` struts, one in each degree: an infinite sum of
boundary-connected diagrams in the completion of the space of open diagrams. -/
noncomputable def strutSeries : JacobiSpace.Completion ℚ Nil Unit := fun n =>
  ⟨jmk (struts n), Submodule.subset_span ⟨struts n, struts_degree n, rfl⟩⟩

/-- The theta graph, a vacuum diagram of degree `1`, as an element of the completion. -/
noncomputable def thetaTerm : JacobiSpace.Completion ℚ Nil Unit :=
  Pi.single 1 ⟨jmk (theta Nil Unit), Submodule.subset_span ⟨theta Nil Unit, by decide, rfl⟩⟩

theorem struts_isBoundaryConnected (n : ℕ) : (struts n).IsBoundaryConnected := fun e he =>
  ⟨e, (struts_isStruts n).1 e he, .refl⟩

/-- Such an element exists: the completion has an element whose component of degree `1` is the
strut plus the theta graph. -/
theorem completion_exists_apply_eq_strut_add_theta :
    ∃ x : JacobiSpace.Completion ℚ Nil Unit,
      (x 1 : JacobiSpace ℚ Nil Unit) = jmk strut + jmk (theta Nil Unit) :=
  ⟨Pi.single 1 ⟨jmk strut + jmk (theta Nil Unit), Submodule.add_mem _
    (Submodule.subset_span ⟨strut, strut_degree, rfl⟩)
    (Submodule.subset_span ⟨theta Nil Unit, by decide, rfl⟩)⟩, by rw [Pi.single_eq_same]⟩

end CompletionProjection

section OpenSeries

/-- The `n`-th power of the strut lies in the ideal of the diagrams of degree at least `n`. -/
theorem strut_pow_mem_degreeIdeal (n : ℕ) :
    amk strut ^ n ∈ JacobiAlgebra.degreeIdeal ℚ Unit n := by
  have h := amk_pow_mem_degreeIdeal strut n
  rwa [show strut.degree = 1 by decide, mul_one] at h

/-- The partial sums of the powers of the strut, read modulo the ideals of the filtration, are
a compatible family. -/
theorem strutFamily_mem_completionSubalgebra :
    (fun n => Ideal.Quotient.mk (JacobiAlgebra.degreeIdeal ℚ Unit n)
      (∑ k ∈ Finset.range n, amk strut ^ k)) ∈
        JacobiAlgebra.completionSubalgebra ℚ Unit := fun m n hmn => by
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← Finset.sum_Ico_eq_sub _ hmn]
  exact Submodule.sum_mem _ fun k hk => JacobiAlgebra.degreeIdeal_le_of_le ℚ Unit
    (Finset.mem_Ico.1 hk).1 (strut_pow_mem_degreeIdeal k)

/-- The sum of all the powers of the strut, an element of the completed algebra `B` of open
diagrams. -/
noncomputable def strutPowerSeries : OpenJacobiAlgebra ℚ :=
  ⟨_, strutFamily_mem_completionSubalgebra⟩

/-- In `B` the element `1 - strut` has an inverse: the series of the powers of the strut. -/
theorem open_one_sub_strut_mul_strutPowerSeries :
    ((1 - JacobiAlgebra.toCompletion ℚ Unit (amk strut)) * strutPowerSeries :
      OpenJacobiAlgebra ℚ) = 1 := by
  refine Subtype.ext (funext fun n => ?_)
  change (1 - Ideal.Quotient.mk _ (amk strut)) *
    Ideal.Quotient.mk _ (∑ k ∈ Finset.range n, amk strut ^ k) = 1
  rw [← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_mul, mul_neg_geom_sum, map_sub,
    Ideal.Quotient.eq_zero_iff_mem.2 (strut_pow_mem_degreeIdeal n), sub_zero]

open Polynomial in
/-- `B` holds infinite sums: the series of the powers of the strut is not the image of an
element of the algebra of open diagrams before completion. -/
theorem open_toCompletion_ne_strutPowerSeries (a : JacobiAlgebra ℚ Unit) :
    (JacobiAlgebra.toCompletion ℚ Unit a : OpenJacobiAlgebra ℚ) ≠ strutPowerSeries := by
  intro ha
  have hstrut : ∀ k, legChar Unit (amk strut ^ k) = X ^ (2 * k) := by
    intro k
    rw [map_pow, legChar_amk, legPoly, if_pos (by decide), show strut.ends.card = 2 by decide,
      ← pow_mul]
  have hcoeff : ∀ j, (legChar Unit a).coeff (2 * j) = 1 := by
    intro j
    have h1 : Ideal.Quotient.mk (JacobiAlgebra.degreeIdeal ℚ Unit (j + 1)) a =
        Ideal.Quotient.mk (JacobiAlgebra.degreeIdeal ℚ Unit (j + 1))
          (∑ k ∈ Finset.range (j + 1), amk strut ^ k) :=
      congrArg (fun x : OpenJacobiAlgebra ℚ => x.1 (j + 1)) ha
    have h2 := degreeIdeal_le_comap_legChar Unit _ (Ideal.Quotient.eq.1 h1)
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_pow_dvd_iff] at h2
    have h3 := h2 (2 * j) (by omega)
    rw [map_sub, coeff_sub, sub_eq_zero, map_sum, finsetSum_coeff] at h3
    rw [h3, Finset.sum_eq_single j]
    · rw [hstrut, coeff_X_pow, if_pos rfl]
    · intro k _ hkj
      rw [hstrut, coeff_X_pow, if_neg (by omega)]
    · intro hj
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_self j)) hj
  have := hcoeff ((legChar Unit a).natDegree + 1)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)] at this
  exact zero_ne_one this

end OpenSeries

section OpenLabel

/-- The strut whose two legs carry the labels `y` and `y'`. -/
def mixedStrut {L : Type*} [DecidableEq L] (y y' : L) : JacobiDiagram Nil L where
  ends := {leg y 0, leg y' 1}
  pair e := if e = leg y 0 then leg y' 1 else if e = leg y' 1 then leg y 0 else e
  pair_pair e := by
    by_cases h0 : e = leg y 0
    · simp [h0]
    · by_cases h1 : e = leg y' 1
      · simp [h1]
      · simp [h0, h1]
  pair_eq_self e := by
    by_cases h0 : e = leg y 0
    · simp [h0]
    · by_cases h1 : e = leg y' 1
      · simp [h1]
      · simp [h0, h1]
  inner_mem := by simp

/-- An element of a completed algebra of diagrams without skeleton is the class of a diagram
two of whose legs carry different labels. -/
def IsTwoLabelClass {L : Type*} (x : JacobiAlgebra.Completion ℚ L) : Prop :=
  ∃ (D : JacobiDiagram Nil L) (y y' : L) (i j : ℕ), y ≠ y' ∧ leg y i ∈ D.ends ∧
    leg y' j ∈ D.ends ∧ x = JacobiAlgebra.toCompletion ℚ L (amk D)

/-- With two labels at hand some class comes from a diagram whose legs carry different labels:
the strut that joins a leg with the first label to a leg with the second. -/
theorem exists_isTwoLabelClass (L : Type*) [Nontrivial L] :
    ∃ x : JacobiAlgebra.Completion ℚ L, IsTwoLabelClass x := by
  classical
  obtain ⟨y, y', h⟩ := exists_pair_ne L
  exact ⟨_, mixedStrut y y', y, y', 0, 1, h, by simp [mixedStrut], by simp [mixedStrut], rfl⟩

/-- With two labels at hand it is false that no class comes from a diagram two of whose legs
carry different labels: `exists_isTwoLabelClass` in the form that is set against
`open_not_isTwoLabelClass`. -/
@[simp high] theorem not_forall_not_isTwoLabelClass (L : Type*) [Nontrivial L] :
    ¬ ∀ x : JacobiAlgebra.Completion ℚ L, ¬ IsTwoLabelClass x := fun h =>
  (exists_isTwoLabelClass L).elim h

/-- The legs of the diagrams of `B` all carry one label: no class of `B` comes from a diagram
two of whose legs carry different labels. -/
theorem open_not_isTwoLabelClass (x : OpenJacobiAlgebra ℚ) : ¬ IsTwoLabelClass x :=
  fun ⟨_, y, y', _, _, h, _⟩ => h (Subsingleton.elim y y')

/-- The space and the algebra of the diagrams without skeleton go together: the classes of the
diagrams in the algebra `A_f(∅ ∪ L)` satisfy the relations of the space `A_f(∅ ∪ L)`, so that a
linear map from the space onto the algebra sends the class of each diagram to its class. -/
theorem exists_space_to_algebra (L : Type*) :
    ∃ f : JacobiSpace ℚ Nil L →ₗ[ℚ] JacobiAlgebra ℚ L,
      (∀ D : JacobiDiagram Nil L, f (jmk D) = amk D) ∧ Function.Surjective f := by
  have hker : Submodule.span ℚ {r | Relator ℚ true r} ≤
      LinearMap.ker (Finsupp.linearCombination ℚ (amk (L := L))) := by
    rw [Submodule.span_le]
    intro r hr
    have h1 := RingQuot.mkAlgHom_rel ℚ (AlgRel.relator (R := ℚ) (L := L) hr)
    rw [map_zero, ← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination] at h1
    exact h1
  have hmk : ∀ D : JacobiDiagram Nil L, Submodule.liftQ _ _ hker (jmk D) = amk D := fun D => by
    rw [jmk, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]
  refine ⟨Submodule.liftQ _ _ hker, hmk, fun x => ?_⟩
  have hx : x ∈ LinearMap.range (Submodule.liftQ _ _ hker) :=
    Submodule.span_le.2 (by rintro _ ⟨D, rfl⟩; exact ⟨jmk D, hmk D⟩)
      (algebra_mem_span_diagrams ℚ L x)
  exact hx

end OpenLabel

end JacobiDiagram.Sanity
