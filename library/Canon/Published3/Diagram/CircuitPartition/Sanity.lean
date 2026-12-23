/-
Tests for circuit partitions and their admissibility.
-/
import Canon.LinkPoly.HomflyPolynomial.Sanity
import Canon.Published3.Diagram.Ascending
import Canon.Published3.Diagram.CircuitPartition
import Mathlib.Tactic

/-!
# Tests for `Published3.circuitPartition` and `Published3.IsAdmissiblePartition`

* The empty set gives the diagram itself, which is always admissible, and the set of all crossings
  gives the Seifert circles.  The directions of the strands are kept.
* Every crossing is met on the walk from the starting points, so that admissibility restricts every
  smoothed crossing.
* The mirrored form of Jaeger's sum over the admissible partitions of a closed braid, with the
  starting points at the top, is the HOMFLY-PT polynomial: for the two trefoils and the Hopf link
  with both linkings.
* For the figure-eight knot, started at the arcs one after the other, the admissible partitions have
  the data of the leaves of Kauffman's skein-template algorithm for the mirror image.
-/

namespace Published3

namespace CircuitPartitionTest

open Diagram LinkPoly LinkPoly.HomflyExample LaurentPolynomial Equiv

variable {D : PD} {o : D.Orientation} {l : List D.Dart} {S : Finset D.Crossing}

/-! ### The partition of a set of crossings -/

/-- With no crossing smoothed the partition is the diagram. -/
theorem circuitPartition_empty (o : D.Orientation) : circuitPartition D o ∅ = fun _ => none :=
  funext fun _ => if_neg (Finset.notMem_empty _)

/-- With all crossings smoothed the components are the Seifert circles. -/
theorem circuitPartition_univ (o : D.Orientation) :
    circuitPartition D o Finset.univ = fun c => some (D.orientedState o c) :=
  funext fun _ => if_pos (Finset.mem_univ _)

/-- The directions of the strands fit together in every partition. -/
theorem out_connect (o : D.Orientation) (S : Finset D.Crossing) (d : D.Dart) :
    o.out ((circuitPartition D o S).connect d) = !o.out d := by
  obtain ⟨c, i⟩ := d
  by_cases h : c ∈ S
  · have key : ∀ (f g : ZMod 4 → Bool) (s : Bool), (∀ j, f (j + 2) = !f j) →
        (∀ j, g (j + 1) = !g j) → s = ((f 0 == f 1) == g 1) →
          ∀ i, f (if g i = s then i + 1 else i - 1) = !f i := by decide
    have h1 : (circuitPartition D o S).connect (c, i) =
        (c, if D.isOver (c, i) = D.orientedState o c then i + 1 else i - 1) := by
      rw [PartialState.connect, show circuitPartition D o S (c, i).1 = some (D.orientedState o c)
        from if_pos h, Option.elim_some, PD.smooth]
      split_ifs <;> rfl
    rw [h1]
    exact key (fun j => o.out (c, j)) (fun j => D.isOver (c, j)) _ (fun j => o.out_opp (c, j))
      (D.isOver_rot c) (D.orientedState_apply o c) i
  · rw [PartialState.connect, show circuitPartition D o S (c, i).1 = none from if_neg h,
      Option.elim_none]
    exact o.out_opp _

/-- The partition with the directions of the diagram. -/
def orientation (o : D.Orientation) (S : Finset D.Crossing) :
    (circuitPartition D o S).Orientation :=
  ⟨o.out, o.out_edge, out_connect o S, o.loopDir⟩

/-! ### The walk from the starting points -/

/-- A passage on the component of a starting point is reached from it in fewer steps than there are
darts. -/
theorem exists_iterate {d a : D.Dart} (hd : o.out d = true) (ha : o.out a = false)
    (h : (circuitPartition D o S).componentOf a = (circuitPartition D o S).componentOf d) :
    ∃ m < Fintype.card D.Dart,
      a = (fun a => D.edge ((circuitPartition D o S).connect a))^[m] (D.edge d) := by
  set s := circuitPartition D o S
  let τ : Perm D.Dart := Function.Involutive.toPerm s.connect s.connect_connect
  have hrel : InvolutionPair.CircleRel D.edgePerm τ a d :=
    (InvolutionPair.circleRel_iff_eqvGen D.edge_edge s.connect_connect a d).2
      (Quotient.exact (Sum.inl_injective h))
  have hcyc : (D.edgePerm * τ).SameCycle (D.edge d) a := by
    rcases hrel with h1 | h1
    · have h2 := InvolutionPair.colour_eq_of_sameCycle (χ := o.out) o.out_edge (out_connect o S) h1
      rw [ha, hd] at h2
      cases h2
    · have h2 : (τ * D.edgePerm)⁻¹ = D.edgePerm * τ := by
        rw [mul_inv_rev, InvolutionPair.inv_eq_self D.edge_edge,
          InvolutionPair.inv_eq_self s.connect_connect]
      rw [← h2, Perm.sameCycle_inv]
      exact h1.symm
  have hs : ∀ m : ℕ, ((D.edgePerm * τ) ^ m) (D.edge d) =
      (fun a => D.edge (s.connect a))^[m] (D.edge d) := by
    intro m
    rw [← Perm.iterate_eq_pow]
    rfl
  by_cases hx : D.edge d ∈ (D.edgePerm * τ).support
  · obtain ⟨m, hm, rfl⟩ := hcyc.exists_pow_eq_of_mem_support hx
    exact ⟨m, hm.trans_le (Finset.card_le_univ _), hs m⟩
  · exact ⟨0, Fintype.card_pos_iff.2 ⟨a⟩, (hcyc.eq_of_left (Perm.notMem_support.1 hx)).symm⟩

/-- When every component of the partition contains a starting point, every crossing is met on the
walk. -/
theorem exists_firstPassage (hl : ∀ d ∈ l, o.out d = true)
    (hm : ∀ d, (circuitPartition D o S).componentOf d ∈ l.map (circuitPartition D o S).componentOf)
    (c : D.Crossing) : ∃ a ∈ (circuitPartition D o S).firstPassage l c, a.1 = c := by
  obtain ⟨a, hac, ha⟩ : ∃ a : D.Dart, a.1 = c ∧ o.out a = false := by
    cases hc : o.out (c, 0) with
    | false => exact ⟨(c, 0), rfl, hc⟩
    | true => exact ⟨D.opp (c, 0), rfl, by rw [o.out_opp, hc]; rfl⟩
  have hs : ((circuitPartition D o S).firstPassage l c).isSome := by
    rw [PartialState.firstPassage, List.find?_isSome]
    obtain ⟨d, hd, hda⟩ := List.mem_map.1 (hm a)
    refine ⟨a, ?_, by simpa using hac⟩
    rw [PartialState.passages, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨d, hd, List.mem_iterate.2 (exists_iterate (hl d hd) ha hda.symm)⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨b, hb, by simpa using List.find?_some hb⟩

/-- With no crossing smoothed the first passages are those on the walk through the diagram. -/
theorem firstPassage_empty (o : D.Orientation) (l : List D.Dart) (c : D.Crossing) :
    (circuitPartition D o ∅).firstPassage l c = firstPassage D l c := by
  rw [circuitPartition_empty]
  rfl

/-- The diagram itself is an admissible partition. -/
theorem isAdmissiblePartition_empty (hl : ∀ d ∈ l, o.out d = true)
    (hm : ∀ d, D.componentOf d ∈ l.map D.componentOf) : IsAdmissiblePartition D o l ∅ := by
  refine ⟨hl, fun d => ?_, fun c hc => absurd hc (Finset.notMem_empty c)⟩
  rw [circuitPartition_empty]
  exact hm d

/-- When every arc carries a starting point, only the first passages matter. -/
theorem isAdmissiblePartition_iff (hl : ∀ d, d ∈ l ↔ o.out d = true) :
    IsAdmissiblePartition D o l S ↔
      ∀ c ∈ S, ∀ a ∈ (circuitPartition D o S).firstPassage l c, D.isOver a = true := by
  refine ⟨fun h => h.2.2, fun h => ⟨fun d hd => (hl d).1 hd, fun d => ?_, h⟩⟩
  cases hd : o.out d with
  | true => exact List.mem_map_of_mem ((hl d).2 hd)
  | false =>
    have h1 : (circuitPartition D o S).componentOf (D.edge d) =
        (circuitPartition D o S).componentOf d :=
      congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        (Or.inl rfl))))
    exact h1 ▸ List.mem_map_of_mem ((hl _).2 (by rw [o.out_edge, hd]; rfl))

/-! ### The HOMFLY-PT polynomial -/

/-- The data of the term of a set `S` of crossings of a closed braid on `n` strands: the number of
crossings in `S`, the number of the negative ones, the exponent `n - 1 - w`, where `w` is the writhe
of the diagram, and the number of components of the partition. -/
def termData (n : ℤ) (D : PD) (o : D.Orientation) (S : Finset D.Crossing) : ℕ × ℕ × ℤ × ℕ :=
  (S.card, (S.filter fun c => D.sign o c = -1).card, n - 1 - D.writhe o,
    Fintype.card (circuitPartition D o S).Component)

/-- The mirrored form of Jaeger's sum over the admissible partitions of a closed braid on `n`
strands, for the starting points `l`. -/
noncomputable def jaegerSum (n : ℤ) (D : PD) (o : D.Orientation) (l : List D.Dart) :
    LaurentPolynomial (LaurentPolynomial ℤ) :=
  ∑ S with IsAdmissiblePartition D o l S, (-1) ^ (termData n D o S).2.1 *
    T ((termData n D o S).1 : ℤ) * C (T (termData n D o S).2.2.1 : LaurentPolynomial ℤ) *
      (C (T 0 - T (-2) : LaurentPolynomial ℤ) * T (-1)) ^ ((termData n D o S).2.2.2 - 1)

/-- The set of the crossings with the numbers in a list. -/
def crossings (D : PD) (m : List ℕ) : Finset D.Crossing :=
  Finset.univ.filter fun c => c.1 ∈ m

/-- The sum, from a list of the admissible partitions and their data. -/
theorem jaegerSum_eq {n : ℤ} {m : List (ℕ × ℕ × ℤ × ℕ)} (L : List (List ℕ))
    (hL : (L.map (crossings D)).Nodup)
    (h : ∀ S, IsAdmissiblePartition D o l S ↔ S ∈ L.map (crossings D))
    (hm : (L.map (crossings D)).map (termData n D o) = m) :
    jaegerSum n D o l = (m.map fun x => (-1) ^ x.2.1 * T (x.1 : ℤ) *
      C (T x.2.2.1 : LaurentPolynomial ℤ) *
        (C (T 0 - T (-2) : LaurentPolynomial ℤ) * T (-1)) ^ (x.2.2.2 - 1)).sum := by
  classical
  rw [jaegerSum, show (Finset.univ.filter fun S => IsAdmissiblePartition D o l S) =
    (L.map (crossings D)).toFinset from
    Finset.ext fun S => by rw [Finset.mem_filter, List.mem_toFinset, h S]; simp,
    List.sum_toFinset _ hL, ← hm]
  simp only [List.map_map]
  rfl

/-- The admissible partitions of the closed braid on two strands with three positive crossings. -/
theorem isAdmissiblePartition_trefoilRight (S : Finset trefoilRight.Crossing) :
    IsAdmissiblePartition trefoilRight trefoilRightO
      [((0 : Fin 3), (2 : ZMod 4)), ((0 : Fin 3), (3 : ZMod 4))] S ↔
        S ∈ [∅, {(1 : Fin 3)}, {(0 : Fin 3), (1 : Fin 3)}] := by
  revert S
  decide +kernel

/-- The admissible partitions of the closed braid on two strands with three negative crossings. -/
theorem isAdmissiblePartition_trefoilLeft (S : Finset trefoilLeft.Crossing) :
    IsAdmissiblePartition trefoilLeft trefoilLeftO
      [((0 : Fin 3), (2 : ZMod 4)), ((0 : Fin 3), (3 : ZMod 4))] S ↔
        S ∈ [∅, {(0 : Fin 3)}, {(2 : Fin 3)}, {(1 : Fin 3), (2 : Fin 3)}, Finset.univ] := by
  revert S
  decide +kernel

/-- The diagram of the right-handed trefoil as a closed braid on two strands, started at the top:
three partitions are admissible, and the sum is the HOMFLY-PT polynomial. -/
theorem jaegerSum_trefoilRight :
    jaegerSum 2 trefoilRight trefoilRightO
      [((0 : Fin 3), (2 : ZMod 4)), ((0 : Fin 3), (3 : ZMod 4))] =
        homflyPT trefoilRight trefoilRightO := by
  rw [jaegerSum_eq (m := [(0, 0, -2, 1), (1, 0, -2, 2), (2, 0, -2, 1)]) [[], [1], [0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel),
    HomflyPolynomialSanity.homflyPT_trefoilRight]
  exact LaurentList.sum_terms_eq (m := [(-2, 0, 2), (-4, 0, -1), (-2, 2, 1)]) (-1) 0 (-2) (-1)
    (fun c => c - 1) (by simp) (by decide) (by simp [LaurentList.interp, LaurentList.mono_eq]; ring)

open HomflyPolynomialSanity in
/-- The HOMFLY-PT polynomial of the left-handed trefoil: `(2 * a² - a⁴) + a² * z²`. -/
theorem homflyPT_trefoilLeft :
    homflyPT trefoilLeft trefoilLeftO = 2 * C (T 2) - C (T 4) + C (T 2) * T 2 := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_trefoilLeft]
  exact LaurentList.sum_terms_eq (m := [(2, 0, 2), (4, 0, -1), (2, 2, 1)]) (-1) 1 (-1) (-1)
    (fun c => c - 1) (by simp) (by decide) (by simp [LaurentList.interp, LaurentList.mono_eq]; ring)

/-- The left-handed trefoil, with five admissible partitions. -/
theorem jaegerSum_trefoilLeft :
    jaegerSum 2 trefoilLeft trefoilLeftO
      [((0 : Fin 3), (2 : ZMod 4)), ((0 : Fin 3), (3 : ZMod 4))] =
        homflyPT trefoilLeft trefoilLeftO := by
  rw [jaegerSum_eq (m := [(0, 0, 4, 1), (1, 1, 4, 2), (1, 1, 4, 2), (2, 2, 4, 1), (3, 3, 4, 2)])
    [[], [0], [2], [1, 2], [0, 1, 2]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel),
    homflyPT_trefoilLeft]
  exact LaurentList.sum_terms_eq (m := [(2, 0, 2), (4, 0, -1), (2, 2, 1)]) (-1) 0 (-2) (-1)
    (fun c => c - 1) (by simp) (by decide) (by simp [LaurentList.interp, LaurentList.mono_eq]; ring)

/-- The Hopf link with two positive crossings. -/
theorem jaegerSum_hopf_pos :
    jaegerSum 2 hopf hopfPosO [((0 : Fin 2), (3 : ZMod 4)), ((0 : Fin 2), (0 : ZMod 4))] =
      homflyPT hopf hopfPosO := by
  rw [jaegerSum_eq (m := [(0, 0, -1, 2), (1, 0, -1, 1)]) [[], [0]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel),
    HomflyPolynomialSanity.homflyPT_hopf_pos]
  exact LaurentList.sum_terms_eq (m := [(-1, -1, 1), (-3, -1, -1), (-1, 1, 1)]) (-1) 0 (-2) (-1)
    (fun c => c - 1) (by simp) (by decide) (by simp [LaurentList.interp, LaurentList.mono_eq]; ring)

/-- The Hopf link with two negative crossings. -/
theorem jaegerSum_hopf_neg :
    jaegerSum 2 hopf hopfNegO [((0 : Fin 2), (0 : ZMod 4)), ((0 : Fin 2), (1 : ZMod 4))] =
      homflyPT hopf hopfNegO := by
  rw [jaegerSum_eq (m := [(0, 0, 3, 2), (1, 1, 3, 1), (2, 2, 3, 2)]) [[], [1], [0, 1]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel),
    HomflyPolynomialSanity.homflyPT_hopf_neg]
  exact LaurentList.sum_terms_eq (m := [(3, -1, 1), (1, -1, -1), (1, 1, -1)]) (-1) 0 (-2) (-1)
    (fun c => c - 1) (by simp) (by decide) (by simp [LaurentList.interp, LaurentList.mono_eq]; ring)

/-! ### The skein-template algorithm -/

/-- The mirror image with the same directions. -/
def mirrorOrientation (o : D.Orientation) : D.mirror.Orientation :=
  ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- The numbers of crossings in `S`, of the positive ones, and of components of the partition. -/
def leafData (D : PD) (o : D.Orientation) (S : Finset D.Crossing) : ℕ × ℕ × ℕ :=
  (S.card, (S.filter fun c => D.sign o c = 1).card,
    Fintype.card (circuitPartition D o S).Component)

/-- The darts at which the arcs of the figure-eight knot start, in lexicographic order. -/
def figureEightStarts : List figureEight.Dart :=
  figureEight.dartList.filter figureEightO.out

/-- The eight admissible partitions of the figure-eight knot, started at its arcs one after the
other, correspond to the leaves of Kauffman's algorithm for the mirror image, which smooths
crossings that it meets first from below. -/
theorem leafData_figureEight :
    let L := [[], [0], [2], [2, 3], [1, 2], [0, 1, 2], [1, 2, 3], [0, 1, 2, 3]].map
      (crossings figureEight)
    (∀ S, IsAdmissiblePartition figureEight figureEightO figureEightStarts S ↔ S ∈ L) ∧
      L.map (leafData figureEight figureEightO) =
        (skeinTemplateLeaves figureEight.mirror (mirrorOrientation figureEightO) []).map
          fun x => (x.1, x.2.1, x.2.2.2) := by
  have hl : ∀ d, d ∈ figureEightStarts ↔ figureEightO.out d = true := by decide +kernel
  simp only [isAdmissiblePartition_iff hl]
  decide +kernel

end CircuitPartitionTest

end Published3
