import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing.FramingFreeEmbedding.ChordWeight

noncomputable section

open JacobiDiagram (HalfEdge)
open scoped TensorProduct

namespace JacobiDiagram.ChordWeightSanity

variable (R : Type*) [CommRing R]

/-- The chord joining the foot `s` of the component `i` to the foot `t` of `j`. -/
def chordJoin {X : TangleSkeleton} (i j : Fin X.circles ⊕ Fin X.arcs) (s t : ℕ)
    (h : (HalfEdge.foot i s : HalfEdge X Empty) ≠ .foot j t) : JacobiDiagram X Empty where
  ends := {.foot i s, .foot j t}
  pair e := if e = .foot i s then .foot j t else if e = .foot j t then .foot i s else e
  pair_pair e := by
    have hba := h.symm
    by_cases h1 : e = .foot i s <;> by_cases h2 : e = .foot j t <;> simp_all
  pair_eq_self e := by
    have hba := h.symm
    by_cases h1 : e = .foot i s <;> by_cases h2 : e = .foot j t <;> simp_all
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self] at h

/-- The empty diagram. -/
def emptyDiagram {X : TangleSkeleton} : JacobiDiagram X Empty where
  ends := ∅
  pair e := e
  pair_pair _ := rfl
  pair_eq_self e := iff_of_true rfl (Finset.notMem_empty e)
  inner_mem _ _ _ h := absurd h (Finset.notMem_empty _)

/-- The interval of the one-interval skeleton `↑`. -/
def a0 : Fin (TangleSkeleton.linesCircles 1 0).circles ⊕
    Fin (TangleSkeleton.linesCircles 1 0).arcs :=
  .inr ⟨0, Nat.one_pos⟩

/-- The first interval of the two-interval skeleton `↑↑`. -/
def b0 : Fin (TangleSkeleton.linesCircles 2 0).circles ⊕
    Fin (TangleSkeleton.linesCircles 2 0).arcs :=
  .inr ⟨0, by decide⟩

/-- The second interval of the two-interval skeleton `↑↑`. -/
def b1 : Fin (TangleSkeleton.linesCircles 2 0).circles ⊕
    Fin (TangleSkeleton.linesCircles 2 0).arcs :=
  .inr ⟨1, by decide⟩

/-- The isolated chord `θ` on `↑`, feet `0` and `1`. -/
def theta : JacobiDiagram (.linesCircles 1 0) Empty :=
  chordJoin a0 a0 0 1 (by simp)

/-- The isolated chord `θ₂` on the second interval of `↑↑`. -/
def thetaTwo : JacobiDiagram (.linesCircles 2 0) Empty :=
  chordJoin b1 b1 0 1 (by simp)

/-- The chord joining the two intervals of `↑↑` (the horizontal chord `t₁₂`). -/
def crossChord : JacobiDiagram (.linesCircles 2 0) Empty :=
  chordJoin b0 b1 0 0 (by simp [b0, b1])

/-- A chord with both feet on one component is a diagram of such chords. -/
theorem chordJoin_isSelfChordDiagram {X : TangleSkeleton} (i : Fin X.circles ⊕ Fin X.arcs)
    (s t : ℕ) (h : (HalfEdge.foot i s : HalfEdge X Empty) ≠ .foot i t) :
    (chordJoin i i s t h).IsSelfChordDiagram := by
  intro e he
  simp only [chordJoin, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨i, s, t, rfl, if_pos rfl⟩
  · exact ⟨i, t, s, rfl, (if_neg h.symm).trans (if_pos rfl)⟩

/-- The feet of a chord on its own component. -/
theorem chordJoin_feetOn {X : TangleSkeleton} (i : Fin X.circles ⊕ Fin X.arcs) (s t : ℕ)
    (h : (HalfEdge.foot i s : HalfEdge X Empty) ≠ .foot i t) :
    (chordJoin i i s t h).feetOn i = 2 := by
  classical
  have hst : s ≠ t := fun e => h (by rw [e])
  simp only [feetOn, chordJoin]
  rw [Finset.filter_true_of_mem fun e he => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact ⟨_, rfl⟩]
  rw [Finset.card_pair h]

/-- The feet of a chord on another component. -/
theorem chordJoin_feetOn_ne {X : TangleSkeleton} (i j : Fin X.circles ⊕ Fin X.arcs) (s t : ℕ)
    (h : (HalfEdge.foot i s : HalfEdge X Empty) ≠ .foot i t) (hij : i ≠ j) :
    (chordJoin i i s t h).feetOn j = 0 := by
  classical
  simp only [feetOn, chordJoin, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_insert, Finset.mem_singleton]
  rintro e (rfl | rfl) ⟨u, hu⟩ <;> exact hij (HalfEdge.foot.inj hu).1

/-- The chord weight of the isolated chord `θ` on one interval is `−θ`: the source's
`(−θ)^{deg D₁}` at a chord diagram of degree one, read on `A(↑)` through the descent.
See more: Bar-Natan, On the Vassiliev knot invariants, Exercise 3.16, pdf p. 20.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem selfChordWeight_theta :
    JacobiSpace.selfChordWeight R _ Empty (Submodule.Quotient.mk (.single theta 1)) =
      -MvPolynomial.X a0 := by
  rw [JacobiSpace.selfChordWeight_mk, JacobiDiagram.selfChordWeight,
    if_pos (show theta.IsSelfChordDiagram from chordJoin_isSelfChordDiagram _ _ _ _),
    Finset.prod_eq_single a0 (fun j _ hj => by
      rw [theta, chordJoin_feetOn_ne _ _ _ _ _ (Ne.symm hj), Nat.zero_div, pow_zero])
      (by simp), theta, chordJoin_feetOn]
  norm_num

/-- The chord weight of the isolated chord on the second of two intervals is `−θ₂`: the weight
remembers the component (a reading with one `θ` for all intervals would give `−θ₁` here too).
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem selfChordWeight_thetaTwo :
    JacobiSpace.selfChordWeight R _ Empty (Submodule.Quotient.mk (.single thetaTwo 1)) =
      -MvPolynomial.X b1 := by
  rw [JacobiSpace.selfChordWeight_mk, JacobiDiagram.selfChordWeight,
    if_pos (show thetaTwo.IsSelfChordDiagram from chordJoin_isSelfChordDiagram _ _ _ _),
    Finset.prod_eq_single b1 (fun j _ hj => by
      rw [thetaTwo, chordJoin_feetOn_ne _ _ _ _ _ (Ne.symm hj), Nat.zero_div, pow_zero])
      (by simp), thetaTwo, chordJoin_feetOn]
  norm_num

/-- `−θ₂ ≠ −θ₁`: the two weights above are different elements of `R[θ₁, θ₂]`.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem selfChordWeight_thetaTwo_ne [Nontrivial R] :
    JacobiSpace.selfChordWeight R _ Empty (Submodule.Quotient.mk (.single thetaTwo 1)) ≠
      -MvPolynomial.X b0 := by
  rw [selfChordWeight_thetaTwo, Ne, neg_inj]
  exact fun h => absurd (MvPolynomial.X_injective h) (by simp [b0, b1])

/-- The chord weight of the chord joining two intervals is `0`: it is a chord diagram of degree
one, but not an isolated chord of either interval (a reading by chord diagrams alone, as on one
strand, would give `−θ` here).
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem selfChordWeight_crossChord :
    JacobiSpace.selfChordWeight R _ Empty (Submodule.Quotient.mk (.single crossChord 1)) = 0 := by
  rw [JacobiSpace.selfChordWeight_mk, JacobiDiagram.selfChordWeight, if_neg]
  intro h
  obtain ⟨j, t, t', he, hp⟩ := h (.foot b0 0) (by simp [crossChord, chordJoin])
  obtain ⟨rfl, rfl⟩ := HalfEdge.foot.inj he
  simp only [crossChord, chordJoin] at hp
  exact absurd (HalfEdge.foot.inj hp).1 (by simp [b0, b1])

/-- The class of the isolated chord in `A(↑)` is not zero over any nontrivial ring, read off the
chord weight.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem theta_class_ne_zero [Nontrivial R] :
    (Submodule.Quotient.mk (.single theta 1) : JacobiSpace R (.linesCircles 1 0) Empty) ≠ 0 :=
  fun h => by
    have := congrArg (JacobiSpace.selfChordWeight R _ Empty) h
    rw [selfChordWeight_theta, map_zero, neg_eq_zero] at this
    exact MvPolynomial.X_ne_zero a0 this

/-- A restriction to all the half-edges is the diagram itself. -/
theorem restrict_of_eq_ends {X : TangleSkeleton} (D : JacobiDiagram X Empty)
    (S : Finset (HalfEdge X Empty)) (h : D.IsUnionOfComponents S) (hS : S = D.ends) :
    D.restrict S h = D := by
  subst hS
  ext e
  · rfl
  · simp only [restrict]
    split_ifs with he
    · rfl
    · exact ((D.pair_eq_self e).2 he).symm

/-- A restriction to no half-edge is the empty diagram. -/
theorem restrict_of_eq_empty {X : TangleSkeleton} (D : JacobiDiagram X Empty)
    (S : Finset (HalfEdge X Empty)) (h : D.IsUnionOfComponents S) (hS : S = ∅) :
    D.restrict S h = emptyDiagram := by
  subst hS
  ext e
  · rfl
  · simp [restrict, emptyDiagram]

/-- Splitting off the isolated chord: `(w ⊗ id)(Δθ) = (−θ) ⊗ 1 + 1 ⊗ θ` on `A(↑)`. Once `θ`
acts on `A(↑)` this becomes `−θ + θ = 0`, the source's `p(Θ) = 0` (CDM Exercise 4.4.6 (2)); a
splitting by all chord diagrams alike, or by the diagrams without isolated chords, would differ.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem chordWeightSplit_theta :
    JacobiSpace.chordWeightSplit R _ Empty (Submodule.Quotient.mk (.single theta 1)) =
      (-MvPolynomial.X a0) ⊗ₜ Submodule.Quotient.mk (.single emptyDiagram 1) +
        1 ⊗ₜ Submodule.Quotient.mk (.single theta 1) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : HalfEdge (.linesCircles 1 0) Empty, x = .foot a0 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : HalfEdge (.linesCircles 1 0) Empty, y = .foot a0 1 := ⟨_, rfl⟩
  have hxy : x ≠ y := by rw [hx, hy]; simp
  have hends : theta.ends = insert x {y} := by rw [hx, hy]; rfl
  have hpx : theta.pair x = y := by rw [hx, hy]; simp [theta, chordJoin]
  have hpy : theta.pair y = x := by rw [hx, hy]; simp [theta, chordJoin]
  have hw0 : JacobiDiagram.selfChordWeight R (emptyDiagram : JacobiDiagram (.linesCircles 1 0)
      Empty) = 1 := by
    rw [JacobiDiagram.selfChordWeight, if_pos (show (emptyDiagram : JacobiDiagram
      (.linesCircles 1 0) Empty).IsSelfChordDiagram from
        fun e he => absurd he (Finset.notMem_empty e))]
    exact Finset.prod_eq_one fun j _ => by simp [feetOn, emptyDiagram]
  have hw1 : JacobiDiagram.selfChordWeight R theta = -MvPolynomial.X a0 := by
    rw [← JacobiSpace.selfChordWeight_mk]
    exact selfChordWeight_theta R
  simp only [JacobiSpace.chordWeightSplit, LinearMap.comp_apply, JacobiSpace.coproduct,
    Submodule.liftQ_apply, JacobiDiagram.linearCoproduct,
    Finsupp.linearCombination_single, one_smul]
  have key : ∀ {M : Type _} [AddCommMonoid M] (F : Finset (HalfEdge (.linesCircles 1 0) Empty) → M),
      ∑ S ∈ theta.ends.powerset, F S = (F ∅ + F {y}) + (F (insert x ∅) + F (insert x {y})) := by
    intro M _ F
    have hp : ({y} : Finset (HalfEdge (.linesCircles 1 0) Empty)).powerset = {∅, {y}} := by
      ext t
      simp [Finset.subset_singleton_iff]
    rw [hends, Finset.sum_powerset_insert (by simpa using hxy), hp,
      Finset.sum_pair (Finset.singleton_ne_empty y).symm,
      Finset.sum_pair (Finset.singleton_ne_empty y).symm]
  rw [JacobiDiagram.coproduct, key]
  have u0 : theta.IsUnionOfComponents ∅ := ⟨Finset.empty_subset _, by simp, by simp⟩
  have uy : ¬ theta.IsUnionOfComponents {y} := fun h => by
    have := h.2.1 y (Finset.mem_singleton_self y)
    rw [hpy, Finset.mem_singleton] at this
    exact hxy this
  have ux : ¬ theta.IsUnionOfComponents (insert x ∅) := fun h => by
    have := h.2.1 x (by simp)
    rw [hpx] at this
    simp at this
    exact hxy this.symm
  have uxy : theta.IsUnionOfComponents (insert x {y}) := by
    rw [← hends]
    refine ⟨subset_refl _, fun e he => ?_, fun v k k' hv => theta.inner_mem v k k' hv⟩
    by_contra hn
    exact (theta.pair_eq_self e).1
      (by rw [← (theta.pair_eq_self _).2 hn, theta.pair_pair]) he
  rw [dif_pos u0, dif_neg uy, dif_neg ux, dif_pos uxy]
  simp only [map_add, add_zero, zero_add, TensorProduct.map_tmul]
  rw [restrict_of_eq_empty theta ∅ u0 rfl, restrict_of_eq_ends theta (insert x {y}) uxy hends.symm]
  erw [restrict_of_eq_ends theta (theta.ends \ ∅) _ Finset.sdiff_empty]
  erw [restrict_of_eq_empty theta _ _ ?_]
  swap
  · rw [← hends]
    ext e
    simp only [Finset.mem_sdiff, and_not_self, Finset.notMem_empty]
  simp only [Submodule.mkQ_apply, LinearMap.id_apply, JacobiSpace.selfChordWeight_mk, hw0, hw1]
  rw [add_comm]

/-- `θ · 1 = θ` on diagrams: the isolated chord put into the empty diagram of `↑` is the chord
`θ` on the places `0, 1` (a reading that put the new chord above the feet of the diagram, or on
other places, would give another diagram).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertTheta_emptyDiagram :
    ThetaInsertion.insertTheta (⟨0, Nat.one_pos⟩ : Fin (TangleSkeleton.linesCircles 1 0).arcs)
      emptyDiagram = theta := by
  ext e
  · simp [ThetaInsertion.insertTheta, theta, chordJoin, emptyDiagram, a0]
  · by_cases h0 : e = .foot a0 0
    · subst h0
      simp [ThetaInsertion.insertTheta, theta, chordJoin, a0]
    · by_cases h1 : e = .foot a0 1
      · subst h1
        simp [ThetaInsertion.insertTheta, theta, chordJoin, a0]
      · have h0' : e ≠ .foot (.inr ⟨0, Nat.one_pos⟩) 0 := h0
        have h1' : e ≠ .foot (.inr ⟨0, Nat.one_pos⟩) 1 := h1
        simp only [ThetaInsertion.insertTheta, theta, chordJoin, emptyDiagram]
        rw [if_neg h0', if_neg h1', if_neg h0, if_neg h1]
        exact ThetaInsertion.shift_unshift _ e h0' h1'

/-- `θ · 1 = θ` in `A(↑)`: the descended insertion on the class of the empty diagram.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertTheta_class_empty :
    JacobiSpace.insertTheta R (⟨0, Nat.one_pos⟩ : Fin (TangleSkeleton.linesCircles 1 0).arcs)
      (Submodule.Quotient.mk (.single emptyDiagram 1) :
        JacobiSpace R (.linesCircles 1 0) Empty) =
      Submodule.Quotient.mk (.single theta 1) := by
  rw [JacobiSpace.insertTheta_mk, insertTheta_emptyDiagram]

/-- `θ · θ` in `A(↑)` has chord weight `θ²` (`(−θ)²`): the insertion matches the multiplication
by `−θ` on weights at a diagram with a chord already on the interval (a reading that dropped the
old chord, or counted the new one twice, would give `−θ` or `−θ³`).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem selfChordWeight_insertTheta_theta :
    JacobiSpace.selfChordWeight R _ Empty (JacobiSpace.insertTheta R
      (⟨0, Nat.one_pos⟩ : Fin (TangleSkeleton.linesCircles 1 0).arcs)
      (Submodule.Quotient.mk (.single theta 1))) = MvPolynomial.X a0 ^ 2 := by
  rw [JacobiSpace.insertTheta_mk, JacobiSpace.selfChordWeight_mk,
    ThetaInsertion.selfChordWeight_insertTheta, ← JacobiSpace.selfChordWeight_mk,
    selfChordWeight_theta]
  show -MvPolynomial.X a0 * -MvPolynomial.X a0 = _
  ring

/-- The printed `p(Θ) = 0` (CDM Exercise 4.4.6 (2)) on `A(↑)`: the deframing operator kills the
isolated chord, `p(θ) = −θ · 1 + θ = 0` (a sign dropped, or the product put on the wrong factor,
gives `2θ` or `−θ · θ + 1`).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem deframe_theta :
    JacobiSpace.deframe R _ Empty (Submodule.Quotient.mk (.single theta 1)) = 0 := by
  have hb : ∀ s, (MvPolynomial.basisMonomials _ R).constr R
      (JacobiSpace.insertMonomial R (X := .linesCircles 1 0) (Y := Empty))
        (MvPolynomial.monomial s 1) = JacobiSpace.insertMonomial R s := fun s => by
    rw [← congrFun (MvPolynomial.coe_basisMonomials _ R) s, Module.Basis.constr_basis]
  have hl : List.finRange (TangleSkeleton.linesCircles 1 0).arcs = [⟨0, Nat.one_pos⟩] := rfl
  rw [JacobiSpace.deframe, LinearMap.comp_apply, chordWeightSplit_theta, map_add,
    JacobiSpace.thetaAction, TensorProduct.lift.tmul, TensorProduct.lift.tmul, map_neg,
    MvPolynomial.one_def, MvPolynomial.X, hb, hb]
  simp only [JacobiSpace.insertMonomial, hl, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, LinearMap.neg_apply,
    Finsupp.coe_zero, Pi.zero_apply, pow_zero, Module.End.one_apply]
  erw [Finsupp.single_eq_same]
  rw [pow_one]
  erw [insertTheta_class_empty]
  rw [neg_add_cancel]

/-- Inserting `θ` on the first interval of `↑↑` into the chord `t₁₂` moves its foot on the first
interval from place `0` to place `2` and leaves its foot on the second interval at place `0`
(`shiftPos`: a reading that moved the feet of every interval fails the second half).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem insertTheta_crossChord_feet :
    HalfEdge.foot b0 2 ∈ (ThetaInsertion.insertTheta
      (⟨0, by decide⟩ : Fin (TangleSkeleton.linesCircles 2 0).arcs) crossChord).ends ∧
    HalfEdge.foot b1 0 ∈ (ThetaInsertion.insertTheta
      (⟨0, by decide⟩ : Fin (TangleSkeleton.linesCircles 2 0).arcs) crossChord).ends := by
  have h0 : ThetaInsertion.shiftPos (⟨0, by decide⟩ : Fin (TangleSkeleton.linesCircles 2 0).arcs)
      b0 0 = 2 := by simp [ThetaInsertion.shiftPos, b0]
  have h1 : ThetaInsertion.shiftPos (⟨0, by decide⟩ : Fin (TangleSkeleton.linesCircles 2 0).arcs)
      b1 0 = 0 := by simp [ThetaInsertion.shiftPos, b1]
  constructor
  · have := (ThetaInsertion.shift_mem_insertTheta
      (⟨0, by decide⟩ : Fin (TangleSkeleton.linesCircles 2 0).arcs) crossChord
      (.foot b0 0)).2 (by simp [crossChord, chordJoin])
    rw [ThetaInsertion.shift_foot, h0] at this
    exact this
  · have := (ThetaInsertion.shift_mem_insertTheta
      (⟨0, by decide⟩ : Fin (TangleSkeleton.linesCircles 2 0).arcs) crossChord
      (.foot b1 0)).2 (by simp [crossChord, chordJoin])
    rw [ThetaInsertion.shift_foot, h1] at this
    exact this

/-- A renaming lifted to `θ · D` moves along with the feet: the swap of the places `0, 1` of `↑`,
lifted, sends place `2` to place `3` (a lift that forgot to move the renaming up would fix place
`2`).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem liftPerm_swap_two :
    ThetaInsertion.liftPerm (⟨0, Nat.one_pos⟩ : Fin (TangleSkeleton.linesCircles 1 0).arcs)
      (Equiv.swap (HalfEdge.foot a0 0 : HalfEdge _ Empty) (.foot a0 1)) (.foot a0 2) =
        .foot a0 3 := by
  have h2 : (HalfEdge.foot a0 2 : HalfEdge (.linesCircles 1 0) Empty) =
      ThetaInsertion.shift ⟨0, Nat.one_pos⟩ (.foot a0 0) := by
    rw [ThetaInsertion.shift_foot]
    simp [ThetaInsertion.shiftPos, a0]
  have h3 : (HalfEdge.foot a0 3 : HalfEdge (.linesCircles 1 0) Empty) =
      ThetaInsertion.shift ⟨0, Nat.one_pos⟩ (.foot a0 1) := by
    rw [ThetaInsertion.shift_foot]
    simp [ThetaInsertion.shiftPos, a0]
  rw [h2, h3, ThetaInsertion.liftPerm_shift, Equiv.swap_apply_left]

end JacobiDiagram.ChordWeightSanity
