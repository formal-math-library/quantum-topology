/-
Tests of simple loops.
-/
import Canon.Lemmas.KnotResurgence.FigureEightRows
import Canon.Lemmas.SpineCalculus.SimpleLoop.Examples
import Canon.Lemmas.ThreeDIndex.Curves
import Canon.SpineCalculus.NeumannZagier
import Canon.SpineCalculus.SimpleLoop

/-!
# Tests: simple loops

* On the figure-eight cusp the short loop, in both directions, a loop round an end of an edge, a
  loop through every triangle and one that passes two corners twice are simple; the short loop run
  twice is not, nor is a crossing loop with the class of the short loop.
* A simple loop has the class of a multicurve and minus its turning numbers, the orientation of
  the loops being the opposite one; so its rows in the Neumann–Zagier matrices are those numbers.
-/

noncomputable section

open Finset Equiv

namespace SpineCalculus.SimpleLoopSanity

open TuraevViro TuraevViro.GluedTetrahedra IdealExamples IndexExamples FigureEightCusp LoopExamples

section General

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The signed count of the arcs at a corner is that of the steps there. -/
theorem cornerTurning_eq_sum {L : T.CuspLoop} {γ : T.NormalMulticurve} {p : Fin (L.n + 1) → ℕ}
    [DecidableEq T.Tet]
    (hb : Set.BijOn (stepArc L p) Set.univ {x | x.2.2.2 < (γ.arcs x.1 x.2.1 x.2.2.1).length})
    (hd : ∀ i, (γ.arcs (L.step i).1 ((L.step i).2 0) ((L.step i).2 1))[p i]? =
      some (decide (Perm.sign (L.step i).2 = 1)))
    (t : T.Tet) (a c : Fin 4) :
    γ.cornerTurning t a c = ∑ i, if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 1 = c
      then (Perm.sign (L.step i).2 : ℤ) else 0 := by
  have hl : ∀ l : List Bool, signedCount l = ∑ k : Fin l.length, if l[k] then (1 : ℤ) else -1 := by
    intro l
    simp only [signedCount, ← Fin.sum_univ_fun_getElem l]
    rfl
  rw [NormalMulticurve.cornerTurning, hl, ← Finset.sum_filter]
  have hmap : ∀ i, i ∈ univ.filter (fun i : Fin (L.n + 1) =>
      (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 1 = c) →
      p i < (γ.arcs t a c).length := by
    intro i hi
    obtain ⟨rfl, rfl, rfl⟩ := (Finset.mem_filter.1 hi).2
    exact hb.mapsTo (Set.mem_univ i)
  refine (Finset.sum_bij (fun i hi => (⟨p i, hmap i hi⟩ : Fin (γ.arcs t a c).length))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).symm
  · intro i hi j hj h
    obtain ⟨rfl, rfl, rfl⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hj).2
    have h4 : p i = p j := by simpa using h
    exact hb.injOn (Set.mem_univ i) (Set.mem_univ j)
      (Prod.ext h1.symm (Prod.ext h2.symm (Prod.ext h3.symm h4)))
  · intro k _
    obtain ⟨i, -, hi⟩ := hb.surjOn (a := (t, a, c, (k : ℕ))) k.2
    simp only [stepArc, Prod.mk.injEq] at hi
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi.1, hi.2.1, hi.2.2.1⟩, Fin.ext hi.2.2.2⟩
  · intro i hi
    obtain ⟨rfl, rfl, rfl⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.1 (hd i)
    rcases Int.units_eq_one_or (Perm.sign (L.step i).2) with e | e <;> simp_all

open Classical in
/-- A simple loop has the class of a multicurve, and minus its turning numbers. -/
theorem exists_multicurve_of_isSimpleLoop {L : T.CuspLoop} (h : IsSimpleLoop L) :
    ∃ γ : T.NormalMulticurve, loopClass L = γ.homologyClass ∧
      ∀ t j, γ.turningNumber t j = -L.cornerCount t j := by
  obtain ⟨γ, p, hb, hd⟩ := h
  have hc := cornerTurning_eq_sum hb fun i => (hd i).1
  refine ⟨γ, ?_, fun t j => ?_⟩
  · refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun t => funext fun a =>
      funext fun b => ?_))
    show loopFlux L t a b = T.sideFlux γ.cornerTurning t a b
    simp only [loopFlux, exitSide, entrySide, sideFlux, hc, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have key : ∀ (σ : Perm (Fin 4)) (a b : Fin 4),
        ((if σ 0 = a ∧ σ 3 = b then (1 : ℤ) else 0) - if σ 0 = a ∧ σ 2 = b then 1 else 0) =
          ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b,
            ((if σ 0 = a ∧ σ 1 = π 2 then (Perm.sign σ : ℤ) else 0) -
              if σ 0 = a ∧ σ 1 = π 3 then (Perm.sign σ : ℤ) else 0) := by
      decide +kernel
    by_cases ht : (L.step i).1 = t
    · simpa [Prod.ext_iff, ht] using key (L.step i).2 a b
    · simp [Prod.ext_iff, ht]
  · simp only [NormalMulticurve.turningNumber, hc, CuspLoop.cornerCount, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have key : ∀ (σ : Perm (Fin 4)) (j : Fin 3),
        (∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j,
            if σ 0 = π 0 ∧ σ 1 = π 1 then (Perm.sign σ : ℤ) else 0) =
          -(if (leadingEdge σ).parameterIndex = j then -(Perm.sign σ : ℤ) else 0) := by
      decide +kernel
    by_cases ht : (L.step i).1 = t
    · simpa [ht] using key (L.step i).2 j
    · simp [ht]

/-- The row of a simple loop in the Neumann–Zagier matrices is made of minus the turning numbers
of a multicurve with the class of the loop. -/
theorem row_neumannZagier_of_isSimpleLoop {L : T.CuspLoop} (h : IsSimpleLoop L)
    (Q : T.Tet → Fin 3) (e : T.Tet ≃ T.Edge) (t₀ : T.Tet) :
    ∃ γ : T.NormalMulticurve, loopClass L = γ.homologyClass ∧ ∀ t,
      neumannZagierA T Q e t₀ L t₀ t =
          γ.turningNumber t (Q t + 1) - γ.turningNumber t (Q t) ∧
        neumannZagierB T Q e t₀ L t₀ t =
          γ.turningNumber t (Q t + 1) - γ.turningNumber t (Q t + 2) := by
  obtain ⟨γ, hγ, ht⟩ := exists_multicurve_of_isSimpleLoop h
  refine ⟨γ, hγ, fun t => ?_⟩
  have row : ∀ k, shapeIncidence T Q e t₀ L k t₀ t = L.cornerCount t (Q t + k) := fun k =>
    congrFun ((Function.injective_of_subsingleton (fun _ : Unit => t₀)).extend_apply
      (fun _ t' => L.cornerCount t' (Q t + k))
      (fun i t' => (T.edgeCount (e i) t' (Q t + k) : ℤ)) ()) t
  simp only [neumannZagierA, neumannZagierB, Matrix.sub_apply, row, ht, neg_sub_neg, add_zero,
    and_self]

end General

/-! ### The figure-eight cusp -/

theorem isSimpleLoop_shortLoop : IsSimpleLoop shortLoop := by
  refine ⟨meridian, fun _ => 0, ⟨fun i _ => ?_, ?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · revert i; decide +kernel
  · intro i _ j _ h; revert h; revert i j; decide +kernel
  · rintro ⟨t, a, c, k⟩ h
    revert h
    simp only [Set.mem_ofPred_eq, Set.image_univ, Set.mem_range]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · revert t a c; decide +kernel
    · intro h
      exfalso
      have : ∀ (t : Bool) a c, (meridian.arcs t a c).length ≤ 1 := by decide +kernel
      have := this t a c
      exact absurd (lt_of_lt_of_le h this) (by omega)
  · revert i; decide +kernel
  · fin_cases i <;>
      first
        | (left; unfold NormalMulticurve.ArcLink; decide +kernel)
        | (right; unfold NormalMulticurve.ArcLink; decide +kernel)

/-- Backwards, too, it is simple. -/
theorem isSimpleLoop_shortLoopReversed : IsSimpleLoop shortLoopReversed := by
  refine ⟨meridianReverse, fun _ => 0, ⟨fun i _ => ?_, ?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · revert i; decide +kernel
  · intro i _ j _ h; revert h; revert i j; decide +kernel
  · rintro ⟨t, a, c, k⟩ h
    have hl : ∀ (t : Bool) a c, (meridianReverse.arcs t a c).length ≤ 1 := by decide +kernel
    obtain rfl : k = 0 := Nat.lt_one_iff.1 (lt_of_lt_of_le h (hl t a c))
    simp only [Set.image_univ, Set.mem_range]
    revert h
    simp only [Set.mem_ofPred_eq]
    revert t a c
    decide +kernel
  · revert i; decide +kernel
  · fin_cases i <;>
      first
        | (left; unfold NormalMulticurve.ArcLink; decide +kernel)
        | (right; unfold NormalMulticurve.ArcLink; decide +kernel)

/-- The loop through every triangle is simple. -/
theorem isSimpleLoop_longLoop : IsSimpleLoop longLoop := by
  refine ⟨longitude, fun _ => 0, ⟨fun i _ => ?_, ?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · revert i; decide +kernel
  · intro i _ j _ h; revert h; revert i j; decide +kernel
  · rintro ⟨t, a, c, k⟩ h
    have hl : ∀ (t : Bool) a c, (longitude.arcs t a c).length ≤ 1 := by decide +kernel
    obtain rfl : k = 0 := Nat.lt_one_iff.1 (lt_of_lt_of_le h (hl t a c))
    simp only [Set.image_univ, Set.mem_range]
    revert h
    simp only [Set.mem_ofPred_eq]
    revert t a c
    decide +kernel
  · revert i; decide +kernel
  · fin_cases i <;>
      first
        | (left; unfold NormalMulticurve.ArcLink; decide +kernel)
        | (right; unfold NormalMulticurve.ArcLink; decide +kernel)

/-- The circle round an end of an edge, clockwise in the orientation of the multicurves. -/
abbrev clockwiseCircle : figureEight.NormalMulticurve where
  arcs t a c := if a ≠ c ∧ vertexNumber (t, a, c) = 0 then [false] else []
  arcs_self := by decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- A circle round an end of an edge is simple. -/
theorem isSimpleLoop_linkingLoop : IsSimpleLoop (linkingLoop true) := by
  refine ⟨clockwiseCircle, fun _ => 0, ⟨fun i _ => ?_, ?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · revert i; decide +kernel
  · intro i _ j _ h; revert h; revert i j; decide +kernel
  · rintro ⟨t, a, c, k⟩ h
    have hl : ∀ (t : Bool) a c, (clockwiseCircle.arcs t a c).length ≤ 1 := by decide +kernel
    obtain rfl : k = 0 := Nat.lt_one_iff.1 (lt_of_lt_of_le h (hl t a c))
    simp only [Set.image_univ, Set.mem_range]
    revert h
    simp only [Set.mem_ofPred_eq]
    revert t a c
    decide +kernel
  · revert i; decide +kernel
  · fin_cases i <;>
      first
        | (left; unfold NormalMulticurve.ArcLink; decide +kernel)
        | (right; unfold NormalMulticurve.ArcLink; decide +kernel)

/-- A simple loop may pass a corner twice and begin on the outer arc. -/
theorem isSimpleLoop_nestedLoop : IsSimpleLoop nestedLoop := by
  refine ⟨nestedCurve, ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0], ⟨fun i _ => ?_, ?_, ?_⟩,
    fun i => ⟨?_, ?_⟩⟩
  · revert i; decide +kernel
  · intro i _ j _ h; revert h; revert i j; decide +kernel
  · rintro ⟨t, a, c, k⟩ h
    have hl : ∀ (t : Bool) a c, (nestedCurve.arcs t a c).length ≤ 2 := by decide +kernel
    obtain rfl | rfl : k = 0 ∨ k = 1 := by
      have h' : k < (nestedCurve.arcs t a c).length := h
      have := hl t a c
      omega
    all_goals
      simp only [Set.image_univ, Set.mem_range]
      revert h
      simp only [Set.mem_ofPred_eq]
      revert t a c
      decide +kernel
  · revert i; decide +kernel
  · fin_cases i <;>
      first
        | (left; unfold NormalMulticurve.ArcLink; decide +kernel)
        | (right; unfold NormalMulticurve.ArcLink; decide +kernel)

/-- Two parallel meridians are two curves, in whichever order the steps of the short loop run
twice are placed on them. -/
theorem not_linked_twice : ∀ q : Fin 4 → Fin 2, q 0 ≠ q 2 → q 1 ≠ q 3 →
    ∃ i, ¬doubleMeridian.ArcLink (stepArc shortLoopTwice (fun i => (q i : ℕ)) i)
          (stepArc shortLoopTwice (fun i => (q i : ℕ)) (i + 1)) ∧
        ¬doubleMeridian.ArcLink (stepArc shortLoopTwice (fun i => (q i : ℕ)) (i + 1))
          (stepArc shortLoopTwice (fun i => (q i : ℕ)) i) := by
  intro q h0 h1
  have key : ∀ a b c d : Fin 2, a ≠ c → b ≠ d →
      ∃ i, ¬doubleMeridian.ArcLink (stepArc shortLoopTwice (fun i => (![a, b, c, d] i : ℕ)) i)
        (stepArc shortLoopTwice (fun i => (![a, b, c, d] i : ℕ)) (i + 1)) ∧
        ¬doubleMeridian.ArcLink (stepArc shortLoopTwice (fun i => (![a, b, c, d] i : ℕ)) (i + 1))
          (stepArc shortLoopTwice (fun i => (![a, b, c, d] i : ℕ)) i) := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> intro h h' <;>
      first
        | exact absurd rfl h
        | exact absurd rfl h'
        | (refine ⟨0, ?_, ?_⟩ <;> (unfold NormalMulticurve.ArcLink; decide +kernel))
        | (refine ⟨1, ?_, ?_⟩ <;> (unfold NormalMulticurve.ArcLink; decide +kernel))
  have e : q = ![q 0, q 1, q 2, q 3] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact key _ _ _ _ h0 h1

/-- The short loop run twice is not simple: two parallel arcs at each corner make two curves. -/
theorem not_isSimpleLoop_shortLoopTwice : ¬IsSimpleLoop shortLoopTwice := by
  rintro ⟨γ, p, hb, hd⟩
  have mem : ∀ i, p i < (γ.arcs (shortLoopTwice.step i).1 ((shortLoopTwice.step i).2 0)
      ((shortLoopTwice.step i).2 1)).length := fun i => hb.mapsTo (Set.mem_univ i)
  have inj : ∀ i j, stepArc shortLoopTwice p i = stepArc shortLoopTwice p j → i = j :=
    fun i j h => hb.injOn (Set.mem_univ i) (Set.mem_univ j) h
  have surj : ∀ t a c k, k < (γ.arcs t a c).length →
      ∃ i, stepArc shortLoopTwice p i = (t, a, c, k) := fun t a c k h => by
    obtain ⟨i, -, hi⟩ := hb.surjOn (a := (t, a, c, k)) h
    exact ⟨i, hi⟩
  have hp : ∀ i, p i < 2 := by
    intro i
    have hc : ∀ i : Fin (shortLoopTwice.n + 1), ∃ j, j ≠ i ∧
        (shortLoopTwice.step j).1 = (shortLoopTwice.step i).1 ∧
        (shortLoopTwice.step j).2 0 = (shortLoopTwice.step i).2 0 ∧
        (shortLoopTwice.step j).2 1 = (shortLoopTwice.step i).2 1 ∧
        ∀ k, (shortLoopTwice.step k).1 = (shortLoopTwice.step i).1 → k = i ∨ k = j := by
      decide +kernel
    obtain ⟨j, hji, hj1, hj2, hj3, hall⟩ := hc i
    by_contra hi
    obtain ⟨x, hx⟩ := surj _ _ _ 0 (lt_of_le_of_lt (Nat.zero_le _) (mem i))
    obtain ⟨y, hy⟩ := surj _ _ _ 1 (lt_of_le_of_lt (by omega) (mem i))
    simp only [stepArc, Prod.mk.injEq] at hx hy
    rcases hall x hx.1 with rfl | rfl <;> rcases hall y hy.1 with rfl | rfl <;> omega
  have hne : ∀ i j, i ≠ j → (shortLoopTwice.step i).1 = (shortLoopTwice.step j).1 → p i ≠ p j := by
    intro i j hij h hp'
    have hcor : ∀ i j : Fin (shortLoopTwice.n + 1),
        (shortLoopTwice.step i).1 = (shortLoopTwice.step j).1 →
          (shortLoopTwice.step i).2 0 = (shortLoopTwice.step j).2 0 ∧
            (shortLoopTwice.step i).2 1 = (shortLoopTwice.step j).2 1 := by decide +kernel
    exact hij (inj i j (Prod.ext h (Prod.ext (hcor i j h).1 (Prod.ext (hcor i j h).2 hp'))))
  have harcs : γ.arcs = doubleMeridian.arcs := by
    funext t a c
    refine List.ext_getElem ?_ fun k hk _ => ?_
    · rcases Nat.lt_trichotomy (γ.arcs t a c).length (doubleMeridian.arcs t a c).length with
        h | h | h
      · exfalso
        have hc : ∀ (t : Bool) a c, (doubleMeridian.arcs t a c).length = 0 ∨
            ((doubleMeridian.arcs t a c).length = 2 ∧ ∃ i j, i ≠ j ∧
              (shortLoopTwice.step i).1 = t ∧ (shortLoopTwice.step j).1 = t ∧
              (shortLoopTwice.step i).2 0 = a ∧ (shortLoopTwice.step i).2 1 = c ∧
              (shortLoopTwice.step j).2 0 = a ∧ (shortLoopTwice.step j).2 1 = c) := by
          decide +kernel
        rcases hc t a c with h0 | ⟨h2, i, j, hij, hi, hj, hia, hic, hja, hjc⟩
        · omega
        · have e := hne i j hij (hi.trans hj.symm)
          have h1 := mem i
          have h3 := mem j
          rw [hi, hia, hic] at h1
          rw [hj, hja, hjc] at h3
          omega
      · exact h
      · exfalso
        obtain ⟨i, hi⟩ := surj t a c _ h
        have hk : p i = (doubleMeridian.arcs t a c).length := congrArg (fun x => x.2.2.2) hi
        obtain ⟨rfl, rfl, rfl⟩ : (shortLoopTwice.step i).1 = t ∧ (shortLoopTwice.step i).2 0 = a ∧
            (shortLoopTwice.step i).2 1 = c :=
          ⟨congrArg (fun x => x.1) hi, congrArg (fun x => x.2.1) hi,
            congrArg (fun x => x.2.2.1) hi⟩
        have hc : ∀ i : Fin (shortLoopTwice.n + 1), (doubleMeridian.arcs (shortLoopTwice.step i).1
            ((shortLoopTwice.step i).2 0) ((shortLoopTwice.step i).2 1)).length = 2 := by
          decide +kernel
        exact absurd (hk.trans (hc i)) (ne_of_lt (hp i))
    · obtain ⟨i, hi⟩ := surj t a c k hk
      simp only [stepArc, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
      obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.1 (hd i).1
      rw [h]
      have hc : ∀ (i : Fin (shortLoopTwice.n + 1)) (q : Fin 2), (doubleMeridian.arcs
          (shortLoopTwice.step i).1 ((shortLoopTwice.step i).2 0)
            ((shortLoopTwice.step i).2 1))[(q : ℕ)]? =
            some (decide (Perm.sign (shortLoopTwice.step i).2 = 1)) := by
        decide +kernel
      obtain ⟨_, h'⟩ := List.getElem?_eq_some_iff.1 (hc i ⟨p i, hp i⟩)
      exact h'.symm
  obtain rfl : γ = doubleMeridian := NormalMulticurve.ext harcs
  obtain ⟨q, rfl⟩ : ∃ q : Fin 4 → Fin 2, p = fun i => (q i : ℕ) :=
    ⟨fun i => ⟨p i, hp i⟩, rfl⟩
  obtain ⟨i, h1, h2⟩ := not_linked_twice q (fun h => hne 0 2 (by decide) (by decide) (congrArg Fin.val h))
    (fun h => hne 1 3 (by decide) (by decide) (congrArg Fin.val h))
  exact (hd i).2.elim h1 h2

/-- A loop with a primitive class need not be simple: the arcs of the curled loop have one choice
of places only, and the crossings of glued sides do not then agree. -/
theorem not_isSimpleLoop_curledLoop : ¬IsSimpleLoop curledLoop := by
  rintro ⟨γ, p, hb, hd⟩
  have hc : ∀ i j : Fin (curledLoop.n + 1), (curledLoop.step i).1 = (curledLoop.step j).1 →
      (curledLoop.step i).2 0 = (curledLoop.step j).2 0 →
        (curledLoop.step i).2 1 = (curledLoop.step j).2 1 → i = j := by decide +kernel
  let table : Bool → Fin 4 → Fin 4 → List Bool := fun t a c =>
    if (t, a, c) = (false, 3, 2) ∨ (t, a, c) = (false, 3, 1) then [false]
    else if (t, a, c) = (false, 0, 1) ∨ (t, a, c) = (true, 2, 1) ∨ (t, a, c) = (true, 0, 1) ∨
      (t, a, c) = (false, 2, 1) ∨ (t, a, c) = (true, 3, 1) ∨ (t, a, c) = (false, 2, 0) ∨
      (t, a, c) = (true, 0, 2) ∨ (t, a, c) = (true, 2, 3) then [true]
    else []
  have hp : ∀ i, p i = 0 := fun i => by
    obtain ⟨j, -, hj⟩ := hb.surjOn
      (a := ((curledLoop.step i).1, (curledLoop.step i).2 0, (curledLoop.step i).2 1, 0))
      (lt_of_le_of_lt (Nat.zero_le _) (hb.mapsTo (Set.mem_univ i)))
    obtain rfl := hc j i (congrArg (fun x => x.1) hj) (congrArg (fun x => x.2.1) hj)
      (congrArg (fun x => x.2.2.1) hj)
    exact congrArg (fun x => x.2.2.2) hj
  have hv : ∀ i, (table (curledLoop.step i).1 ((curledLoop.step i).2 0)
      ((curledLoop.step i).2 1)) = [decide (Perm.sign (curledLoop.step i).2 = 1)] := by
    decide +kernel
  have hcov : ∀ t a c, table t a c = [] ∨ ∃ i, (curledLoop.step i).1 = t ∧
      (curledLoop.step i).2 0 = a ∧ (curledLoop.step i).2 1 = c := by decide +kernel
  have harcs : γ.arcs = table := by
    funext t a c
    have key : ∀ k, k < (γ.arcs t a c).length → k = 0 ∧ ∃ i, (curledLoop.step i).1 = t ∧
        (curledLoop.step i).2 0 = a ∧ (curledLoop.step i).2 1 = c := fun k hk => by
      obtain ⟨i, -, hi⟩ := hb.surjOn (a := (t, a, c, k)) hk
      exact ⟨(congrArg (fun x => x.2.2.2) hi).symm.trans (hp i), i, congrArg (fun x => x.1) hi,
        congrArg (fun x => x.2.1) hi, congrArg (fun x => x.2.2.1) hi⟩
    by_cases h : ∃ i, (curledLoop.step i).1 = t ∧ (curledLoop.step i).2 0 = a ∧
        (curledLoop.step i).2 1 = c
    · obtain ⟨i, rfl, rfl, rfl⟩ := h
      have h0 := (hd i).1
      rw [hp i] at h0
      obtain ⟨hl, h0⟩ := List.getElem?_eq_some_iff.1 h0
      rw [hv i]
      refine List.ext_getElem ?_ fun k hk _ => ?_
      · have : ∀ k, k < (γ.arcs (curledLoop.step i).1 ((curledLoop.step i).2 0)
            ((curledLoop.step i).2 1)).length → k = 0 := fun k hk => (key k hk).1
        exact Nat.le_antisymm (Nat.not_lt.1 fun h2 => one_ne_zero (this 1 h2)) hl
      · obtain rfl := (key k hk).1
        exact h0
    · rw [(hcov t a c).resolve_right h]
      exact List.eq_nil_iff_forall_not_mem.2 fun x hx =>
        h (key 0 (List.length_pos_of_mem hx)).2
  have hg := γ.glue
  rw [harcs] at hg
  revert hg
  unfold sideCrossings
  decide +kernel

/-- The crossing loop and the short loop have one class. -/
theorem loopClass_curledLoop : loopClass curledLoop = loopClass shortLoop := by
  have h : ∀ L : figureEight.CuspLoop, periods (loopFlux L) = periods fun t a b =>
      ∑ i, ((if exitSide L i = (t, a, b) then 1 else 0) -
        (if entrySide L i = (t, a, b) then 1 else 0)) := fun L => by
    congr 1
    funext t a b
    unfold loopFlux
    congr!
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2
    ((mem_peripheralBoundaries_iff _ ((-(⟨_, loopFlux_mem_peripheralCycles curledLoop⟩ :
      figureEight.peripheralCycles) + ⟨_, loopFlux_mem_peripheralCycles shortLoop⟩)).2).2 ?_))
  have e : ∀ φ ψ, periods (-φ + ψ) = -periods φ + periods ψ := fun φ ψ => by
    simp [periods]; constructor <;> ring
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, e, h]
  unfold periods exitSide entrySide
  decide +kernel

end SpineCalculus.SimpleLoopSanity

end
