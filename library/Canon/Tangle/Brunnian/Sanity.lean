/-
Tests for `TangleB.IsBrunnian`: the trivial tangle, invariance under isotopy and under the
numbering of the arcs, the end points joined by the components, the clasp of two strands and the
half twist, three strands of which two are linked, and the words of fewer than two letters.
-/
import Canon.Tangle.Brunnian
import Canon.Lemmas.Tangle.EraseArc
import Canon.Lemmas.Tangle.LinkedPair
import Canon.Lemmas.Tangle.StringProduct
import Canon.Lemmas.Tangle.Ext

namespace TangleB

namespace BrunnianSanity

open Set

/-- The trivial tangle is Brunnian. -/
theorem isBrunnian_strands (w : List Bool) : IsBrunnian w (strands w) :=
  ⟨rfl, rfl, rfl, fun i => ⟨i, FixedEndIsotopic.refl _⟩⟩

/-- A tangle that is fixed-end isotopic to a Brunnian tangle is Brunnian: being Brunnian is a
property of the isotopy class relative to the boundary. In particular it does not depend on the
parametrisation of the arcs. -/
theorem isBrunnian_of_fixedEndIsotopic {w : List Bool} {γ γ' : TangleB w.length 0}
    (h : IsBrunnian w γ) (hi : γ.FixedEndIsotopic γ') : IsBrunnian w γ' := by
  refine ⟨hi.width_eq.symm.trans h.1, hi.height_eq.symm.trans h.2.1,
    hi.range_endPoint_eq.symm.trans h.2.2.1, fun i => ?_⟩
  obtain ⟨k, hk⟩ := hi.symm.exists_eraseArc i
  obtain ⟨i', hi'⟩ := h.2.2.2 k
  exact ⟨i', hk.trans hi'⟩

/-- A tangle whose arcs are the strands of the trivial tangle, numbered in any other way, is
Brunnian: which component is called which plays no role. -/
theorem isBrunnian_of_arc_eq_strands_perm (w : List Bool) (σ : Equiv.Perm (Fin w.length))
    (γ : TangleB w.length 0) (hw : γ.width = (strands w).width)
    (hh : γ.height = (strands w).height) (harc : ∀ i, γ.arc i = (strands w).arc (σ i)) :
    IsBrunnian w γ := by
  have e : γ = (strands w).permArcs σ :=
    ext_of hw hh (fun i t => by rw [harc, permArcs_arc]) (fun j => j.elim0)
  rw [e]
  exact isBrunnian_of_fixedEndIsotopic (isBrunnian_strands w)
    (isReparam_permArcs _ σ).fixedEndIsotopic

/-- In a Brunnian tangle with at least two components, every component joins the two end points
of one strand of the trivial tangle, and runs between them in the direction of that strand. -/
theorem exists_arc_eq_of_isBrunnian {w : List Bool} {γ : TangleB w.length 0}
    (h : IsBrunnian w γ) (hw : 2 ≤ w.length) (i : Fin w.length) :
    ∃ k, γ.arc i 0 = (strands w).arc k 0 ∧ γ.arc i 1 = (strands w).arc k 1 := by
  obtain ⟨c, hc⟩ : ∃ c : Fin w.length, i ≠ c := by
    by_cases h0 : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by
        have := congrArg Fin.val e
        simp only at this
        omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (congrArg Fin.val e)⟩
  obtain ⟨c', hc'⟩ := h.2.2.2 c
  obtain ⟨k, -, hk⟩ := hc'.exists_arc_eq_of_eraseArc hc
  exact ⟨k, hk⟩

/-- Orientation matters. Two parallel strands of which the left one is directed upwards and the
right one downwards do not form a Brunnian tangle with respect to two strands directed upwards,
although they have the same end points and deleting the right strand of each leaves the same
strand. -/
theorem not_isBrunnian_strands_reversed : ¬ IsBrunnian [false, false] (strands [false, true]) := by
  intro h
  obtain ⟨k, h0, -⟩ := exists_arc_eq_of_isBrunnian h (by simp) (1 : Fin 2)
  rw [strands_arc_zero, strands_arc_zero] at h0
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  fin_cases k <;> simp at h2

/-- Two strands twisted around each other through the total angle `a`, in the box of two parallel
strands directed downwards: they start at `(1/2, 0, 1)` and `(3/2, 0, 1)` and descend on the
cylinder of radius `1/2` around the axis `x = 1`, `y = 0`. They form a Brunnian tangle exactly
when `a` is a multiple of `2π`: each strand alone can then be pulled straight with its end points
fixed, whereas for an odd multiple of `π` the strands join the wrong end points. -/
theorem isBrunnian_twist_iff (a : ℝ) (ha : Real.sin a = 0) (γ : TangleB 2 0) (hw : γ.width = 2)
    (hh : γ.height = 1)
    (harc : ∀ (i : Fin 2) (t : ℝ), γ.arc i t =
      (1 + (((i : ℕ) : ℝ) - 1 / 2) * Real.cos (a * t),
        (((i : ℕ) : ℝ) - 1 / 2) * Real.sin (a * t), 1 - t)) :
    IsBrunnian [true, true] γ ↔ Real.cos a = 1 := by
  have e : γ = twistedPair a ha := by
    refine ext_of hw hh (fun i t => ?_) (fun j => j.elim0)
    rw [harc, twistedPair_arc]
    fin_cases i <;> simp [twoHelixRadius] <;> norm_num
  rw [e]
  constructor
  · intro h
    rcases Real.sin_eq_zero_iff_cos_eq.1 ha with hc | hc
    · exact hc
    · exfalso
      obtain ⟨k, h0, h1⟩ := exists_arc_eq_of_isBrunnian h (by simp) (0 : Fin 2)
      rw [twistedPair_arc_zero, strands_true_true_arc] at h0
      rw [twistedPair_arc_one_of_cos_eq_neg_one a ha hc, strands_true_true_arc] at h1
      have e0 := congrArg Prod.fst h0
      have e1 := congrArg Prod.fst h1
      simp only [Fin.val_zero, Nat.cast_zero] at e0 e1
      linarith
  · intro hc
    refine ⟨?_, rfl, range_endPoint_twistedPair a ha,
      fun i => ⟨i, fixedEndIsotopic_eraseArc_twistedPair a ha hc i⟩⟩
    show (2 : ℝ) = max 1 ((2 : ℕ) : ℝ)
    norm_num

/-- The clasp of two strands, in which each strand makes a full turn around the other, exists and
is a Brunnian tangle: it is the tangle `B_0` on one side of the move `M_0`. It is not the trivial
tangle: it leaves the plane `y = 0`, in which the parallel strands lie. -/
theorem exists_isBrunnian_clasp :
    ∃ γ : TangleB 2 0, γ.width = 2 ∧ γ.height = 1 ∧
      (∀ (i : Fin 2) (t : ℝ), γ.arc i t =
        (1 + (((i : ℕ) : ℝ) - 1 / 2) * Real.cos (2 * Real.pi * t),
          (((i : ℕ) : ℝ) - 1 / 2) * Real.sin (2 * Real.pi * t), 1 - t)) ∧
      IsBrunnian [true, true] γ ∧ γ.carrier ≠ (strands [true, true]).carrier := by
  have harc : ∀ (i : Fin 2) (t : ℝ),
      (twistedPair (2 * Real.pi) Real.sin_two_pi).arc i t =
        (1 + (((i : ℕ) : ℝ) - 1 / 2) * Real.cos (2 * Real.pi * t),
          (((i : ℕ) : ℝ) - 1 / 2) * Real.sin (2 * Real.pi * t), 1 - t) := by
    intro i t
    rw [twistedPair_arc]
    fin_cases i <;> simp [twoHelixRadius] <;> norm_num
  refine ⟨twistedPair (2 * Real.pi) Real.sin_two_pi, rfl, rfl, harc,
    (isBrunnian_twist_iff _ Real.sin_two_pi _ rfl rfl harc).2 Real.cos_two_pi, fun hcar => ?_⟩
  have hmem : (twistedPair (2 * Real.pi) Real.sin_two_pi).arc 0 (1 / 4) ∈
      (twistedPair (2 * Real.pi) Real.sin_two_pi).carrier :=
    Or.inl (mem_iUnion.2 ⟨0, 1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩)
  rw [hcar] at hmem
  rcases hmem with hm | hm
  · obtain ⟨k, t, -, e⟩ := mem_iUnion.1 hm
    rw [strands_true_true_arc, harc] at e
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    have hs : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    simp only [hs, Fin.val_zero, Nat.cast_zero] at e2
    norm_num at e2
  · obtain ⟨j, -⟩ := mem_iUnion.1 hm
    exact j.elim0

/-- The half twist of two strands exists and is not a Brunnian tangle. -/
theorem exists_not_isBrunnian_halfTwist :
    ∃ γ : TangleB 2 0, γ.width = 2 ∧ γ.height = 1 ∧
      (∀ (i : Fin 2) (t : ℝ), γ.arc i t =
        (1 + (((i : ℕ) : ℝ) - 1 / 2) * Real.cos (Real.pi * t),
          (((i : ℕ) : ℝ) - 1 / 2) * Real.sin (Real.pi * t), 1 - t)) ∧
      ¬ IsBrunnian [true, true] γ := by
  have harc : ∀ (i : Fin 2) (t : ℝ), (twistedPair Real.pi Real.sin_pi).arc i t =
      (1 + (((i : ℕ) : ℝ) - 1 / 2) * Real.cos (Real.pi * t),
        (((i : ℕ) : ℝ) - 1 / 2) * Real.sin (Real.pi * t), 1 - t) := by
    intro i t
    rw [twistedPair_arc]
    fin_cases i <;> simp [twoHelixRadius] <;> norm_num
  refine ⟨twistedPair Real.pi Real.sin_pi, rfl, rfl, harc, fun h => ?_⟩
  have hc := (isBrunnian_twist_iff _ Real.sin_pi _ rfl rfl harc).1 h
  rw [Real.cos_pi] at hc
  norm_num at hc

/-- Having the end points of the trivial tangle is not enough. In the box of three parallel
strands directed downwards there is a tangle of three strands, each with the initial point and
the final point of the corresponding parallel strand, that is not Brunnian: its first and third
strands are vertical, and its second strand makes a full turn around the first, so that deleting
the third strand leaves two linked strands, which their linking integral tells apart from two
parallel strands. -/
theorem exists_not_isBrunnian_linked :
    ∃ γ : TangleB 3 0, γ.width = 3 ∧ γ.height = 1 ∧
      (∀ t : ℝ, γ.arc 0 t = (1 / 2, 0, 1 - t)) ∧
      (∀ t : ℝ, γ.arc 1 t = (3 / 2 - 5 / 4 * Real.sin (Real.pi * t) ^ 2,
        5 / 8 * Real.sin (2 * Real.pi * t), 1 - t)) ∧
      (∀ t : ℝ, γ.arc 2 t = (5 / 2, 0, 1 - t)) ∧
      (∀ i : Fin 3, γ.arc i 0 = (strands [true, true, true]).arc i 0 ∧
        γ.arc i 1 = (strands [true, true, true]).arc i 1) ∧
      ¬ IsBrunnian [true, true, true] γ := by
  refine ⟨linkedTriple, rfl, rfl, fun t => rfl, fun t => ?_, fun t => rfl, fun i => ⟨?_, ?_⟩,
    fun h => ?_⟩
  · show loopStrand (-1 / 4) t = _
    rw [loopStrand]
    norm_num
    ring
  · rw [linkedTriple_arc, linkedStrands_zero, strands_arc_zero]
    fin_cases i <;> rfl
  · rw [linkedTriple_arc, linkedStrands_one, strands_arc_one]
    fin_cases i <;> rfl
  · obtain ⟨i', hi'⟩ := h.2.2.2 (2 : Fin 3)
    exact not_fixedEndIsotopic_eraseArc_of_linked rfl (fun _ => rfl) (fun _ => rfl) i' hi'

/-- For a word of one letter the definition asks nothing of the arc beyond its two boundary
points, as deleting the arc leaves the empty tangle: the vertical strand directed either way is
Brunnian, just as every knot is a Brunnian link. -/
theorem isBrunnian_singleton (b b' : Bool) : IsBrunnian [b] (strands [b']) :=
  ⟨rfl, rfl, (range_endPoint_strands_singleton b').trans (range_endPoint_strands_singleton b).symm,
    fun i => ⟨i, fixedEndIsotopic_of_isEmpty rfl rfl⟩⟩

/-- A straight strand from the point `(x₀, 0, 1)` of the top line to the point `(x₁, 0, 0)` of
the bottom line of the box of one vertical strand is Brunnian for the word of one letter exactly
when it has the end points of that vertical strand, which stands over `x = 1/2`. -/
theorem isBrunnian_straight_iff (x₀ x₁ : ℝ) (γ : TangleB 1 0) (hw : γ.width = 1)
    (hh : γ.height = 1) (harc : ∀ (i : Fin 1) (t : ℝ), γ.arc i t = (x₀ + (x₁ - x₀) * t, 0, 1 - t)) :
    IsBrunnian [true] γ ↔ x₀ = 1 / 2 ∧ x₁ = 1 / 2 := by
  have hwid : γ.width = (strands [true]).width := by
    rw [hw]
    show (1 : ℝ) = max 1 ((1 : ℕ) : ℝ)
    norm_num
  constructor
  · intro h
    have hr := h.2.2.1
    rw [range_endPoint_strands_singleton] at hr
    have m0 : γ.endPoint (0, false) ∈
        ({((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ))} :
          Set (ℝ × ℝ × ℝ)) := hr ▸ mem_range_self _
    have m1 : γ.endPoint (0, true) ∈
        ({((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ))} :
          Set (ℝ × ℝ × ℝ)) := hr ▸ mem_range_self _
    simp only [endPoint, harc] at m0 m1
    constructor
    · rcases m0 with e | e
      · simpa using congrArg Prod.fst e
      · simpa using congrArg Prod.fst e
    · rcases m1 with e | e
      · simpa using congrArg Prod.fst e
      · simpa using congrArg Prod.fst e
  · rintro ⟨rfl, rfl⟩
    refine ⟨hwid, hh, ?_, fun i => ⟨i, fixedEndIsotopic_of_isEmpty hwid hh⟩⟩
    refine congrArg range (funext ?_)
    rintro ⟨i, b⟩
    rw [strands_endPoint]
    cases b <;> simp [endPoint, harc]

/-- For the empty word the Brunnian tangles are the empty tangles in the box of the empty trivial
tangle, of width `1` and height `1`. -/
theorem isBrunnian_nil_iff (γ : TangleB 0 0) : IsBrunnian [] γ ↔ γ.width = 1 ∧ γ.height = 1 := by
  have hw : (strands []).width = 1 := by
    show max 1 ((0 : ℕ) : ℝ) = 1
    norm_num
  constructor
  · intro h
    exact ⟨h.1.trans hw, h.2.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1.trans hw.symm, h2, ?_, fun i => i.elim0⟩
    rw [range_eq_empty_iff.2 ⟨fun e => e.1.elim0⟩, range_eq_empty_iff.2 ⟨fun e => e.1.elim0⟩]

end BrunnianSanity

end TangleB
