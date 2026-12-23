import Canon.Published3.Khovanov.SpringerTori

/-!
# Tests for the Springer fibre as a union of products of two-spheres

The lines of a flag are lines, the first one is the image of the first member of the flag, and two
consecutive lines are orthogonal exactly when the flag jumps over a full preimage of the nilpotent
operator. The point of a line is computed from a unit vector, and orthogonal lines have antipodal
points.

For `n = 1` the operator is zero and a flag is a line `L` of `ℂ²`: its two lines are `L` and the
orthogonal line. The line of the first basis vector is the north pole of the sphere, so the two
points are the north and the south pole, and twice the north pole in Khovanov's space. -/

noncomputable section

open Khovanov Khovanov.SpringerFibre Module

namespace Published3

namespace SpringerToriSanity

variable {n : ℕ}

/-- The subspaces `springerLine V i` are lines. -/
theorem finrank_springerLine (V : SpringerFibre (twoBlockNilpotent n)) (i : Fin (2 * n)) :
    finrank ℂ (springerLine V i) = 1 :=
  finrank_map_eval V i.2

/-- The first line is the image of the first member of the flag. -/
theorem springerLine_zero (V : SpringerFibre (twoBlockNilpotent n)) (h : 0 < 2 * n) :
    springerLine V ⟨0, h⟩ = (V.space 1).map (eval n) := by
  have h0 : V.space 0 = ⊥ := Submodule.finrank_eq_zero.1 (finrank_space_of_le V (Nat.zero_le _))
  show (V.space 1 ⊓ (V.space 0)ᗮ).map (eval n) = _
  rw [h0, Submodule.bot_orthogonal_eq_top, inf_top_eq]

/-- Two consecutive lines are orthogonal exactly when the member two steps further is the preimage
of the first one under the nilpotent operator (Cautis and Kamnitzer, Theorem 2.1). -/
theorem springerLine_succ_eq_orthogonal_iff (V : SpringerFibre (twoBlockNilpotent n)) {i : ℕ}
    (h : i + 1 < 2 * n) :
    springerLine V ⟨i + 1, h⟩ = (springerLine V ⟨i, by omega⟩)ᗮ ↔
      V.space (i + 2) = (V.space i).comap (twoBlockNilpotent n) := by
  have hn : n ≤ 2 * n := by omega
  have hw : ∀ {k : ℕ}, k ≤ 2 * n →
      flag (2 * n) (lineWord (lineAt V) k) = (V.space k).map (extend n (2 * n)) :=
    flag_lineWord fun _ => rfl
  have h2 := hw (k := i + 2) (by omega)
  rw [lineWord_succ _ h, lineWord_succ _ (by omega : i < 2 * n)] at h2
  have hp := flag_perp_cons (N := 2 * n) (l := lineAt V ⟨i, by omega⟩)
    (x := lineWord (lineAt V) i) (by simp [length_lineWord]; omega)
  have hc : (((V.space i).map (extend n (2 * n))).comap (lower (2 * n))).comap
      (extend n (2 * n)) = (V.space i).comap (twoBlockNilpotent n) := by
    ext w
    rw [Submodule.mem_comap, Submodule.mem_comap, lower_extend hn]
    refine ⟨fun ⟨v, hv, e⟩ => ?_, fun hw => Submodule.mem_map_of_mem hw⟩
    rw [Submodule.mem_comap, ← (extend_injective hn e : v = twoBlockNilpotent n w)]
    exact hv
  rw [hw (by omega)] at hp
  constructor
  · intro e
    have e' : lineAt V ⟨i + 1, h⟩ = perp (lineAt V ⟨i, by omega⟩) := Line.ext e
    rw [e', hp] at h2
    rw [← hc, h2, Submodule.comap_map_eq_of_injective (extend_injective hn)]
  · intro e
    refine congrArg Line.carrier (flag_cons_injective (N := 2 * n) (l := lineAt V ⟨i + 1, h⟩)
      (l' := perp (lineAt V ⟨i, by omega⟩))
      (x := lineAt V ⟨i, by omega⟩ :: lineWord (lineAt V) i)
      (by simp [length_lineWord]; omega) (Submodule.eq_of_le_of_finrank_eq ?_ ?_))
    · rw [h2, hp, e, ← hc]
      exact Submodule.map_comap_le _ _
    · rw [finrank_flag (by simp [length_lineWord]; omega),
        finrank_flag (by simp [length_lineWord]; omega)]
      rfl

/-- The point of the line of a unit vector. -/
theorem linePoint_span {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    linePoint (ℂ ∙ v) = WithLp.toLp 2 ![2 * (v 0 * star (v 1)).re, 2 * (v 0 * star (v 1)).im,
      ‖v 0‖ ^ 2 - ‖v 1‖ ^ 2] := by
  refine (bloch_ofUnit ⟨v, mem_sphere_zero_iff_norm.2 hv⟩).trans ?_
  simp [Complex.normSq_eq_norm_sq]
  ring

/-- Orthogonal lines have antipodal points. -/
theorem linePoint_orthogonal {l : Submodule ℂ (EuclideanSpace ℂ (Fin 2))} (hl : finrank ℂ l = 1) :
    linePoint lᗮ = -linePoint l :=
  congrArg Subtype.val (lineHomeomorphSphere_perp ⟨l, hl⟩)

/-- Every point of the unit sphere is the point of exactly one line. -/
theorem existsUnique_linePoint_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    ∃! l : Submodule ℂ (EuclideanSpace ℂ (Fin 2)), finrank ℂ l = 1 ∧ linePoint l = x := by
  obtain ⟨l, hl⟩ := bloch_surjective ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
  exact ⟨l.carrier, ⟨l.finrank_eq, hl⟩, fun l' h' => congrArg Line.carrier
    (bloch_injective (a₁ := ⟨l', h'.1⟩) (h'.2.trans hl.symm))⟩

/-- For `n = 1` the nilpotent operator is zero. -/
theorem twoBlockNilpotent_one : twoBlockNilpotent 1 = 0 := by
  ext w p
  simp [twoBlockNilpotent]

/-- The flag `0 < L < ℂ²` of the Springer fibre for `n = 1`, where `L` is spanned by the first basis
vector. -/
def poleFlag : SpringerFibre (twoBlockNilpotent 1) :=
  ⟨fun k => if k = 0 then ⊥ else if k = 1 then ℂ ∙ EuclideanSpace.single (0, 0) 1 else ⊤, by
    have hd : finrank ℂ (EuclideanSpace ℂ (Fin 2 × Fin 1)) = 2 := by simp
    refine ⟨fun k => ?_, monotone_nat_of_le_succ fun k => ?_, fun k => ?_⟩
    · rcases k with _ | _ | k
      · simp
      · rw [hd]
        exact finrank_span_singleton (by simp)
      · exact (finrank_top ℂ _).trans (by rw [hd, min_eq_right (by omega)])
    · rcases k with _ | _ | k <;> simp
    · rw [twoBlockNilpotent_one, Submodule.map_zero]
      exact bot_le⟩

/-- The first line of this flag is spanned by the first basis vector of `ℂ²`. -/
theorem springerLine_poleFlag_zero :
    springerLine poleFlag 0 = ℂ ∙ EuclideanSpace.single 0 1 := by
  refine (springerLine_zero poleFlag (by omega)).trans ?_
  show (ℂ ∙ EuclideanSpace.single ((0 : Fin 2), (0 : Fin 1)) (1 : ℂ)).map (eval 1) = _
  rw [Submodule.map_span, Set.image_singleton]
  refine congrArg (fun v => ℂ ∙ v) ?_
  ext a
  fin_cases a <;> simp [eval_apply]

/-- The second line of this flag is orthogonal to the first one. -/
theorem springerLine_poleFlag_one :
    springerLine poleFlag 1 = (springerLine poleFlag 0)ᗮ := by
  refine (springerLine_succ_eq_orthogonal_iff poleFlag (i := 0) (by omega)).2 ?_
  refine (space_eq_top poleFlag le_rfl).trans (eq_top_iff.2 fun w _ => ?_).symm
  have h : twoBlockNilpotent 1 w = 0 := congrArg (· w) twoBlockNilpotent_one
  rw [Submodule.mem_comap, h]
  exact zero_mem _

/-- The north pole of the two-sphere. -/
abbrev northPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The points of this flag are the north pole and the south pole. -/
theorem springerAntidiagonalHomeomorph_poleFlag :
    (springerAntidiagonalHomeomorph 1 poleFlag).1 = ![northPole, -northPole] := by
  have h : linePoint (springerLine poleFlag 0) = EuclideanSpace.single 2 1 := by
    rw [springerLine_poleFlag_zero, linePoint_span (by simp)]
    ext i
    fin_cases i <;> simp
  funext i
  fin_cases i
  · exact Subtype.ext h
  · refine Subtype.ext ?_
    show linePoint (springerLine poleFlag 1) = -EuclideanSpace.single 2 1
    rw [springerLine_poleFlag_one, linePoint_orthogonal (finrank_springerLine _ _), h]

/-- The map to `S̃` keeps the points with even numbers, counted from `0`. -/
theorem antidiagonalHomeomorph_apply_of_even (x : sphereAntidiagonals n) {i : Fin (2 * n)}
    (h : Even (i : ℕ)) : (antidiagonalHomeomorph n x).1 i = x.1 i := by
  simp [antidiagonalHomeomorph, h]

/-- The map to `S̃` replaces the points with odd numbers by the antipodal ones. -/
theorem antidiagonalHomeomorph_apply_of_odd (x : sphereAntidiagonals n) {i : Fin (2 * n)}
    (h : Odd (i : ℕ)) : (antidiagonalHomeomorph n x).1 i = -x.1 i := by
  simp [antidiagonalHomeomorph, Nat.not_even_iff_odd.2 h]

/-- In `S̃` the flag has twice the north pole. -/
theorem springerDiagonalHomeomorph_poleFlag :
    (springerDiagonalHomeomorph 1 poleFlag).1 = ![northPole, northPole] := by
  have h := springerAntidiagonalHomeomorph_poleFlag
  funext i
  fin_cases i
  · exact (antidiagonalHomeomorph_apply_of_even _ (by simp)).trans (congrFun h 0)
  · exact (antidiagonalHomeomorph_apply_of_odd _ (by simp)).trans
      ((congrArg Neg.neg (congrFun h 1)).trans (neg_neg _))

end SpringerToriSanity

end Published3

end
