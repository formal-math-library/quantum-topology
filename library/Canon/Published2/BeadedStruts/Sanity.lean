import Canon.FiniteTypeFoundations.JacobiCategory.DiagramAlgebra
import Canon.FiniteTypeFoundations.LMOFunctor.OpenDiagrams
import Canon.Lemmas.Links2.ColouredDiagrams
import Canon.Published2.BeadedStruts
import Mathlib.Logic.Equiv.Bool

/-!
# Tests of struts with beads

* A strut without hair is the strut, and a strut with one hair is the tripod.
* Seen from the other end, a strut with `n` hairs changes by the sign `(-1) ^ n`. So the bead `f` in
  one direction is the bead `f (-h)` in the other.
* For constant beads the sum is half the combination of struts of a matrix. For a Hermitian matrix
  of beads it has each strut between two different colours once, and half of each strut with twice
  the same colour.
-/

noncomputable section

namespace Published2.BeadedStruts.Sanity

open Jacobi Jacobi.TangleDiagram OpenJacobi SmallDiagram FiniteTypeFoundations

variable {C : Type} [DecidableEq C]

section diagrams

variable {k : Type*} [CommRing k] (i j : C)

/-- The colour of a leg: `i` at the start, `j` at the end, and `none` at a hair. -/
theorem site_hairyStrut (n : ℕ) (l : Bool ⊕ Fin n) :
    (hairyStrut i j n).site l = l.elim (fun e => some (if e then j else i)) fun _ => none :=
  site_eq_of_mem _ (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ l, rfl⟩) :
    l ∈ (hairyStrut i j n).legs _)

/-- A strut without hair is the strut. -/
theorem of_hairyStrut_zero :
    ColouredSpace.of k (hairyStrut i j 0) = ColouredSpace.of k (strandChord (some i) (some j)) := by
  refine TangleSpace.of_eq_of_site (D := hairyStrut i j 0) (E := strandChord (some i) (some j))
    (Equiv.equivOfIsEmpty (Fin 0) Empty)
    ((Equiv.sumEmpty Bool (Fin 0)).trans finTwoEquiv.symm) ?_ fun l => ?_
  · rintro (⟨v, -⟩ | (_ | _) | v) <;> first | exact v.elim0 | rfl
  · refine (site_strandChord _ _ _).trans (Eq.trans ?_ (site_hairyStrut i j 0 l).symm)
    rcases l with (_ | _) | v <;> first | exact v.elim0 | rfl

/-- A strut with one hair is the tripod with the legs at the hair, the end and the start, in this
cyclic order. -/
theorem of_hairyStrut_one :
    ColouredSpace.of k (hairyStrut i j 1) =
      ColouredSpace.of k (strandTripod none (some j) (some i)) := by
  let g : Bool ⊕ Fin 1 ≃ Fin 3 :=
    { toFun := Sum.elim (fun e => if e then 1 else 2) fun _ => 0
      invFun := ![Sum.inr 0, Sum.inl true, Sum.inl false]
      left_inv := by decide
      right_inv := by decide }
  refine TangleSpace.of_eq_of_site (D := hairyStrut i j 1)
    (E := strandTripod none (some j) (some i)) (Equiv.ofUnique (Fin 1) Unit) g ?_ fun l => ?_
  · rintro (⟨(v : Fin 1), a⟩ | (_ | _) | (v : Fin 1))
    · obtain rfl := Subsingleton.elim v 0
      fin_cases a <;> rfl
    · rfl
    · rfl
    · obtain rfl := Subsingleton.elim v 0
      rfl
  · refine (site_strandTripod _ _ _ _).trans (Eq.trans ?_ (site_hairyStrut i j 1 l).symm)
    rcases l with (_ | _) | v <;> rfl

/-- The half-edges seen from the other end of the edge. -/
def reversed (n : ℕ) : HairyEdge.Half n → HairyEdge.Half n
  | Sum.inl (v, a) => Sum.inl (v.rev, Equiv.swap 1 2 a)
  | Sum.inr (Sum.inl e) => Sum.inr (Sum.inl !e)
  | Sum.inr (Sum.inr v) => Sum.inr (Sum.inr v.rev)

/-- Reversing the edge exchanges the halves of its pieces. -/
theorem reversed_start {n : ℕ} (p : Fin (n + 1)) :
    reversed n (HairyEdge.start p) = HairyEdge.stop p.rev := by
  cases p using Fin.cases with
  | zero =>
    rw [Fin.rev_zero, HairyEdge.stop_last]
    rfl
  | succ v =>
    rw [Fin.rev_succ, HairyEdge.stop_castSucc]
    rfl

/-- Reversing the edge exchanges the halves of its pieces. -/
theorem reversed_stop {n : ℕ} (p : Fin (n + 1)) :
    reversed n (HairyEdge.stop p) = HairyEdge.start p.rev := by
  cases p using Fin.lastCases with
  | last =>
    rw [HairyEdge.stop_last, Fin.rev_last]
    rfl
  | cast v =>
    rw [HairyEdge.stop_castSucc, Fin.rev_castSucc]
    rfl

/-- Reversing the edge keeps the edges of the graph. -/
theorem other_reversed {n : ℕ} (x : HairyEdge.Half n) :
    HairyEdge.other (reversed n x) = reversed n (HairyEdge.other x) := by
  have h1 : ∀ p : Fin (n + 1), HairyEdge.other (reversed n (HairyEdge.start p)) =
      reversed n (HairyEdge.other (HairyEdge.start p)) := fun p => by
    rw [reversed_start, HairyEdge.other_stop, HairyEdge.other_start, reversed_stop]
  have h2 : ∀ p : Fin (n + 1), HairyEdge.other (reversed n (HairyEdge.stop p)) =
      reversed n (HairyEdge.other (HairyEdge.stop p)) := fun p => by
    rw [reversed_stop, HairyEdge.other_start, HairyEdge.other_stop, reversed_start]
  match x with
  | Sum.inl (v, 0) => rfl
  | Sum.inl (v, 1) => exact h1 v.succ
  | Sum.inl (v, 2) => simpa using h2 v.castSucc
  | Sum.inr (Sum.inr v) => rfl
  | Sum.inr (Sum.inl false) => exact h1 0
  | Sum.inr (Sum.inl true) => simpa using h2 (Fin.last n)

/-- Seen from the other end, the hairs stand on the other side: each of them changes the sign. -/
theorem of_hairyStrut_swap (n : ℕ) :
    ColouredSpace.of k (hairyStrut j i n) =
      (-1) ^ n • ColouredSpace.of k (hairyStrut i j n) := by
  have h := TangleSpace.of_mirror (k := k) (κ := fun _ => SiteKind.asterisk) (hairyStrut i j n)
  rw [show Fintype.card (hairyStrut i j n).V = n from Fintype.card_fin n] at h
  refine Eq.trans ?_ h
  let e : HairyEdge.Half n ≃ HairyEdge.Half n :=
    halfEdgeEquiv Fin.revPerm (Equiv.sumCongr Equiv.boolNot Fin.revPerm)
  have he : ∀ y, (hairyStrut i j n).flipPerm Finset.univ.toList (reversed n y) = e y := by
    rintro (⟨v, a⟩ | (l | v))
    · exact ((hairyStrut i j n).flipPerm_univ_inl v.rev _).trans
        (congrArg (fun a => Sum.inl (v.rev, a)) (Equiv.swap_apply_self 1 2 a))
    · exact (hairyStrut i j n).flipPerm_inr _ _
    · exact (hairyStrut i j n).flipPerm_inr _ _
  refine TangleSpace.of_eq_of_site (D := hairyStrut j i n) (E := (hairyStrut i j n).mirror)
    Fin.revPerm (Equiv.sumCongr Equiv.boolNot Fin.revPerm) (fun x => ?_) fun l => ?_
  · refine Eq.trans ?_ ((congrArg _ (other_reversed x)).trans (he _))
    rcases x with ⟨v, a⟩ | (l | v)
    · exact mirror_pair_inl (hairyStrut i j n) v.rev a
    · exact mirror_pair_inr (hairyStrut i j n) _
    · exact mirror_pair_inr (hairyStrut i j n) _
  · refine (site_eq_of_mem (hairyStrut i j n).mirror
      (mem_legs_site (hairyStrut i j n) _)).trans ((site_hairyStrut i j n _).trans
        (Eq.trans ?_ (site_hairyStrut j i n l).symm))
    rcases l with (_ | _) | v <;> rfl

/-! ### Beads -/

/-- A bead has no term of degree zero: the strut itself has degree one. -/
theorem component_zero_beadedStrut (f : PowerSeries k) :
    GradedCompletion.component _ 0 (beadedStrut i j f) = 0 :=
  PowerSeries.coeff_zero_X_mul _

/-- The term `fₙ h ^ n` of the bead stands for `fₙ` times the strut with `n` hairs. -/
theorem component_succ_beadedStrut (f : PowerSeries k) (n : ℕ) :
    GradedCompletion.component _ (n + 1) (beadedStrut i j f) =
      PowerSeries.coeff n f • ColouredSpace.of k (hairyStrut i j n) :=
  (PowerSeries.coeff_succ_X_mul _ _).trans (PowerSeries.coeff_mk _ _)

/-- The bead `f` from `i` to `j` is the bead `f (-h)` from `j` to `i`. -/
theorem beadedStrut_swap (f : PowerSeries k) :
    beadedStrut j i (PowerSeries.evalNegHom f) = beadedStrut i j f := by
  refine GradedCompletion.ext fun d => ?_
  cases d with
  | zero => rw [component_zero_beadedStrut, component_zero_beadedStrut]
  | succ n =>
    rw [component_succ_beadedStrut, component_succ_beadedStrut, of_hairyStrut_swap i j n,
      PowerSeries.evalNegHom, PowerSeries.coeff_rescale, ← Int.cast_smul_eq_zsmul k, smul_smul]
    congr 1
    rw [Int.cast_pow, Int.cast_neg, Int.cast_one, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]

end diagrams

/-! ### Matrices of beads -/

section matrix

variable {k : Type*} [Field k] [CharZero k] [Fintype C]

/-- The terms of the quadratic part. -/
theorem component_succ_strutSum (D : Matrix C C (PowerSeries k)) (n : ℕ) :
    GradedCompletion.component _ (n + 1) (strutSum D) =
      (2 : k)⁻¹ • ∑ i, ∑ j,
        PowerSeries.coeff n (D i j) • ColouredSpace.of k (hairyStrut i j n) := by
  simp only [strutSum, map_smul, map_sum, component_succ_beadedStrut]

/-- For a Hermitian matrix of beads the quadratic part has every strut between two different colours
once, and half of every strut with twice the same colour. -/
theorem strutSum_of_hermitian {m : ℕ} (D : Matrix (Fin m) (Fin m) (PowerSeries k))
    (hD : ∀ i j, D j i = PowerSeries.evalNegHom (D i j)) :
    strutSum D = (∑ i, ∑ j ∈ Finset.Ioi i, beadedStrut i j (D i j)) +
      (2 : k)⁻¹ • ∑ i, beadedStrut i i (D i i) := by
  have h : ∀ i j, beadedStrut j i (D j i) = beadedStrut i j (D i j) := fun i j => by
    rw [hD i j, beadedStrut_swap]
  have h2 : ∑ i, ∑ j, beadedStrut i j (D i j) =
      ∑ i, beadedStrut i i (D i i) + (2 : k) • ∑ i, ∑ j ∈ Finset.Ioi i, beadedStrut i j (D i j) :=
    calc ∑ i, ∑ j, beadedStrut i j (D i j)
      _ = ∑ i, (beadedStrut i i (D i i) + ∑ j ∈ {i}ᶜ, beadedStrut j i (D j i)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_congr rfl fun j _ => h i j, Fintype.sum_eq_add_sum_compl i]
      _ = ∑ i, beadedStrut i i (D i i) +
            ∑ i, ∑ j ∈ Finset.Ioi i, (beadedStrut j i (D j i) + beadedStrut i j (D i j)) := by
        rw [Finset.sum_add_distrib,
          Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag fun i j => beadedStrut i j (D i j)]
      _ = _ := by simp only [h, ← two_smul k, Finset.smul_sum]
  rw [strutSum, h2, smul_add, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, add_comm]

/-- The diagrams with coloured legs among those that may have components without legs. -/
def toDiagrams (S : Type) : ColouredSpace ℚ S →ₗ[ℚ] DiagramSpace ℚ S :=
  ofOpenSpace S

/-- For constant beads the quadratic part is half the combination of struts of the matrix. -/
theorem toDiagrams_component_one_strutSum (A : Matrix C C ℚ) :
    toDiagrams (Option C) (GradedCompletion.component _ 1 (strutSum (A.map PowerSeries.C))) =
      (2 : ℚ)⁻¹ • DiagramSpace.recolour ℚ some (DiagramSpace.strutsOfMatrix ℚ A) := by
  have h : ∀ i j : C, toDiagrams (Option C) (ColouredSpace.of ℚ (hairyStrut i j 0)) =
      DiagramSpace.recolour ℚ some (DiagramSpace.strut ℚ i j) := fun i j => by
    rw [of_hairyStrut_zero]
    refine (ofOpenSpace_of _).trans (Eq.trans ?_ (DiagramSpace.recolour_of _ _ _).symm)
    refine congrArg (DiagramSpace.of ℚ strut.graph) (funext fun l => ?_)
    refine (site_strandChord _ _ l).trans ?_
    fin_cases l <;> rfl
  simp only [component_succ_strutSum, DiagramSpace.strutsOfMatrix, map_smul, map_sum, h,
    Matrix.map_apply, PowerSeries.coeff_zero_C]

/-- One colour and the bead `1`: half the strut. -/
theorem component_one_strutSum_one :
    GradedCompletion.component _ 1 (strutSum (1 : Matrix Unit Unit (PowerSeries ℚ))) =
      (2 : ℚ)⁻¹ • ColouredSpace.of ℚ (strandChord (some ()) (some ())) := by
  rw [component_succ_strutSum, Fintype.sum_unique, Fintype.sum_unique, of_hairyStrut_zero,
    Matrix.one_apply_eq, PowerSeries.coeff_zero_one, one_smul]

end matrix

end Published2.BeadedStruts.Sanity

end
