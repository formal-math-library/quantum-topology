import Canon.WFoam.HorizontalAssociator
import Canon.Lemmas.WFoam.HorizontalAssociator
import Canon.Lemmas.WFoam.Structure.Components
import Canon.Lemmas.WFoam.Translate.AssociatorSign
import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.KashiwaraVergne.Associator
import Canon.Lemmas.KashiwaraVergne.Subst
import Canon.Lemmas.KZAssociator.Drinfeld
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for horizontal chord associators

The associator of Knizhnik and Zamolodchikov gives one over `ℂ`, and with a series also every
series that differs from it by a four-term relation is one. Every one has constant term `1`, no
term of degree one and, in degree two, the class of `-[t¹², t²³] / 24`; the series `0`, `1` and a
single chord are none; the Drinfeld associator of one is unique, and at the derivations of the
infinitesimal braids one takes the value `Ψ^{1,2,3}` of it. Each one is non-degenerate (deleting a
strand leaves `1`) and mirror skew-symmetric (reversing the strands gives the inverse).

The sign in degree two is that of the source: its twist equation and its associator equation have a
common solution for every horizontal chord associator, and the associator equation has none for a
series with another coefficient. Drinfeld's associators, whose pentagon has its factors in the
other order, are the inverses.
-/

namespace WFoamB.HorizontalAssociatorSanity

open KV KV.Ass
open GradedCompletion (component)
open FreeAlgebra (gradedPart)

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The value of a term of a series is the sum over the words of its degree. -/
theorem lift_component {n : ℕ} {A : Type*} [Ring A] [Algebra K A] (y : Fin n → A) (d : ℕ)
    (f : Ass K (Fin n)) :
    FreeAlgebra.lift K y (component (gradedPart K (Fin n)) d f) =
      ∑ v : Fin d → Fin n, coeff (List.ofFn v) f • ((List.ofFn v).map y).prod := by
  refine (StrandWords.map_eq_sum_repr (FreeAlgebra.lift K y).toLinearMap
    (Ass.component_mem d f)).trans (Finset.sum_congr rfl fun v _ => ?_)
  rw [AlgHom.toLinearMap_apply, FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply,
    FreeMonoid.toList_ofList, map_list_prod, List.map_map, coeff_eq_repr_component,
    List.length_ofFn]
  rw [show FreeAlgebra.lift K y ∘ FreeAlgebra.ι K = y from
    funext fun i => FreeAlgebra.lift_ι_apply y i]

/-- Over `ℂ` a horizontal chord associator exists: that of Knizhnik and Zamolodchikov. -/
theorem exists_isHorizontalChordAssociator_complex :
    ∃ Φ : Ass ℂ (Fin 3), IsHorizontalChordAssociator Φ :=
  ⟨_, .of_subst (isDrinfeldAssociator_subst_swap_smul (μ := 2 * (Real.pi : ℂ) * Complex.I)
    (by simp [Real.pi_ne_zero]) Associator.isDrinfeldAssociator_phi)⟩

/-- The series `Ψ(t¹², t²³)` of a Drinfeld associator is one. -/
theorem isHorizontalChordAssociator_subst {Ψ : Ass K (Fin 2)} (hΨ : IsDrinfeldAssociator Ψ) :
    IsHorizontalChordAssociator (subst ![gen 0, gen 2] Ψ : Ass K (Fin 3)) :=
  .of_subst hΨ

/-- The same over `ℂ`. -/
theorem isHorizontalChordAssociator_subst_complex (Ψ : Ass ℂ (Fin 2))
    (hΨ : IsDrinfeldAssociator Ψ) :
    IsHorizontalChordAssociator (subst ![gen 0, gen 2] Ψ : Ass ℂ (Fin 3)) :=
  .of_subst hΨ

/-- A series that differs from one by the relation `[t¹², t¹³ + t²³]` is one. -/
theorem add_fourTerm {Φ : Ass K (Fin 3)} (h : IsHorizontalChordAssociator Φ) :
    IsHorizontalChordAssociator
      (Φ + (gen 0 * (gen 1 + gen 2) - (gen 1 + gen 2) * gen 0) : Ass K (Fin 3)) := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h
  refine ⟨Ψ, hΨ, fun d => ?_⟩
  rw [← hΦ d, map_add, map_add, add_eq_left]
  have e : (gen 0 * (gen 1 + gen 2) - (gen 1 + gen 2) * gen 0 : Ass K (Fin 3)) =
      FreeAlgebra.lift K gen
        (FreeAlgebra.ι K (0 : Fin 3) * (FreeAlgebra.ι K 1 + FreeAlgebra.ι K 2) -
        (FreeAlgebra.ι K 1 + FreeAlgebra.ι K 2) * FreeAlgebra.ι K 0) := by simp
  have hm : ∀ x : Fin 3, FreeAlgebra.ι K x ∈ gradedPart K (Fin 3) 1 := fun x =>
    KV.ι_mem_gradedPart_one x
  rw [e, Ass.component_lift_gen_of_mem (Submodule.sub_mem _
    (SetLike.mul_mem_graded (hm 0) (Submodule.add_mem _ (hm 1) (hm 2)))
    (SetLike.mul_mem_graded (Submodule.add_mem _ (hm 1) (hm 2)) (hm 0)))]
  split_ifs
  · simp only [map_sub, map_mul, map_add, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact sub_eq_zero.2
      (ChordDiagram.HorizontalAlgebra.chord_mul_add (0 : Fin 3) 1 2 _ _ _)
  · exact map_zero _

/-- The same over `ℂ`. -/
theorem add_fourTerm_complex (Φ : Ass ℂ (Fin 3)) (h : IsHorizontalChordAssociator Φ) :
    IsHorizontalChordAssociator
      (Φ + (gen 0 * (gen 1 + gen 2) - (gen 1 + gen 2) * gen 0) : Ass ℂ (Fin 3)) :=
  add_fourTerm h

/-- The constant term is `1`. -/
theorem coeff_nil {Φ : Ass K (Fin 3)} (h : IsHorizontalChordAssociator Φ) :
    coeff [] Φ = 1 := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h
  have e := lift_eq_of_lift_chord_eq hΦ (A := K) (y := 0) (fun a => Commute.all _ _) 0
  simp only [lift_component, Fintype.sum_unique, List.ofFn_zero, List.map_nil, List.prod_nil,
    smul_eq_mul, mul_one] at e
  rw [e, hΨ.1.1]

/-- There is no term of degree one. -/
theorem coeff_letter {Φ : Ass K (Fin 3)} (h : IsHorizontalChordAssociator Φ) (i : Fin 3) :
    coeff [i] Φ = 0 := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h
  have e := lift_eq_of_lift_chord_eq hΦ (A := K) (y := Pi.single i 1) (fun a => Commute.all _ _) 1
  simp only [lift_component, ← (Equiv.funUnique (Fin 1) _).symm.sum_comp] at e
  fin_cases i <;> simpa [Fin.sum_univ_three, hΨ.coeff_letter] using e

/-- In degree two the coefficient of `t¹²t²³`, once `t¹³` is rewritten as the central sum of the
chords less the other two, is `-1 / 24`. -/
theorem coeff_t12_t23 {Φ : Ass K (Fin 3)} (h : IsHorizontalChordAssociator Φ) :
    coeff [0, 2] Φ - coeff [0, 1] Φ - coeff [1, 2] Φ + coeff [1, 1] Φ = -(1 / 24) := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h
  let a : Matrix (Fin 3) (Fin 3) K := Matrix.single 0 1 1
  let b : Matrix (Fin 3) (Fin 3) K := Matrix.single 1 2 1
  have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 2)
    (lift_eq_of_lift_chord_eq hΦ (y := ![a, -a - b, b]) (fun x => by
      have : (![a, -a - b, b] 0 + ![a, -a - b, b] 1 + ![a, -a - b, b] 2 :
          Matrix (Fin 3) (Fin 3) K) = 0 := by
        simp [sub_eq_add_neg, add_comm]
      rw [this]
      exact Commute.zero_right _) 2)
  simp only [lift_component] at e
  simp [← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_three, Fin.sum_univ_two, a, b, Matrix.single, Matrix.mul_apply, hΨ.coeff_AB] at e
  linear_combination e

/-- The same over `ℂ`. -/
theorem coeff_t12_t23_complex (Φ : Ass ℂ (Fin 3)) (h : IsHorizontalChordAssociator Φ) :
    coeff [0, 2] Φ - coeff [0, 1] Φ - coeff [1, 2] Φ + coeff [1, 1] Φ = -(1 / 24) :=
  coeff_t12_t23 h

/-- The Drinfeld associator of a horizontal chord associator is the value at `(A, -A - B, B)`,
so it is unique. -/
theorem exists_lift_component_eq {Φ : Ass K (Fin 3)} (h : IsHorizontalChordAssociator Φ) :
    ∃ Ψ : Ass K (Fin 2), IsDrinfeldAssociator Ψ ∧ ∀ d,
      FreeAlgebra.lift K ![FreeAlgebra.ι K (0 : Fin 2), -FreeAlgebra.ι K 0 - FreeAlgebra.ι K 1,
          FreeAlgebra.ι K 1] (component (gradedPart K (Fin 3)) d Φ) =
        component (gradedPart K (Fin 2)) d Ψ := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h
  refine ⟨Ψ, hΨ, fun d => ?_⟩
  rw [lift_eq_of_lift_chord_eq hΦ fun x => ?_]
  · exact AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun y => by fin_cases y <;> simp) :
      FreeAlgebra.lift K _ = AlgHom.id K (FreeAlgebra K (Fin 2))) _
  · simp [sub_eq_add_neg, add_comm]

/-- The series `0` is no horizontal chord associator. -/
theorem not_isHorizontalChordAssociator_zero :
    ¬ IsHorizontalChordAssociator (0 : Ass K (Fin 3)) := fun h => by
  simpa using coeff_nil h

/-- The series `1`, the value without chords, is no horizontal chord associator. -/
theorem not_isHorizontalChordAssociator_one :
    ¬ IsHorizontalChordAssociator (1 : Ass K (Fin 3)) := fun h => by
  simpa [coeff_one] using coeff_t12_t23 h

/-- A single chord is no horizontal chord associator. -/
theorem not_isHorizontalChordAssociator_gen (i : Fin 3) :
    ¬ IsHorizontalChordAssociator (gen i : Ass K (Fin 3)) := fun h => by
  simpa [coeff_gen] using coeff_nil h

/-- At the derivations of the infinitesimal braids on three strands a horizontal chord
associator takes the value `Ψ^{1,2,3}` of its Drinfeld associator. -/
theorem exists_opEval_eq_assocAut {Φ : Ass K (Fin 3)} (h : IsHorizontalChordAssociator Φ) :
    ∃ Ψ, IsDrinfeldAssociator Ψ ∧
      opEval Φ ![tupleDer (infBraid K 3 0 1), tupleDer (infBraid K 3 0 2),
        tupleDer (infBraid K 3 1 2)] = assocAut Ψ 0 1 2 := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h
  exact ⟨Ψ, hΨ, opEval_eq_assocAut_of_lift_chord_eq hΦ⟩

/-- For every horizontal chord associator the twist equation (17) and the associator equation (19) of
the source have a common solution among the solutions of the Kashiwara–Vergne equations. -/
theorem exists_isSolution_isAssociatorSolution {Φ : Ass K (Fin 3)}
    (h : IsHorizontalChordAssociator Φ) :
    ∃ u : tder K 2, IsSolution u ∧ IsTwistSolution u ∧ IsAssociatorSolution Φ u :=
  (exists_normalised_isSolution h).imp fun _ hu => ⟨hu.1, hu.2.1, hu.2.2.1⟩

/-- The sign of the term of degree two is that of the source: a group-like series `Ψ(t¹², t²³)`
without terms of degree one for which the associator equation has a normalised solution begins with
`1 - [t¹², t²³] / 24`. -/
theorem coeff_AB_eq_of_isAssociatorSolution {Ψ : Ass K (Fin 2)} (hΨ : Ass.IsGroupLike Ψ)
    (hl : ∀ i, coeff [i] Ψ = 0) {u : tder K 2} (hu : IsSolution u)
    (h1 : component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0)
    (h : IsAssociatorSolution (subst ![gen 0, gen 2] Ψ) u) : coeff [0, 1] Ψ = -(1 / 24) :=
  coeff_AB_of_isAssociatorSolution hΨ hl hu h1 h

/-- An associator `Ψ` of Drinfeld, whose pentagon has its factors in the other order, gives the
horizontal chord associator `Ψ(t²³, t¹²)`, the inverse of `Ψ(t¹², t²³)`. -/
theorem isHorizontalChordAssociator_subst_swap {Ψ : Ass K (Fin 2)}
    (h : Associator.IsDrinfeldAssociator (1 : K) Ψ) :
    IsHorizontalChordAssociator (subst ![gen 2, gen 0] Ψ : Ass K (Fin 3)) := by
  have h1 := isDrinfeldAssociator_subst_swap_smul one_ne_zero h
  rw [inv_one, one_smul, one_smul] at h1
  have e := IsHorizontalChordAssociator.of_subst h1
  rw [subst_subst _ _ fun x => by fin_cases x <;> simp [coeff_gen]] at e
  convert e using 3
  funext x
  fin_cases x <;> simp [subst_gen_of_coeff_nil, coeff_gen]

/-- Modulo the relations of horizontal chords the term of degree two of the reversed series, which
is the inverse, is `[t¹², t²³] / 24`: the sign of the inverse associator, for which the pentagon
reads in the other order. -/
theorem coeff_t23_t12 {Φ : Ass K (Fin 3)} (h : IsHorizontalChordAssociator Φ) :
    coeff [2, 0] Φ - coeff [2, 1] Φ - coeff [1, 0] Φ + coeff [1, 1] Φ = 1 / 24 := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h
  let a : Matrix (Fin 3) (Fin 3) K := Matrix.single 1 2 1
  let b : Matrix (Fin 3) (Fin 3) K := Matrix.single 0 1 1
  have hba : coeff [1, 0] Ψ = 1 / 24 := by
    have h1 := hΨ.1.coeff_add_coeff 0 1
    rw [hΨ.coeff_letter 0, zero_mul, hΨ.coeff_AB] at h1
    linear_combination h1
  have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 2)
    (lift_eq_of_lift_chord_eq hΦ (y := ![a, -a - b, b]) (fun x => by
      have : (![a, -a - b, b] 0 + ![a, -a - b, b] 1 + ![a, -a - b, b] 2 :
          Matrix (Fin 3) (Fin 3) K) = 0 := by
        simp [sub_eq_add_neg, add_comm]
      rw [this]
      exact Commute.zero_right _) 2)
  simp only [lift_component] at e
  simp [← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_three, Fin.sum_univ_two, a, b, Matrix.single, Matrix.mul_apply, hba] at e
  linear_combination e

omit [CharZero K] in
/-- The value of a horizontal chord associator at three elements, each commuting with their sum, is
the value of its Drinfeld associator at the first and the third. -/
theorem mk_lift_eq_eval {Φ : Ass K (Fin 3)} {Ψ : Ass K (Fin 2)}
    (hΦ : ∀ d, FreeAlgebra.lift K ![ChordDiagram.HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide),
        ChordDiagram.HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide),
        ChordDiagram.HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)]
          (component (gradedPart K (Fin 3)) d Φ) =
      FreeAlgebra.lift K ![ChordDiagram.HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide),
        ChordDiagram.HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)]
          (component (gradedPart K (Fin 2)) d Ψ))
    {A : Type*} [Ring A] [Algebra K A] {y : Fin 3 → A}
    (hy : ∀ a, Commute (y a) (y 0 + y 1 + y 2)) :
    PowerSeries.mk (fun d => FreeAlgebra.lift K y (component (gradedPart K (Fin 3)) d Φ)) =
      Associator.eval Ψ (y 0) (y 2) := by
  ext d
  rw [PowerSeries.coeff_mk, coeff_eval, lift_eq_of_lift_chord_eq hΦ hy]

/-- A horizontal chord associator is non-degenerate: deleting any of the three strands kills two
of the chords, and what is left is `1`. -/
theorem nondegenerate {Φ : Ass K (Fin 3)} (h : IsHorizontalChordAssociator Φ) {A : Type*}
    [Ring A] [Algebra K A] (z : A) (i : Fin 3) :
    PowerSeries.mk (fun d =>
      FreeAlgebra.lift K (Pi.single i z) (component (gradedPart K (Fin 3)) d Φ)) = 1 := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h
  rw [mk_lift_eq_eval hΦ fun a => by fin_cases i <;> fin_cases a <;> simp [Commute.refl]]
  fin_cases i
  · simpa using eval_left_zero hΨ.1 (hΨ.coeff_letter 0) z
  · simpa using eval_left_zero hΨ.1 (hΨ.coeff_letter 0) (0 : A)
  · simpa using eval_zero_right hΨ.1 (hΨ.coeff_letter 1) z

/-- The same over `ℂ`, in the commutative algebra `ℂ`. -/
theorem nondegenerate_complex (Φ : Ass ℂ (Fin 3)) (h : IsHorizontalChordAssociator Φ) (z : ℂ)
    (i : Fin 3) :
    PowerSeries.mk (fun d =>
      FreeAlgebra.lift ℂ (Pi.single i z) (component (gradedPart ℂ (Fin 3)) d Φ)) = 1 :=
  nondegenerate h z i

/-- A horizontal chord associator is mirror skew-symmetric: reversing the order of the strands,
which exchanges `t¹²` and `t²³`, gives the inverse. -/
theorem mirror_skew_symmetric {Φ : Ass K (Fin 3)} (h : IsHorizontalChordAssociator Φ) {A : Type*}
    [Ring A] [Algebra K A] (y : Fin 3 → A) (hy : ∀ a, Commute (y a) (y 0 + y 1 + y 2)) :
    PowerSeries.mk (fun d =>
        FreeAlgebra.lift K ![y 2, y 1, y 0] (component (gradedPart K (Fin 3)) d Φ)) *
      PowerSeries.mk (fun d => FreeAlgebra.lift K y (component (gradedPart K (Fin 3)) d Φ)) =
      1 := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h
  have hy' : ∀ a, Commute (![y 2, y 1, y 0] a)
      (![y 2, y 1, y 0] 0 + ![y 2, y 1, y 0] 1 + ![y 2, y 1, y 0] 2) := fun a => by
    rw [show ![y 2, y 1, y 0] 0 + ![y 2, y 1, y 0] 1 + ![y 2, y 1, y 0] 2 = y 0 + y 1 + y 2 by
      simp; abel]
    fin_cases a <;> simp [hy]
  rw [mk_lift_eq_eval hΦ hy', mk_lift_eq_eval hΦ hy]
  have h1 := congrArg (PowerSeries.map (FreeAlgebra.lift K ![y 0, y 2]).toRingHom)
    ((subst_swap_mul_eq_one_iff Ψ).1 hΨ.2.1)
  rw [map_mul, map_one, map_eval, map_eval] at h1
  simpa using h1

end WFoamB.HorizontalAssociatorSanity
