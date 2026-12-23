/-
Tests of the diagrams of permutations of coloured strands.
-/
import Canon.Lemmas.BorderedFloer.Inversions
import Canon.Lemmas.KLR.BasisGraded
import Canon.Published3.KLR.PermutationDiagram

/-!
# Tests of the diagrams of permutations of coloured strands

* The degree: the identity has the degree `0`, the crossing of two neighbours the degree
  `-i_a · i_(a+1)`; in the algebra `R(ν)` the product of crossings along a reduced word of `w` has
  the degree of the diagram of `w`. For the graph with one edge, the three crossings of strands with
  the colours `i, j, i` have the degree `0`.
* The diagrams with the fewest crossings: exactly one in each class of permutations with the same
  colours at the bottom and at the top, and it has the fewest inversions.
-/

namespace Published3.KLR.PermutationDiagramSanity

open Garside.Perm (invCount inversions mem_inversions)

variable {I : Type*} {n : ℕ}

/-- The diagram without crossings has the degree `0`. -/
theorem diagramDegree_one (c : I → I → ℤ) (i : Fin n → I) : diagramDegree c i 1 = 0 := by
  rw [diagramDegree, neg_eq_zero]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h := (Finset.mem_filter.1 hp).2
  exact absurd h.2 (lt_asymm h.1)

/-- The degree of the crossing of two neighbouring strands. -/
theorem diagramDegree_swap (c : I → I → ℤ) (i : Fin n → I) {a b : Fin n} (h : b.1 = a.1 + 1) :
    diagramDegree c i (Equiv.swap a b) = -c (i a) (i b) := by
  have hab : a < b := by rw [Fin.lt_def]; omega
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ Equiv.swap a b p.2 < Equiv.swap a b p.1) = {(a, b)} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, ?_⟩,
      fun p hp => ?_⟩
    · rwa [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · obtain ⟨h2, h3⟩ := (Finset.mem_filter.1 hp).2
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h3
      refine Prod.ext ?_ ?_ <;> split_ifs at h3 <;>
        simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
  rw [diagramDegree, h1, Finset.sum_singleton]

/-- In the algebra `R(ν)` the product of the crossings along a reduced word, on the strands with the
colours `i`, has the degree of the diagram of the permutation of the word. -/
theorem tauWord_mul_idem_mem_grading {k : Type*} [CommRing k] (c : I → I → ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I} {l : List ℕ}
    (hl : invCount (KLRAlgebra.wordPerm (Multiset.card ν) l) = l.length) (i : KLRAlgebra.Seq ν) :
    KLRAlgebra.tauWord Q l * KLRAlgebra.idem Q i ∈ KLRAlgebra.grading c Q ν
      (diagramDegree c i (KLRAlgebra.wordPerm (Multiset.card ν) l)) := by
  have h := KLRAlgebra.tauWord_mul_idem_mem_grading Q c hl i
  rwa [KLRAlgebra.invPairing_eq_sum_inversions] at h

/-- For the graph with one edge between two vertices, the degrees of the diagram of the longest
permutation of three strands: with the colours `i, j, i` it is `0`, with the colours `i, i, j` as
well, and with one colour it is `-6`. -/
theorem diagramDegree_three :
    diagramDegree (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![0, 1, 0] Fin.revPerm = 0 ∧
      diagramDegree (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![0, 0, 1] Fin.revPerm = 0 ∧
        diagramDegree (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) ![0, 0, 0] Fin.revPerm = -6 := by
  decide

/-- For a permutation that is not an involution the colours are those at the bottom. -/
theorem diagramDegree_cycle :
    diagramDegree (fun x y : Fin 3 => (x : ℤ) + 3 * y) ![0, 1, 2] (finRotate 3) = -13 := by
  decide

/-- Exchanging the ends of two crossing strands lowers the number of crossings. -/
private theorem invCount_mul_swap_lt {w : Equiv.Perm (Fin n)} {a b : Fin n} (h : a < b)
    (hw : w b < w a) : invCount (w * Equiv.swap a b) < invCount w := by
  have h1 : ∀ v : Equiv.Perm (Fin n),
      BorderedFloer.inversions (fun m => (v m : ℕ) + 1) = inversions v := fun v => by
    refine Finset.ext fun p => ?_
    rw [BorderedFloer.mem_inversions, mem_inversions, Fin.lt_def, Fin.lt_def]
    omega
  have h2 := BorderedFloer.card_inversions_swap_lt (v := fun m => (w m : ℕ) + 1) (p := (a, b))
    (by rw [h1, mem_inversions]; exact ⟨h, hw⟩)
  rw [h1] at h2
  exact (congrArg Finset.card (h1 (w * Equiv.swap a b))).symm.trans_lt h2

/-- A permutation that is no minimal diagram has more crossings than another one with the same
colours at the bottom and at the top. -/
private theorem exists_lt_of_not_isMinimalDiagram {i : Fin n → I} {w : Equiv.Perm (Fin n)}
    (h : ¬ IsMinimalDiagram i w) :
    ∃ g : Equiv.Perm (Fin n), i ∘ g = i ∧ invCount (w * g) < invCount w := by
  simp only [IsMinimalDiagram, not_forall, not_lt] at h
  obtain ⟨a, b, hab, hi, hw⟩ := h
  refine ⟨Equiv.swap a b, funext fun m => ?_, invCount_mul_swap_lt hab
    (lt_of_le_of_ne hw fun h => hab.ne' (w.injective h))⟩
  rw [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hi]
  · rw [h2, hi]
  · rfl

/-- Two minimal diagrams with the same colours at the bottom and at the top are equal. -/
private theorem eq_one_of_isMinimalDiagram {i : Fin n → I} {w g : Equiv.Perm (Fin n)} (hg : i ∘ g = i)
    (h1 : IsMinimalDiagram i w) (h2 : IsMinimalDiagram i (w * g)) : g = 1 := by
  have hg' : ∀ m, i (g m) = i m := fun m => congrFun hg m
  have hlt : ∀ a b, i a = i b → a < b → g a < g b := fun a b hi hab => by
    have h3 := h2 a b hab hi
    rcases lt_trichotomy (g a) (g b) with h | h | h
    · exact h
    · exact absurd (g.injective h) hab.ne
    · exact absurd (h1 _ _ h (by rw [hg', hg', hi])) (lt_asymm h3)
  refine Equiv.ext fun m => ?_
  let S := {x : Fin n // i x = i m}
  let e : S ≃o S :=
    StrictMono.orderIsoOfSurjective (fun x : S => (⟨g x.1, (hg' x.1).trans x.2⟩ : S))
      (fun x y hxy => hlt x.1 y.1 (x.2.trans y.2.symm) hxy)
      (fun y => ⟨⟨g.symm y.1, by
        rw [← hg' (g.symm y.1), Equiv.apply_symm_apply]; exact y.2⟩,
          Subtype.ext (g.apply_symm_apply y.1)⟩)
  have he : e = OrderIso.refl S := Subsingleton.elim _ _
  exact congrArg Subtype.val (DFunLike.congr_fun he ⟨m, rfl⟩)

/-- The minimal diagrams are those with the fewest crossings among all diagrams with the same
colours at the bottom and at the top. -/
theorem isMinimalDiagram_iff {i : Fin n → I} {w : Equiv.Perm (Fin n)} :
    IsMinimalDiagram i w ↔
      ∀ g : Equiv.Perm (Fin n), i ∘ g = i → invCount w ≤ invCount (w * g) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · suffices H : ∀ (N : ℕ) (g : Equiv.Perm (Fin n)), i ∘ g = i → invCount (w * g) = N →
        invCount w ≤ N from fun g hg => H _ g hg rfl
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      rintro g hg rfl
      by_cases hwg : IsMinimalDiagram i (w * g)
      · rw [eq_one_of_isMinimalDiagram hg h hwg, mul_one]
      · obtain ⟨g', hg', hlt⟩ := exists_lt_of_not_isMinimalDiagram hwg
        rw [mul_assoc] at hlt
        exact (ih _ hlt (g * g') (by rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hg, hg'])
          rfl).trans hlt.le
  · by_contra hw
    obtain ⟨g, hg, hlt⟩ := exists_lt_of_not_isMinimalDiagram hw
    exact absurd (h g hg) (not_le.2 hlt)

/-- For every permutation there is exactly one minimal diagram with the same colours at the bottom
and at the top. -/
theorem existsUnique_isMinimalDiagram (i : Fin n → I) (w : Equiv.Perm (Fin n)) :
    ∃! g : Equiv.Perm (Fin n), i ∘ g = i ∧ IsMinimalDiagram i (w * g) := by
  classical
  obtain ⟨g, hg, hmin⟩ := (Finset.univ.filter fun g : Equiv.Perm (Fin n) => i ∘ g = i).exists_min_image
    (fun g => invCount (w * g)) ⟨1, by simp⟩
  have hg := (Finset.mem_filter.1 hg).2
  have hwg : IsMinimalDiagram i (w * g) := isMinimalDiagram_iff.2 fun g' hg' => by
    rw [mul_assoc]
    exact hmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hg, hg']⟩)
  refine ⟨g, ⟨hg, hwg⟩, fun g' ⟨hg', hwg'⟩ => ?_⟩
  have h1 : i ∘ (g⁻¹ * g' : Equiv.Perm (Fin n)) = i := by
    have h2 : i ∘ (g⁻¹ : Equiv.Perm (Fin n)) = i := by
      conv_lhs => rw [← hg]
      rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
        Function.comp_id]
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h2, hg']
  have h3 := eq_one_of_isMinimalDiagram h1 hwg (by rwa [mul_assoc, mul_inv_cancel_left])
  exact (inv_mul_eq_one.1 h3).symm

/-- With different colours every permutation is minimal, with one colour only the identity. -/
theorem isMinimalDiagram_examples (w : Equiv.Perm (Fin n)) :
    IsMinimalDiagram (id : Fin n → Fin n) w ∧
      (IsMinimalDiagram (fun _ : Fin n => (0 : ℕ)) w ↔ w = 1) := by
  refine ⟨fun a b hab h => absurd h hab.ne, fun h => ?_, ?_⟩
  · exact eq_one_of_isMinimalDiagram (i := fun _ : Fin n => (0 : ℕ)) (w := 1) (g := w) rfl
      (fun a b hab _ => hab) (by rwa [one_mul])
  · rintro rfl a b hab -
    exact hab

/-- The rotation of three strands lets the first two strands run side by side across the third one:
it is minimal when these two have the same colour, and not when the first and the last do. -/
theorem isMinimalDiagram_finRotate : IsMinimalDiagram (![0, 0, 1] : Fin 3 → ℕ) (finRotate 3) ∧
    ¬ IsMinimalDiagram (![0, 1, 0] : Fin 3 → ℕ) (finRotate 3) := by
  unfold IsMinimalDiagram
  decide

end Published3.KLR.PermutationDiagramSanity
