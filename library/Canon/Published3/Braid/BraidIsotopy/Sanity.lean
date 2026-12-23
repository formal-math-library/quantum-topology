import Canon.Published3.Braid.BraidIsotopy
import Canon.Knot.Transverse.BraidAxis.Sanity
import Canon.Lemmas.Braid.ClosedBraid.SigmaUnknot
import Canon.Lemmas.Checks.Knot.GeometricBraidClasses

/-!
# Tests of braid isotopy

* On closed braids about the axis it is an equivalence relation, finer than equivalence of links.
* Closed braids that represent braids on the same number of strands are braid isotopic exactly when
  these braids are conjugate, and braid isotopic links represent the same braids.
* All round circles about the axis are braid isotopic.
* The closures of the generator of `B₂`, of its inverse and of the braid on one strand are all
  trivial knots, and no two of them are braid isotopic.
-/

namespace Published3

open Knot Knot.Link Braid
open scoped Manifold ContDiff

namespace BraidIsotopySanity

variable {m n : ℕ} {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- Property. A link is braid isotopic to itself exactly when it is a closed braid about the
axis. -/
theorem isBraidIsotopic_self_iff : IsBraidIsotopic L L ↔ L.IsClosedBraidAboutAxis := by
  refine ⟨?_, fun h => IsBraided.braidIsotopic_refl h⟩
  rintro ⟨σ, F, -, -, h1, h⟩
  exact h1 ▸ h 1

/-- Property. Braid isotopy is symmetric. -/
theorem isBraidIsotopic_symm (h : IsBraidIsotopic L L') : IsBraidIsotopic L' L :=
  BraidIsotopic.symm h

/-- Property. Braid isotopy is transitive. -/
theorem isBraidIsotopic_trans (h : IsBraidIsotopic L L') (h' : IsBraidIsotopic L' L'') :
    IsBraidIsotopic L L'' :=
  BraidIsotopic.trans h h'

/-- Property. Braid isotopic links are equivalent oriented links. -/
theorem equivalent_of_isBraidIsotopic (h : IsBraidIsotopic L L') : L.Equivalent L' := by
  obtain ⟨σ, F, hF, h0, h1, -⟩ := h
  exact ⟨σ, F, hF, h0, h1⟩

/-- Property. The numbering of the components of a closed braid plays no role. -/
theorem isBraidIsotopic_reindex (h : L.IsClosedBraidAboutAxis) (σ : Equiv.Perm (Fin m)) :
    IsBraidIsotopic L (L.reindex σ) :=
  ⟨σ, fun _ => L.reindex σ, isSmoothFamily_const _, rfl, rfl, fun _ i t => h (σ i) t⟩

/-- Property. Braid isotopic links represent the same braids. -/
theorem representsBraid_iff_of_isBraidIsotopic (h : IsBraidIsotopic L L')
    (β : BraidGroup n) : L.RepresentsBraid β ↔ L'.RepresentsBraid β := by
  have key : ∀ {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}, IsBraidIsotopic K K' →
      K'.RepresentsBraid β → K.RepresentsBraid β := by
    rintro K K' ⟨σ, hσ⟩ h'
    have h1 := BraidAxisSanity.representsBraid_reindex
      (BraidAxisSanity.representsBraid_of_joinedThrough h' hσ) σ⁻¹
    rwa [reindex_reindex, mul_inv_cancel, reindex_one] at h1
  exact ⟨key (isBraidIsotopic_symm h), key h⟩

/-- Property (Morton's theorem). Two closed braids that represent the braids `β` and `β'` on `n`
strands are braid isotopic exactly when `β` and `β'` are conjugate in the braid group. -/
theorem isBraidIsotopic_iff_isConj {β β' : BraidGroup n} (h : L.RepresentsBraid β)
    (h' : L'.RepresentsBraid β') : IsBraidIsotopic L L' ↔ IsConj β β' :=
  ⟨fun e => (Checks.GeometricBraid.exists_braidIsotopic_iff_isConj h h').1 ⟨rfl, e⟩,
    fun e => ((Checks.GeometricBraid.exists_braidIsotopic_iff_isConj h h').2 e).2⟩

/-- Example. Every circle `(c + r cos t, r sin t, a sin t)` that winds round the axis is braid
isotopic to the unit circle of the plane. -/
theorem isBraidIsotopic_inclinedCircle (c r a : ℝ) (hr : 0 < r) (hc : |c| < r) :
    IsBraidIsotopic (inclinedCircle c r a hr.ne') Knot.unknot := by
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, |(1 - u) * c| < (1 - u) * r + u := fun u hu => by
    rw [abs_mul, abs_of_nonneg (by linarith [hu.2])]
    rcases hu.2.lt_or_eq with h | rfl
    · nlinarith [hu.1]
    · norm_num
  have hpos' : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - u) * r + u := fun u hu =>
    (abs_nonneg _).trans_lt (hpos u hu)
  rw [← inclinedCircle_eq_unknot]
  refine braidIsotopic_of_joinedThrough
    (joinedThrough_of_curveFamily _ _
      (fun u _ => inclinedCurve ((1 - u) * c) ((1 - u) * r + u) ((1 - u) * a))
      (fun _ => contDiff_inclinedCurve (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
      (fun u hu i => (inclinedCircle _ _ ((1 - u) * a) (hpos' u hu).ne').periodic i)
      (fun u hu i => (inclinedCircle _ _ ((1 - u) * a) (hpos' u hu).ne').deriv_ne_zero i)
      (fun u hu i j s t => (inclinedCircle _ _ ((1 - u) * a) (hpos' u hu).ne').injective)
      (fun u hu K hK => ?_) (fun i t => ?_) (fun i t => ?_))
  · rw [show K = inclinedCircle _ _ ((1 - u) * a) (hpos' u hu).ne' from Link.ext hK]
    exact BraidAxisSanity.isClosedBraidAboutAxis_inclinedCircle _ _ _ (hpos' u hu) (hpos u hu)
  · norm_num
  · norm_num

/-- Non-example. The closures of the generator of `B₂` and of its inverse are both isotopic to the
unit circle, but they are not braid isotopic. -/
theorem exists_not_isBraidIsotopic : ∃ C C' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
    C.RepresentsBraid (BraidGroup.σ 0 : BraidGroup 2) ∧
      C'.RepresentsBraid (BraidGroup.σ 0 : BraidGroup 2)⁻¹ ∧
      C.IsotopicB C' ∧ ¬ IsBraidIsotopic C C' := by
  obtain ⟨C, hC, h⟩ := ClosedBraid.exists_isClosedBraidFrom_singleton_isotopicB_unknot true
  obtain ⟨C', hC', h'⟩ := ClosedBraid.exists_isClosedBraidFrom_singleton_isotopicB_unknot false
  have e : C.RepresentsBraid (BraidGroup.σ 0 : BraidGroup 2) :=
    BraidAxisSanity.representsBraid_of_isClosedBraid ⟨_, hC⟩
  have e' : C'.RepresentsBraid (BraidGroup.σ 0 : BraidGroup 2)⁻¹ :=
    BraidAxisSanity.representsBraid_of_isClosedBraid ⟨_, hC'⟩
  exact ⟨C, C', e, e', h.symm.trans h', fun i =>
    BraidAxisSanity.not_representsBraid_σ_and_inv
      ((representsBraid_iff_of_isBraidIsotopic i _).1 e) e'⟩

/-- Non-example. A trivial knot that is a closed braid on two strands is not braid isotopic to the
unit circle, which turns only once about the axis. -/
theorem not_isBraidIsotopic_unknot {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {β : BraidGroup 2} (h : C.RepresentsBraid β) : ¬ IsBraidIsotopic Knot.unknot C := fun i =>
  absurd (BraidAxisSanity.strands_unique BraidAxisSanity.representsBraid_unknot
    ((representsBraid_iff_of_isBraidIsotopic i _).2 h)) (by norm_num)

/-- Non-example. A circle beside the axis is not braid isotopic to any link. -/
theorem not_isBraidIsotopic_beside (C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ IsBraidIsotopic (inclinedCircle 3 1 0 one_ne_zero) C := fun h =>
  BraidAxisSanity.not_isClosedBraidAboutAxis_beside
    (isBraidIsotopic_self_iff.1 (isBraidIsotopic_trans h (isBraidIsotopic_symm h)))

end BraidIsotopySanity

end Published3
