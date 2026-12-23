import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.AntipodeWords
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.Halves
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData

/-!
# The antipode on the two halves of the integral and of the dual lattice

The anti-automorphism of `f` that fixes the generators keeps the integral form and the lattice
dual to it. Hence `K ν * S` maps the span over `ℤ[v, v⁻¹]` of the `E^(n)` of degree `ν`, and that
of the `(q; q)_n E^(n)`, into itself, and `K (-ν) * S` maps those of the `F^(m) K_m` into
themselves times `K (-2 ν)`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 5.2 and 5.5.

## Main results

* `Canon.NegativeHalf.rev_pbwHalf_mem_span`, `halfScale_smul_rev_pbwHalf_mem_span`: the reversal.
* `Canon.FormalQuantumGroup.IsStandardData.twistedAntipode_pbwE_mem`,
  `exists_twistedAntipode_pbwF_eq`: the two halves.
-/

noncomputable section

open scoped LaurentPolynomial
open Canon.RootDatum.TriangularModel (Pos)

namespace Canon

variable {I : Type*} {D : CartanDatum I} {w : List I}

namespace NegativeHalf

/-- The reversal of a monomial is in the span of the monomials over `ℤ[q, q⁻¹]`. -/
theorem rev_pbwHalf_mem_span (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (n : Fin w.length → ℕ) :
    rev D (pbwHalf D w n) ∈ Submodule.span ℤ[T;T⁻¹] (Set.range (pbwHalf D w)) := by
  obtain ⟨P, hP, -, hspan⟩ := exists_integral_pbwBasis hD hw
  obtain rfl : P = pbwHalf D w := funext fun l ↦ eq_pbwHalf hD hw.1 (hP l)
  obtain ⟨c, hc, he⟩ := hspan _ (rev_mem_integralForm (pbwHalf_mem_integralForm hD hw.1 n))
  rw [← he, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  obtain ⟨p, hp⟩ := hc l
  dsimp only
  rw [← hp, ← laurent_smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

/-- The reversal of a scaled monomial is in the span of the scaled monomials. -/
theorem halfScale_smul_rev_pbwHalf_mem_span (hD : D.IsFiniteType) (hw : D.IsLongestWord w)
    (n : Fin w.length → ℕ) :
    halfScale D n • rev D (pbwHalf D w n) ∈
      Submodule.span ℤ[T;T⁻¹] (Set.range fun l ↦ halfScale D l • pbwHalf D w l) := by
  refine (mem_dualForm_iff hD hw).1 fun y hy ↦ ?_
  rw [laurent_smul_def, ← map_smul, ← laurent_smul_def, form_rev_left]
  exact halfScale_smul_pbwHalf_mem_dualForm hD hw n _ (rev_mem_integralForm hy)

end NegativeHalf

namespace FormalQuantumGroup

open NegativeHalf (pbwHalf halfScale barPos)
open QuantumGroup (posHom negHom)

variable [Fintype I] [DecidableEq I] {d : I → ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- Semilinear maps into the extension take a span over `ℤ[q, q⁻¹]` into a lattice that receives
its generators. -/
theorem exists_toLaurent_eq_of_mem_span {ι : Type*}
    (S : Submodule ↥formalParameterHom.range (FormalQuantumGroup D.a d))
    (G : NegativeHalf D →+ LaurentExtension D.a d)
    (hG : ∀ c x, G (c • x) = genericScalar ℂ (barQ c) • G x) (g : ι → NegativeHalf D)
    (hg : ∀ l, ∃ y ∈ S, G (g l) = toLaurent D.a d y) {x : NegativeHalf D}
    (hx : x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range g)) :
    ∃ y ∈ S, G x = toLaurent D.a d y := by
  induction hx using Submodule.span_induction with
  | mem z hz => obtain ⟨l, rfl⟩ := hz; exact hg l
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy, ea⟩ := ha
    obtain ⟨z, hz, eb⟩ := hb
    exact ⟨y + z, add_mem hy hz, by rw [map_add, ea, eb, map_add]⟩
  | smul p z _ hz =>
    obtain ⟨y, hy, e⟩ := hz
    obtain ⟨r, hr⟩ :=
      exists_genericScalar_eq (NegativeHalf.barQ_mem_integralLaurent ⟨p, rfl⟩)
    exact ⟨r • y, Submodule.smul_mem _ _ hy, by
      rw [NegativeHalf.laurent_smul_def, hG, e, hr, Subring.smul_def, toLaurent_smul]⟩

variable (a : (Fin w.length → ℕ) → ℤ[T;T⁻¹])
  (hbar : ∀ n, ∃ u ∈ laurentUnits, barQ (integralLaurentHom (a n)) =
    (u : RatFunc ℚ) * integralLaurentHom (a n))
  (hrev : ∀ n, a n • NegativeHalf.rev D (pbwHalf D w n) ∈
    Submodule.span ℤ[T;T⁻¹] (Set.range fun l ↦ a l • pbwHalf D w l))
  (h : IsStandardData D d w)

include hbar hrev in
/-- `K ν * S` on the span of the `a_n E^(n)`. -/
theorem IsStandardData.twistedAntipode_pbwE_mem (n : Fin w.length → ℕ) :
    twistedAntipode h.symmetric (∑ r, n r • D.wordRoot w r) 0
        (formalParameterHom (a n) • pbwMonomial D d w 0 0 n) ∈
      Submodule.span ↥formalParameterHom.range
        (Set.range fun l ↦ formalParameterHom (a l) • pbwMonomial D d w 0 0 l) := by
  classical
  set ν := ∑ r, n r • D.wordRoot w r
  set ψ := (twistedAntipode h.symmetric ν 0).baseChange (LaurentSeries ℂ)
  set c := formalParameterHom (reversalScalar D 1 ν) with hc
  have key : ∀ x ∈ Pos.degreePart D qVar ν,
      ψ (genericHom h.coe_scaling (posHom D qVar x)) =
        algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) c •
          genericHom h.coe_scaling (posHom D qVar (Pos.rev D qVar x)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, hv, rfl⟩ := hz
      have hE : ∀ u : List I, genericHom h.coe_scaling
          (posHom D qVar (u.map (RootDatum.TriangularModel.theta D qVar)).prod) =
            toLaurent D.a d (u.map (E D.a d)).prod := fun u ↦ by
        simp [map_list_prod, Function.comp_def]
      have hr : Pos.rev D qVar (v.map (RootDatum.TriangularModel.theta D qVar)).prod =
          (v.reverse.map (RootDatum.TriangularModel.theta D qVar)).prod := by
        clear hv
        induction v with
        | nil => simp
        | cons i v ih => simp [ih]
      rw [hr, hE, hE, ← toLaurent_smul, hc, ← hv,
        ← twistedAntipode_E_word h.symmetric h.coe_scaling, hv]
      exact LinearMap.baseChange_tmul ..
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy, smul_add]
    | smul r x _ hx =>
      simp only [map_smul, genericHom_smul, hx]
      exact smul_comm ..
  let G : NegativeHalf D →+ LaurentExtension D.a d :=
    ((genericHom h.coe_scaling).comp
      ((posHom D qVar).toRingHom.comp (barPos D))).toAddMonoidHom
  have hGapply : ∀ x, G x = genericHom h.coe_scaling (posHom D qVar (barPos D x)) := fun _ ↦ rfl
  have hG : ∀ r x, G (r • x) = genericScalar ℂ (barQ r) • G x := fun r x ↦ by
    rw [hGapply, hGapply, NegativeHalf.barPos_smul, map_smul, genericHom_smul]
  have hp : ∀ l, G (pbwHalf D w l) = toLaurent D.a d (pbwMonomial D d w 0 0 l) := fun l ↦ by
    rw [hGapply, ← NegativeHalf.barEmbedding_eq_posHom,
      NegativeHalf.barEmbedding_pbwHalf h.isFiniteType h.isLongestWord.1, genericHom_pbwDividedE]
  obtain ⟨y, hy, ey⟩ := exists_toLaurent_eq_of_mem_span
    (Submodule.span ↥formalParameterHom.range
      (Set.range fun l ↦ formalParameterHom (a l) • pbwMonomial D d w 0 0 l)) G hG
    (fun l ↦ a l • pbwHalf D w l) (fun l ↦ by
      obtain ⟨u, hu, e⟩ := hbar l
      obtain ⟨r, hr⟩ := exists_genericScalar_eq (coe_mem_integralLaurent hu)
      refine ⟨r • (formalParameterHom (a l) • pbwMonomial D d w 0 0 l),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩), ?_⟩
      rw [NegativeHalf.laurent_smul_def, hG, hp, e, map_mul, hr,
        genericScalar_integralLaurentHom, Subring.smul_def, toLaurent_smul, toLaurent_smul,
        smul_smul]
      rfl) (hrev n)
  obtain ⟨u, hu, e⟩ := hbar n
  obtain ⟨r, hr⟩ := exists_genericScalar_eq (coe_mem_integralLaurent (inv_mem hu))
  convert Submodule.smul_mem _ r (Submodule.smul_mem _
    (⟨c, RingHom.mem_range.2 ⟨_, hc.symm⟩⟩ : ↥formalParameterHom.range) hy) using 1
  apply h.toLaurent_injective
  rw [map_smul (twistedAntipode _ _ _), Subring.smul_def, Subring.smul_def, toLaurent_smul,
    toLaurent_smul, toLaurent_smul, ← ey, NegativeHalf.laurent_smul_def, hG, e, map_mul,
    hGapply, NegativeHalf.barPos_rev, ← hr]
  have hk := key _ (NegativeHalf.barPos_pbwHalf_mem_degreePart h.isFiniteType h.isLongestWord.1 n)
  rw [← hGapply, hp] at hk
  rw [show toLaurent D.a d (twistedAntipode h.symmetric ν 0 (pbwMonomial D d w 0 0 n)) =
    ψ (toLaurent D.a d (pbwMonomial D d w 0 0 n)) from (LinearMap.baseChange_tmul ..).symm, hk,
    genericScalar_integralLaurentHom, smul_smul, smul_smul, smul_smul]
  congr 1
  have hcancel : genericScalar ℂ ((u⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) * genericScalar ℂ u = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hc' : algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)
      (formalParameterHom (a n)) = algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)
      (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ)) (vParam ℂ) (a n)) := rfl
  dsimp only
  rw [hc']
  linear_combination (-(algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) c *
    algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)
      (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ)) (vParam ℂ) (a n)))) * hcancel

include hbar hrev in
/-- `K (-ν) * S` on the span of the `a_m F^(m) K_m`. -/
theorem IsStandardData.exists_twistedAntipode_pbwF_eq (m : Fin w.length → ℕ) :
    ∃ y ∈ Submodule.span ↥formalParameterHom.range
        (Set.range fun l ↦ formalParameterHom (a l) • pbwMonomial D d w l 0 0),
      twistedAntipode h.symmetric (-∑ r, m r • D.wordRoot w r) 0
          (formalParameterHom (a m) • pbwMonomial D d w m 0 0) =
        y * K D.a d (-(2 • ∑ r, m r • D.wordRoot w r)) := by
  classical
  set ν := ∑ r, m r • D.wordRoot w r
  set ψ := (twistedAntipode h.symmetric (-(2 • ν)) ν).baseChange (LaurentSeries ℂ)
  set c := formalParameterHom (reversalScalar D (-1) ν * LaurentPolynomial.T (D.form ν ν)) with hc
  have key : ∀ x ∈ Pos.degreePart D qVar ν,
      ψ (genericHom h.coe_scaling (negHom D qVar x)) =
        algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) c •
          genericHom h.coe_scaling (negHom D qVar (Pos.rev D qVar x)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, hv, rfl⟩ := hz
      have hF : ∀ u : List I, genericHom h.coe_scaling
          (negHom D qVar (u.map (RootDatum.TriangularModel.theta D qVar)).prod) =
            toLaurent D.a d (u.map (F D.a d)).prod := fun u ↦ by
        simp [map_list_prod, Function.comp_def]
      have hr : Pos.rev D qVar (v.map (RootDatum.TriangularModel.theta D qVar)).prod =
          (v.reverse.map (RootDatum.TriangularModel.theta D qVar)).prod := by
        clear hv
        induction v with
        | nil => simp
        | cons i v ih => simp [ih]
      rw [hr, hF, hF, ← toLaurent_smul, hc, ← hv,
        ← twistedAntipode_F_word h.symmetric h.coe_scaling, hv]
      exact LinearMap.baseChange_tmul ..
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy, smul_add]
    | smul r x _ hx =>
      simp only [map_smul, genericHom_smul, hx]
      exact smul_comm ..
  let G : NegativeHalf D →+ LaurentExtension D.a d :=
    { toFun := fun x ↦ genericHom h.coe_scaling
        (negHom D qVar (Pos.degreeProj D qVar ν (barPos D x)) * QuantumGroup.K ν)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_mul] }
  have hGapply : ∀ x, G x = genericHom h.coe_scaling
      (negHom D qVar (Pos.degreeProj D qVar ν (barPos D x)) * QuantumGroup.K ν) := fun _ ↦ rfl
  have hG : ∀ r x, G (r • x) = genericScalar ℂ (barQ r) • G x := fun r x ↦ by
    rw [hGapply, hGapply, NegativeHalf.barPos_smul, map_smul, map_smul, smul_mul_assoc,
      genericHom_smul]
  have hF : ∀ l, ∃ u ∈ laurentUnits, negHom D qVar (barPos D (pbwHalf D w l)) =
      ((u : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        QuantumGroup.pbwDividedF D.rootLattice qVar w l := fun l ↦ by
    obtain ⟨u, hu, e⟩ :=
      QuantumGroup.exists_pbwDividedF_eq_flipHom h.isFiniteType h.isLongestWord.1 l
    refine ⟨u⁻¹, inv_mem hu, ?_⟩
    rw [e, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
      ← NegativeHalf.barEmbedding_pbwHalf h.isFiniteType h.isLongestWord.1,
      NegativeHalf.barEmbedding_eq_posHom, QuantumGroup.flipHom_posHom]
  obtain ⟨y, hy, ey⟩ := exists_toLaurent_eq_of_mem_span
    (Submodule.span ↥formalParameterHom.range
      (Set.range fun l ↦ formalParameterHom (a l) • pbwMonomial D d w l 0 0)) G hG
    (fun l ↦ a l • pbwHalf D w l) (fun l ↦ by
      have hl := NegativeHalf.barPos_pbwHalf_mem_degreePart h.isFiniteType h.isLongestWord.1 l
      by_cases hdeg : ∑ r, l r • D.wordRoot w r = ν
      · obtain ⟨u, hu, e⟩ := hbar l
        obtain ⟨u', hu', e'⟩ := hF l
        obtain ⟨r, hr⟩ := exists_genericScalar_eq (coe_mem_integralLaurent (mul_mem hu hu'))
        refine ⟨r • (formalParameterHom (a l) • pbwMonomial D d w l 0 0),
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩), ?_⟩
        rw [NegativeHalf.laurent_smul_def, hG, hGapply, Pos.degreeProj_of_mem (hdeg ▸ hl), e',
          smul_mul_assoc, genericHom_smul, ← hdeg, genericHom_pbwDividedF, e, Subring.smul_def,
          toLaurent_smul, toLaurent_smul, ← hr, Units.val_mul, map_mul, map_mul,
          genericScalar_integralLaurentHom, smul_smul, smul_smul]
        congr 1
        rw [mul_right_comm]
        rfl
      · exact ⟨0, zero_mem _, by
          rw [NegativeHalf.laurent_smul_def, hG, hGapply, Pos.degreeProj_of_mem_ne hl hdeg]
          simp⟩) (hrev m)
  have hm := NegativeHalf.barPos_pbwHalf_mem_degreePart h.isFiniteType h.isLongestWord.1 m
  obtain ⟨u, hu, e⟩ := hbar m
  obtain ⟨u', hu', e'⟩ := hF m
  obtain ⟨r, hr⟩ := exists_genericScalar_eq (coe_mem_integralLaurent (inv_mem (mul_mem hu hu')))
  refine ⟨_, Submodule.smul_mem _ r (Submodule.smul_mem _
    (⟨c, RingHom.mem_range.2 ⟨_, hc.symm⟩⟩ : ↥formalParameterHom.range) hy), ?_⟩
  set p := pbwMonomial D d w m 0 0 with hp
  have hσ : twistedAntipode h.symmetric (-ν) 0 p =
      twistedAntipode h.symmetric (-(2 • ν)) ν (p * K D.a d (-ν)) * K D.a d ν *
        K D.a d (-(2 • ν)) := by
    simp only [twistedAntipode_apply, map_mul, MulOpposite.unop_mul, antipodeHom_K, neg_neg,
      K_zero_eq_one, mul_one, two_nsmul, neg_add]
    rw [← mul_assoc (K D.a d (-ν + -ν)), K_mul_K, mul_assoc _ (K D.a d ν) (K D.a d ν),
      K_mul_K, mul_assoc _ (K D.a d (ν + ν)), K_mul_K,
      show -ν + -ν + ν = -ν by abel, show ν + ν + (-ν + -ν) = 0 by abel, K_zero_eq_one, mul_one]
  rw [map_smul, hσ, ← smul_mul_assoc, ← smul_mul_assoc]
  congr 1
  apply h.toLaurent_injective
  have hpK : toLaurent D.a d (p * K D.a d (-ν)) = genericScalar ℂ ((u'⁻¹ : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) • genericHom h.coe_scaling (negHom D qVar (barPos D (pbwHalf D w m))) := by
    rw [e', genericHom_smul, smul_smul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      map_one, one_smul, map_mul, hp, ← genericHom_pbwDividedF h.coe_scaling, ← genericHom_K
      h.coe_scaling, ← map_mul, mul_assoc, QuantumGroup.K_mul_K, add_neg_cancel,
      QuantumGroup.K_zero, mul_one]
  have hk : toLaurent D.a d (twistedAntipode h.symmetric (-(2 • ν)) ν (p * K D.a d (-ν))) =
      genericScalar ℂ ((u'⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) c • genericHom h.coe_scaling
          (negHom D qVar (Pos.rev D qVar (barPos D (pbwHalf D w m)))) := by
    rw [show toLaurent D.a d (twistedAntipode h.symmetric (-(2 • ν)) ν (p * K D.a d (-ν))) =
      ψ (toLaurent D.a d (p * K D.a d (-ν))) from (LinearMap.baseChange_tmul ..).symm, hpK,
      map_smul, key _ hm]
  rw [Subring.smul_def, Subring.smul_def, map_mul, toLaurent_smul, toLaurent_smul,
    toLaurent_smul, ← ey, hk, NegativeHalf.laurent_smul_def, hG, hGapply, NegativeHalf.barPos_rev,
    Pos.degreeProj_of_mem (Pos.rev_mem hm), map_mul (genericHom _), genericHom_K, e,
    map_mul (genericScalar ℂ), ← hr,
    genericScalar_integralLaurentHom, ← smul_mul_assoc, smul_smul, smul_smul, smul_smul]
  have hcancel : genericScalar ℂ (((u * u')⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      genericScalar ℂ (u : RatFunc ℚ) =
        genericScalar ℂ ((u'⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [← map_mul, ← Units.val_mul, mul_inv_rev, inv_mul_cancel_right]
  rw [← hcancel]
  simp only [formalParameterHom, vParam, ← smul_mul_assoc, smul_smul]
  congr 2
  ring

end FormalQuantumGroup

end Canon

end
