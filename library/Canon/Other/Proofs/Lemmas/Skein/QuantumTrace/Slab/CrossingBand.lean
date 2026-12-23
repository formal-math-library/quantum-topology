import Canon.Other.Proofs.Knot.Families.RationalTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabField
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStrands
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.FramedValue

/-!
# The value of a single exchange of two strands

Two strands that change places, the one from the bottom right pushed towards the eye, project to
one crossing whose upper strand falls from left to right, without turns of the line of sight.

## Main results

* `Canon.QuantumTrace.slabValue_swap`: the value of this band.
-/

noncomputable section

open Set

namespace Canon

open Tangle VirtualTangleDiagram

/-- The profile of an exchange is one half at one moment only. -/
lemma braidProfile_one_eq_half_iff {t : ℝ} : braidProfile 1 t = 1 / 2 ↔ t = 3 / 8 := by
  have e : braidProfile 1 t = Real.smoothTransition (4 * t - 1) := by simp [braidProfile]
  rw [e]
  constructor
  · intro h
    rcases lt_trichotomy (4 * t - 1) (1 / 2) with hlt | heq | hgt
    · exact absurd h (smoothTransition_lt_half hlt).ne
    · linarith
    · exfalso
      by_cases h1 : 1 ≤ 4 * t - 1
      · rw [Real.smoothTransition.one_of_one_le h1] at h
        norm_num at h
      · have := smoothTransition_strictMonoOn (by norm_num) ⟨by linarith, by linarith⟩ hgt
        rw [smoothTransition_half, h] at this
        exact this.false
  · rintro rfl
    norm_num [smoothTransition_half]

/-- The profile of an exchange rises at its middle moment with speed `8`. -/
lemma hasDerivAt_braidProfile_half : HasDerivAt (braidProfile 1) 8 (3 / 8) := by
  rw [show braidProfile 1 = fun z => Real.smoothTransition (4 * z - 1) from
    funext fun z => by simp [braidProfile]]
  have h := (show HasDerivAt Real.smoothTransition 2 (4 * (3 / 8) - 1) by
    norm_num; exact smoothTransition_hasDerivAt_half).comp (3 / 8 : ℝ)
      (((hasDerivAt_id (3 / 8 : ℝ)).const_mul 4).sub_const 1)
  simpa [Function.comp_def, show (2 : ℝ) * 4 = 8 by norm_num] using h

namespace QuantumTrace

/-- The code of one crossing between two strands that go up, the one from the right on top. -/
def swapCode : VirtualTangleDiagram (2 + 2) where
  toUnorientedVirtualTangleDiagram := UnorientedVirtualTangleDiagram.singleCrossing false
  isPositive _ := false
  isInward := ![true, true, false, false]
  edge_outgoing := by decide

variable {R : Type*} [CommRing R] (ω : Rˣ)

/-- The band of two strands that change places, the one flagged `true` starting on the right, has
the matrix of a crossing whose upper strand falls from left to right. -/
theorem slabValue_swap {σ : Fin 2 → Bool} (h0 : σ 0 = false) (h1 : σ 1 = true) {K : ℝ}
    (hK : 0 < K) :
    slabValue (R := R) ω (permEnds (Equiv.swap (0 : Fin 2) 1))
        (strandCurve (braidStrandX (Equiv.swap (0 : Fin 2) 1)) (braidStrandY K σ),
          fun _ _ => sightVector) =
      biangleMatrix (n := 2) (m := 2) ω (UnorientedVirtualTangleDiagram.singleCrossing false) := by
  classical
  set π := Equiv.swap (0 : Fin 2) 1
  have hex : IsExchange π σ := fun i j hij _ => by
    fin_cases i <;> fin_cases j <;> simp_all
  set x := braidStrandX π
  set y := braidStrandY K σ
  have hstr := (hex.isPushedStrands hK).toIsStrands
  have hband := hstr.isStraightBand
  set T := hband.tangle
  have hgen : T.IsGeneric := hex.isGeneric hK
  have hx : ∀ t, x 0 t = 1 + braidProfile 1 t ∧ x 1 t = 2 - braidProfile 1 t := fun t => by
    refine ⟨by simp [x, braidStrandX, π], ?_⟩
    simp [x, braidStrandX, π]
    ring
  have hs : ∀ i : Fin 2, T.shadow (.inl i) = fun t => (x i t, t) := fun i => funext fun t => by
    show ((!₂[x i t, y i t, t] : EuclideanSpace ℝ (Fin 3)) 0,
      (!₂[x i t, y i t, t] : EuclideanSpace ℝ (Fin 3)) 2) = _
    simp
  have hd : ∀ i : Fin 2, deriv (T.shadow (.inl i)) (3 / 8) = (if i = 0 then 8 else -8, 1) :=
      fun i => by
    rw [hs]
    refine HasDerivAt.deriv (HasDerivAt.prodMk ?_ (hasDerivAt_id _))
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte]
      rw [funext fun t => (hx t).1]
      exact hasDerivAt_braidProfile_half.const_add 1
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [funext fun t => (hx t).2]
      exact hasDerivAt_braidProfile_half.const_sub 2
  have hdp : ∀ (i : Fin 2) (t : ℝ), T.IsDoublePoint (.inl i, t) ↔ t = 3 / 8 := by
    intro i t
    constructor
    · rintro ⟨⟨j | j, u⟩, -, hne, hm⟩
      · obtain ⟨hm, rfl⟩ := Prod.mk.inj
          (((congrFun (hs j) u).symm.trans hm).trans (congrFun (hs i) t))
        refine braidProfile_one_eq_half_iff.1 ?_
        have hij : j ≠ i := fun e => hne ⟨congrArg Sum.inl e, 0, by simp⟩
        change Fin 2 at j
        obtain rfl | rfl := (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) i <;>
          obtain rfl | rfl := (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) j
        · exact absurd rfl hij
        · rw [(hx u).1, (hx u).2] at hm; linarith
        · rw [(hx u).1, (hx u).2] at hm; linarith
        · exact absurd rfl hij
      · exact j.elim0
    · rintro rfl
      refine ⟨(.inl (π i), 3 / 8), ⟨by norm_num, by norm_num⟩, fun ⟨e, _⟩ => ?_, ?_⟩
      · have : π i = i := Sum.inl_injective e
        fin_cases i <;> simp [π] at this
      · have hb := braidProfile_one_eq_half_iff.2 (rfl : (3 / 8 : ℝ) = 3 / 8)
        refine (congrFun (hs (π i)) _).trans (Eq.trans ?_ (congrFun (hs i) _).symm)
        refine Prod.ext ?_ rfl
        show x (π i) (3 / 8) = x i (3 / 8)
        fin_cases i <;> simp [π, (hx _).1, (hx _).2, hb] <;> norm_num
  have hbp : ∀ j : Fin (2 + 2), T.boundaryParam j =
      ((Sum.inl (![(0 : Fin 2), 1, 0, 1] j) : Fin 2 ⊕ Fin 0), (![0, 0, 1, 1] j : ℝ)) := fun j => by
    show (Sum.inl ((permEnds π).symm ((stripBoundaryEquiv 2 2).symm j)).1,
      ((((permEnds π).symm ((stripBoundaryEquiv 2 2).symm j)).2 : ℕ) : ℝ)) = _
    have hj : (permEnds π).symm ((stripBoundaryEquiv 2 2).symm j) =
        ![((0 : Fin 2), (0 : Fin 2)), (1, 0), (0, 1), (1, 1)] j := by
      revert j; decide
    rw [hj]
    fin_cases j <;> simp <;> rfl
  have hhalf : braidProfile 1 (3 / 8) = 1 / 2 := braidProfile_one_eq_half_iff.2 rfl
  have hbump : braidBump 1 (3 / 8) = 1 :=
    braidBump_eq_one (by rw [hhalf]; norm_num) (by rw [hhalf]; norm_num)
  have hD : swapCode.IsProjectionOf T := by
    refine ⟨hgen,
      fun c => ((Sum.inl (if c.2 then (1 : Fin 2) else 0) : Fin 2 ⊕ Fin 0), (3 / 8 : ℝ)),
      fun a b e => ?_, fun p => ⟨?_, ?_⟩,
      fun c => ⟨?_, ?_, ?_⟩, fun j => ?_, ?_, ?_⟩
    · obtain ⟨a, a'⟩ := a
      obtain ⟨b, b'⟩ := b
      refine Prod.ext (Subsingleton.elim (α := Fin 1) a b) ?_
      have e' : (if a' then (1 : Fin 2) else 0) = if b' then 1 else 0 :=
        Sum.inl_injective (congrArg Prod.fst e :)
      cases a' <;> cases b' <;> simp at e' ⊢
    · rintro ⟨c, rfl⟩
      exact ⟨⟨by norm_num, by norm_num⟩, (hdp _ _).2 rfl⟩
    · rintro ⟨-, hp⟩
      obtain ⟨i | i, t⟩ := p
      · obtain rfl := (hdp i t).1 hp
        change Fin 2 at i
        refine ⟨((0 : Fin 1), decide (i = (1 : Fin 2))), ?_⟩
        fin_cases i <;> simp <;> rfl
      · exact i.elim0
    · show T.shadow (.inl (1 : Fin 2)) (3 / 8) = T.shadow (.inl (0 : Fin 2)) (3 / 8)
      erw [hs 1, hs 0]
      simp only [(hx _).1, (hx _).2, hhalf]
      norm_num
    · show y 1 (3 / 8) < y 0 (3 / 8)
      simp [y, braidStrandY, h0, h1, hbump]
      linarith
    · refine iff_of_false Bool.false_ne_true ?_
      show ¬0 < Link.planeCross (deriv (T.shadow (.inl (1 : Fin 2))) (3 / 8))
        (deriv (T.shadow (.inl (0 : Fin 2))) (3 / 8))
      rw [hd 1, hd 0]
      norm_num [Link.planeCross]
    · rw [hbp]
      fin_cases j <;> simp [swapCode]
    · intro pos z hz
      have hedge : (∀ k : Fin 4, swapCode.edge (.inl ((0 : Fin 1), k)) = .inr k) ∧
          ∀ k : Fin 4, swapCode.edge (.inr k) = .inl ((0 : Fin 1), k) :=
        ⟨fun k => by fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl⟩
      rcases hedge with ⟨hedge₁, hedge₂⟩
      rcases z with ⟨c, k⟩ | j
      · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        fin_cases k <;> first | (exact absurd hz (by decide)) | skip
        all_goals
          refine ⟨?_, 5 / 8, 0, by norm_num, by norm_num, ?_, fun _ _ => rfl, fun u hu hu' => ?_⟩
          · simp only [pos]
            erw [hedge₁]
            simp only [Sum.elim_inl, Sum.elim_inr]
            rw [hbp]
            simp
            rfl
          · simp only [pos]
            erw [hedge₁]
            simp only [Sum.elim_inl, Sum.elim_inr]
            rw [hbp]
            norm_num
          · have := (hdp _ u).1 hu'
            simp [pos] at hu
            linarith [hu.1]
      · fin_cases j <;> first | (exact absurd hz (by decide)) | skip
        all_goals
          refine ⟨?_, 3 / 8, 0, by norm_num, by norm_num, ?_, fun _ _ => rfl, fun u hu hu' => ?_⟩
          · simp only [pos]
            erw [hedge₂]
            simp only [Sum.elim_inl, Sum.elim_inr]
            rw [hbp]
            simp
            rfl
          · simp only [pos]
            erw [hedge₂]
            simp only [Sum.elim_inl, Sum.elim_inr]
            rw [hbp]
            norm_num
          · simp [pos, hbp] at hu hu'
            have := (hdp _ u).1 hu'
            linarith [hu.2]
    · rw [eq_comm, Nat.card_eq_zero.2 (Or.inl ⟨fun i => i.1.elim0⟩)]
      rfl
  have hF : HasTurns (T := T) (strandCurve x y) (fun _ _ => sightVector) 0 := by
    have := hasTurns_of_angle (T := T) (γ := strandCurve x y) (W := fun _ _ => sightVector)
      (inferInstanceAs (IsEmpty (Fin 0))) (fun _ _ => Real.pi / 2) (fun _ => 0)
      (fun _ => continuousOn_const) (fun _ => rfl) (fun _ => by simp)
      (fun i t _ => by
        show frontProjection
          (deriv (strandCurve (braidStrandX π) (braidStrandY K σ) (.inl i)) t) ≠ 0
        erw [(hstr.hasDerivAt i t).deriv]
        simp [frontProjection_apply])
      fun i t _ => ⟨0, by simp⟩
    simpa using this
  rw [IsSlabCode.slabValue_eq ω (x := (swapCode, 0))
      ⟨_, _, hband, SlabHomotopic.refl (p := (strandCurve x y, fun _ _ => sightVector))
        hband.toIsSlabBand, hD, hF⟩]
  simp [swapCode]

end QuantumTrace

end Canon
