/-
The slope of the surgery in the group of the figure-eight knot complement.
-/
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Kirby.UnknotSurgeryGroup
import Canon.Lemmas.Manifold3.SurgeryGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.PeripheralPair
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.ComplementEndSign

/-!
# The slope in the complement group

Let a positive structure on the complement of the figure-eight knot have the group of the
deformed gauges, and let the parallel of a tube link the knot `p` times.  The meridian of the tube
generates the group normally, so it lifts to a translation by `±1`; the linking number and the
orientation of the periods then make the parallel lift to the translation by `±(p - 2√3 i)`.

## Main results

* `WRT.FigureEightAsymptotics.exists_slopeLoop`
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic Hyperbolic.CoordinateModels
open Canon.UpperHalfSpace3.FigureEight (toGroup cuspShift exists_abelianisation
  isUnit_and_eq_zero_of_forall_hom)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S₀ : CompleteStructure ↥K.complement}

/-- The value on the end periods of the class of a loop that runs along a period: the opposite
of the element that moves the lift. -/
theorem monodromy_period (hΓ : S₀.Γ = complementGroup) {b : ↥K.complement}
    (e : S₀.proj ⁻¹' {b}) (l : Path b b) {x : complementGroup} (P : Path e.1 (x • e.1))
    (hP : ∀ s, S₀.proj (P s) = l s) :
    S₀.proj_isQuotientCoveringMap.fundamentalGroupToMulOpposite e
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      MulOpposite.op ⟨x.1, by rw [hΓ]; exact x.2⟩ := by
  rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
  have he : x • e.1 ∈ S₀.proj ⁻¹' {b} := (proj_smul_eq hΓ x e.1).trans e.2
  refine (congrArg Subtype.val (S₀.proj_isQuotientCoveringMap.isCoveringMap.monodromy_eq_of_map_eq
    (ey := ⟨x • e.1, he⟩) (Path.Homotopic.Quotient.mk P) ?_)).symm
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hP))

/-- The period segment of the lifted end. -/
theorem exists_period_path {T : Knot.Tube K} {Q : C(ℝ × ℂ, UpperHalfSpace)}
    {δ : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ)}
    (hQ : ∀ y, S₀.proj (Q y) = polarTube T y)
    (hper : ∀ (n k : ℤ) y, Q (y + ((n : ℝ), (k : ℂ))) =
      latticeShift (δ (Multiplicative.ofAdd (n, k))) • Q y) (n k : ℤ) (y : ℝ × ℂ) :
    ∃ P : Path (Q y) (latticeShift (δ (Multiplicative.ofAdd (n, k))) • Q y),
      ∀ s : unitInterval, S₀.proj (P s) =
        polarTube T (y + (((s : ℝ) * n, ((s : ℝ) : ℂ) * k) : ℝ × ℂ)) :=
  ⟨{ toFun := fun s => Q (y + (((s : ℝ) * n, ((s : ℝ) : ℂ) * k) : ℝ × ℂ))
     continuous_toFun := Q.continuous.comp (by fun_prop)
     source' := by simp [Prod.mk_zero_zero]
     target' := by simpa using hper n k y }, fun s => hQ _⟩

/-- **The parallel of a tube that links the knot `p` times lifts to the slope or its inverse.** -/
theorem exists_slopeLoop {p : ℤ} (hΓ : S₀.Γ = complementGroup)
    (hpos : S₀.IsPositive ((Manifold.sphereOrientation 3).restrictOpens K.complement))
    (hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S₀.proj (logChart x)) (T₀ : Knot.Tube K)
    (hlk : (T₀.corePair 0).sphereLinkingNumber 0 1 = p) :
    ∃ (q : UpperHalfSpace) (x : complementGroup),
      (x = otherElement.symm (toGroup (cuspShift p (-1))) ∨
        x = (otherElement.symm (toGroup (cuspShift p (-1))))⁻¹) ∧
      ∃ P : Path q (x • q), ∀ t,
        (S₀.proj (P t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          T₀ 0 (2 * Real.pi * t, 2) := by
  obtain ⟨c, hc⟩ := T₀.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  set T := T₀.conjOn c with hT
  have hfr : T.HasFraming 0 p := (T.hasFraming_iff_corePair hc 0 p).2 (by
    rw [hT, Knot.Tube.corePair_conjOn]
    exact hlk)
  obtain ⟨Q, δ, hQ, hclimb, hper⟩ := exists_endPeriods T hΓ
  have hsign := det_endPeriods_pos T hc hpos hsm hQ hclimb hper
  set v₁ := (δ (Multiplicative.ofAdd (1, 0))).toAdd
  set v₂ := (δ (Multiplicative.ofAdd (0, 1))).toAdd
  -- the base point, on the boundary torus
  set Ψ : ↥(Set.range (K 0))ᶜ ≃ₜ ↥K.complement :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_eq_compl_range K).symm
  have hbase : S₀.proj (Q 0) = Ψ (T.framingBase 0) := (hQ 0).trans (Subtype.ext (by
    show T 0 (_, _) = T 0 (0, 1)
    simp))
  set e : S₀.proj ⁻¹' {Ψ (T.framingBase 0)} := ⟨Q 0, hbase⟩
  set Φ := S₀.proj_isQuotientCoveringMap.fundamentalGroupToMulOpposite e
  let E : S₀.Γ ≃* complementGroup := MulEquiv.subgroupCongr hΓ
  let ev : FundamentalGroup ↥(Set.range (K 0))ᶜ (T.framingBase 0) →* complementGroupᵐᵒᵖ :=
    ((MulEquiv.op E).toMonoidHom.comp Φ).comp
      (FundamentalGroup.map (Ψ : C(↥(Set.range (K 0))ᶜ, ↥K.complement)) (T.framingBase 0))
  have hev : Function.Surjective ev := (MulEquiv.op E).surjective.comp
    ((S₀.proj_isQuotientCoveringMap.fundamentalGroupToMulOpposite_surjective e).comp
      (FundamentalGroup.map_homeomorph_bijective Ψ _).2)
  have hloop : ∀ (n k : ℤ) (l : Path (T.framingBase 0) (T.framingBase 0)),
      (∀ s : unitInterval, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T 0 (2 * Real.pi * ((s : ℝ) * n),
          Complex.exp (2 * Real.pi * Complex.I * (((s : ℝ) : ℂ) * k)))) →
      ev (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        MulOpposite.op (latticeShift (δ (Multiplicative.ofAdd (n, k)))) := by
    intro n k l hl
    obtain ⟨P, hP⟩ := exists_period_path hQ hper n k 0
    have h := monodromy_period hΓ e (l.map Ψ.continuous) P fun s =>
      (hP s).trans (Subtype.ext (by
        refine Eq.trans ?_ (hl s).symm
        show T 0 (_, _) = _
        simp [mul_assoc]))
    exact congrArg (MulEquiv.op E) h
  have hpar := hloop 1 0 (T.parallelLoop 0) fun s => by
    show T 0 (_, _) = _
    simp
  have hmer := hloop 0 1 (T.meridianLoop 0) fun s => by
    show T 0 (_, _) = _
    congr 2
    · simp
    · simp [mul_comm, mul_left_comm]
  -- the linking number
  obtain ⟨χ, hχ⟩ := exists_abelianisation
  have hχv : ∀ v : Multiplicative (ℤ × ℤ),
      χ (otherElement (latticeShift v)) = Multiplicative.ofAdd v.toAdd.1 := fun v => by
    show χ (otherElement (latticeShift (Multiplicative.ofAdd (v.toAdd.1, v.toAdd.2)))) = _
    rw [latticeShift_ofAdd, MulEquiv.apply_symm_apply, hχ]
  have h1 : v₁.1 = p * v₂.1 := by
    let ψ : FundamentalGroup ↥(Set.range (K 0))ᶜ (T.framingBase 0) →* Multiplicative ℤ :=
      MonoidHom.mk' (fun γ => χ (otherElement (ev γ).unop)) fun γ γ' => by
        rw [map_mul, MulOpposite.unop_mul, map_mul, map_mul, mul_comm]
    have h := congrArg (Abelianization.lift ψ) hfr
    rw [map_zpow, Knot.Tube.parallelHomology, Knot.Tube.meridianHomology,
      Abelianization.lift_apply_of, Abelianization.lift_apply_of] at h
    simp only [ψ, MonoidHom.mk'_apply, hpar, hmer, MulOpposite.unop_op, hχv, ← ofAdd_zsmul,
      smul_eq_mul] at h
    exact Multiplicative.ofAdd.injective h
  -- the meridian generates normally
  have hgen : ∀ (G : Type) [Group G] (φ : complementGroup →* G),
      φ (latticeShift (δ (Multiplicative.ofAdd (0, 1)))) = 1 → φ = 1 := by
    intro G _ φ hφ
    let φ' : FundamentalGroup ↥(Set.range (K 0))ᶜ (T.framingBase 0) →* G :=
      MonoidHom.mk' (fun γ => φ (ev γ).unop⁻¹) fun γ γ' => by
        rw [map_mul, MulOpposite.unop_mul, _root_.mul_inv_rev, map_mul]
    have hpc : IsPathConnected (Set.range (K 0))ᶜ := by
      have : PathConnectedSpace ↥K.complement := S₀.proj_surj.pathConnectedSpace
        S₀.proj_isQuotientCoveringMap.isCoveringMap.continuous
      exact isPathConnected_iff_pathConnectedSpace.2
        (Ψ.symm.surjective.pathConnectedSpace Ψ.symm.continuous)
    obtain ⟨ψ, hψ⟩ := T.exists_monoidHom_comp_map_eq 0 hpc (T.meridianLoop 0) (fun s => rfl) φ'
      (by
        show φ (ev _).unop⁻¹ = 1
        rw [hmer, MulOpposite.unop_op, map_inv, hφ, inv_one])
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    refine MonoidHom.ext fun x => ?_
    obtain ⟨γ, hγ⟩ := hev (MulOpposite.op x⁻¹)
    have hx := (DFunLike.congr_fun hψ γ).symm
    rw [MonoidHom.comp_apply, Subsingleton.elim (FundamentalGroup.map _ _ γ) 1, map_one] at hx
    show φ x = 1
    simpa [φ', hγ] using hx
  obtain ⟨ha, hb⟩ := isUnit_and_eq_zero_of_forall_hom (p := v₂.1) (q := v₂.2) fun G _ ψ hψ => by
    have h := hgen G (ψ.comp otherElement.toMonoidHom) (by
      show ψ (otherElement (latticeShift (Multiplicative.ofAdd (v₂.1, v₂.2)))) = 1
      rw [latticeShift_ofAdd, MulEquiv.apply_symm_apply, hψ])
    exact MonoidHom.ext fun x => by
      simpa using DFunLike.congr_fun h (otherElement.symm x)
  -- the longitude
  have hd : IsUnit v₁.2 := by
    obtain ⟨w, hw⟩ := surjective_endPeriods T hΓ hQ hclimb hper (Multiplicative.ofAdd (0, 1))
    have hlin : w = Multiplicative.ofAdd (1, 0) ^ w.toAdd.1 *
        Multiplicative.ofAdd (0, 1) ^ w.toAdd.2 := by
      apply Multiplicative.toAdd.injective
      ext <;> simp
    rw [hlin, map_mul, map_zpow, map_zpow] at hw
    have := congrArg (fun z : Multiplicative (ℤ × ℤ) => z.toAdd.2) hw
    simp only [toAdd_mul, toAdd_zpow, Prod.snd_add, Prod.smul_snd, smul_eq_mul, toAdd_ofAdd] at this
    rw [hb, mul_zero, add_zero] at this
    exact .of_mul_eq_one_right _ this
  have hv : δ (Multiplicative.ofAdd (1, 0)) = Multiplicative.ofAdd (p, -1) ∨
      δ (Multiplicative.ofAdd (1, 0)) = (Multiplicative.ofAdd (p, -1))⁻¹ := by
    rw [hb, mul_zero] at hsign
    rcases Int.isUnit_iff.1 ha with ha' | ha' <;> rcases Int.isUnit_iff.1 hd with hd' | hd' <;>
      rw [ha', hd'] at hsign <;> norm_num at hsign
    · exact .inl (Multiplicative.toAdd.injective (Prod.ext (by
        show v₁.1 = p
        rw [h1, ha', mul_one]) hd'))
    · refine .inr (Multiplicative.toAdd.injective (Prod.ext ?_ ?_))
      · show v₁.1 = -p
        rw [h1, ha', mul_neg, mul_one]
      · show v₁.2 = -(-1)
        rw [hd', neg_neg]
  -- the parallel at radius two
  set y₀ : ℝ × ℂ := (0, ((-(Real.log 2 / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I)
  obtain ⟨P, hP⟩ := exists_period_path hQ hper 1 0 y₀
  refine ⟨Q y₀, _, ?_, P, fun t => ?_⟩
  · rcases hv with h | h <;> rw [h]
    · exact .inl (latticeShift_ofAdd p (-1))
    · exact .inr (by rw [map_inv, latticeShift_ofAdd])
  · have h2 : Complex.exp (2 * Real.pi * Complex.I *
        (y₀.2 + ((t : ℝ) : ℂ) * ((0 : ℤ) : ℂ))) = 2 := by
      rw [Int.cast_zero, mul_zero, add_zero, show 2 * Real.pi * Complex.I * y₀.2 =
        ((Real.log 2 : ℝ) : ℂ) by
          simp only [y₀]
          push_cast
          field_simp [Complex.I_sq]
          simp [Complex.I_sq],
        ← Complex.ofReal_exp, Real.exp_log two_pos]
      simp
    have hfix := Knot.Tube.discConjIf_ofReal (c 0) (2 * Real.pi * t) 2
    rw [Complex.ofReal_ofNat] at hfix
    rw [hP]
    show T 0 (2 * Real.pi * (y₀.1 + (t : ℝ) * ((1 : ℤ) : ℝ)), Complex.exp _) = _
    rw [Prod.snd_add, h2, Int.cast_one, mul_one, show y₀.1 = 0 from rfl, zero_add, hT,
      Knot.Tube.conjOn_apply, hfix]

end WRT.FigureEightAsymptotics

end
