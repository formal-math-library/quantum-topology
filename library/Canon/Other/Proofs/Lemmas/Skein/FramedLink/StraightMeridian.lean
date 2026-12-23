import Canon.Other.Proofs.Lemmas.Knot.MarkedMobius
import Canon.Other.Proofs.Lemmas.Knot.SmoothTube
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CoreTransport
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.Skein.MeridianExtension
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SpaceKnot
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# A round loop about a straight piece of a knot is a meridian

Near a point where a knot is a vertical segment in some smooth coordinates, a horizontal circle
about it with vertical framing is, beside every link that stays away, isotopic to the framed
meridian of a thin tube about the knot: the meridian of a thin tube is nearly the image of a circle
under a linear map transverse to the segment.

## Main results

* `Canon.Knot.isIsotopic_union_of_spaceFamily`
* `Canon.Knot.exists_isMeridianExtension_union_chartCircle`
* `Canon.Knot.exists_isMeridianExtension_union_circle`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function Filter
open Canon.Skein

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-! ### Loops in space -/

namespace Skein

/-- The point `exp 2πit` of the unit circle of the plane. -/
def unitLoop (t : ℝ) : ℂ := Circle.exp (2 * π * t)

lemma unitLoop_eq (t : ℝ) : unitLoop t = Complex.exp ((2 * π * t : ℝ) * Complex.I) :=
  Circle.coe_exp _

lemma norm_unitLoop (t : ℝ) : ‖unitLoop t‖ = 1 := Circle.norm_coe _

lemma hasDerivAt_unitLoop (t : ℝ) :
    HasDerivAt unitLoop (unitLoop t * ((2 * π : ℝ) * Complex.I)) t := by
  rw [show unitLoop = fun u : ℝ => Complex.exp ((2 * π * u : ℝ) * Complex.I) from funext unitLoop_eq]
  simpa using (((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp.mul_const Complex.I).cexp

lemma contDiff_unitLoop : ContDiff ℝ ∞ unitLoop := by
  rw [show unitLoop = fun u : ℝ => Complex.exp ((2 * π * u : ℝ) * Complex.I) from funext unitLoop_eq]
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

lemma unitLoop_add_one (t : ℝ) : unitLoop (t + 1) = unitLoop t := by
  simp only [unitLoop, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

lemma exists_int_of_unitLoop_eq {s t : ℝ} (h : unitLoop s = unitLoop t) : ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.ext h : Circle.exp (2 * π * s) = _)
  refine ⟨-k, ?_⟩
  push_cast
  exact mul_left_cancel₀ two_pi_pos.ne' (by linarith)

lemma conj_unitLoop (t : ℝ) : (starRingEnd ℂ) (unitLoop t) = unitLoop (-t) := by
  rw [unitLoop, unitLoop, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_neg]

lemma exists_unitLoop_eq {w : ℂ} (hw : ‖w‖ = 1) : ∃ t, unitLoop t = w := by
  refine ⟨Complex.arg w / (2 * π), ?_⟩
  rw [unitLoop_eq, mul_div_cancel₀ _ two_pi_pos.ne']
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w, hw, Complex.ofReal_one, one_mul]

/-- A vector of the plane as a horizontal vector of space. -/
def horizontalVec : ℂ →L[ℝ] E :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

/-- The horizontal part of a vector of space. -/
def horizontalPart : E →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight Complex.I

@[simp] lemma horizontalVec_apply (z : ℂ) (i : Fin 3) :
    horizontalVec z i = ![z.re, z.im, 0] i := by
  fin_cases i <;> simp [horizontalVec]

lemma horizontalPart_apply (q : E) : horizontalPart q = ⟨q 0, q 1⟩ := by
  apply Complex.ext <;> simp [horizontalPart]

lemma horizontalPart_horizontalVec (z : ℂ) : horizontalPart (horizontalVec z) = z := by
  apply Complex.ext <;> simp [horizontalPart_apply]

lemma norm_horizontalVec (z : ℂ) : ‖horizontalVec z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_def, Complex.normSq_apply]
  simp [sq]

/-- A map that is an injective immersion near a circle about the origin carries it, framed by the
image of the radial field, to a framed knot. -/
lemma isSpaceKnot_radial {G : ℂ → E} {D : ℂ → ℂ →L[ℝ] E} {η : ℝ} (hη : 0 < η)
    (hd : ∀ t, HasFDerivAt G (D ((η : ℂ) * unitLoop t)) ((η : ℂ) * unitLoop t))
    (hD : ∀ t, Injective (D ((η : ℂ) * unitLoop t)))
    (hinj : ∀ s t, G ((η : ℂ) * unitLoop s) = G ((η : ℂ) * unitLoop t) → unitLoop s = unitLoop t)
    (hs : ContDiff ℝ ∞ fun t => G ((η : ℂ) * unitLoop t))
    (hsD : ContDiff ℝ ∞ fun t => D ((η : ℂ) * unitLoop t) ((η : ℂ) * unitLoop t)) :
    IsSpaceKnot (fun t => G ((η : ℂ) * unitLoop t))
      fun t => D ((η : ℂ) * unitLoop t) ((η : ℂ) * unitLoop t) where
  smooth := hs
  smooth_framing := hsD
  periodic t := ⟨by simp only [unitLoop_add_one], by simp only [unitLoop_add_one]⟩
  injective s t e := exists_int_of_unitLoop_eq (hinj s t e)
  independent t := by
    have hcomp : HasDerivAt (fun u => G ((η : ℂ) * unitLoop u)) _ t :=
      (hd t).comp_hasDerivAt t ((hasDerivAt_unitLoop t).const_mul (η : ℂ))
    rw [hcomp.deriv]
    set w := (η : ℂ) * unitLoop t
    have hw : w ≠ 0 := mul_ne_zero (by exact_mod_cast hη.ne')
      (norm_ne_zero_iff.1 (by rw [norm_unitLoop]; exact one_ne_zero))
    rw [LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    have h0 := hD t (hab.trans (map_zero _).symm)
    have h1 : ((a * (2 * π) : ℝ) * Complex.I + (b : ℂ)) * w = 0 := by
      rw [← h0]; simp [w, Complex.real_smul]; ring
    have h2 := (mul_eq_zero.1 h1).resolve_right hw
    have hi := congrArg Complex.im h2
    have hr := congrArg Complex.re h2
    simp at hi hr
    exact ⟨hi, hr⟩

/-- A horizontal circle, framed by a field between the radial and the vertical one, is a framed
knot. -/
lemma isSpaceKnot_circle (q : E) {z : ℂ} (hz : z ≠ 0) {ε a b : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hab : a ≠ 0 ∨ b ≠ 0) : IsSpaceKnot (fun t => q + horizontalVec (z * unitLoop (ε * t)))
      fun t => a • horizontalVec (z * unitLoop (ε * t)) + b • vertical where
  smooth := contDiff_const.add (horizontalVec.contDiff.comp
    (contDiff_const.mul (contDiff_unitLoop.comp (contDiff_const.mul contDiff_id))))
  smooth_framing := ((horizontalVec.contDiff.comp
    (contDiff_const.mul (contDiff_unitLoop.comp (contDiff_const.mul contDiff_id)))).const_smul a).add
      contDiff_const
  periodic t := by
    have : unitLoop (ε * (t + 1)) = unitLoop (ε * t) := by
      rcases hε with rfl | rfl
      · simp only [one_mul, unitLoop_add_one]
      · rw [show -1 * (t + 1) = -1 * t - 1 by ring]
        have e := unitLoop_add_one (-1 * t - 1)
        rw [sub_add_cancel] at e
        exact e.symm
    exact ⟨by simp only [this], by simp only [this]⟩
  injective s t e := by
    have e' := mul_left_cancel₀ hz ((congrArg horizontalPart (add_left_cancel e)).symm.trans
      (horizontalPart_horizontalVec _) |>.symm.trans (horizontalPart_horizontalVec _))
    obtain ⟨k, hk⟩ := exists_int_of_unitLoop_eq e'
    rcases hε with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  independent t := by
    have hd := ((hasDerivAt_unitLoop (ε * t)).scomp t
      (by simpa using (hasDerivAt_id t).const_mul ε : HasDerivAt (fun u : ℝ => ε * u) ε t)).const_mul z
    have hd' : HasDerivAt (fun u => q + horizontalVec (z * unitLoop (ε * u))) _ t :=
      (horizontalVec.hasFDerivAt.comp_hasDerivAt t hd).const_add q
    rw [hd'.deriv]
    set w := z * unitLoop (ε * t)
    have hw : w ≠ 0 := mul_ne_zero hz (norm_ne_zero_iff.1 (by rw [norm_unitLoop]; exact one_ne_zero))
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have hp : (((x * ε * (2 * π) : ℝ) : ℂ) * Complex.I + ((y * a : ℝ) : ℂ)) * w = 0 := by
      have e := congrArg horizontalPart hxy
      simp only [map_add, map_smul, horizontalPart_horizontalVec, map_zero] at e
      have hv : horizontalPart vertical = 0 := by
        apply Complex.ext <;> simp [horizontalPart_apply, vertical]
      rw [hv, smul_zero, add_zero] at e
      rw [← e]
      simp [w, Complex.real_smul]
      ring
    have h2 := (mul_eq_zero.1 hp).resolve_right hw
    have hi := congrArg Complex.im h2
    have hr := congrArg Complex.re h2
    have hz2 := congrArg (fun v : E => v 2) hxy
    simp [vertical] at hi hr hz2
    have hx : x = 0 := hi.resolve_right hε0
    rcases hr with hy | ha
    · exact ⟨hx, hy⟩
    · exact ⟨hx, hz2.resolve_right (hab.resolve_left (not_not.2 ha))⟩

/-- An injective real linear map of the plane as `α w + β conj w` with `|α| ≠ |β|`. -/
lemma exists_conj_decomposition (A : ℂ →L[ℝ] ℂ) (hA : Injective A) :
    ∃ α β : ℂ, ‖α‖ ≠ ‖β‖ ∧ ‖α‖ ≤ ‖A‖ ∧ ‖β‖ ≤ ‖A‖ ∧
      ∀ w, A w = α * w + β * (starRingEnd ℂ) w := by
  set α := (A 1 - Complex.I * A Complex.I) / 2 with hα
  set β := (A 1 + Complex.I * A Complex.I) / 2 with hβ
  have hAw : ∀ w, A w = α * w + β * (starRingEnd ℂ) w := fun w => by
    have e : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp [Complex.real_smul]
    have e' : A w = w.re • A 1 + w.im • A Complex.I := by
      conv_lhs => rw [e, map_add, map_smul, map_smul]
    rw [e']
    apply Complex.ext <;> simp [hα, hβ] <;> ring
  have hb1 : ‖A 1‖ ≤ ‖A‖ := by simpa using A.le_opNorm 1
  have hbI : ‖Complex.I * A Complex.I‖ ≤ ‖A‖ := by simpa using A.le_opNorm Complex.I
  refine ⟨α, β, fun h => ?_, ?_, ?_, hAw⟩
  · rcases eq_or_ne α 0 with ha | ha
    · have hb : β = 0 := norm_eq_zero.1 (h ▸ by simp [ha])
      exact one_ne_zero (hA (show A 1 = A 0 by rw [hAw, map_zero, ha, hb]; simp))
    · rcases eq_or_ne β α with hba | hba
      · exact Complex.I_ne_zero (hA (show A Complex.I = A 0 by
          rw [hAw, map_zero, hba, Complex.conj_I]; ring))
      · refine (sub_ne_zero.2 (fun e => hba ?_) : (1 : ℂ) - β / α ≠ 0)
          (hA (show A (1 - β / α) = A 0 from ?_))
        · rw [eq_div_iff ha, one_mul] at e; exact e.symm
        · rw [hAw, map_zero, map_sub, map_one]
          have hv : β * (starRingEnd ℂ) (β / α) = α := by
            have hn : (β / α) * (starRingEnd ℂ) (β / α) = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, ← h,
                div_self (norm_ne_zero_iff.2 ha)]
              simp
            calc β * (starRingEnd ℂ) (β / α) = α * (β / α * (starRingEnd ℂ) (β / α)) := by
                  field_simp
              _ = α := by rw [hn, mul_one]
          field_simp at hv ⊢
          linear_combination (-1 : ℂ) * hv
  · rw [hα, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    linarith [norm_sub_le (A 1) (Complex.I * A Complex.I)]
  · rw [hβ, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    linarith [norm_add_le (A 1) (Complex.I * A Complex.I)]

end Skein

/-! ### Families in space, read in the complement of a knot -/

namespace Knot

variable {K : Knot} {U : Set E}

/-- A knot in space inside an open set off a knot is a framed link of one component in the
complement, with the same parametrisation. -/
theorem exists_complementKnot (hU : IsOpen U) (hUK : Disjoint U K.1.image) {P W : ℝ → E}
    (hP : IsSpaceKnot P W) (hmem : ∀ t, P t ∈ U) :
    ∃ ν : FramedLink (𝓡 3) K.sphereComplement, ν.numComponents = 1 ∧ ∀ i t,
      tangentMap (𝓡 3) (𝓡 3) Subtype.val (ν.band i t) =
        tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint (P t) (W t)) := by
  have hoff : ∀ x : (⟨U, hU⟩ : TopologicalSpace.Opens E),
      toSphereThree (x : E) ∈ K.sphereComplement := fun x ⟨a, ha, he⟩ =>
    hUK.notMem_of_mem_left x.2 (toSphereThree_injective he ▸ ha)
  let ι : (⟨U, hU⟩ : TopologicalSpace.Opens E) → K.sphereComplement :=
    fun x => ⟨toSphereThree x, hoff x⟩
  have hι : ContMDiff (𝓡 3) (𝓡 3) ∞ ι := fun x =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1
      ((contMDiff_toSphereThree.comp contMDiff_subtype_val) x)
  have hvb : ∀ x : (⟨U, hU⟩ : TopologicalSpace.Opens E),
      Bijective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : _ → E) x) := fun x => by
    rw [mfderiv_opens_val]; exact bijective_id
  obtain ⟨ν, hν⟩ := FramedLink.exists_map_eq contMDiff_subtype_val Subtype.val_injective hvb
    (spaceKnot hP) (by
      rw [image_spaceKnot]
      rintro _ ⟨t, rfl⟩
      exact ⟨⟨_, hmem t⟩, rfl⟩)
  have hιd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) ι x) := fun x a b hab => by
    have e := mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hι.mdifferentiableAt (by simp)) (g := (Subtype.val : K.sphereComplement → SphereThree))
    have e' := mfderiv_comp x (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (f := (Subtype.val : (⟨U, hU⟩ : TopologicalSpace.Opens E) → E))
    refine (hvb x).1 (mfderiv_toSphereThree_injective _ ((DFunLike.congr_fun e' a).symm.trans
      (Eq.trans ?_ (DFunLike.congr_fun e' b))))
    exact (DFunLike.congr_fun e a).trans ((congrArg (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : K.sphereComplement → SphereThree) (ι x)) hab).trans
        (DFunLike.congr_fun e b).symm)
  obtain ⟨m, b, hb⟩ := ν
  have hm : m = 1 := congrArg FramedLink.numComponents hν
  subst hm
  simp only [FramedLink.map, spaceKnot, FramedLink.mk.injEq, heq_eq_eq, true_and] at hν
  refine ⟨(⟨1, b, hb⟩ : FramedLink (𝓡 3) (⟨U, hU⟩ : TopologicalSpace.Opens E)).map hι
    (fun x y e => Subtype.ext (toSphereThree_injective (congrArg Subtype.val e))) hιd, rfl,
    fun i t => ?_⟩
  show tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap (𝓡 3) (𝓡 3) ι (b i t)) = _
  rw [← congrFun (congrFun hν i) t, ← tangentMap_comp_at (b i t)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hι.mdifferentiableAt (by simp)), ← tangentMap_comp_at (b i t)
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
  rfl

/-- A knot in space inside an open set off a knot is a framed link in the complement. -/
theorem exists_complementLink (hU : IsOpen U) (hUK : Disjoint U K.1.image) {P W : ℝ → E}
    (hP : IsSpaceKnot P W) (hmem : ∀ t, P t ∈ U) :
    ∃ ν : FramedLink (𝓡 3) K.sphereComplement, tangentMap (𝓡 3) (𝓡 3) Subtype.val '' ν.support =
      range fun t => tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint (P t) (W t)) := by
  obtain ⟨ν, hn, hν⟩ := exists_complementKnot hU hUK hP hmem
  refine ⟨ν, ?_⟩
  ext x
  simp only [FramedLink.support, image_iUnion, ← range_comp, mem_iUnion, mem_range, comp_apply, hν]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, by omega⟩, h⟩⟩

/-- Loops that move in an open set of space off a knot and off a link give isotopic unions with
that link in the complement. -/
theorem isIsotopic_union_of_spaceFamily (hU : IsOpen U) (hUK : Disjoint U K.1.image)
    {L μ μ' : FramedLink (𝓡 3) K.sphereComplement}
    (hUL : ∀ p ∈ L.image, ∀ q ∈ U, toSphereThree q ≠ p.1) (P W : ℝ × ℝ → E)
    (hP : ContDiff ℝ ∞ P) (hW : ContDiff ℝ ∞ W)
    (hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t))
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∈ U)
    (hμ : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' μ.support = range fun t =>
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint (P (0, t)) (W (0, t))))
    (hμ' : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' μ'.support = range fun t =>
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint (P (1, t)) (W (1, t))))
    (hd : Disjoint L.image μ.image) (hd' : Disjoint L.image μ'.image) :
    (L.union μ hd).IsIsotopic (L.union μ' hd') := by
  classical
  have hoff : ∀ q ∈ U, toSphereThree q ∈ K.sphereComplement := fun q hq ⟨a, ha, he⟩ =>
    hUK.notMem_of_mem_left hq (toSphereThree_injective he ▸ ha)
  have hP0 : P (0, 0) ∈ U := hmem 0 ⟨le_rfl, zero_le_one⟩ 0
  let ψ : E → K.sphereComplement := fun q =>
    if h : q ∈ U then ⟨toSphereThree q, hoff q h⟩ else ⟨toSphereThree (P (0, 0)), hoff _ hP0⟩
  have hval : ∀ q ∈ U, (ψ q : SphereThree) = toSphereThree q := fun q hq => by
    simp only [ψ, dif_pos hq]
  have hψs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ U := fun q hq =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ q).1
      ((contMDiff_toSphereThree q).contMDiffWithinAt.congr (fun r hr => hval r hr) (hval q hq))
  have hψi : InjOn ψ U := fun a ha b hb e =>
    toSphereThree_injective ((hval a ha).symm.trans ((congrArg Subtype.val e).trans (hval b hb)))
  have htan : ∀ v : TangentBundle (𝓡 3) E, v.proj ∈ U →
      tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap (𝓡 3) (𝓡 3) ψ v) =
        tangentMap (𝓡 3) (𝓡 3) toSphereThree v := fun v hv => by
    have he : (Subtype.val ∘ ψ) =ᶠ[𝓝 v.proj] toSphereThree :=
      eventually_of_mem (hU.mem_nhds hv) hval
    rw [← tangentMap_comp_at v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hψs.contMDiffAt (hU.mem_nhds hv)).mdifferentiableAt (by simp))]
    refine Bundle.TotalSpace.ext he.self_of_nhds ?_
    simp only [tangentMap]
    rw [he.mfderiv_eq]
    rfl
  have hψd : ∀ q ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) ψ q) := fun q hq a b hab => by
    have e := (htan ⟨q, a⟩ hq).symm.trans (Eq.trans (congrArg (tangentMap (𝓡 3) (𝓡 3) Subtype.val)
      (show tangentMap (𝓡 3) (𝓡 3) ψ ⟨q, a⟩ = tangentMap (𝓡 3) (𝓡 3) ψ ⟨q, b⟩ from
        Bundle.TotalSpace.ext rfl (heq_of_eq hab))) (htan ⟨q, b⟩ hq))
    exact mfderiv_toSphereThree_injective q (eq_of_heq (Bundle.TotalSpace.mk.inj e).2)
  have hF := isSmoothFamily_spaceKnot P W hP hW hknot
  have hmem' : ∀ (s : ℝ) t, P (smoothTransition s, t) ∈ U := fun s t =>
    hmem _ ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩ t
  let Φ : Fin 1 → ℝ × ℝ → TangentBundle (𝓡 3) K.sphereComplement := fun _ x =>
    tangentMap (𝓡 3) (𝓡 3) ψ
      (spaceFramedPoint (P (smoothTransition x.1, x.2)) (W (smoothTransition x.1, x.2)))
  have hΦ : FramedLink.IsSmoothFamily Φ := ⟨fun i x => (contMDiffAt_tangentMap hU hψs
    (show (spaceFramedPoint _ _).proj ∈ U from hmem' x.1 x.2)).comp x (hF.1 i x),
      fun s => isFramedLinkBand_mapOn (hF.2 s) hU hψs hψi hψd fun _ t => hmem' s t⟩
  have hh := (FramedLink.isSmoothFamily_const L).append hΦ fun s => disjoint_left.2 fun x hx hx' =>
    by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx'
    exact hUL _ hx _ (hmem' s t) (hval _ (hmem' s t)).symm
  have hsupp : ∀ (s : ℝ) (ν : FramedLink (𝓡 3) K.sphereComplement) (hν : Disjoint L.image ν.image),
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' ν.support = range (fun t =>
        tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint (P (smoothTransition s, t))
          (W (smoothTransition s, t)))) →
      (hh.member s).support = (L.union ν hν).support := by
    intro s ν hν e
    have e' : ν.support = range fun t => Φ 0 (s, t) := by
      refine K.injective_tangentMap_val.image_injective (e.trans ?_)
      rw [← range_comp]
      exact congrArg range (funext fun t => (htan _ (hmem' s t)).symm)
    rw [FramedLink.support_union, e']
    show (⋃ i, range fun t => Fin.append (fun k (p : ℝ × ℝ) => L.band k p.2) Φ i (s, t)) = _
    simp only [FramedLink.support]
    ext x
    simp only [mem_iUnion, mem_union, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      induction i using Fin.addCases with
      | left i => exact .inl ⟨i, t, by simp⟩
      | right i => exact .inr ⟨t, by simp [Subsingleton.elim i 0]⟩
    · rintro (⟨i, t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨Fin.castAdd _ i, t, by simp⟩
      · exact ⟨Fin.natAdd _ 0, t, by simp⟩
  exact .trans _ _ _ (FramedLink.isIsotopic_of_support_eq
      (hsupp 0 μ hd (by rw [smoothTransition.zero]; exact hμ)).symm)
    (.trans _ _ _ hh.isIsotopic (FramedLink.isIsotopic_of_support_eq
      (hsupp 1 μ' hd' (by rw [smoothTransition.one]; exact hμ'))))

/-- An injective chart of space maps neighbourhoods onto neighbourhoods, with smooth inverse. -/
private theorem map_nhds_chart {Φ : E → E} {W : Set E} (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ W) (hΦi : InjOn Φ W) (hΦd : ∀ q ∈ W, Injective (fderiv ℝ Φ q)) {q : E}
    (hq : q ∈ W) : map Φ (𝓝 q) = 𝓝 (Φ q) ∧ ContDiffAt ℝ ∞ (invFunOn Φ W) (Φ q) := by
  have hb : Bijective (fderiv ℝ Φ q) :=
    ⟨hΦd q hq, (LinearMap.injective_iff_surjective
      (f := ((fderiv ℝ Φ q : E →L[ℝ] E) : E →ₗ[ℝ] E))).1 (hΦd q hq)⟩
  obtain ⟨h1, h2⟩ := map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 3) (J := 𝓡 3) hW hΦ.contMDiffOn
    hΦi hq (by rw [mfderiv_eq_fderiv]; exact hb)
  exact ⟨h1, contMDiffAt_iff_contDiffAt.1 h2⟩

/-- Near a point where the knot is vertical, some tube missing a given link has its meridian disc
in space around that point, transverse to the vertical. -/
private theorem exists_tube_disc {Φ : E → E} {W : Set E} (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ W) (hΦi : InjOn Φ W) (hΦd : ∀ q ∈ W, Injective (fderiv ℝ Φ q))
    {q₀ : E} (hq₀ : q₀ ∈ W) (hline : ∀ q ∈ W, (Φ q ∈ K.1.image ↔ horizontalPart (q - q₀) = 0))
    (L : FramedLink (𝓡 3) K.sphereComplement) :
    ∃ (f : Circle × ℂ → SphereThree) (g : ℂ → E) (O : Set ℂ), K.IsSmoothTube f ∧
      Disjoint (Subtype.val '' L.image) (range f) ∧ IsOpen O ∧ (0 : ℂ) ∈ O ∧ g 0 = q₀ ∧
      ContDiffOn ℝ ∞ g O ∧ (∀ w ∈ O, toSphereThree (Φ (g w)) = f (1, w)) ∧
      Injective (horizontalPart.comp (fderiv ℝ g 0)) := by
  have hK₀ : toSphereThree (Φ q₀) ∈ K.1.sphereImage :=
    mem_image_of_mem _ ((hline q₀ hq₀).2 (by simp))
  have hinv : ∀ q ∈ W, Φ '' W ∈ 𝓝 (Φ q) ∧ ContDiffAt ℝ ∞ (invFunOn Φ W) (Φ q) := fun q hq => by
    obtain ⟨h1, h2⟩ := map_nhds_chart hW hΦ hΦi hΦd hq
    exact ⟨h1 ▸ Filter.image_mem_map (hW.mem_nhds hq), h2⟩
  have hΦW : IsOpen (Φ '' W) := isOpen_iff_mem_nhds.2 fun y ⟨q, hq, e⟩ => e ▸ (hinv q hq).1
  obtain ⟨f₀, hf₀⟩ := K.exists_isSmoothTube
  obtain ⟨z₀, hz₀⟩ := hf₀.2.2.2.symm ▸ hK₀
  -- turn the tube so that `1` lies over the point
  let T : Circle × ℂ → Circle × ℂ := fun p => (z₀ * p.1, p.2)
  have hmul : ∀ z : Circle, ContMDiff (𝓡 1) (𝓡 1) ∞ (fun y : Circle => z * y) := fun z =>
    contMDiff_mul_left
  have hT : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ T :=
    ((hmul z₀).comp contMDiff_fst).prodMk contMDiff_snd
  have hTi : ∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) T p) := by
    intro p
    let T' : Circle × ℂ → Circle × ℂ := fun p => (z₀⁻¹ * p.1, p.2)
    have hT' : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ T' :=
      ((hmul z₀⁻¹).comp contMDiff_fst).prodMk contMDiff_snd
    have hc := mfderiv_comp p (hT'.mdifferentiableAt (by simp) (x := T p))
      (hT.mdifferentiableAt (by simp) (x := p))
    rw [show T' ∘ T = id from funext fun p => by simp [T, T'], mfderiv_id] at hc
    exact fun v w e => (DFunLike.congr_fun hc v).trans
      ((congrArg _ e).trans (DFunLike.congr_fun hc w).symm)
  have hf₁ : K.IsSmoothTube (f₀ ∘ T) := by
    refine ⟨hf₀.1.comp ((Homeomorph.mulLeft z₀).prodCongr (Homeomorph.refl ℂ)).isOpenEmbedding,
      hf₀.2.1.comp hT, fun p => ?_, ?_⟩
    · rw [mfderiv_comp p (hf₀.2.1.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))]
      exact (hf₀.2.2.1 _).comp (hTi p)
    · rw [← hf₀.2.2.2]
      exact (Homeomorph.mulLeft z₀).surjective.range_comp fun z => f₀ (z, 0)
  -- squeeze it off the link
  have hcl : IsClosed (Subtype.val '' L.image) :=
    (L.isCompact_image.image continuous_subtype_val).isClosed
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hcl.isOpen_compl.preimage hf₁.1.continuous) fun p hp => by
      rintro ⟨x, -, hx⟩
      refine x.2 ?_
      rw [hx, show p = (p.1, 0) from Prod.ext rfl hp.2]
      exact hf₁.2.2.2 ▸ ⟨p.1, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  set f : Circle × ℂ → SphereThree :=
    fun p => (f₀ ∘ T) (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2) with hfdef
  have hf : K.IsSmoothTube f := hf₁.squash hε
  have hf10 : f (1, 0) = toSphereThree (Φ q₀) := by
    simp [hfdef, T, hz₀]
  have hdisj : Disjoint (Subtype.val '' L.image) (range f) := by
    refine disjoint_left.2 fun x hx ⟨p, hpx⟩ => huv (show
      (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2) ∈ u ×ˢ v from ⟨hu (mem_univ p.1), hball ?_⟩)
        (show f p ∈ _ from hpx ▸ hx)
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hε]
    exact (OpenPartialHomeomorph.univBall (0 : ℂ) ε).map_source
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  -- the tube in space near the point
  let O : Set (Circle × ℂ) :=
    f ⁻¹' ({SphereThree.northPole}ᶜ ∩ ofSphereThree ⁻¹' (Φ '' W))
  have hO : IsOpen O := (continuousOn_ofSphereThree.isOpen_inter_preimage isOpen_compl_singleton
    hΦW).preimage hf.1.continuous
  have hO0 : ((1 : Circle), (0 : ℂ)) ∈ O := by
    refine ⟨?_, ?_⟩ <;> rw [hf10]
    · exact toSphereThree_ne_northPole _
    · show ofSphereThree (toSphereThree (Φ q₀)) ∈ Φ '' W
      rw [ofSphereThree_toSphereThree]
      exact mem_image_of_mem Φ hq₀
  let G₀ : ℝ × ℂ → E := fun x => stereographicExtension (f (Circle.exp (2 * π * x.1), x.2)).1
  let G : ℝ × ℂ → E := fun x => invFunOn Φ W (G₀ x)
  let Q : ℝ × ℂ → Circle × ℂ := fun x => (Circle.exp (2 * π * x.1), x.2)
  have hQ : ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Q :=
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
      contDiff_snd.contMDiff
  have hQ0 : Q (0, 0) = (1, 0) := by simp [Q]
  have hG₀ : ∀ x, Q x ∈ O → ContDiffAt ℝ ∞ G₀ x := fun x hx => by
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
    have h1 : ContDiff ℝ ∞ fun y => (f (Q y)).1 :=
      contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (hf.2.1.comp hQ))
    exact (contDiffAt_stereographicExtension
      fun e => hx.1 ((SphereThree.eq_northPole_iff _).2 e)).comp
        (f := fun y => (f (Q y)).1) x h1.contDiffAt
  have hGW : ∀ x, Q x ∈ O → G x ∈ W ∧ Φ (G x) = G₀ x := fun x hx => by
    obtain ⟨q, hq, e⟩ := hx.2
    exact ⟨invFunOn_mem ⟨q, hq, e⟩, invFunOn_eq ⟨q, hq, e⟩⟩
  have hG : ∀ x, Q x ∈ O → ContDiffAt ℝ ∞ G x := fun x hx => by
    obtain ⟨q, hq, e⟩ := hx.2
    have h2 := (hinv q hq).2
    rw [show Φ q = G₀ x from e] at h2
    exact h2.comp x (hG₀ x hx)
  have hGQ : ∀ x, Q x ∈ O → toSphereThree (Φ (G x)) = f (Q x) := fun x hx => by
    rw [(hGW x hx).2]
    exact toSphereThree_ofSphereThree hx.1
  have hG0 : G (0, 0) = q₀ := by
    show invFunOn Φ W (ofSphereThree (f (Q (0, 0)))) = q₀
    rw [hQ0, hf10, ofSphereThree_toSphereThree]
    exact hΦi (invFunOn_mem ⟨q₀, hq₀, rfl⟩) hq₀ (invFunOn_eq ⟨q₀, hq₀, rfl⟩)
  have hQO : Q (0, 0) ∈ O := by rw [hQ0]; exact hO0
  have hd0 := ((hG (0, 0) hQO).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ G (0, 0)
  have hDinj : Injective D := by
    have he : (toSphereThree ∘ (Φ ∘ G)) =ᶠ[𝓝 (0, 0)] f ∘ Q :=
      eventually_of_mem ((hO.preimage hQ.continuous).mem_nhds hQO) hGQ
    have hΦ0 := ((hΦ.contDiffAt (hW.mem_nhds (hG0.symm ▸ hq₀ : G (0, 0) ∈ W))).differentiableAt
      (by simp)).hasFDerivAt
    have hd1 := hΦ0.comp ((0, 0) : ℝ × ℂ) hd0
    suffices h : Injective (fderiv ℝ (Φ ∘ G) (0, 0)) by
      rw [hd1.fderiv] at h
      exact Injective.of_comp (f := fderiv ℝ Φ (G (0, 0))) h
    have e := he.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓡 3)
    rw [mfderiv_comp ((0, 0) : ℝ × ℂ) (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        hd1.hasMFDerivAt.mdifferentiableAt,
      mfderiv_comp ((0, 0) : ℝ × ℂ) (hf.2.1.mdifferentiableAt (by simp))
        (hQ.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at e
    have hQi : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Q (0, 0)) := by
      have hfst : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ) (Prod.fst : ℝ × ℂ → ℝ) (0, 0)
          (ContinuousLinearMap.fst ℝ ℝ ℂ) := hasFDerivAt_fst.hasMFDerivAt
      have hexp0 : MDifferentiableAt 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) 0 :=
        (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).mdifferentiableAt
          (n := ∞) (by simp)
      have hexp := hexp0.hasMFDerivAt
      have h1 := (hexp.comp ((0, 0) : ℝ × ℂ) hfst).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0, 0) : ℝ × ℂ))).hasMFDerivAt
      rw [HasMFDerivAt.mfderiv (f := Q) h1]
      intro v w e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      refine Prod.ext ?_ e2
      have hne := MobiusBand.mfderiv_circleExp_ne_zero 0
      let L₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) 0
      have e1' : v.1 • L₁ (1 : ℝ) = w.1 • L₁ (1 : ℝ) := by
        rw [← L₁.map_smul, ← L₁.map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
        exact e1
      exact smul_left_injective ℝ hne e1'
    intro v w hvw
    have := (DFunLike.congr_fun e v).symm.trans
      ((congrArg (mfderiv (𝓡 3) (𝓡 3) toSphereThree _) hvw).trans (DFunLike.congr_fun e w))
    exact hQi (hf.2.2.1 _ this)
  -- along the knot the tube is vertical
  have hcore : ∀ᶠ s : ℝ in 𝓝 0, horizontalPart (G (s, 0) - q₀) = 0 := by
    have hc : ContinuousAt (fun s : ℝ => G (s, 0)) 0 :=
      ((hG _ hQO).continuousAt).comp (f := fun s : ℝ => (s, (0 : ℂ))) (by fun_prop)
    filter_upwards [hc.preimage_mem_nhds (hW.mem_nhds (show G (0, 0) ∈ W by rw [hG0]; exact hq₀)),
      ((hO.preimage hQ.continuous).preimage (by fun_prop : Continuous fun s : ℝ => (s, (0 : ℂ)))
        ).mem_nhds (show Q (0, 0) ∈ O by rw [hQ0]; exact hO0)] with s hsW hsO
    refine (hline _ hsW).1 ?_
    obtain ⟨a, ha, e⟩ : f (Q (s, 0)) ∈ K.1.sphereImage := hf.2.2.2 ▸ ⟨_, rfl⟩
    show Φ (G (s, 0)) ∈ K.1.image
    rwa [show Φ (G (s, 0)) = a by
      rw [(hGW _ hsO).2]
      show ofSphereThree (f (Q (s, 0))) = a
      rw [← e, ofSphereThree_toSphereThree]]
  have hker : horizontalPart (D (1, 0)) = 0 := by
    have h1 := horizontalPart.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hd0.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℂ)))
        ).sub_const q₀)
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hcore)
  have hslice : HasFDerivAt (fun w : ℂ => G (0, w)) (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 :=
    hd0.comp (0 : ℂ) ((hasFDerivAt_const (0 : ℝ) (0 : ℂ)).prodMk (hasFDerivAt_id _))
  refine ⟨f, fun w => G (0, w), {w | Q (0, w) ∈ O}, hf, hdisj, hO.preimage (hQ.continuous.comp
    (by fun_prop)), hQO, hG0, fun w hw => ((hG _ hw).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt, fun w hw => by
        rw [hGQ _ hw]; simp [Q], ?_⟩
  rw [hslice.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : horizontalPart (D (0, v)) = 0 := hv
  have key : ∀ q : E, horizontalPart q = 0 → q = q 2 • EuclideanSpace.single (2 : Fin 3) 1 := by
    intro q hq
    rw [horizontalPart_apply] at hq
    ext i
    fin_cases i
    · simpa using congrArg Complex.re hq
    · simpa using congrArg Complex.im hq
    · simp
  have h10 : D (1, 0) 2 ≠ 0 := fun e => by
    have h0 := key _ hker
    rw [e, zero_smul, ← map_zero D] at h0
    exact one_ne_zero (congrArg Prod.fst (hDinj h0))
  have hz : D (D (0, v) 2 • ((1 : ℝ), (0 : ℂ)) - D (1, 0) 2 • ((0 : ℝ), v)) = 0 := by
    rw [map_sub, map_smul, map_smul, key _ hker, key _ hv']
    simp [smul_smul, mul_comm]
  have h2 := congrArg Prod.snd (hDinj (hz.trans (map_zero D).symm))
  simpa [h10] using h2

/-- An immersion transverse to the vertical carries every small circle, through framed knots off
the vertical, to its linear part. -/
private theorem exists_linearFamily {g : ℂ → E} {O : Set ℂ} (hO : IsOpen O) (hO0 : (0 : ℂ) ∈ O)
    {q₀ : E} (hg0 : g 0 = q₀) (hg : ContDiffOn ℝ ∞ g O) {A : ℂ →L[ℝ] ℂ}
    (hA0 : horizontalPart.comp (fderiv ℝ g 0) = A) (hA : Injective A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ P W : ℝ × ℝ → E, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ W ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
        dist (P (u, t)) q₀ < δ ∧ horizontalPart (P (u, t) - q₀) ≠ 0) ∧
      (∀ t, (η : ℂ) * unitLoop t ∈ O ∧ P (0, t) = g ((η : ℂ) * unitLoop t) ∧
        W (0, t) = fderiv ℝ g ((η : ℂ) * unitLoop t) ((η : ℂ) * unitLoop t)) ∧
      ∀ t, P (1, t) = q₀ + horizontalVec (A ((η : ℂ) * unitLoop t)) ∧
        W (1, t) = horizontalVec (A ((η : ℂ) * unitLoop t)) := by
  obtain ⟨cA, hcA, hcA'⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
  set k : ℝ := (2 * (cA : ℝ))⁻¹ with hk
  have hcA0 : (0 : ℝ) < cA := NNReal.coe_pos.2 hcA
  have hk0 : 0 < k := by positivity
  have hAk : ∀ v, 2 * k * ‖v‖ ≤ ‖A v‖ := fun v => by
    have h := hcA'.le_mul_dist v 0
    rw [dist_zero_right, map_zero, dist_zero_right] at h
    replace h : ‖v‖ ≤ cA * ‖A v‖ := h
    rw [hk]
    field_simp
    linarith
  have hdg : ∀ w ∈ O, HasFDerivAt g (fderiv ℝ g w) w := fun w hw =>
    ((hg.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have hcont : ContinuousAt (fun w => horizontalPart.comp (fderiv ℝ g w)) 0 :=
    (continuous_const.clm_comp continuous_id).continuousAt.comp
      ((hg.contDiffAt (hO.mem_nhds hO0)).fderiv_right (m := 0) (by simp)).continuousAt
  have hgc : ContinuousAt g 0 := (hdg 0 hO0).continuousAt
  obtain ⟨η₁, hη₁, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hO.mem_nhds hO0) (inter_mem
    (hcont.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hk0))
    (hgc.preimage_mem_nhds (Metric.ball_mem_nhds (g 0) hδ))))
  refine ⟨min (η₁ / 2) (δ / (2 * (‖A‖ + 1))), lt_min (by linarith) (by positivity),
    fun η hη hle => ?_⟩
  have hηA : (2 * (‖A‖ + 1)) * η ≤ δ := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact hle.trans (min_le_right _ _)
  have hwη : ∀ t, ‖(η : ℂ) * unitLoop t‖ = η := fun t => by
    rw [norm_mul, norm_unitLoop, Complex.norm_real, Real.norm_of_nonneg hη.le, mul_one]
  have hB : ∀ w : ℂ, ‖w‖ ≤ η → w ∈ Metric.ball (0 : ℂ) η₁ := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hle.trans (min_le_left (η₁ / 2) _)]
  have hBO : ∀ w ∈ Metric.ball (0 : ℂ) η₁, w ∈ O ∧
      ‖horizontalPart.comp (fderiv ℝ g w) - A‖ ≤ k ∧ dist (g w) q₀ < δ := fun w hw =>
    ⟨(hball hw).1, hA0 ▸ mem_closedBall_iff_norm.1 (hball hw).2.1, hg0 ▸ (hball hw).2.2⟩
  have hmv : ∀ w ∈ Metric.ball (0 : ℂ) η₁, ∀ w' ∈ Metric.ball (0 : ℂ) η₁,
      ‖horizontalPart (g w) - horizontalPart (g w') - A (w - w')‖ ≤ k * ‖w - w'‖ :=
    fun w hw w' hw' => Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun w => horizontalPart (g w))
      (fun x hx => (horizontalPart.hasFDerivAt.comp x (hdg x (hBO x hx).1)).hasFDerivWithinAt)
      (fun x hx => (hBO x hx).2.1) (convex_ball _ _) hw' hw
  let w : ℝ → ℂ := fun t => (η : ℂ) * unitLoop t
  have hwc : ContDiff ℝ ∞ w := contDiff_const.mul contDiff_unitLoop
  let G : ℝ → ℂ → E := fun u v => g v + u • (q₀ + horizontalVec (A v) - g v)
  let DG : ℝ → ℂ → ℂ →L[ℝ] E := fun u v =>
    fderiv ℝ g v + u • (horizontalVec.comp A - fderiv ℝ g v)
  let P₁ : ℝ × ℝ → E := fun x => G x.1 (w x.2)
  let W₁ : ℝ × ℝ → E := fun x => DG x.1 (w x.2) (w x.2)
  have hwx : ∀ x : ℝ × ℝ, w x.2 ∈ O := fun x => (hBO _ (hB _ (hwη _).le)).1
  have hgw : ContDiff ℝ ∞ fun x : ℝ × ℝ => g (w x.2) :=
    hg.comp_contDiff (hwc.comp contDiff_snd) hwx
  have hdw : ContDiff ℝ ∞ fun x : ℝ × ℝ => fderiv ℝ g (w x.2) :=
    (hg.fderiv_of_isOpen hO le_rfl).comp_contDiff (hwc.comp contDiff_snd) hwx
  have hwx' : ContDiff ℝ ∞ fun x : ℝ × ℝ => w x.2 := hwc.comp contDiff_snd
  have hP₁ : ContDiff ℝ ∞ P₁ := hgw.add (contDiff_fst.smul
    ((contDiff_const.add (horizontalVec.contDiff.comp (A.contDiff.comp hwx'))).sub hgw))
  have hW₁ : ContDiff ℝ ∞ W₁ :=
    ((hdw.add (contDiff_fst.smul (contDiff_const.sub hdw))).clm_apply hwx')
  have hhor : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Metric.ball (0 : ℂ) η₁, ∀ v' ∈ Metric.ball (0 : ℂ) η₁,
      k * ‖v - v'‖ ≤ ‖horizontalPart (G u v - G u v')‖ := by
    intro u hu v hv v' hv'
    have e : horizontalPart (G u v - G u v') = A (v - v') +
        (1 - u) • (horizontalPart (g v) - horizontalPart (g v') - A (v - v')) := by
      simp only [G, map_sub, map_add, map_smul, horizontalPart_horizontalVec]
      module
    rw [e]
    refine le_trans ?_ (norm_sub_le_norm_add _ _)
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2)]
    have h1 := mul_le_of_le_one_left (norm_nonneg
      (horizontalPart (g v) - horizontalPart (g v') - A (v - v'))) (show 1 - u ≤ 1 by linarith [hu.1])
    linarith [hAk (v - v'), hmv v hv v' hv']
  have hG0 : ∀ u, G u 0 = q₀ := fun u => by simp [G, hg0]
  have hknot₁ : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P₁ (u, t)) fun t => W₁ (u, t) := by
    intro u hu
    have hP₁' : ContDiff ℝ ∞ fun t => P₁ (u, t) :=
      hP₁.comp (f := fun t : ℝ => (u, t)) (contDiff_const.prodMk contDiff_id)
    have hW₁' : ContDiff ℝ ∞ fun t => W₁ (u, t) :=
      hW₁.comp (f := fun t : ℝ => (u, t)) (contDiff_const.prodMk contDiff_id)
    refine isSpaceKnot_radial (G := G u) (D := DG u) hη (fun t => ?_) (fun t => ?_) (fun s t e => ?_)
      hP₁' hW₁'
    · exact (hdg _ (hwx (u, t))).add (((horizontalVec.hasFDerivAt.comp _ A.hasFDerivAt
        ).const_add q₀ |>.sub (hdg _ (hwx (u, t)))).const_smul u)
    · refine (injective_iff_map_eq_zero _).2 fun v hv => norm_le_zero_iff.1 ?_
      have e : horizontalPart (DG u (w t) v) = A v +
          (1 - u) • ((horizontalPart.comp (fderiv ℝ g (w t))) - A) v := by
        simp only [DG, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, map_sub,
          horizontalPart_horizontalVec]
        module
      rw [show DG u (w t) v = 0 from hv, map_zero, eq_comm, add_eq_zero_iff_eq_neg] at e
      have h1 := hAk v
      rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2)] at h1
      have h2 := ((horizontalPart.comp (fderiv ℝ g (w t))) - A).le_of_opNorm_le
        (hBO _ (hB _ (hwη t).le)).2.1 v
      have h3 := mul_le_of_le_one_left
        (norm_nonneg (((horizontalPart.comp (fderiv ℝ g (w t))) - A) v))
        (show 1 - u ≤ 1 by linarith [hu.1])
      nlinarith [norm_nonneg v]
    · have h1 := hhor u hu _ (hB _ (hwη s).le) _ (hB _ (hwη t).le)
      rw [e, sub_self, map_zero, norm_zero] at h1
      have h2 : (η : ℂ) * unitLoop s - (η : ℂ) * unitLoop t = 0 :=
        norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hk0)
      exact mul_left_cancel₀ (by exact_mod_cast hη.ne') (sub_eq_zero.1 h2)
  refine ⟨P₁, W₁, hP₁, hW₁, hknot₁, fun u hu t => ⟨?_, fun e => ?_⟩,
    fun t => ⟨hwx (0, t), by simp [P₁, G, w], by simp [W₁, DG, w]⟩,
    fun t => ⟨by simp [P₁, G, w], by simp [W₁, DG, w]⟩⟩
  · refine Metric.mem_ball.1 ((convex_ball q₀ δ).add_smul_sub_mem (x := g (w t))
      (y := q₀ + horizontalVec (A (w t))) (Metric.mem_ball.2 (hBO _ (hB _ (hwη t).le)).2.2) ?_ hu)
    rw [Metric.mem_ball, dist_self_add_left, norm_horizontalVec]
    refine (A.le_opNorm _).trans_lt ?_
    rw [hwη]
    nlinarith [norm_nonneg A]
  · have h1 := hhor u hu _ (hB _ (hwη t).le) 0 (Metric.mem_ball_self hη₁)
    rw [hG0, show horizontalPart (G u (w t) - q₀) = 0 from e, norm_zero, sub_zero, hwη] at h1
    nlinarith

/-- An injective linear map carries a circle, through framed knots off the vertical, to the same
or the opposite circle scaled and turned. -/
private theorem exists_similarityFamily (q₀ : E) {A : ℂ →L[ℝ] ℂ} (hA : Injective A) {η : ℝ}
    (hη : 0 < η) :
    ∃ (P W : ℝ × ℝ → E) (z₁ : ℂ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ z₁ ≠ 0 ∧ ‖z₁‖ ≤ 2 * ‖A‖ * η ∧
      ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ W ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
        ∃ z : ℂ, P (u, t) = q₀ + horizontalVec z ∧ z ≠ 0 ∧ ‖z‖ ≤ 2 * ‖A‖ * η) ∧
      (∀ t, P (0, t) = q₀ + horizontalVec (A ((η : ℂ) * unitLoop t)) ∧
        W (0, t) = horizontalVec (A ((η : ℂ) * unitLoop t))) ∧
      ∀ t, P (1, t) = q₀ + horizontalVec (z₁ * unitLoop (ε * t)) ∧
        W (1, t) = horizontalVec (z₁ * unitLoop (ε * t)) := by
  let w : ℝ → ℂ := fun t => (η : ℂ) * unitLoop t
  have hwc : ContDiff ℝ ∞ w := contDiff_const.mul contDiff_unitLoop
  have hwη : ∀ t, ‖(η : ℂ) * unitLoop t‖ = η := fun t => by
    rw [norm_mul, norm_unitLoop, Complex.norm_real, Real.norm_of_nonneg hη.le, mul_one]
  have hw0 : ∀ t, w t ≠ 0 := fun t => norm_ne_zero_iff.1 ((hwη t).trans_ne hη.ne')
  have hwx' : ContDiff ℝ ∞ fun x : ℝ × ℝ => w x.2 := hwc.comp contDiff_snd
  obtain ⟨α, β, hαβ, hα, hβ, hAw⟩ := exists_conj_decomposition A hA
  obtain ⟨a, b, z₁, ε, hε, hz₁, hab, ha1, hb1, hend⟩ : ∃ (a b : ℝ → ℂ) (z₁ : ℂ) (ε : ℝ),
      (ε = 1 ∨ ε = -1) ∧ z₁ ≠ 0 ∧ ((∀ u ∈ Icc (0 : ℝ) 1, ‖b u‖ < ‖a u‖) ∨
        ∀ u ∈ Icc (0 : ℝ) 1, ‖a u‖ < ‖b u‖) ∧
      (ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ a 0 = α ∧ b 0 = β) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ‖a u‖ ≤ ‖A‖ ∧ ‖b u‖ ≤ ‖A‖) ∧
      ∀ t, a 1 * w t + b 1 * (starRingEnd ℂ) (w t) = z₁ * unitLoop (ε * t) := by
    have hle : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖(1 - u) • z‖ ≤ ‖z‖ := fun u hu z => by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1])
    have hsm : ∀ z : ℂ, ContDiff ℝ ∞ fun u : ℝ => (1 - u) • z := fun z =>
      (contDiff_const.sub contDiff_id).smul contDiff_const
    have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    rcases lt_or_gt_of_ne hαβ with h | h
    · exact ⟨fun u => (1 - u) • α, fun _ => β, β * η, -1, .inr rfl,
        mul_ne_zero (norm_pos_iff.1 ((norm_nonneg α).trans_lt h)) hηc,
        .inr fun u hu => (hle u hu α).trans_lt h,
        ⟨hsm α, contDiff_const, by simp, rfl⟩, fun u hu => ⟨(hle u hu α).trans hα, hβ⟩,
        fun t => by simp [w, conj_unitLoop, mul_assoc]⟩
    · exact ⟨fun _ => α, fun u => (1 - u) • β, α * η, 1, .inl rfl,
        mul_ne_zero (norm_pos_iff.1 ((norm_nonneg β).trans_lt h)) hηc,
        .inl fun u hu => (hle u hu β).trans_lt h,
        ⟨contDiff_const, hsm β, rfl, by simp⟩, fun u hu => ⟨hα, (hle u hu β).trans hβ⟩,
        fun t => by simp [w, mul_assoc]⟩
  let Bu : ℝ → ℂ →L[ℝ] ℂ := fun u => a u • ContinuousLinearMap.id ℝ ℂ +
    b u • Complex.conjCLE.toContinuousLinearMap
  have hBu : ∀ u v, Bu u v = a u * v + b u * (starRingEnd ℂ) v := fun u v => by simp [Bu]
  have hBinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v, Bu u v = 0 → v = 0 := fun u hu v hv => by
    rw [hBu, add_eq_zero_iff_eq_neg] at hv
    have e := congrArg norm hv
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj] at e
    by_contra hne
    have e' := mul_right_cancel₀ (norm_ne_zero_iff.2 hne) e
    rcases hab with h | h
    · exact (h u hu).ne e'.symm
    · exact (h u hu).ne e'
  let P₂ : ℝ × ℝ → E := fun x => q₀ + horizontalVec (Bu x.1 (w x.2))
  let W₂ : ℝ × ℝ → E := fun x => horizontalVec (Bu x.1 (w x.2))
  have hW₂ : ContDiff ℝ ∞ W₂ := horizontalVec.contDiff.comp ((((ha1.1.comp contDiff_fst).smul
    contDiff_const).add ((ha1.2.1.comp contDiff_fst).smul contDiff_const)).clm_apply hwx')
  have hP₂ : ContDiff ℝ ∞ P₂ := contDiff_const.add hW₂
  have hknot₂ : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P₂ (u, t)) fun t => W₂ (u, t) :=
    fun u hu => by
      have hP₂' : ContDiff ℝ ∞ fun t => P₂ (u, t) :=
        hP₂.comp (f := fun t : ℝ => (u, t)) (contDiff_const.prodMk contDiff_id)
      have hW₂' : ContDiff ℝ ∞ fun t => W₂ (u, t) :=
        hW₂.comp (f := fun t : ℝ => (u, t)) (contDiff_const.prodMk contDiff_id)
      refine isSpaceKnot_radial (G := fun v => q₀ + horizontalVec (Bu u v))
        (D := fun _ => horizontalVec.comp (Bu u)) hη (fun t => ?_) (fun t => ?_) (fun s t e => ?_)
        hP₂'
        hW₂'
      · exact (horizontalVec.hasFDerivAt.comp _ (Bu u).hasFDerivAt).const_add q₀
      · refine (injective_iff_map_eq_zero _).2 fun v hv => hBinj u hu v ?_
        rw [← horizontalPart_horizontalVec (Bu u v)]
        exact (congrArg horizontalPart hv).trans (map_zero _)
      · have e1 := congrArg horizontalPart (add_left_cancel e)
        rw [horizontalPart_horizontalVec, horizontalPart_horizontalVec, ← sub_eq_zero,
          ← map_sub] at e1
        exact mul_left_cancel₀ (by exact_mod_cast hη.ne') (sub_eq_zero.1 (hBinj u hu _ e1))
  have hBle : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ‖Bu u (w t)‖ ≤ 2 * ‖A‖ * η := fun u hu t => by
    rw [hBu]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (a u), norm_mul (b u), Complex.norm_conj, hwη]
    nlinarith [hb1 u hu]
  refine ⟨P₂, W₂, z₁, ε, hε, hz₁, ?_, hP₂, hW₂, hknot₂,
    fun u hu t => ⟨_, rfl, fun e => hw0 t (hBinj u hu _ e), hBle u hu t⟩, fun t => ?_,
    fun t => ⟨by simp only [P₂, hBu, hend], by simp only [W₂, hBu, hend]⟩⟩
  · have e := hBle 1 (by norm_num) 0
    rwa [hBu, hend, norm_mul, norm_unitLoop, mul_one] at e
  · have e : Bu 0 (w t) = A (w t) := by rw [hBu, ha1.2.2.1, ha1.2.2.2, hAw]
    exact ⟨by simp [P₂, e, w], by simp [W₂, e, w]⟩

/-- A horizontal circle grows, while its framing turns from radial to vertical. -/
private theorem exists_turningFamily (q₀ : E) {z₁ : ℂ} {ε r : ℝ} (hz₁ : z₁ ≠ 0)
    (hε : ε = 1 ∨ ε = -1) (hr : ‖z₁‖ ≤ r) :
    ∃ P W : ℝ × ℝ → E, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ W ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∃ z : ℂ, P (u, t) = q₀ + horizontalVec z ∧ z ≠ 0 ∧ ‖z‖ ≤ r) ∧
      (∀ t, P (0, t) = q₀ + horizontalVec (z₁ * unitLoop (ε * t)) ∧
        W (0, t) = horizontalVec (z₁ * unitLoop (ε * t))) ∧
      (range fun t => spaceFramedPoint (P (1, t)) (W (1, t))) =
        range fun t => spaceFramedPoint (q₀ + horizontalVec ((r : ℂ) * unitLoop t)) vertical := by
  have hn1 : 0 < ‖z₁‖ := norm_pos_iff.2 hz₁
  let ρ : ℝ → ℝ := fun u => 1 - u + u * (r / ‖z₁‖)
  let z : ℝ → ℂ := fun u => (ρ u : ℂ) * z₁
  have hρ : ∀ u ∈ Icc (0 : ℝ) 1, 0 < ρ u := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · simp [ρ]
    · exact add_pos_of_nonneg_of_pos (by linarith [hu.2]) (mul_pos h (div_pos (hn1.trans_le hr) hn1))
  let P₃ : ℝ × ℝ → E := fun x => q₀ + horizontalVec (z x.1 * unitLoop (ε * x.2))
  let W₃ : ℝ × ℝ → E := fun x => cos (π / 2 * x.1) • horizontalVec (z x.1 * unitLoop (ε * x.2)) +
    sin (π / 2 * x.1) • vertical
  have hzc : ContDiff ℝ ∞ fun x : ℝ × ℝ => horizontalVec (z x.1 * unitLoop (ε * x.2)) :=
    horizontalVec.contDiff.comp (((Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)))).mul
        contDiff_const).mul (contDiff_unitLoop.comp (contDiff_const.mul contDiff_snd)))
  have hP₃ : ContDiff ℝ ∞ P₃ := contDiff_const.add hzc
  have hW₃ : ContDiff ℝ ∞ W₃ :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).smul hzc).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).smul contDiff_const)
  have hz0 : ∀ u ∈ Icc (0 : ℝ) 1, z u ≠ 0 := fun u hu =>
    mul_ne_zero (by exact_mod_cast (hρ u hu).ne') hz₁
  have hknot₃ : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P₃ (u, t)) fun t => W₃ (u, t) :=
    fun u hu => isSpaceKnot_circle q₀ (a := cos (π / 2 * u)) (b := sin (π / 2 * u))
      (hz0 u hu) hε (by
      by_contra! h
      have := Real.sin_sq_add_cos_sq (π / 2 * u)
      simp only [h.1, h.2] at this
      norm_num at this)
  refine ⟨P₃, W₃, hP₃, hW₃, hknot₃, fun u hu t => ⟨_, rfl,
    mul_ne_zero (hz0 u hu) (norm_ne_zero_iff.1 (by simp [norm_unitLoop])), ?_⟩,
    fun t => by simp [P₃, W₃, z, ρ], ?_⟩
  · rw [norm_mul, norm_unitLoop, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hρ u hu).le]
    simp only [ρ]
    rw [add_mul, mul_assoc u, div_mul_cancel₀ _ hn1.ne']
    nlinarith [hu.1, hu.2]
  obtain ⟨s, hs⟩ := exists_unitLoop_eq (w := z₁ / ‖z₁‖) (by simp [hn1.ne'])
  have e1 : ∀ t, P₃ (1, t) = q₀ + horizontalVec ((r : ℂ) * unitLoop (s + ε * t)) := fun t => by
    have : unitLoop (s + ε * t) = unitLoop s * unitLoop (ε * t) := by
      simp [unitLoop, mul_add, Circle.exp_add]
    simp only [P₃, z, ρ, this, hs]
    congr 2
    push_cast
    ring
  have e2 : ∀ t, W₃ (1, t) = vertical := fun t => by simp [W₃]
  simp only [e1, e2]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨s + ε * t, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨ε * (t - s), ?_⟩
    rcases hε with rfl | rfl <;> simp

/-- In smooth coordinates where a piece of a knot is vertical, a horizontal circle about it with
vertical framing is, beside every link away from the neighbourhood of its disc, isotopic to a
meridian of the knot. -/
theorem exists_isMeridianExtension_union_chartCircle {Φ : E → E} {W : Set E} (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ W) (hΦi : InjOn Φ W) (hΦd : ∀ q ∈ W, Injective (fderiv ℝ Φ q))
    {q₀ : E} {r : ℝ} (hr : 0 < r) (hdisc : ∀ z : ℂ, ‖z‖ ≤ r → q₀ + horizontalVec z ∈ W)
    (hline : ∀ q ∈ W, (Φ q ∈ K.1.image ↔ horizontalPart (q - q₀) = 0))
    {L μ : FramedLink (𝓡 3) K.sphereComplement}
    (hL : ∀ p ∈ L.image, ∀ q ∈ W, toSphereThree (Φ q) ≠ p.1)
    (hμ : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' μ.support = range fun t =>
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint
        (Φ (q₀ + horizontalVec ((r : ℂ) * unitLoop t)))
        (fderiv ℝ Φ (q₀ + horizontalVec ((r : ℂ) * unitLoop t)) vertical)))
    (hd : Disjoint L.image μ.image) :
    ∃ U, K.IsMeridianExtension L U ∧ (L.union μ hd).IsIsotopic U := by
  have hq₀ : q₀ ∈ W := by simpa using hdisc 0 (by simpa using hr.le)
  obtain ⟨f, g, O, hf, hfL, hO, hO0, hg0, hg, hgf, hA⟩ := exists_tube_disc hW hΦ hΦi hΦd hq₀ hline L
  set A : ℂ →L[ℝ] ℂ := horizontalPart.comp (fderiv ℝ g 0)
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW q₀ hq₀
  obtain ⟨η₀, hη₀, hfam⟩ := exists_linearFamily hO hO0 hg0 hg (A := A) rfl hA hδ
  set η := min η₀ (r / (2 * (‖A‖ + 1))) with hη'
  have hden : 0 < 2 * (‖A‖ + 1) := by positivity
  have hη : 0 < η := lt_min hη₀ (div_pos hr hden)
  have hηr : 2 * ‖A‖ * η ≤ r := by
    have h : η * (2 * (‖A‖ + 1)) ≤ r := (le_div_iff₀ hden).1 (min_le_right _ _)
    nlinarith
  obtain ⟨P₁, W₁, hP₁, hW₁, hknot₁, hpts₁, hstart₁, hend₁⟩ := hfam η hη (min_le_left _ _)
  obtain ⟨P₂, W₂, z₁, ε, hε, hz₁, hz₁A, hP₂, hW₂, hknot₂, hpts₂, hstart₂, hend₂⟩ :=
    exists_similarityFamily q₀ hA hη
  obtain ⟨P₃, W₃, hP₃, hW₃, hknot₃, hpts₃, hstart₃, hend₃⟩ :=
    exists_turningFamily q₀ hz₁ hε (hz₁A.trans hηr)
  let U : Set E := W ∩ {q | horizontalPart (q - q₀) ≠ 0}
  have hUo : IsOpen U := hW.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  let V : Set E := Φ '' U
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun y ⟨q, hq, e⟩ => by
    obtain ⟨h1, -⟩ := map_nhds_chart hW hΦ hΦi hΦd hq.1
    exact e ▸ h1 ▸ Filter.image_mem_map (hUo.mem_nhds hq)
  have hVK : Disjoint V K.1.image := disjoint_left.2 fun y ⟨q, hq, e⟩ hK =>
    hq.2 ((hline q hq.1).1 (e ▸ hK))
  have hVL : ∀ p ∈ L.image, ∀ y ∈ V, toSphereThree y ≠ p.1 := fun p hp y ⟨q, hq, e⟩ =>
    e ▸ hL p hp q hq.1
  have hsmall : ∀ z : ℂ, ‖z‖ ≤ r → z ≠ 0 → q₀ + horizontalVec z ∈ U := fun z hz hz0 =>
    ⟨hdisc z hz, by simpa [horizontalPart_horizontalVec] using hz0⟩
  have hmem₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P₁ (u, t) ∈ U := fun u hu t =>
    ⟨hδW (hpts₁ u hu t).1, (hpts₁ u hu t).2⟩
  have hmem₂ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P₂ (u, t) ∈ U := fun u hu t => by
    obtain ⟨z, e, hz0, hz⟩ := hpts₂ u hu t
    exact e ▸ hsmall z (hz.trans hηr) hz0
  have hmem₃ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P₃ (u, t) ∈ U := fun u hu t => by
    obtain ⟨z, e, hz0, hz⟩ := hpts₃ u hu t
    exact e ▸ hsmall z hz hz0
  -- the meridian of the shrunk tube
  have hfr := hf.shrink (show 0 < 2 * η by linarith)
  have hrg : range (fun p : Circle × ℂ => f (p.1, (2 * η) • p.2)) ⊆ range f :=
    range_subset_iff.2 fun p => mem_range_self _
  have hfL' := hfL.mono_right hrg
  set M := hfr.meridianLink
  have hdM : Disjoint L.image M.image := by
    refine disjoint_left.2 fun x hx hxμ => ?_
    rw [M.image_eq_iUnion, mem_iUnion] at hxμ
    obtain ⟨i, t, rfl⟩ := hxμ
    refine hfL'.notMem_of_mem_left ⟨_, hx, rfl⟩ ?_
    rw [show M.curve i t = _ from hfr.curve_meridianLink i t]
    exact ⟨_, rfl⟩
  let w : ℝ → ℂ := fun t => (η : ℂ) * unitLoop t
  have hM : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' M.support = range fun t =>
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint (Φ (P₁ (0, t)))
        (fderiv ℝ Φ (P₁ (0, t)) (W₁ (0, t)))) := by
    rw [hfr.image_support_meridianLink]
    have key : ∀ t, tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (fun v => f (1, (2 * η) • v))
        ⟨(1 / 2 : ℂ) * unitLoop t, (1 / 2 : ℂ) * unitLoop t⟩ =
        tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint (Φ (P₁ (0, t)))
          (fderiv ℝ Φ (P₁ (0, t)) (W₁ (0, t)))) := by
      intro t
      set v₀ := (1 / 2 : ℂ) * unitLoop t
      have hv₀ : (2 * η) • v₀ = w t := by
        simp [v₀, w, Complex.real_smul]; ring
      have hdg : ∀ v ∈ O, HasFDerivAt g (fderiv ℝ g v) v := fun v hv =>
        ((hg.contDiffAt (hO.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
      have hmem : ∀ᶠ v in 𝓝 v₀, (2 * η) • v ∈ O :=
        (continuous_const_smul (2 * η)).continuousAt.preimage_mem_nhds
          (hO.mem_nhds (hv₀ ▸ (hstart₁ t).1))
      have he : (fun v => f (1, (2 * η) • v)) =ᶠ[𝓝 v₀]
          toSphereThree ∘ fun v => Φ (g ((2 * η) • v)) :=
        hmem.mono fun v hv => (hgf _ hv).symm
      have hd1 : HasFDerivAt (fun v : ℂ => g ((2 * η) • v))
          ((fderiv ℝ g (w t)).comp ((2 * η) • ContinuousLinearMap.id ℝ ℂ)) v₀ := by
        have h1 : HasFDerivAt g (fderiv ℝ g (w t)) ((2 * η) • v₀) := by
          rw [hv₀]
          exact hdg _ (hstart₁ t).1
        exact h1.comp v₀ ((hasFDerivAt_id v₀).const_smul (2 * η))
      have hgW : g ((2 * η) • v₀) ∈ W := by
        rw [hv₀, ← (hstart₁ t).2.1]
        exact (hmem₁ 0 (by norm_num) t).1
      have hd2 : HasFDerivAt (fun v : ℂ => Φ (g ((2 * η) • v))) _ v₀ :=
        ((hΦ.contDiffAt (hW.mem_nhds hgW)).differentiableAt (by simp)).hasFDerivAt.comp
          (g := Φ) v₀ hd1
      have hc := tangentMap_comp_at (I'' := 𝓡 3) (⟨v₀, v₀⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)
        (g := toSphereThree) (f := fun v => Φ (g ((2 * η) • v)))
        (contMDiff_toSphereThree.mdifferentiableAt (by simp)) hd2.hasMFDerivAt.mdifferentiableAt
      refine (Bundle.TotalSpace.ext he.self_of_nhds ?_).trans (hc.trans (congrArg _ ?_))
      · simp only [tangentMap]
        rw [he.mfderiv_eq]
        rfl
      · refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
        · show Φ (g ((2 * η) • v₀)) = Φ (P₁ (0, t))
          rw [hv₀, (hstart₁ t).2.1]
        · show mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun v => Φ (g ((2 * η) • v))) v₀ v₀ =
            fderiv ℝ Φ (P₁ (0, t)) (W₁ (0, t))
          rw [HasMFDerivAt.mfderiv hd2.hasMFDerivAt]
          show fderiv ℝ Φ (g ((2 * η) • v₀)) (fderiv ℝ g (w t) ((2 * η) • v₀)) = _
          rw [hv₀, (hstart₁ t).2.2, (hstart₁ t).2.1]
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      obtain ⟨t, ht⟩ := exists_unitLoop_eq (w := 2 * v) (by
        rw [norm_mul, hv, Complex.norm_two]; norm_num)
      exact ⟨t, (key t).symm.trans (by
        rw [ht, show (1 / 2 : ℂ) * (2 * v) = v by ring])⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, by simp [norm_unitLoop], key t⟩
  refine ⟨L.union M hdM, ⟨_, hfr, hfL', M, L.isDisjointUnion_union M hdM,
    hfr.image_support_meridianLink⟩, ?_⟩
  have hpush : ∀ {P W' : ℝ → E}, IsSpaceKnot P W' → (∀ t, P t ∈ U) →
      IsSpaceKnot (fun t => Φ (P t)) fun t => fderiv ℝ Φ (P t) (W' t) := fun {P W'} hP hPU =>
    { smooth := hΦ.comp_contDiff hP.smooth fun t => (hPU t).1
      smooth_framing := ((hΦ.fderiv_of_isOpen hW le_rfl).comp_contDiff hP.smooth
        fun t => (hPU t).1).clm_apply hP.smooth_framing
      periodic := fun t => by simp only [(hP.periodic t).1, (hP.periodic t).2, and_self]
      injective := fun a b e => hP.injective a b (hΦi (hPU a).1 (hPU b).1 e)
      independent := fun t => by
        have hd' : HasDerivAt (fun t => Φ (P t)) (fderiv ℝ Φ (P t) (deriv P t)) t :=
          ((hΦ.contDiffAt (hW.mem_nhds (hPU t).1)).differentiableAt (by simp)).hasFDerivAt
            |>.comp_hasDerivAt t (hP.smooth.differentiable (by simp) t).hasDerivAt
        rw [hd'.deriv]
        have h' := (hP.independent t).map' (fderiv ℝ Φ (P t)).toLinearMap
          (LinearMap.ker_eq_bot.2 (hΦd _ (hPU t).1))
        rwa [show (fderiv ℝ Φ (P t)).toLinearMap ∘ ![deriv P t, W' t] =
          ![fderiv ℝ Φ (P t) (deriv P t), fderiv ℝ Φ (P t) (W' t)] by
            funext j; fin_cases j <;> rfl] at h' }
  have hwit : ∀ (P W' : ℝ → E), IsSpaceKnot P W' → (∀ t, P t ∈ U) →
      ∃ ν : FramedLink (𝓡 3) K.sphereComplement, Disjoint L.image ν.image ∧
        tangentMap (𝓡 3) (𝓡 3) Subtype.val '' ν.support = range fun t =>
          tangentMap (𝓡 3) (𝓡 3) toSphereThree
            (spaceFramedPoint (Φ (P t)) (fderiv ℝ Φ (P t) (W' t))) := by
    intro P W' hP hPU
    obtain ⟨ν, hν⟩ := exists_complementLink hVo hVK (hpush hP hPU) fun t =>
      mem_image_of_mem Φ (hPU t)
    refine ⟨ν, disjoint_left.2 fun x hx hx' => ?_, hν⟩
    obtain ⟨v, hv, rfl⟩ := hx'
    obtain ⟨t, ht⟩ := hν.le (mem_image_of_mem _ hv)
    exact hVL _ hx _ (mem_image_of_mem Φ (hPU t)) (congrArg Bundle.TotalSpace.proj ht)
  have hiso : ∀ {P W' : ℝ × ℝ → E}, ContDiff ℝ ∞ P → ContDiff ℝ ∞ W' →
      (∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W' (u, t)) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∈ U) →
      ∀ {ν ν' : FramedLink (𝓡 3) K.sphereComplement},
      (tangentMap (𝓡 3) (𝓡 3) Subtype.val '' ν.support = range fun t =>
        tangentMap (𝓡 3) (𝓡 3) toSphereThree
          (spaceFramedPoint (Φ (P (0, t))) (fderiv ℝ Φ (P (0, t)) (W' (0, t))))) →
      (tangentMap (𝓡 3) (𝓡 3) Subtype.val '' ν'.support = range fun t =>
        tangentMap (𝓡 3) (𝓡 3) toSphereThree
          (spaceFramedPoint (Φ (P (1, t))) (fderiv ℝ Φ (P (1, t)) (W' (1, t))))) →
      ∀ (hν : Disjoint L.image ν.image) (hν' : Disjoint L.image ν'.image),
      (L.union ν hν).IsIsotopic (L.union ν' hν') := by
    intro P W' hP hW' hknot hmem ν ν' e e' hν hν'
    let T : ℝ × ℝ → ℝ × ℝ := fun x => (smoothTransition x.1, x.2)
    have hT : ContDiff ℝ ∞ T :=
      (smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    have hTI : ∀ x, (T x).1 ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have hTU : ∀ x, P (T x) ∈ U := fun x => hmem _ (hTI x) x.2
    refine isIsotopic_union_of_spaceFamily hVo hVK hVL (fun x => Φ (P (T x)))
      (fun x => fderiv ℝ Φ (P (T x)) (W' (T x)))
      (hΦ.comp_contDiff (hP.comp hT) fun x => (hTU x).1)
      (((hΦ.fderiv_of_isOpen hW le_rfl).comp_contDiff (hP.comp hT) fun x => (hTU x).1).clm_apply
        (hW'.comp hT))
      (fun u _ => hpush (hknot _ (hTI (u, 0))) fun t => hTU (u, t))
      (fun u _ t => mem_image_of_mem Φ (hTU (u, t))) ?_ ?_ hν hν'
    · simpa only [T, smoothTransition.zero] using e
    · simpa only [T, smoothTransition.one] using e'
  obtain ⟨ν₂, hd₂, hν₂⟩ := hwit _ _ (hknot₂ 0 (by norm_num)) (hmem₂ 0 (by norm_num))
  obtain ⟨ν₃, hd₃, hν₃⟩ := hwit _ _ (hknot₂ 1 (by norm_num)) (hmem₂ 1 (by norm_num))
  have h1 := hiso hP₁ hW₁ hknot₁ hmem₁ hM (hν₂.trans (congrArg range (funext fun t => by
      rw [(hend₁ t).1, (hend₁ t).2, (hstart₂ t).1, (hstart₂ t).2]))) hdM hd₂
  have h2 := hiso hP₂ hW₂ hknot₂ hmem₂ hν₂ hν₃ hd₂ hd₃
  have h3 := hiso hP₃ hW₃ hknot₃ hmem₃ (hν₃.trans (congrArg range (funext fun t => by
      rw [(hend₂ t).1, (hend₂ t).2, (hstart₃ t).1, (hstart₃ t).2]))) (hμ.trans (by
      let Ψ : TangentBundle (𝓡 3) E → TangentBundle (𝓡 3) SphereThree := fun v =>
        tangentMap (𝓡 3) (𝓡 3) toSphereThree (spaceFramedPoint (Φ v.proj) (fderiv ℝ Φ v.proj v.2))
      show range (Ψ ∘ fun t => spaceFramedPoint (q₀ + horizontalVec ((r : ℂ) * unitLoop t))
        vertical) = range (Ψ ∘ fun t => spaceFramedPoint (P₃ (1, t)) (W₃ (1, t)))
      rw [range_comp, range_comp, ← hend₃])) hd₃ hd
  exact .symm _ _ (.trans _ _ _ h1 (.trans _ _ _ h2 h3))

/-- A horizontal circle with vertical framing about a vertical piece of a knot is, beside every
link away from a neighbourhood of its disc, isotopic to a meridian of the knot. -/
theorem exists_isMeridianExtension_union_circle {W : Set E} (hW : IsOpen W) {q₀ : E} {r : ℝ}
    (hr : 0 < r) (hdisc : ∀ z : ℂ, ‖z‖ ≤ r → q₀ + horizontalVec z ∈ W)
    (hline : ∀ q ∈ W, (q ∈ K.1.image ↔ horizontalPart (q - q₀) = 0))
    {L μ : FramedLink (𝓡 3) K.sphereComplement}
    (hL : ∀ p ∈ L.image, ∀ q ∈ W, toSphereThree q ≠ p.1)
    (hμ : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' μ.support = range fun t =>
      tangentMap (𝓡 3) (𝓡 3) toSphereThree
        (spaceFramedPoint (q₀ + horizontalVec ((r : ℂ) * unitLoop t)) vertical))
    (hd : Disjoint L.image μ.image) :
    ∃ U, K.IsMeridianExtension L U ∧ (L.union μ hd).IsIsotopic U :=
  exists_isMeridianExtension_union_chartCircle (Φ := id) hW contDiffOn_id (injOn_id _)
    (fun q _ => by rw [fderiv_id]; exact injective_id) hr hdisc hline hL
    (by simpa using hμ) hd

end Knot

end Canon

end
