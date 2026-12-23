/-
Tests for the zero-framed unlink.
-/
import Canon.Published2.FramedUnlink.Basic
import Canon.Knot.SelfLinking.Sanity
import Canon.Knot.Standard.Sanity
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for the zero-framed unlink

The zero-framed unlink is characterised by its link and its framing numbers; planar pictures of it
are recognised, and the unknot with another framing, the trefoil and the Hopf link are excluded.
-/

noncomputable section

namespace Published2.FramedUnlink.BasicSanity

open scoped Manifold ContDiff

variable {n : ℕ}

/-! ### The standard model -/

/-- The link under the zero-framed unlink is the trivial link. -/
theorem zeroFramedUnlink_toLink (n : ℕ) : (zeroFramedUnlink n).toLink = Knot.trivialLink n := rfl

/-- The zero-framed unlink carries the blackboard framing. -/
theorem isBlackboard_zeroFramedUnlink (n : ℕ) : (zeroFramedUnlink n).IsBlackboard :=
  fun _ _ => rfl

/-- The point of parameter `t` of the component `i`, and the vector of the framing there. -/
theorem zeroFramedUnlink_apply (n : ℕ) (i : Fin n) (t : ℝ) :
    (zeroFramedUnlink n).toFun i t = !₂[(i : ℝ) + Real.cos t / 4, Real.sin t / 4, 0] ∧
      (zeroFramedUnlink n).framing i t = !₂[0, 0, 1] := by
  refine ⟨rfl, ?_⟩
  show EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = _
  ext k
  fin_cases k <;> simp

/-- The trivial link framed by the unit vectors that point away from the centres of its circles:
the framing lies in the plane of the link. -/
def outwardUnlink (n : ℕ) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.FramedLink.withFraming (Knot.trivialLink n) (fun _ t => !₂[Real.cos t, Real.sin t, 0])
    (fun _ => by
      rw [contDiff_euclidean]
      intro k
      fin_cases k
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin
      · exact contDiff_const)
    (fun _ t => by simp [Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun i t c h => by
      have hd : deriv (Knot.trivialLink n i) t = _ := (Knot.hasDerivAt_latticeCircle i t).deriv
      rw [hd] at h
      have h0 : Real.cos t = c * (1 / 4 * -Real.sin t) := congrFun (congrArg WithLp.ofLp h) 0
      have h1 : Real.sin t = c * (1 / 4 * Real.cos t) := congrFun (congrArg WithLp.ofLp h) 1
      have e := Real.sin_sq_add_cos_sq t
      have e2 : Real.sin t ^ 2 + Real.cos t ^ 2 = 0 := by
        linear_combination Real.sin t * h1 + Real.cos t * h0
      linarith)

/-- **The framing in the plane of the circles is the same framing**: the trivial link framed by the
vectors pointing away from the centres is a zero-framed unlink. -/
theorem isZeroFramedUnlink_outwardUnlink (n : ℕ) : IsZeroFramedUnlink (outwardUnlink n) := by
  refine Knot.FramedLink.isotopic_of_framing_segment _ _ (fun _ _ => rfl) ?_
  intro u hu i t c h
  have hd : deriv ((outwardUnlink n).toFun i) t = _ := (Knot.hasDerivAt_latticeCircle i t).deriv
  rw [hd] at h
  have hs : ∀ k : Fin 3, (1 - u) * (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) k +
      u * (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) k =
        c * (1 / 4 * (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) k) :=
    fun k => congrFun (congrArg WithLp.ofLp h) k
  have h0 : (1 - u) * Real.cos t = c * (1 / 4 * -Real.sin t) := by simpa using hs 0
  have h1 : (1 - u) * Real.sin t = c * (1 / 4 * Real.cos t) := by simpa using hs 1
  have h2 : u = 0 := by simpa using hs 2
  rw [h2] at h0 h1
  have e := Real.sin_sq_add_cos_sq t
  have e2 : Real.sin t ^ 2 + Real.cos t ^ 2 = 0 := by
    linear_combination Real.sin t * h1 + Real.cos t * h0
  linarith

/-! ### The framing numbers -/

/-- Each component of a link in the plane `z = 0` with the blackboard framing has framing number
`0`: it is not linked with its copy shifted by `ε > 0`, which lies in a parallel plane. -/
theorem linkingIntegral_eq_zero_of_planar {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hL : ∀ i t, L.toFun i t 2 = 0) (hb : L.IsBlackboard) {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    Knot.linkingIntegral (L.toFun i) (fun t => L.toFun i t + ε • L.framing i t) = 0 := by
  have h2 : ContDiff ℝ 2 (L.toFun i) := (L.toLink.contDiff i).of_le ENat.LEInfty.out
  refine Knot.linkingIntegral_eq_zero_of_apply_two_lt (a := ε / 2) h2
    (h2.add (((L.contDiff_framing i).of_le ENat.LEInfty.out).const_smul ε))
    (L.toLink.periodic i) (Knot.FramedLink.periodic_pushoff L i ε)
    (fun s => by rw [hL]; exact half_pos hε) fun t => ?_
  rw [hb i t]
  have e : (L.toFun i t + ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = ε := by simp [hL]
  rw [e]
  exact half_lt_self hε

/-- Each component of the zero-framed unlink has framing number `0`. -/
theorem linkingIntegral_zeroFramedUnlink {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    Knot.linkingIntegral ((zeroFramedUnlink n).toFun i)
      (fun t => (zeroFramedUnlink n).toFun i t + ε • (zeroFramedUnlink n).framing i t) = 0 :=
  linkingIntegral_eq_zero_of_planar (fun _ _ => rfl) (isBlackboard_zeroFramedUnlink n) hε i

/-- **A framed link is a zero-framed unlink exactly when its link is trivial and every component has
framing number `0`**: for all small `ε > 0`, the Gauss linking integral of each component with its
copy shifted by `ε` along the framing vanishes. -/
theorem isZeroFramedUnlink_iff {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} :
    IsZeroFramedUnlink L ↔ L.toLink.IsotopicB (Knot.trivialLink n) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
        Knot.linkingIntegral (L.toFun i) (fun t => L.toFun i t + ε • L.framing i t) = 0 := by
  unfold IsZeroFramedUnlink
  rw [Knot.FramedLink.isotopic_iff_toLink_and_linkingIntegral_eq]
  refine and_congr_right fun _ => exists_congr fun ε₀ => and_congr_right fun _ =>
    forall_congr' fun ε => forall_congr' fun hε => forall_congr' fun _ => forall_congr' fun i => ?_
  rw [show Knot.linkingIntegral ((zeroFramedUnlink n).toFun i) ((zeroFramedUnlink n).pushoff i ε) =
    0 from linkingIntegral_zeroFramedUnlink hε i]
  rfl

/-- **A zero-framed unknot is an unknot whose self-linking number is `0`.** -/
theorem isZeroFramedUnlink_knot_iff {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} :
    IsZeroFramedUnlink K ↔ K.toLink.IsUnknot ∧ K.IsSelfLinkingNumber 0 := by
  have h0 : (zeroFramedUnlink 1).IsSelfLinkingNumber 0 :=
    Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_of_isotopic
      (isZeroFramedUnlink_outwardUnlink 1)
      (Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_zero_of_flat (fun _ => rfl) fun _ => rfl)
  unfold IsZeroFramedUnlink
  rw [Knot.FramedLink.SelfLinkingSanity.isotopic_iff_isSelfLinkingNumber]
  constructor
  · rintro ⟨h, z, hz, hz'⟩
    refine ⟨h.trans Knot.trivialLink_one_isotopic_unknot, ?_⟩
    rwa [Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique hz' h0] at hz
  · rintro ⟨h, hz⟩
    exact ⟨h.trans Knot.trivialLink_one_isotopic_unknot.symm, 0, hz, h0⟩

/-! ### Planar pictures -/

/-- **Disjoint round circles side by side in a plane, with the blackboard framing, form a
zero-framed unlink.**  The circles have radius `1` and their centres lie on the first axis. -/
theorem isZeroFramedUnlink_of_circles {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (c : Fin n → ℝ) (hL : ∀ i t, L.toFun i t = !₂[c i + Real.cos t, Real.sin t, 0])
    (hb : L.IsBlackboard) : IsZeroFramedUnlink L :=
  isZeroFramedUnlink_iff.2 ⟨Knot.Standard.Sanity.isotopic_trivialLink_of_circles _ c hL,
    1, one_pos, fun _ hε _ => linkingIntegral_eq_zero_of_planar (fun i t => by rw [hL]; rfl) hb hε⟩

/-- Being a zero-framed unlink is invariant under isotopy of framed links. -/
theorem isZeroFramedUnlink_of_isotopic {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (hL : IsZeroFramedUnlink L) : IsZeroFramedUnlink L' :=
  h.symm.trans hL

/-- The framed link without components is a zero-framed unlink. -/
theorem isZeroFramedUnlink_zero (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 0) :
    IsZeroFramedUnlink L := by
  rw [show L = zeroFramedUnlink 0 from
    Knot.FramedLink.ext' (fun i => i.elim0) fun i => i.elim0]
  exact Knot.FramedLink.IsotopicB.refl _

/-! ### What is excluded -/

/-- **The framing matters**: the plane circle with a field that turns `k ≠ 0` times around it is no
zero-framed unknot. -/
theorem not_isZeroFramedUnlink_twisted {k : ℤ} (hk : k ≠ 0)
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.toLink = Knot.unknot)
    (hv : ∀ t : ℝ, K.framing 0 t =
      !₂[Real.cos (k * t) * Real.cos t, Real.cos (k * t) * Real.sin t, Real.sin (k * t)]) :
    ¬ IsZeroFramedUnlink K := fun h => hk <| neg_eq_zero.1 <|
  Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique
    (Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unknot_twisted k hK hv)
    (isZeroFramedUnlink_knot_iff.1 h).2

/-- There is such a framing for every `k`. -/
theorem exists_twisted_not_isZeroFramedUnlink {k : ℤ} (hk : k ≠ 0) :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      K.toLink = Knot.unknot ∧ ¬ IsZeroFramedUnlink K := by
  obtain ⟨K, hK, hv, -⟩ :=
    Knot.FramedLink.SelfLinkingSanity.exists_unknot_twisted_isSelfLinkingNumber k
  exact ⟨K, hK, not_isZeroFramedUnlink_twisted hk hK hv⟩

/-- **The knot matters**: no framing makes the left trefoil a zero-framed unknot. -/
theorem not_isZeroFramedUnlink_leftTrefoil {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.toLink = Knot.leftTrefoil) : ¬ IsZeroFramedUnlink K := fun h =>
  Knot.not_isotopic_leftTrefoil_unknot (hK ▸ (isZeroFramedUnlink_knot_iff.1 h).1)

/-- **The components are unlinked**: no framing makes the Hopf link a zero-framed unlink. -/
theorem not_isZeroFramedUnlink_hopfLink {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2}
    (hL : L.toLink = Knot.hopfLink) : ¬ IsZeroFramedUnlink L := fun h =>
  Knot.Standard.Sanity.hopfLink_not_isotopic_trivialLink (hL ▸ (isZeroFramedUnlink_iff.1 h).1)

end Published2.FramedUnlink.BasicSanity

end
