/-
Tests for the unknot with an integer framing.
-/
import Canon.Published2.FramedUnlink.Basic.Sanity
import Canon.Published3.Knot.FramedUnknot
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# Tests for `Published3.framedUnknot`

* Values: the field at the points of the circle; it is the outward field for `k = 0`, and for
  `k = 1` it points down after a quarter of a turn.
* The framing: the self-linking number of the unknot with framing `k` is `k`.
* The framing and the knot determine the framed knot: a framed knot is isotopic to the unknot with
  framing `k` if and only if it is an unknot with self-linking number `k`.
* Non-examples: unknots with different framings are not isotopic as framed knots.
* It is the plane circle with its outward field, twisted `k` times; for `k = 0` the band along the
  field is the flat annulus of `FramedLink.unknot`.
-/

namespace Published3

namespace FramedUnknotSanity

open scoped Manifold
open Knot Knot.FramedLink Real

/-- Value. The knot is the plane circle. -/
theorem framedUnknot_toFun (k : ℤ) (t : ℝ) :
    (framedUnknot k).toFun 0 t = !₂[cos t, sin t, 0] := rfl

/-- Value. The field at the point `(cos t, sin t, 0)`. -/
theorem framedUnknot_framing (k : ℤ) (t : ℝ) :
    (framedUnknot k).framing 0 t =
      !₂[cos (k * t) * cos t, cos (k * t) * sin t, -sin (k * t)] := rfl

/-- Value. For `k = 0` the field points outwards in the plane of the circle. -/
theorem framedUnknot_zero_framing (t : ℝ) :
    (framedUnknot 0).framing 0 t = (framedUnknot 0).toFun 0 t := by
  rw [framedUnknot_framing, framedUnknot_toFun]
  simp

/-- Value. For `k = 1` the field starts outwards and points down after a quarter of a turn. -/
theorem framedUnknot_one_framing :
    (framedUnknot 1).framing 0 0 = !₂[1, 0, 0] ∧
      (framedUnknot 1).framing 0 (π / 2) = !₂[0, 0, -1] := by
  constructor <;> rw [framedUnknot_framing] <;> simp

/-- The unknot with framing `k` is the plane circle framed by the outward field with `k` twists put
into it. -/
theorem framedUnknot_eq_twist (k : ℤ) :
    framedUnknot k = Diagram.outwardUnknot.twist fun _ => k := by
  refine ext' (fun _ _ => rfl) fun i t => ?_
  rw [Subsingleton.elim i 0, twist_outwardUnknot_framing, framedUnknot_framing]

/-- A framed knot has self-linking number `z` as soon as the Gauss linking integral of the knot and
its small push-offs is `4π z`, and only then. -/
theorem isSelfLinkingNumber_iff {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {z : ℤ} :
    K.IsSelfLinkingNumber z ↔ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (K.toFun 0) (K.pushoff 0 ε) = 4 * π * z := by
  constructor
  · rintro ⟨ε₀, hε₀, h⟩
    refine ⟨ε₀, hε₀, fun ε h0 h1 => ?_⟩
    obtain ⟨P, hP0, hP1, hz⟩ := h ε h0 h1
    have e : K.pushoff 0 ε = fun t => K.toFun 0 t + ε • K.framing 0 t := rfl
    rw [e, ← hP1, ← hP0, ← hz]
    exact P.linkingIntegral_eq_four_pi_mul_linkingNumber (by decide)
  · rintro ⟨ε₀, hε₀, h⟩
    exact K.exists_pos_forall_link_pushoff 0 hε₀ h

/-- **The framing is `k`**: the linking number of the circle and its copy pushed off along the
field is `k`. -/
theorem isSelfLinkingNumber_framedUnknot (k : ℤ) : (framedUnknot k).IsSelfLinkingNumber k := by
  rw [isSelfLinkingNumber_iff]
  have h := exists_pos_forall_linkingIntegral_pushoff_unknot (-k) (K := framedUnknot k) rfl
    fun t => by rw [framedUnknot_framing]; simp
  simpa using h

/-- **Every unknot with framing `k` is this one**: a framed knot is isotopic to the unknot with
framing `k` if and only if it is an unknot and its self-linking number is `k`. -/
theorem isotopicB_framedUnknot_iff (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (k : ℤ) :
    K.IsotopicB (framedUnknot k) ↔ K.toLink.IsUnknot ∧ K.IsSelfLinkingNumber k := by
  obtain ⟨ε₁, hε₁, h₁⟩ := isSelfLinkingNumber_iff.1 (isSelfLinkingNumber_framedUnknot k)
  rw [isotopic_iff_toLink_and_linkingIntegral_eq, isSelfLinkingNumber_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ε₀, hε₀, h⟩
    exact ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ε h0 hle =>
      (h ε h0 (hle.trans (min_le_left _ _)) 0).trans (h₁ ε h0 (hle.trans (min_le_right _ _)))⟩
  · rintro ⟨ε₀, hε₀, h⟩
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ε h0 hle i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact (h ε h0 (hle.trans (min_le_left _ _))).trans
      (h₁ ε h0 (hle.trans (min_le_right _ _))).symm

/-- A framed knot has at most one self-linking number. -/
theorem isSelfLinkingNumber_unique {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {z w : ℤ}
    (hz : K.IsSelfLinkingNumber z) (hw : K.IsSelfLinkingNumber w) : z = w := by
  obtain ⟨ε₀, hε₀, h⟩ := isSelfLinkingNumber_iff.1 hz
  obtain ⟨ε₁, hε₁, h'⟩ := isSelfLinkingNumber_iff.1 hw
  have e := (h _ (lt_min hε₀ hε₁) (min_le_left _ _)).symm.trans
    (h' _ (lt_min hε₀ hε₁) (min_le_right _ _))
  have hπ : (4 * π : ℝ) ≠ 0 := by positivity
  exact_mod_cast mul_left_cancel₀ hπ e

/-- Non-example. Unknots with different framings are not isotopic as framed knots. -/
theorem not_framedUnknot_isotopicB {k l : ℤ} (h : k ≠ l) :
    ¬ (framedUnknot k).IsotopicB (framedUnknot l) := fun h' =>
  h (isSelfLinkingNumber_unique (isSelfLinkingNumber_framedUnknot k)
    ((isotopicB_framedUnknot_iff _ l).1 h').2)

/-- With framing `0`, and with no other framing, it is a zero-framed unlink of one component. -/
theorem isZeroFramedUnlink_framedUnknot_iff (k : ℤ) :
    Published2.FramedUnlink.IsZeroFramedUnlink (framedUnknot k) ↔ k = 0 := by
  rw [Published2.FramedUnlink.BasicSanity.isZeroFramedUnlink_knot_iff]
  refine ⟨fun h => isSelfLinkingNumber_unique (isSelfLinkingNumber_framedUnknot k) h.2, ?_⟩
  rintro rfl
  exact ⟨.refl _, isSelfLinkingNumber_framedUnknot 0⟩

/-- The unknot with framing `0` given by a flat annulus, `FramedLink.unknot`, is the plane circle
with the band along the field of `framedUnknot 0`. -/
theorem unknot_ribbonMap (t : ℝ) (s : unitInterval) :
    FramedLink.unknot.ribbonMap ((), Circle.exp t, s) =
      (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1, p 2))
        ((framedUnknot 0).toFun 0 t + (exp (s / 2) - 1) • (framedUnknot 0).framing 0 t) := by
  have e : ((1 + 2 * (s : ℝ)) / 4 - 1 / 4) = s / 2 := by ring
  have h : FramedLink.unknot.ribbonMap ((), Circle.exp t, s) =
      (exp ((1 + 2 * (s : ℝ)) / 4 - 1 / 4) * (Circle.exp t : ℂ).re,
        exp ((1 + 2 * (s : ℝ)) / 4 - 1 / 4) * (Circle.exp t : ℂ).im, -((1 / 2 - 1 / 2) / 4)) := rfl
  rw [h, e, framedUnknot_zero_framing, framedUnknot_toFun, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp
  constructor <;> ring

end FramedUnknotSanity

end Published3
