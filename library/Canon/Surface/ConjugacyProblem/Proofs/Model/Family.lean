/-
The laws of twists on every marked surface, and the chains they give.
-/
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Surface.ConjugacyProblem.Proofs.Bands.Exists
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Bounds
import Canon.Surface.ConjugacyProblem.Proofs.Maximal.Marking
import Canon.Surface.ConjugacyProblem.Proofs.Model.Chains
import Canon.Surface.ConjugacyProblem.Proofs.Model.ShortConjugator
import Canon.Surface.ConjugacyProblem.Proofs.Twist.DehnLaw
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Laws

/-!
# The laws on every marked surface

Every marked surface has a family with computable bounds, twists in its universal covering and
band sums, and every multicurve is short in a marking.  So the laws of twists hold with a number
and a bound computable in the genus, once automorphisms are small which make short classes cross
short classes boundedly.

## Main results

* `NormalSurfaces.Conjugacy.exists_connectBound_of_isSmallOuter`: the bound of the chains.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Canon Surface
open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

/-- **A computable bound of chains**, from a computable bound for the automorphisms which make
short classes cross short classes boundedly. -/
theorem exists_connectBound_of_isSmallOuter {L : ℕ → ℕ} {b : ℕ → ℕ → ℕ} (hL : Computable L)
    (hb : Computable₂ b)
    (hsmall : ∀ {G} (M : MarkedSurface G) (φ : MulAut (SurfaceGroup G)) B,
      (∀ c d : M.Curve, classLength c.1 ≤ L G → classLength d.1 ≤ L G →
        M.inter (φ • c) d ≤ B) → IsSmallOuter (b G B) φ) :
    ∃ Φ : ℕ → ℕ → ℕ, Computable₂ Φ ∧ ConnectBound Φ := by
  obtain ⟨g, hg, hfam⟩ := MarkedSurface.exists_family_bounds
  have h6 : Computable fun G : ℕ => 6 * G :=
    Primrec.nat_mul.to_comp.comp (Computable.const 6) Computable.id
  set H : ℕ → ℕ := fun G => 6 * G + 32
  have hH : Computable H := Primrec.nat_add.to_comp.comp h6 (Computable.const 32)
  set g' : ℕ → ℕ → ℕ := fun G N =>
    g G N + b G (crossingBound (g G) (6 * G) (L G) N) + markingBound G
  have hg' : Computable₂ g' :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hg
      (hb.comp Computable.fst (computable_crossingBound hg h6 hL)))
      (computable_markingBound.comp Computable.fst)).to₂
  refine exists_connectBound hH hg' (fun G => show 3 * G - 3 ≤ 6 * G + 32 by omega) fun G M => ?_
  obtain ⟨E, _, p, hp, hps, _, _⟩ := exists_simplyConnected_covering (X := M.carrier)
    (exists_nhds_loops_nullhomotopic_of_model (𝓡 2) (M := M.carrier))
  obtain ⟨F₀, hcard, hF⟩ := hfam M
  have h32 : 32 ≤ H G := Nat.le_add_left _ _
  have hle : ∀ N, g G N ≤ g' G N := fun N => by simp only [g']; omega
  have hconj := fun {N} φ => MarkedSurface.IsBoundedFamily.inter_smul_le hF hcard
    (L := L G) (N := N) φ
  obtain ⟨hlen, hfill, hwt, hinter⟩ := hF
  exact ⟨F₀, MarkedSurface.twist p hp hps, MarkedSurface.twistLaws (g := g' G)
    (show 3 * G - 3 ≤ 6 * G + 32 by omega) (hcard.trans (Nat.le_add_right _ _))
    (fun x hx => (hlen _ x hx).trans (hle _))
    (fun c => (hfill _ c).trans (Nat.mul_le_mul_right _ (hle _)))
    (fun c x hc hx => (hinter c x hc hx).trans (hle _))
    (fun {N} φ h => (hsmall M φ _ (hconj φ h)).mono (by simp only [g']; omega))
    (fun h h' => (MarkedSurface.natAbs_twist_le hp hps h h').trans
      (Nat.mul_le_mul_right _ (le_trans (by omega) h32)))
    (fun h h' h'' => (MarkedSurface.natAbs_twist_sub_add_le hp hps h h' h'').trans
      (le_trans (by omega) h32))
    (fun φ {c x y} h h' => (MarkedSurface.natAbs_twist_smul_le hp hps φ h h').trans
      (Nat.add_le_add_left (le_trans (by omega) h32) _))
    (fun hC s => (MarkedSurface.exists_twist hp hps hC s).imp fun φ hφ => ⟨hφ.1,
      fun c hc x y hx hy => (hφ.2 c hc x y hx hy).trans (le_trans (by omega) h32)⟩)
    (fun hC y => MarkedSurface.exists_bands hp hps F₀ h32 hC y)
    (fun hC _ => (M.exists_marking F₀ hC).imp fun m hm c hc =>
      (hm c hc).trans (by simp only [g']; omega)),
    fun a c => MarkedSurface.weight_family_le
      (fun c => (hwt _ c).trans (Nat.mul_le_mul_right _ (hle _))) a c⟩

end NormalSurfaces.Conjugacy

end
