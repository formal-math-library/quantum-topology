/-
The half turn that exchanges the first two holes, on the loops.
-/
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HolesTurnLoops
import Canon.Surface.Wajnryb.Proofs.Relations.GapTwist

/-!
# The turn of the first two holes

The half turn about the middle of the first two holes fixes the crossings beyond them, so it takes
the product of the loops round the second and third hole to that of the first and third.

## Main result

* `Canon.StandardSurface.loopAction_pairTurn`
-/

noncomputable section

open Set
open scoped Topology unitInterval Manifold ContDiff
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- Right of the first two holes each right end is joined to the base point off the turn. -/
theorem joinedIn_offPairTurn (hg : 3 ≤ g) {k : ℕ} (hk : 2 ≤ k) (hkg : k ≤ g) (q : Bool × Bool) :
    JoinedIn (quarter g q ∩ {p | holesOuter 0 2 ^ 2 ≤ sqDist 0 2 (plane p)}) (base g)
      (rightEnd g k) := by
  obtain ⟨s, τ⟩ := q
  set R : ℝ := 3 * (g : ℝ) + 2 with hR
  set x : ℝ := 3 * (k : ℝ) + 2 with hx
  have hgR : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkgR : (k : ℝ) ≤ g := by exact_mod_cast hkg
  have hout : holesOuter 0 2 = 29 / 10 := by
    simp only [holesOuter, centreBetween]; norm_num
  have hsq : ∀ w : ℝ × ℝ, sqDist 0 2 w = (w.1 - 9 / 2) ^ 2 + w.2 ^ 2 := fun w => by
    simp only [sqDist, centreBetween]; norm_num
  have hw : InRegion g (x, 0) := inRegion_axis (abs_le.2 ⟨by linarith, by linarith⟩) fun i => by
    rcases Nat.lt_or_ge (i : ℕ) k with h | h
    · have : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have : (k : ℝ) ≤ (i : ℕ) := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
  let z : I → ℝ := fun t => (1 - (t : ℝ)) * -R + t * x
  have hz : ∀ t, -R ≤ z t ∧ z t ≤ x := fun t => by
    constructor <;> simp only [z] <;> nlinarith [t.2.1, t.2.2]
  have hz2 : ∀ t, z t ^ 2 ≤ R ^ 2 := fun t => by nlinarith [hz t]
  have hrim : JoinedIn (quarter g (s, τ) ∩ {p | holesOuter 0 2 ^ 2 ≤ sqDist 0 2 (plane p)})
      (base g) (lift g true (x, sign s * rim g x)) := by
    refine ⟨{ toFun := fun t => lift g true (z t, sign s * rim g (z t))
              continuous_toFun := continuous_lift true (by unfold z rim; fun_prop)
                fun t => inRegion_rim (hz2 t)
              source' := by simpa [z, R] using lift_rim_base (g := g) s
              target' := by simp [z] }, fun t => ?_⟩
    have hreg := inRegion_rim (g := g) (b := s) (hz2 t)
    have hp : profile g !₂[z t, sign s * rim g (z t), 0] = 0 := profile_eq_zero (k := none)
      (by simp [factor, mul_pow, rim, Real.sq_sqrt (sub_nonneg.2 (hz2 t)), R])
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [Path.coe_mk_mk]
    · rw [incl_lift true hreg]
      simp [← mul_assoc, rim, Real.sqrt_nonneg]
    · simp [incl_lift true hreg, hp]
    · simp only [mem_ofPred_eq, plane, incl_lift true hreg, hsq, hout]
      simp [mul_pow, rim]
      have e := Real.sq_sqrt (sub_nonneg.2 (hz2 t))
      rw [hR] at e
      nlinarith [hz t]
  have hend : lift g τ (x, 0) = rightEnd g k := by
    obtain ⟨h1, h2⟩ := rightEnd_mem (g := g) k (true, true)
    obtain ⟨h3, h4⟩ := rightEnd_mem (g := g) k (false, false)
    simp [sign] at h1 h2 h3 h4
    have hz0 : incl (rightEnd g k) 2 = 0 := le_antisymm h4 h2
    have e : plane (rightEnd g k) = (x, 0) := by
      have hw' : InRegion g (3 * (k : ℝ) + 2, 0) := hw
      simp [plane, rightEnd, incl_lift true hw', hx]
    rw [← e]
    exact lift_plane (by simp [hz0])
  rw [← hend]
  refine hrim.trans ((joinedIn_column τ hw (by simp)).mono fun p hp => ⟨hp.1, ?_⟩)
  obtain ⟨-, hpx, -⟩ := hp
  simp only [mem_ofPred_eq, hsq, plane, hout]
  rw [show incl p 0 = x from hpx]
  nlinarith [sq_nonneg (incl p 1)]

/-- The turn fixes the crossings right of the two holes. -/
theorem loopAction_pairTurn_crossing (hg : 3 ≤ g) {k : ℕ} (hk : 2 ≤ k) (hkg : k ≤ g)
    (q q' : Bool × Bool) :
    loopAction (holesTurnDiffeo g (show 0 < 2 by norm_num) (show 2 ≤ g by omega) 1)
        (holesTurnDiffeo_base _ _ 1) (crossing g q q' k) = crossing g q q' k :=
  mapOfEq_switch_of_fixed _ _ _
    (γ := (joinedIn_offPairTurn hg hk hkg q).somePath)
    (γ' := (joinedIn_offPairTurn hg hk hkg q').somePath)
    (fun t => ((joinedIn_offPairTurn hg hk hkg q).somePath_mem t).1)
    (fun t => ((joinedIn_offPairTurn hg hk hkg q').somePath_mem t).1)
    (fun t => holesTurnDiffeo_eq_self _ _ _ ((joinedIn_offPairTurn hg hk hkg q).somePath_mem t).2)
    fun t => holesTurnDiffeo_eq_self _ _ _ ((joinedIn_offPairTurn hg hk hkg q').somePath_mem t).2

/-- The turn of the first two holes takes the loop round the second and third to the loop round
the first and third. -/
theorem loopAction_pairTurn (hg : 3 ≤ g) :
    loopAction (holesTurnDiffeo g (show 0 < 2 by norm_num) (show 2 ≤ g by omega) 1)
        (holesTurnDiffeo_base _ _ 1) ((loops g).x 1 * (loops g).x 2) =
      (loops g).x 0 * (loops g).x 2 := by
  have h2 : (2 : ℕ) ≤ g := by omega
  have h0 := loopAction_holesTurnDiffeo_x (g := g) (show 0 < 2 by norm_num) h2
  have hfix : ∀ q q', ∀ k, 2 ≤ k → k ≤ g →
      loopAction (holesTurnDiffeo g (show 0 < 2 by norm_num) h2 1) (holesTurnDiffeo_base _ _ 1)
        (crossing g q q' k) = crossing g q q' k :=
    fun q q' k hk hkg => loopAction_pairTurn_crossing hg hk hkg q q'
  have h1 : prefixProd (loops g).x 1 = (loops g).x 0 := by
    rw [prefixProd_succ, prefixProd_zero, one_mul]
  have hx : ∀ k, (loops g).x k = (prefixProd (loops g).x k)⁻¹ * prefixProd (loops g).x (k + 1) :=
    fun k => by rw [prefixProd_succ, inv_mul_cancel_left]
  generalize loopAction (holesTurnDiffeo g (show 0 < 2 by norm_num) h2 1)
    (holesTurnDiffeo_base _ _ 1) = H at h0 hfix ⊢
  have hP : ∀ k, 2 ≤ k → k ≤ g → H (prefixProd (loops g).x k) = prefixProd (loops g).x k :=
    fun k hk hkg => by rw [prefixProd_upperLoop, map_inv, hfix _ _ k hk hkg]
  rw [hx 1, hx 2, map_mul, map_mul, map_mul, map_inv, map_inv, hP 2 le_rfl h2, hP 3 (by omega) hg,
    h1, h0, h1, mul_inv_rev, inv_inv, mul_assoc, mul_assoc, mul_inv_cancel_left]

end Canon.StandardSurface

end
