import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.Gluing

/-!
# The octahedra of a diagram as a sum over the corners of its regions

Let every region of a diagram have a point that its element of the group fixes.  The octahedra at
the crossings, with one point above and one point below the diagram as common vertices, have the
same sum as two tetrahedra at every corner of a region, whose vertices are the point of the region
and points of the two strands at the corner, seen from above and from below.

## Main results

* `KashaevVolumeConjecture.DiagramOctahedra.sum_sign_smul_eq`
-/

noncomputable section

open Diagram Knot

namespace KashaevVolumeConjecture.DiagramOctahedra

variable {P : PD} {d₀ : P.Dart} {G X A : Type*} [Group G] [MulAction G X] [AddCommGroup A]
  {φ : DehnGroup P d₀ →* G} {f : P.Dart → X}

/-- The darts of a crossing in pairs. -/
theorem sum_eq_sum_add_rot (b : Bool) (F : P.Dart → A) :
    ∑ d, F d = ∑ d with P.isOver d = b, (F d + F (P.rot d)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not _ fun d => P.isOver d = b]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp P.rotPerm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [P.rotPerm_apply, PD.isOver_rot_eq_not]
  cases P.isOver d <;> cases b <;> simp

/-- A function that agrees at the two corners beside every overcrossing dart, or beside every
undercrossing dart, has signed sum zero. -/
theorem sum_sign_smul_eq_zero (b : Bool) {F : P.Dart → A}
    (hF : ∀ d, P.isOver d = b → F (P.rot d) = F d) : ∑ d, sign d • F d = 0 := by
  rw [sum_eq_sum_add_rot b]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [hF d (Finset.mem_filter.1 hd).2]
  cases h : P.isOver d <;> simp [sign, PD.isOver_rot_eq_not, h]

section Points

variable (hf : ∀ d y, φ (DehnGroup.meridian P d₀ d) • y = y ↔ y = f d)

include hf

/-- The point of a dart looks the same from below through both regions beside it. -/
theorem inv_of_rot_smul (d : P.Dart) :
    (φ (DehnGroup.of P d₀ (P.rot d)))⁻¹ • f d = (φ (DehnGroup.of P d₀ d))⁻¹ • f d := by
  have h := smul_eq hf d
  rwa [DehnGroup.meridian, map_mul, map_inv, mul_smul, smul_eq_iff_eq_inv_smul] at h

/-- The two ends of an undercrossing strand have one point below the diagram. -/
theorem inv_of_opp_smul {d : P.Dart} (hd : P.isOver d = false) :
    (φ (DehnGroup.of P d₀ (P.opp d)))⁻¹ • f (P.opp d) = (φ (DehnGroup.of P d₀ d))⁻¹ • f d := by
  rw [← inv_of_rot_smul hf d, point_opp_under hf hd, DehnGroup.meridian, P.rot_rot, map_mul,
    map_inv, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]

/-- Terms that depend on the region of the corner and on one strand cancel along the regions. -/
theorem sum_sign_smul_sub_eq_zero {H : P.Dart → X → A} (hH : ∀ d, H (P.nextCorner d) = H d) :
    ∑ d, sign d • (H d (f (underDart d)) - H d (f (overDart d))) = 0 := by
  have h : ∀ d, sign d • (H d (f (underDart d)) - H d (f (overDart d))) =
      H d (f (P.rotPerm.symm d)) - H d (f d) := fun d => by
    cases h : P.isOver d <;> simp [sign, overDart, underDart, h]
  simp only [h, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp P.nextCorner, sub_eq_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h2 : P.rotPerm.symm (P.nextCorner d) = P.edge d := P.rotPerm.symm_apply_apply _
  rw [hH, h2, point_edge hf]

end Points

/-- Three five-term relations at a corner. -/
theorem eq_of_fiveTerm {V : X → X → X → X → A} (hm : ∀ a b c d, V a c b d = -V a b c d)
    (hr : ∀ a b c d, V a b d c = -V a b c d)
    (h5 : ∀ a b c d e, V b c d e - V a c d e + V a b d e - V a b c e + V a b c d = 0)
    (q y p a b a' b' : X) (h : V y p a b = V q p a' b') :
    V q y a b = V p b a b' - V p b' a' a + (V q a b b' - V q a' b' a) +
      (V q y p b - V q p b b' - (V q y p a - V q p a a')) := by
  have e1 := h5 q y p a b
  rw [h] at e1
  linear_combination (norm := abel) e1 + h5 q p a b b' - h5 q p a' b' a - hm p b a b' +
    hm p b' a' a + hr q p b' a - hr q p a a'

/-- **The octahedra of a diagram as a sum over the corners.** -/
theorem sum_sign_smul_eq {V : X → X → X → X → A} (hm : ∀ a b c d, V a c b d = -V a b c d)
    (hr : ∀ a b c d, V a b d c = -V a b c d)
    (h5 : ∀ a b c d e, V b c d e - V a c d e + V a b d e - V a b c e + V a b c d = 0)
    (hG : ∀ (g : G) a b c d, V (g • a) (g • b) (g • c) (g • d) = V a b c d)
    (hf : ∀ d y, φ (DehnGroup.meridian P d₀ d) • y = y ↔ y = f d) {p : P.Dart → X}
    (hp : ∀ d, p (P.nextCorner d) = p d) (hY : ∀ d, φ (DehnGroup.of P d₀ d) • p d = p d) (q : X) :
    ∑ d, sign d • V q (φ (DehnGroup.of P d₀ d) • q) (f (overDart d)) (f (underDart d)) =
      ∑ d, sign d •
        (V (p d) (f (underDart d)) (f (overDart d))
            ((φ (DehnGroup.of P d₀ d))⁻¹ • f (underDart d)) -
          V (p d) (f (underDart d)) (f (overDart d))
            (φ (DehnGroup.of P d₀ d) • f (overDart d))) := by
  let Y : P.Dart → G := fun d => φ (DehnGroup.of P d₀ d)
  -- the parts that cancel along the regions
  let H : P.Dart → X → A := fun d z => V q (Y d • q) (p d) z - V q (p d) z ((Y d)⁻¹ • z)
  have h1 := sum_sign_smul_sub_eq_zero hf (H := H) fun d => by
    simp only [H, Y, hp, DehnGroup.of_nextCorner]
  -- the parts that cancel beside the undercrossing and the overcrossing darts
  have h2 := sum_sign_smul_eq_zero false (F := fun d => V q (f (overDart d)) (f (underDart d))
    ((Y d)⁻¹ • f (underDart d))) fun d hd => by
      have h : f (P.rot d) = f (P.rotPerm.symm d) := by
        have h := point_opp hf (d := P.rotPerm.symm d) (by rw [isOver_rotPerm_symm, hd]; rfl)
        rwa [← P.rot_rot, rot_rotPerm_symm] at h
      simp [Y, overDart, underDart, PD.isOver_rot_eq_not, hd, rotPerm_symm_rot,
        inv_of_rot_smul hf, h]
  have h3 := sum_sign_smul_eq_zero true (F := fun d => V q ((Y d)⁻¹ • f (overDart d))
    ((Y d)⁻¹ • f (underDart d)) (f (overDart d))) fun d hd => by
      have h := inv_of_opp_smul hf (d := P.rotPerm.symm d) (by rw [isOver_rotPerm_symm, hd]; rfl)
      rw [← P.rot_rot, rot_rotPerm_symm, ← inv_of_rot_smul hf (P.rotPerm.symm d),
        rot_rotPerm_symm] at h
      simp [Y, overDart, underDart, PD.isOver_rot_eq_not, hd, rotPerm_symm_rot,
        inv_of_rot_smul hf, h]
  have key : ∀ d, V q (Y d • q) (f (overDart d)) (f (underDart d)) = _ := fun d =>
    eq_of_fiveTerm hm hr h5 q _ (p d) (f (overDart d)) (f (underDart d)) ((Y d)⁻¹ • f (overDart d))
      ((Y d)⁻¹ • f (underDart d)) (by rw [← hG (Y d) q, hY, smul_inv_smul, smul_inv_smul])
  have hlast : ∀ d, V (p d) ((Y d)⁻¹ • f (underDart d)) ((Y d)⁻¹ • f (overDart d))
      (f (overDart d)) = V (p d) (f (underDart d)) (f (overDart d)) (Y d • f (overDart d)) :=
    fun d => by
    rw [← hG (Y d), hY, smul_inv_smul, smul_inv_smul]
  rw [Finset.sum_congr rfl fun d _ => congrArg (sign d • ·) (key d)]
  simp only [smul_add, Finset.sum_add_distrib, hlast]
  rw [h1, add_zero]
  simp only [smul_sub, Finset.sum_sub_distrib, h2, h3, sub_zero, add_zero, Y]

end KashaevVolumeConjecture.DiagramOctahedra

end
