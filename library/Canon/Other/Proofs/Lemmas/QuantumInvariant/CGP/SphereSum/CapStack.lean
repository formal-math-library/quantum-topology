import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ProfileColumn

/-!
# Stacked cubes in the collar

Space squeezed round two stacked cubes and carried by a thin column lands between the radii two
and three, so beside the unit circle it is a positive embedding of space. Its vertical lines in
the middle plane are radial, so a radial row is seen there as a straight row.

## Main definitions

* `Canon.capStack`

## Main results

* `Canon.capStack_eq_capColumn`, `Canon.norm_capStack_mem`
* `Canon.isPositiveEmbedding_windowMap_capStack`
* `Canon.Skein.IsRadialRow.isStraightRow_capStack`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon

open Skein (columnBox)
open Skein.Torus (squash squash_abs_lt squash_eq_self contDiff_squash deriv_squash_pos
  squash_injective)
open CircleSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The width of the box at a height of the stack. -/
def stackDepth (y : ℝ) : ℝ := profileDepth (fun u => squash (u - 3)) y

/-- The stack of cubes in the column of width `c`, the upper cube in its middle. -/
def capStack (c : ℝ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  profileColumn c fun u => squash (u - 3)

private lemma abs_stackProfile_lt (y : ℝ) : |squash (y - 3)| < 7 / 2 :=
  (squash_abs_lt _).trans (by norm_num)

private lemma contDiff_stackProfile : ContDiff ℝ ∞ fun u => squash (u - 3) :=
  contDiff_squash.comp (contDiff_id.sub contDiff_const)

private lemma deriv_stackProfile_pos (y : ℝ) : 0 < deriv (fun u => squash (u - 3)) y := by
  rw [deriv_comp_sub_const]
  exact deriv_squash_pos _

lemma stackDepth_mem (y : ℝ) : stackDepth y ∈ Ioo (49 / 50 : ℝ) (11 / 10) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (squash_abs_lt (y - 3))
  constructor <;> simp only [stackDepth, profileDepth] <;> linarith

lemma capStack_apply (c : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    capStack c z = (11 / 5 : ℝ) •
      !₂[c * squash (z 0) * stackDepth (z 1), -stackDepth (z 1), c * squash (z 2)] :=
  profileColumn_apply (f := fun u => squash (u - 3)) c abs_stackProfile_lt z

/-- In the upper cube the stack is the column, whatever the scale across. -/
lemma capStack_eq_capColumn {c c' k : ℝ} (hk : c = c' * k) {z : EuclideanSpace ℝ (Fin 3)}
    (h0 : |k * z 0| ≤ 1) (h1 : z 1 ∈ Icc (2 : ℝ) 4) (h2 : |k * z 2| ≤ 1) :
    capStack c' !₂[k * z 0, z 1, k * z 2] = capColumn c !₂[z 0, z 1 - 3, z 2] := by
  have h1' : |z 1 - 3| ≤ 1 := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  rw [capStack, profileColumn, capColumn, capColumn, axisAffine_capColumn, axisAffine_capColumn]
  simp [squash_eq_self h0, squash_eq_self h1', squash_eq_self h2, hk, mul_assoc]

lemma contDiff_capStack (c : ℝ) : ContDiff ℝ ∞ (capStack c) :=
  contDiff_profileColumn (f := fun u => squash (u - 3)) c contDiff_stackProfile

lemma capStack_injective {c : ℝ} (hc : c ≠ 0) : Injective (capStack c) :=
  profileColumn_injective (f := fun u => squash (u - 3)) hc
    (strictMono_of_deriv_pos deriv_stackProfile_pos).injective

/-- The stack lies between the radii two and three. -/
theorem norm_capStack_mem {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 15))
    (z : EuclideanSpace ℝ (Fin 3)) : ‖capStack c z‖ ∈ Ioo (2 : ℝ) 3 :=
  norm_profileColumn_mem abs_stackProfile_lt hc z

/-- The stack lies in the window. -/
theorem capStack_mem_range_boxShell {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 15))
    (z : EuclideanSpace ℝ (Fin 3)) : capStack c z ∈ range boxShell := by
  obtain ⟨h2, h3⟩ := norm_capStack_mem hc z
  refine mem_range_boxShell.2 ⟨h2, ?_, ?_⟩
  · nlinarith [add_one_le_exp (2 * π), two_le_pi]
  · have h : |capStack c z 2| ≤ 11 / 25 := by
      have := abs_lt.1 (squash_abs_lt (z 2))
      rw [capStack_apply, abs_le]
      simp
      constructor <;> nlinarith [hc.1, hc.2]
    linarith [(abs_le.1 h).1]

/-- Beside the unit circle the stack is a positive embedding of space. -/
theorem isPositiveEmbedding_windowMap_capStack {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 15)) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (windowMap ∘ capStack c) := by
  have hc' : c ∈ Icc (0 : ℝ) (1 / 15) := Ioc_subset_Icc_self hc
  have hr := capStack_mem_range_boxShell hc'
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving
    (fun z => (isLocalDiffeomorphAt_windowMap (hr z)).contMDiffAt.comp z
      (contDiff_capStack c).contMDiff.contMDiffAt)
    (fun v w h => capStack_injective hc.1.ne' (windowMap_injOn (hr v) (hr w) h)) fun z => ?_
  have hcap : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (capStack c) z :=
    preservesOrientationAt_profileColumn hc.1 contDiff_stackProfile deriv_stackProfile_pos
      abs_stackProfile_lt z
  have hw := isLocalDiffeomorphAt_windowMap (hr z)
  have hT := isLocalDiffeomorphAt_toSphereThree (windowMap (capStack c z))
  obtain ⟨x, hx⟩ := hr z
  have hne : (toSphereThree (windowMap (capStack c z))).wCoord ≠ 0 := by
    rw [← hx, windowMap_boxShell]
    exact (flatExterior_boxSpace x).1
  have hF := isLocalDiffeomorphAt_flatExterior hne
  have hv0 : capStack c z ≠ 0 := norm_pos_iff.1 (two_pos.trans (norm_capStack_mem hc' z).1)
  refine PreservesOrientationAt.comp ?_ hcap (hw.mdifferentiableAt (by simp))
    ((contDiff_capStack c).contMDiff.mdifferentiableAt (by simp))
  refine PreservesOrientationAt.of_comp_left (g := flatExterior ∘ toSphereThree)
    ((preservesOrientationAt_flatExterior hne).comp (preservesOrientationAt_toSphereThree _)
      (hF.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))) ?_
    ((hT.comp (hg := hF)).mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))
  refine PreservesOrientationAt.congr (preservesOrientationAt_shellProj hv0) ?_
  have hopen : IsOpen (range boxShell) :=
    IsLocalDiffeomorph.isOpen_range (f := boxShell) fun x => isLocalDiffeomorphAt_boxShell x
  filter_upwards [hopen.mem_nhds (hr z)] with v hv
  exact flatExterior_windowMap hv

namespace Skein

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A picture that the stack carries onto a radial row is a straight row. -/
theorem IsRadialRow.isStraightRow_capStack {P Q : SpacePicture κ Coupon}
    {t : List (TangleEnd κ)} {x x' : Fin t.length → ℝ} (h : IsRadialRow P t x) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) (1 / 15)) (hx : ∀ j, x j = c * x' j) (hx' : ∀ j, |x' j| < 1)
    (hdir : ∀ d ∈ Q.ribbons, d.direction.proj = d.framed.proj) {a b : ℝ}
    (hQ : (Q.restrict (columnBox a b)).map (capStack c) =
      P.restrict (capStack c '' columnBox a b)) :
    IsStraightRow Q t x' a b :=
  h.isStraightRow_profileColumn hc hx hx' hdir contDiff_stackProfile deriv_stackProfile_pos
    abs_stackProfile_lt hQ

end Skein

end Canon

end
