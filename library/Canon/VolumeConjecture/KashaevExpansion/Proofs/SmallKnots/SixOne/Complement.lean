/-
The complement of the closures of the word of the knot 6₁.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Certificate.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Certificate.Drilled
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Volume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Cases
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ComplementCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Certificate.Path
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Certificate.Table
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Gluing

/-!
# The complement of a closure of the word of `6₁`

The mirror image of a closure of the mirrored word is a closure of the word, a knot `6₁`: the
complement is homeomorphic, with no condition on orientations, to the tetrahedra of the gluing
data.  The root of the data is the shape at the saddle.

## Main results

* `VolumeConjecture.Expansion.SixOne.nonempty_homeomorph_gluing`
* `VolumeConjecture.Expansion.SixOne.saddleShape_eq`
-/

noncomputable section

open scoped Manifold Real
open Canon.SixOne (word IsSaddle potential saddleShape)

namespace VolumeConjecture.Expansion.SixOne

variable {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {x₀ y₀ u : ℂ}

/-- The word of `6₁` with all crossings changed, for which the values are the double sum and the
positive structure is that of the gluing data. -/
def mirrorWord : List (Fin (4 - 1) × Bool) :=
  word.map fun x => (x.1, !x.2)

/-- The mirror image of a closure of the mirrored word is a closure of the word. -/
theorem isClosure_word
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk mirrorWord)) L₀) :
    Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk word)) L₀.mirror :=
  isClosure_mirror (w := word) hw

/-- The table of the four tetrahedra is that of the data. -/
theorem matchesTable_idealTable :
    gluingData.matchesTable Canon.SixOne.Certificate.idealTable = true := by
  decide +kernel

/-- The complement of a closure of the mirrored word is the glued space of the data. -/
theorem nonempty_homeomorph_gluing
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk mirrorWord)) L₀) (u : ℂ) :
    Nonempty (↥L₀.toSphere.complement ≃ₜ Quot (gluingData.gluing u).Glue) := by
  obtain ⟨e⟩ := Canon.SixOne.Certificate.grid.nonempty_homeomorph_space_of_drilling (N := 192)
    (by omega) Canon.SixOne.Certificate.isPairHomeomorphic_full
    Canon.SixOne.Certificate.canConeOff_knot Canon.SixOne.Certificate.coversFaces_drilledFacets
    Certificate.isPairHomeomorphic_reduced Certificate.checkFacets_reduced
  obtain ⟨f⟩ := Certificate.nonempty_homeomorph_idealTable
  obtain ⟨a⟩ := SmallKnots.nonempty_homeomorph_complement_mirror L₀
  obtain ⟨g⟩ := SmallKnots.nonempty_homeomorph_gluing_of_grid (m := 4) (by decide +kernel)
    (by decide +kernel) ⟨e.trans f⟩ matchesTable_idealTable (isClosure_word hw) u
  exact ⟨a.trans g⟩

/-- A root of `X⁴ + X² - X + 1` in the right half-plane is fixed by the sign of its imaginary
part. -/
theorem eq_of_quartic {v w : ℂ} (hv : v ^ 4 + v ^ 2 - v + 1 = 0) (hv₁ : 0 < v.re) (hv₂ : 0 < v.im)
    (hw : w ^ 4 + w ^ 2 - w + 1 = 0) (hw₁ : 0 < w.re) (hw₂ : 0 < w.im) : v = w := by
  have hc : ∀ {z : ℂ}, z ^ 4 + z ^ 2 - z + 1 = 0 →
      (starRingEnd ℂ z) ^ 4 + (starRingEnd ℂ z) ^ 2 - starRingEnd ℂ z + 1 = 0 := fun {z} h => by
    simpa using congrArg (starRingEnd ℂ) h
  have h2 : ∀ {a b : ℂ}, a ≠ b → a ^ 4 + a ^ 2 - a + 1 = 0 → b ^ 4 + b ^ 2 - b + 1 = 0 →
      a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 + a + b - 1 = 0 := fun {a b} hab ha hb =>
    mul_left_cancel₀ (sub_ne_zero.2 hab) (by linear_combination ha - hb)
  have h3 : ∀ {a b c : ℂ}, a ≠ b → a ≠ c → b ≠ c → a ^ 4 + a ^ 2 - a + 1 = 0 →
      b ^ 4 + b ^ 2 - b + 1 = 0 → c ^ 4 + c ^ 2 - c + 1 = 0 →
      a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c + 1 = 0 :=
    fun {a b c} hab hac hbc ha hb hd =>
      mul_left_cancel₀ (sub_ne_zero.2 hbc) (by linear_combination h2 hab ha hb - h2 hac ha hd)
  by_contra hne
  have hvv : v ≠ starRingEnd ℂ v := fun e => by
    have := congrArg Complex.im e; simp at this; linarith
  have hvw : v ≠ starRingEnd ℂ w := fun e => by
    have := congrArg Complex.im e; simp at this; linarith
  have hwv : starRingEnd ℂ v ≠ w := fun e => by
    have := congrArg Complex.im e; simp at this; linarith
  have hcc : starRingEnd ℂ v ≠ starRingEnd ℂ w := fun e => hne ((starRingEnd ℂ).injective e)
  have hww : w ≠ starRingEnd ℂ w := fun e => by
    have := congrArg Complex.im e; simp at this; linarith
  have h4 : v + starRingEnd ℂ v + w + starRingEnd ℂ w = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hww) (by
      linear_combination h3 hvv hne hwv hv (hc hv) hw - h3 hvv hvw hcc hv (hc hv) (hc hw))
  have := congrArg Complex.re h4
  simp at this
  linarith

/-- The shape at a saddle is the root of the data. -/
theorem saddleShape_eq (hs : IsSaddle x₀ y₀) (hu : gluingData.root.IsRoot u) :
    saddleShape x₀ y₀ = u := by
  have hq : u ^ 4 + u ^ 2 - u + 1 = 0 := by
    have := hu.rel_eq
    simp [gluingData, rootData, coeffValue_cons, coeffValue_nil] at this
    linear_combination this
  have hu₁ : 0 < u.re := by
    refine Ball.Contains.re_pos (hu.contains_eltBall [0, 1]) (by decide +kernel) |>.trans_le ?_
    simp [coeffValue_cons, coeffValue_nil]
  have hu₂ : 0 < u.im := by
    refine Ball.Contains.im_pos (hu.contains_eltBall [0, 1]) (by decide +kernel) |>.trans_le ?_
    simp [coeffValue_cons, coeffValue_nil]
  obtain ⟨h₁, h₂⟩ := hs.isShape.arg_mem
  have hne := hs.isShape.ne_zero
  have hπ := Real.pi_pos
  refine eq_of_quartic hs.isShape.quartic ?_ ?_ hq hu₁ hu₂
  · rw [← Complex.norm_mul_cos_arg]
    exact mul_pos (norm_pos_iff.2 hne) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [← Complex.norm_mul_sin_arg]
    exact mul_pos (norm_pos_iff.2 hne) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

end VolumeConjecture.Expansion.SixOne

end
