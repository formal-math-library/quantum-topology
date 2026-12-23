/-
Tests for the mirror image of an ambient isotopy.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Links3.Topology.AmbientIsotopy
import Canon.Published2.AmbientIsotopy.Operations.Sanity
import Canon.Published3.Topology.AmbientIsotopyMirror

/-!
# Tests for `Published2.AmbientIsotopy.mirror`

* The mirror image of an ambient isotopy is the only one that carries, at every time, the mirror
  image of a point to the mirror image of the point to which `φ` carries it.
* It carries the mirror images of links to mirror images.
* It is an involution, and it is compatible with the constant isotopy and with composites.
* Values: the mirror image of an upward translation is the downward one, and horizontal translations
  are their own mirror images.
-/

namespace Published2
namespace AmbientIsotopyMirrorSanity

open scoped Manifold ContDiff

variable {φ ψ : AmbientIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- The reflection in the plane `z = 0` is an involution. -/
theorem mirrorMap_mirrorMap (p : EuclideanSpace ℝ (Fin 3)) :
    Knot.mirrorMap (Knot.mirrorMap p) = p := by
  ext i
  fin_cases i <;> simp [Knot.mirrorMap_apply]

/-- **The mirror image of a moving point is moved by the mirror image of the isotopy**, and no other
isotopy does this. -/
theorem eq_mirror_iff :
    ψ = φ.mirror ↔ ∀ t p, ψ.stage t (Knot.mirrorMap p) = Knot.mirrorMap (φ.stage t p) := by
  constructor
  · rintro rfl t p
    change Knot.mirrorMap (φ.stage t (Knot.mirrorMap (Knot.mirrorMap p))) = _
    rw [mirrorMap_mirrorMap]
  · intro h
    refine AmbientIsotopy.ext_stage fun t p => ?_
    rw [← mirrorMap_mirrorMap p, h]
    change _ = Knot.mirrorMap (φ.stage t (Knot.mirrorMap (Knot.mirrorMap (Knot.mirrorMap p))))
    rw [mirrorMap_mirrorMap]

/-- **Mirror images of links**: if `φ` carries the link `L` to the link `L'`, then the mirror image
of `φ` carries the mirror image of `L` to that of `L'`. -/
theorem mirror_mapDiffeo {n : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.mapDiffeo (φ.stage 1) = L') : L.mirror.mapDiffeo (φ.mirror.stage 1) = L'.mirror := by
  subst h
  exact Knot.Link.ext fun i t => eq_mirror_iff.1 rfl 1 (L i t)

/-- The mirror image of the mirror image is the isotopy itself. -/
theorem mirror_mirror : φ.mirror.mirror = φ :=
  (eq_mirror_iff.2 fun t p => by
    rw [← mirrorMap_mirrorMap (φ.stage t _), ← eq_mirror_iff.1 rfl t, mirrorMap_mirrorMap]).symm

/-- The constant isotopy is its own mirror image, and the mirror image of a composite is the
composite of the mirror images. -/
theorem mirror_refl_trans :
    (AmbientIsotopy.refl _ _).mirror =
        AmbientIsotopy.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∧
      (φ.trans ψ).mirror = φ.mirror.trans ψ.mirror := by
  refine ⟨(eq_mirror_iff.2 fun _ _ => rfl).symm, (eq_mirror_iff.2 fun t p => ?_).symm⟩
  rw [AmbientIsotopyOperationsSanity.trans_stage, AmbientIsotopyOperationsSanity.trans_stage,
    eq_mirror_iff.1 rfl t, eq_mirror_iff.1 rfl t]

/-- Value. The mirror image of the translation by `t (a, b, c)` is the translation by
`t (a, b, -c)`: up becomes down, and horizontal motions stay as they are. -/
theorem mirror_stage_of_translation {a b c : ℝ} (h : ∀ t p, φ.stage t p = p + t • !₂[a, b, c])
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : φ.mirror.stage t p = p + t • !₂[a, b, -c] := by
  rw [← mirrorMap_mirrorMap p, eq_mirror_iff.1 rfl t, h, map_add, map_smul,
    Knot.mirrorMap_apply !₂[a, b, c]]
  rfl

/-- Example. There are isotopies as in `mirror_stage_of_translation`. -/
theorem exists_stage_eq_add_smul (a b c : ℝ) :
    ∃ φ : AmbientIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      ∀ t p, φ.stage t p = p + t • !₂[a, b, c] :=
  ⟨.translation id contDiff_id rfl !₂[a, b, c], fun _ _ => rfl⟩

end AmbientIsotopyMirrorSanity
end Published2
