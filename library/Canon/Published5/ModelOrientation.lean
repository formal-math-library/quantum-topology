/-
Coherent orientations of the Cauchy-Riemann operators on the strip over a trivial bundle.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Coherent orientations of model operators

A linear Cauchy-Riemann operator on the trivial bundle over the strip is
`ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + B ξ`, with real values of `ξ` on the two edges.  Where its potential `B`
tends at both ends to a function of `s` for which the operator is invertible, it is a Fredholm
operator.  The operators with given ends form an affine space, so the determinant line of one is
oriented by that of another, and a coherent orientation has to choose an orientation for every pair
of ends so that gluing multiplies them and a sphere, oriented as a complex object, changes nothing.

The operators along the disks of one homotopy class all have the same two ends in a trivialisation
of the tangent bundle, and these are what is left of the class here.

## Main definitions

* `Published5.modelOperator B`: the operator with the potential `B`.
* `Published5.IsNondegenerateEnd b`: the ends that are admitted.
* `Published5.IsSplicing M q v`: the maps `M` splice in a sphere at the point `q`.
* `Published5.IsCoherentOrientation E sgn`: the signs `sgn B f` of the framings `f` of the operators
  with ends in `E` form a coherent orientation.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace Published5

variable {d : ℕ}

/-- The trivial bundle over the strip, as the tangent spaces of `ℂ^d` along a constant map, with
the potential `B`. -/
def modelRep (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : StripRep d (Fin d → ℂ) :=
  (fun _ => 0, fun _ => .id ℝ _, fun _ => .id ℝ _, B)

/-- The Cauchy-Riemann operator `ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + B ξ` on the strip. -/
def modelOperator (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ :=
  (modelRep B).operator fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)

/-- The function `b` of `s` is a *nondegenerate end*: it is smooth, and the operator that has it as
its potential at all times is invertible. -/
def IsNondegenerateEnd (b : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  ContDiffOn ℝ ∞ b (Icc 0 1) ∧
    BijOn (modelOperator fun p => b p.1) (stripSections d) (stripTargets d)

variable (E : Set (ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))

/-- The potential `B` is smooth on the strip and tends, exponentially with all derivatives, to
nondegenerate ends in `E`: to `b` at the time `-∞` and to `c` at the time `+∞`. -/
def HasEnds (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (b c : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  ContDiffOn ℝ ∞ B strip ∧ (b ∈ E ∧ IsNondegenerateEnd b ∧ ConvergesAtEnd B b (-1)) ∧
    c ∈ E ∧ IsNondegenerateEnd c ∧ ConvergesAtEnd B c 1

/-- The potentials `B τ`, `0 ≤ τ ≤ 1`, are a deformation with the fixed ends `b` and `c` in `E`:
they are continuous in all variables and tend to the ends uniformly in `τ`. -/
def IsDeformation (B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (b c : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  (∀ τ ∈ Icc (0 : ℝ) 1, HasEnds E (B τ) b c) ∧
    ContinuousOn (fun a : ℝ × ℝ × ℝ => B a.1 a.2) (Icc 0 1 ×ˢ strip) ∧
    ∀ ε > 0, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R,
      ‖B τ (s, -t) - b s‖ < ε ∧ ‖B τ (s, t) - c s‖ < ε

/-- The section `ξ` written in the trivialisation that the automorphisms `u s` of `ℂ^d` give. -/
def turnSection (u : ℝ → (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) (ξ : ℝ × ℝ → Fin d → ℂ) :
    ℝ × ℝ → Fin d → ℂ :=
  fun p => u p.1 (ξ p)

/-- The automorphisms `u s` are smooth in `s` and the identity on the two edges. -/
def IsTrivialisation (u : ℝ → (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) : Prop :=
  ContDiffOn ℝ ∞ (fun s => (u s : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) (Icc 0 1) ∧
    u 0 = .refl ℂ _ ∧ u 1 = .refl ℂ _

/-- The complex linear maps `M p` splice a sphere of first Chern number one into the trivial bundle
at the point `q` in the interior of the strip.  They are smooth, the identity on the edges, constant
in time far out and invertible except at `q`.  There `v` is a complex coordinate on the cokernel,
and in it they have a simple positive zero. -/
def IsSplicing (M : ℝ × ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (q : ℝ × ℝ) (v : (Fin d → ℂ) →L[ℂ] ℂ) :
    Prop :=
  ContDiffOn ℝ ∞ M strip ∧ (∀ t : ℝ, M (0, t) = .id ℂ _ ∧ M (1, t) = .id ℂ _) ∧
    (∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, M (s, t) = M (s, R) ∧ M (s, -t) = M (s, -R)) ∧
    q ∈ Ioo (0 : ℝ) 1 ×ˢ univ ∧ (∀ p ∈ strip, p ≠ q → Function.Bijective (M p)) ∧
    Function.Surjective v ∧ (∀ w, v w = 0 ↔ w ∈ range (M q)) ∧
    ∃ w, M q w = 0 ∧ v (fderivWithin ℝ M strip q (1, 0) w) ≠ 0 ∧
      v (fderivWithin ℝ M strip q (0, 1) w) = Complex.I * v (fderivWithin ℝ M strip q (1, 0) w)

/-- The border `f` is a framing of the operator with the potential `B`: it gives an orientation of
its determinant line. -/
def IsModelFraming (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d) : Prop :=
  f.IsFraming (modelOperator B) (stripSections d) (stripTargets d) (stripForms d)

/-- The signs `sgn B f` of the framings `f` of the operators `ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + B ξ` on the
strip with nondegenerate ends in `E` are a *coherent orientation*: they orient the determinant line
of every operator, continuously along deformations with fixed ends, depend neither on the
trivialisation of the bundle, which is fixed on the edges, nor on the origin of time, are multiplied
when two operators are glued at a common end, with the sign of reordering when the unknowns and
equations of the first are written first, and stay the same when a sphere, which has its complex
orientation, is spliced into the bundle.

For the tori of a Heegaard diagram they orient the determinant lines over all homotopy classes of
disks: in frames along the tori the operators along the disks of a class are such operators with two
given ends.

See more: ozsvath-szabo-holomorphic-disks p.29 ; ozsvath-szabo-holomorphic-disks p.27 ; standard
Convention: linear systems of Floer and Hofer, for the strip with real edges: an orientation is a sign for each framing; an end is nondegenerate when its operator is invertible; `E` is any set of ends, for a diagram those of its intersection points; only the trivial bundle, where disk classes are pairs of ends. -/
structure IsCoherentOrientation
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) : Prop where
  /-- A framing has a sign `1` or `-1`. -/
  eq_one_or : ∀ B b c f, HasEnds E B b c → IsModelFraming B f → sgn B f = 1 ∨ sgn B f = -1
  /-- Two framings of one operator differ by their relative sign. -/
  mul_relSign : ∀ B b c f g, HasEnds E B b c → IsModelFraming B f → IsModelFraming B g →
    sgn B g = sgn B f *
      relSign (modelOperator B) (stripSections d) (stripTargets d) (stripForms d) f g
  /-- Along a deformation with fixed ends the signs change by the transport sign. -/
  transport : ∀ B b c f g σ, IsDeformation E B b c → IsModelFraming (B 0) f →
    IsModelFraming (B 1) g →
    TransportSign (fun τ => modelOperator (B τ)) (stripSections d) (stripTargets d)
      (stripForms d) f g σ → sgn (B 1) g = σ * sgn (B 0) f
  /-- Another trivialisation of the bundle, the same on the edges and constant in time, does not
  change the signs. -/
  turn : ∀ B b c B' b' c' u f, HasEnds E B b c → HasEnds E B' b' c' → IsTrivialisation u →
    (∀ ξ ∈ stripSections d,
      modelOperator B' (turnSection u ξ) = turnSection u (modelOperator B ξ)) →
    IsModelFraming B f →
      sgn B' (f.transport (turnSection u) (turnSection fun s => (u s).symm)) = sgn B f
  /-- An operator moved by the time `r` has the same signs. -/
  translate : ∀ B b c f r, HasEnds E B b c → IsModelFraming B f →
    sgn (fun p => B (p.1, p.2 - r)) (f.transport (stripShift r) (stripShift (-r))) = sgn B f
  /-- Gluing multiplies the orientations. -/
  glue : ∀ B B' b c e f f' R, HasEnds E B b c → HasEnds E B' c e →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, B (s, t) = c s ∧ B' (s, -t) = c s) →
    IsModelFraming B f → IsModelFraming B' f' →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, sgn ((modelRep B).glue (modelRep B') T).potential
          ((f.transport (stripShift (-T)) (stripShift T)).append
            (f'.transport (stripShift T) (stripShift (-T)))) =
        StripRep.gluingSign f f' (sgn B f * sgn B' f')
  /-- Splicing in a sphere keeps the orientation: the value at `q`, read in the cokernel there, is
  one more complex equation, written last. -/
  sphere : ∀ B b c B' b' c' M q v f Q, HasEnds E B b c → HasEnds E B' b' c' → IsSplicing M q v →
    (∀ ξ ∈ stripSections d, modelOperator B' (fun p => M p (ξ p)) =
      fun p => M p (modelOperator B ξ p)) →
    (∀ ξ ∈ stripSections d, Q (fun p => M p (ξ p)) = f.Q ξ) → IsModelFraming B f →
    IsModelFraming B' (StripRep.sphereSumBorder f (fun p => (M p).restrictScalars ℝ) Q
      (fun _ : Fin 1 => q) fun _ => v.restrictScalars ℝ) →
      sgn B' (StripRep.sphereSumBorder f (fun p => (M p).restrictScalars ℝ) Q (fun _ : Fin 1 => q)
        fun _ => v.restrictScalars ℝ) = sgn B f

end Published5
