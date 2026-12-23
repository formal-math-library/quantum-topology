/-
Knot Floer homology with integer coefficients in one grading, and monic graded groups.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Knot Floer homology with integer coefficients

Let the curves `a`, `b` on a surface with the basepoints `w` and `z` form a Heegaard diagram of a
knot. The intersection points of the two tori are graded by the relative `Spin^c` structures of the
knot, or by the Alexander grading.  The points of one grading `t` span a complex over the integers
whose differential counts, with signs, the rigid holomorphic disks that avoid both basepoints.  Its
homology is the knot homology group of grading `t`.

A graded group is monic when its group of greatest degree is infinite cyclic; the knot homology of a
fibred knot is monic.

## Main definitions

* `Published2.KnotHomology.hat q a b B o J s t`: the knot homology group of grading `t`, for the set
  `B` of basepoints.
* `Published2.KnotHomology.IsMonic H`: the graded abelian group `H` is monic.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace Published2.KnotHomology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The *knot homology group* `ĤFK(t)` with integer coefficients, for the families `a`, `b` of
curves and the set `B` of basepoints, for a knot `B = {w, z}`: the homology of the complex spanned
by the points `x` of `Tα ∩ Tβ` of grading `s x = t`.  The differential counts the holomorphic disks
for the path `J` of almost complex structures in the classes `φ` of Maslov index one with
multiplicity `n_p(φ) = 0` at every basepoint `p`, each with the sign that it has for the coherent
system of orientations `o`.

See more: ozsvath-szabo-knot-invariants p.14 ; ozsvath-szabo-knot-invariants p.13
Convention: a class counts if one is its only Maslov index and zero its only multiplicity at each basepoint; `q` is any model of the symmetric product and `s` any grading, in the source that by relative `Spin^c` structures; where `∂² ≠ 0`, the cycles modulo the boundaries that are cycles. -/
noncomputable def hat (q : (Fin d → S) → X) (a b : Fin d → Set S) (B : Set S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (o : CoherentOrientation 𝒥 (torus.model q a) (torus.model q b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {ι : Type*}
    (s : ↥(torus.model q a ∩ torus.model q b) → ι) (t : ι) : ModuleCat ℤ :=
  o.signedHomology J (fun _ _ φ => (∀ μ, HasClassMaslovIndex q a b φ μ ↔ μ = 1) ∧
    ∀ p ∈ B, ∀ n, HasClassMultiplicity q a b p φ n ↔ n = 0) {x | s x = t}

/-- The graded abelian group `H` is *monic*: its non-zero group of greatest degree is isomorphic to
`ℤ`.

See more: ni-knot-floer-fibred p.1 ; ghiggini-genus-one-fibred p.2
Convention: said for any graded abelian group; the source says it of knot Floer homology with its Alexander grading. -/
def IsMonic (H : ℤ → Type*) [∀ i, AddCommGroup (H i)] : Prop :=
  ∃ g, (∀ i, g < i → Subsingleton (H i)) ∧ Nonempty (H g ≃+ ℤ)

end Published2.KnotHomology
