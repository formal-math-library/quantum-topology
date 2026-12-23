import Canon.Topology.Knot.Khovanov.BarNatan.Bracket
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Planar arc diagrams drawn in the unit disc

An input disc is the closed disc about its centre through its base point.  The curves avoid the
input discs and one another, their free ends being prescribed points on the boundary circles, and
two such pictures are identified when an isotopy of the plane carries one to the other.

## Main definitions

* `DiscDiagram k ks`: a picture with `k` ends on the unit circle and `ks i` ends on the boundary
  of the input disc `i`.
* `DiscDiagram.Isotopic`, `DiscDiagram.UnorientedIsotopic`: planar isotopy, with the directions
  of the curves respected or not.
* `DiscDiagram.Class`, `DiscDiagram.UnorientedClass`: the quotients by these relations.
* `FlatTangle.CobordismPlanarAlgebra.koszulSign`: the sign `(-1)` to the sum of the earlier
  degrees.
-/

noncomputable section

open CategoryTheory Set Metric Finsupp
open scoped ContDiff

universe u

/-- The point `(j + 1 - i) / (j + 1 + i)` of the unit circle: for `j = 0, 1, 2, …` these are
distinct, differ from the base point `1`, and go counterclockwise from `-i` towards it.

See more: bar-natan-tangles-cobordisms p.22
Convention: the ends of the curves on each circle are put at these points, numbered counterclockwise after the base point; the source fixes no positions, and any other distinct points in this cyclic order are carried to these by an isotopy of the disc fixing the base point. -/
def DiscDiagram.markedPoint (j : ℕ) : ℂ := ((j + 1 : ℂ) - Complex.I) / ((j + 1 : ℂ) + Complex.I)

/-- A configuration of discs and curves, the data of which a planar arc diagram is the planar
isotopy class: the diagram itself is `DiscDiagram.Class`, and this is one picture of it.  The
output disc is the closed unit disc with base point `1`.  The input disc `i : Fin d` is the
closed disc about `center i` with `base i` on its boundary; the input discs are pairwise disjoint
and inside the open unit disc.  There are `nA` arcs, parametrised by `[0, 1]`, and `nL` closed
loops, parametrised with period `1`.  They are smooth, regular, embedded in `ℂ` and pairwise
disjoint.  Loops and interiors of arcs lie in the open unit disc outside all input discs.  The
arcs end, each point being used once, at the marked points `0, …, k - 1` of the unit circle and
`0, …, ks i - 1` of the boundary of the disc `i`.  A curve is oriented by its parameter.

See more: bar-natan-tangles-cobordisms p.22
Convention: only the configuration, before it is taken up to planar isotopy as `DiscDiagram.Class` does; discs are round, the output disc is the unit disc with base point 1, curves are smooth and end at the points `markedPoint j`, counterclockwise from the base point of their circle. -/
structure DiscDiagram (k : ℕ) {d : ℕ} (ks : Fin d → ℕ) where
  /-- The centre of an input disc. -/
  center : Fin d → ℂ
  /-- The base point on the boundary of an input disc. -/
  base : Fin d → ℂ
  /-- An input disc has positive radius. -/
  base_ne : ∀ i, base i ≠ center i
  /-- An input disc lies inside the output disc. -/
  hole_sub : ∀ i, closedBall (center i) ‖base i - center i‖ ⊆ ball 0 1
  /-- The input discs are pairwise disjoint. -/
  hole_disjoint : Pairwise fun i j => Disjoint (closedBall (center i) ‖base i - center i‖)
    (closedBall (center j) ‖base j - center j‖)
  /-- The number of arcs. -/
  nA : ℕ
  /-- The number of closed loops. -/
  nL : ℕ
  /-- The parametrised curves. -/
  curve : Fin nA ⊕ Fin nL → ℝ → ℂ
  /-- An arc is continued by constants outside `[0, 1]`. -/
  clamp : ∀ a t, curve (.inl a) t = curve (.inl a) (max 0 (min 1 t))
  /-- A loop has period `1`. -/
  periodic : ∀ l, Function.Periodic (curve (.inr l)) 1
  /-- The curves are smooth on `[0, 1]`. -/
  smooth : ∀ s, ContDiffOn ℝ ∞ (curve s) (Icc 0 1)
  /-- The loops are smooth. -/
  smooth_loop : ∀ l, ContDiff ℝ ∞ (curve (.inr l))
  /-- The velocity never vanishes. -/
  regular : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (curve s) (Icc 0 1) t ≠ 0
  /-- The curves are embedded and pairwise disjoint in the plane. -/
  inj : ∀ s s', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, curve s t = curve s' t' →
    s = s' ∧ (t = t' ∨ s.isRight ∧ |t - t'| = 1)
  /-- Loops and interiors of arcs lie in the disc with the input discs removed. -/
  interior : ∀ s t, (t ∈ Ioo 0 1 ∨ s.isRight) →
    curve s t ∈ ball 0 1 \ ⋃ i, closedBall (center i) ‖base i - center i‖
  /-- The ends of the arcs are the marked points of the circles, each used once. -/
  ends : BijOn (fun x : Fin nA × Bool => curve (.inl x.1) (bif x.2 then 1 else 0)) univ
    ({z | ∃ j < k, z = DiscDiagram.markedPoint j} ∪
      {z | ∃ i, ∃ j < ks i, z = center i + (base i - center i) * DiscDiagram.markedPoint j})

namespace DiscDiagram

variable {k d : ℕ} {ks : Fin d → ℕ}

/-- The similarity of the plane that carries the unit disc and its base point `1` onto the input
disc `i` and its base point.

See more: bar-natan-tangles-cobordisms p.22 -/
def holeMap (D : DiscDiagram k ks) (i : Fin d) (z : ℂ) : ℂ :=
  D.center i + (D.base i - D.center i) * z

/-- The subset of the plane drawn by the arcs and loops.

See more: bar-natan-tangles-cobordisms p.22 -/
def support (D : DiscDiagram k ks) : Set ℂ := ⋃ s, D.curve s '' Icc 0 1

/-- The family `h` is an isotopy of the plane, starting at the identity and fixed outside the
open unit disc, that ends by carrying each input disc of `D` with its base point onto that of
`D'` with the same label, and the curve `s` of `D` to the curve `σ s` of `D'` through the change
of parameter `φ s`. -/
def IsIsotopy (D D' : DiscDiagram k ks) (h : unitInterval → ℂ ≃ₜ ℂ)
    (σ : Fin D.nA ⊕ Fin D.nL ≃ Fin D'.nA ⊕ Fin D'.nL)
    (φ : Fin D.nA ⊕ Fin D.nL → ℝ ≃ₜ ℝ) : Prop :=
  Continuous (fun p : unitInterval × ℂ => h p.1 p.2) ∧ h 0 = Homeomorph.refl ℂ ∧
    (∀ t z, 1 ≤ ‖z‖ → h t z = z) ∧
    (∀ i, h 1 '' closedBall (D.center i) ‖D.base i - D.center i‖ =
      closedBall (D'.center i) ‖D'.base i - D'.center i‖ ∧ h 1 (D.base i) = D'.base i) ∧
    ∀ s t, h 1 (D.curve s t) = D'.curve (σ s) (φ s t)

/-- Planar isotopy of pictures with the orientations forgotten. -/
def UnorientedIsotopic (D D' : DiscDiagram k ks) : Prop :=
  ∃ h σ φ, D.IsIsotopy D' h σ φ

/-- Planar isotopy of pictures: an isotopy of the plane as above in which every change of
parameter is increasing, so that the orientations are carried along.

See more: bar-natan-tangles-cobordisms p.22
See more: bar-natan-tangles-cobordisms p.22 -/
def Isotopic (D D' : DiscDiagram k ks) : Prop :=
  ∃ h σ φ, D.IsIsotopy D' h σ φ ∧ ∀ s, StrictMono (φ s)

theorem isIsotopy_refl (D : DiscDiagram k ks) :
    D.IsIsotopy D (fun _ => Homeomorph.refl ℂ) (Equiv.refl _) fun _ => Homeomorph.refl ℝ :=
  ⟨continuous_snd, rfl, fun _ _ _ => rfl, fun _ => ⟨by simp, rfl⟩, fun _ _ => rfl⟩

theorem IsIsotopy.symm {D D' : DiscDiagram k ks} {h σ φ} (H : D.IsIsotopy D' h σ φ) :
    D'.IsIsotopy D (fun t => (h 1).symm.trans (h (unitInterval.symm t))) σ.symm
      fun s => (φ (σ.symm s)).symm := by
  obtain ⟨hc, h0, hfix, hhole, hcurve⟩ := H
  refine ⟨?_, ?_, fun t z hz => ?_, fun i => ?_, fun s t => ?_⟩
  · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((h 1).symm.continuous.comp continuous_snd))
  · ext z
    simp
  · have : (h 1).symm z = z := (h 1).symm_apply_eq.2 (hfix 1 z hz).symm
    simp [this, hfix _ z hz]
  · obtain ⟨hball, hbase⟩ := hhole i
    constructor
    · simp [h0, ← hball, image_image]
    · simp [h0, ← hbase]
  · have := hcurve (σ.symm s) ((φ (σ.symm s)).symm t)
    simp only [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply] at this
    simp [h0, ← this]

theorem IsIsotopy.trans {D D' D'' : DiscDiagram k ks} {h σ φ h' σ' φ'}
    (H : D.IsIsotopy D' h σ φ) (H' : D'.IsIsotopy D'' h' σ' φ') :
    D.IsIsotopy D'' (fun t => (h t).trans (h' t)) (σ.trans σ')
      fun s => (φ s).trans (φ' (σ s)) := by
  obtain ⟨hc, h0, hfix, hhole, hcurve⟩ := H
  obtain ⟨hc', h0', hfix', hhole', hcurve'⟩ := H'
  refine ⟨hc'.comp (continuous_fst.prodMk hc), by simp [h0, h0']; rfl, fun t z hz => ?_,
    fun i => ?_, fun s t => ?_⟩
  · simp [hfix t z hz, hfix' t z hz]
  · obtain ⟨hball, hbase⟩ := hhole i
    obtain ⟨hball', hbase'⟩ := hhole' i
    exact ⟨by rw [← hball', ← hball, image_image]; rfl, by simp [hbase, hbase']⟩
  · simp [hcurve, hcurve']

theorem equivalence_isotopic : Equivalence (Isotopic (k := k) (ks := ks)) where
  refl D := ⟨_, _, _, D.isIsotopy_refl, fun _ => strictMono_id⟩
  symm := fun ⟨_, σ, φ, H, hφ⟩ => ⟨_, _, _, H.symm, fun s a b hab =>
    (hφ (σ.symm s)).lt_iff_lt.1 (by simpa using hab)⟩
  trans := fun ⟨_, σ, _, H, hφ⟩ ⟨_, _, _, H', hφ'⟩ =>
    ⟨_, _, _, H.trans H', fun s => (hφ' (σ s)).comp (hφ s)⟩

theorem equivalence_unorientedIsotopic :
    Equivalence (UnorientedIsotopic (k := k) (ks := ks)) where
  refl D := ⟨_, _, _, D.isIsotopy_refl⟩
  symm := fun ⟨_, _, _, H⟩ => ⟨_, _, _, H.symm⟩
  trans := fun ⟨_, _, _, H⟩ ⟨_, _, _, H'⟩ => ⟨_, _, _, H.trans H'⟩

variable (k ks) in
/-- A planar arc diagram with `d` inputs: a planar isotopy class of pictures with `k` ends on
the output circle and `ks i` ends on the `i`-th input circle.

See more: bar-natan-tangles-cobordisms p.22
See more: bar-natan-tangles-cobordisms p.22 -/
def Class : Type :=
  Quotient (Setoid.mk _ (equivalence_isotopic (k := k) (ks := ks)))

variable (k ks) in
/-- An unoriented planar arc diagram: a class of pictures under planar isotopy that forgets the
directions of the curves.

See more: bar-natan-tangles-cobordisms p.22
See more: bar-natan-tangles-cobordisms p.22 -/
def UnorientedClass : Type :=
  Quotient (Setoid.mk _ (equivalence_unorientedIsotopic (k := k) (ks := ks)))

/-- The planar arc diagram of a picture. -/
def toClass (D : DiscDiagram k ks) : Class k ks := Quotient.mk _ D

/-- The unoriented planar arc diagram of a picture. -/
def toUnorientedClass (D : DiscDiagram k ks) : UnorientedClass k ks := Quotient.mk _ D

/-- The picture has one input disc about `0` with base point `r > 0`, and is made of the radial
segments at the marked points. -/
def IsRadial {c : ℕ} (D : DiscDiagram c fun _ : Fin 1 => c) : Prop :=
  D.center 0 = 0 ∧ ∃ r : ℝ, 0 < r ∧ D.base 0 = r ∧
    D.support = ⋃ j ∈ Finset.range c, (fun t : ℝ => (t : ℂ) * markedPoint j) '' Icc r 1

end DiscDiagram

namespace FlatTangle

variable {ι : Type} {n : ℕ} {ks : ι → ℕ}

namespace CobordismPlanarAlgebra

variable [Fintype ι] [LinearOrder ι]

/-- The Koszul sign of the input `i` for degrees `r`: `(-1)` to the sum of the degrees of the
inputs before `i`. -/
def koszulSign (r : ι → ℤ) (i : ι) : ℤˣ := (∑ j ∈ Finset.univ.filter (· < i), r j).negOnePow

end CobordismPlanarAlgebra

end FlatTangle
