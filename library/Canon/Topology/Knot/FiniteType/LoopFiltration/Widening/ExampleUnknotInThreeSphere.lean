import Canon.Topology.Knot.FiniteType.LoopFiltration
import Canon.Topology.ThreeManifold.SphereOrientation
import Canon.Models.SphereHomology

noncomputable section

namespace KnottedHomologySphereExample

open Set unitInterval
open scoped Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝒦[" M "]" => (LinkPattern.ofCircles 1 : LinkPattern 𝓘(ℝ, ℝ³) M)
local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

/-- The round 3-sphere `S³ ⊂ ℝ⁴` as an integral homology sphere: Mathlib's unit sphere with its
stereographic smooth structure, oriented by `ThreeSphere.orientation`; `H₁(S³; ℤ) = 0`
because every singular 1-cycle of `S³` bounds (`SmallChains.cyclesBound_threeSphere`).
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
def threeSphere : IntegralHomologySphere where
  carrier := ThreeSphere.S3
  connectedSpace := Subtype.connectedSpace (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; norm_num) 0 zero_le_one)
  orientation := ThreeSphere.orientation
  h₁ := SmallChains.cyclesBound_threeSphere.1

/-- The unnormalised tube about the great circle: `(θ, s, u) ↦ (Re θ, Im θ, (s - ½)/4, (u - ½)/4)`.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
def tubeVec (p : Circle × I × I) : ThreeSphere.E4 :=
  !₂[(p.1 : ℂ).re, (p.1 : ℂ).im, ((p.2.1 : ℝ) - 1 / 2) / 4, ((p.2.2 : ℝ) - 1 / 2) / 4]

/-- The first two coordinates of the unnormalised tube lie on the unit circle.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem tubeVec_sq (p : Circle × I × I) : tubeVec p 0 ^ 2 + tubeVec p 1 ^ 2 = 1 := by
  show (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1
  have h := Circle.normSq_coe p.1
  rw [Complex.normSq_apply] at h
  nlinarith [h]

/-- The unnormalised tube does not vanish.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem tubeVec_ne_zero (p : Circle × I × I) : tubeVec p ≠ 0 := by
  intro h
  have h0 : tubeVec p 0 = 0 := by rw [h]; rfl
  have h1 : tubeVec p 1 = 0 := by rw [h]; rfl
  have h2 := tubeVec_sq p
  rw [h0, h1] at h2
  norm_num at h2

/-- The unnormalised tube is continuous.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem continuous_tubeVec : Continuous tubeVec := by
  have hG : ContDiff ℝ 0 (fun q : ℂ × ℝ × ℝ =>
      (!₂[q.1.re, q.1.im, (q.2.1 - 1 / 2) / 4, (q.2.2 - 1 / 2) / 4] : ThreeSphere.E4)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.comp contDiff_fst
    · exact Complex.imCLM.contDiff.comp contDiff_fst
    · show ContDiff ℝ 0 (fun q : ℂ × ℝ × ℝ => (q.2.1 - 1 / 2) / 4)
      fun_prop
    · show ContDiff ℝ 0 (fun q : ℂ × ℝ × ℝ => (q.2.2 - 1 / 2) / 4)
      fun_prop
  exact hG.continuous.comp (by fun_prop : Continuous fun p : Circle × I × I =>
    ((p.1 : ℂ), (p.2.1 : ℝ), (p.2.2 : ℝ)))

/-- The tube about the great circle in `S³`: the unnormalised tube divided by its norm.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
def tubeMap (p : Circle × I × I) : ThreeSphere.S3 :=
  ⟨‖tubeVec p‖⁻¹ • tubeVec p, ThreeSphere.normalize_mem _ (tubeVec_ne_zero p)⟩

/-- The tube is continuous.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem continuous_tubeMap : Continuous tubeMap :=
  ((continuous_tubeVec.norm.inv₀ fun p => norm_ne_zero_iff.2 (tubeVec_ne_zero p)).smul
    continuous_tubeVec).subtype_mk _

/-- The tube is injective: its point of `S³` gives back the angle and both thickness coordinates.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem tubeMap_injective : Function.Injective tubeMap := by
  intro p p' h
  have hN := ThreeSphere.normalize_inj _ _ (tubeVec_ne_zero p) (tubeVec_ne_zero p')
    (tubeVec_sq p) (tubeVec_sq p') (congrArg Subtype.val h)
  have h0 : (p.1 : ℂ).re = (p'.1 : ℂ).re := congrArg (fun w : ThreeSphere.E4 => w 0) hN
  have h1 : (p.1 : ℂ).im = (p'.1 : ℂ).im := congrArg (fun w : ThreeSphere.E4 => w 1) hN
  have h2 : ((p.2.1 : ℝ) - 1 / 2) / 4 = ((p'.2.1 : ℝ) - 1 / 2) / 4 :=
    congrArg (fun w : ThreeSphere.E4 => w 2) hN
  have h3 : ((p.2.2 : ℝ) - 1 / 2) / 4 = ((p'.2.2 : ℝ) - 1 / 2) / 4 :=
    congrArg (fun w : ThreeSphere.E4 => w 3) hN
  refine Prod.ext (Subtype.ext (Complex.ext h0 h1)) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · linarith
  · linarith

/-- The angle of a point of the source `S¹ ⊔ ∅` of a knot (the pattern has one circle, no arc).
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
def sourceAngle : (𝒦[threeSphere]).Source → Circle :=
  Sum.elim (fun x => x.2) (fun x => (x.1 : Empty).elim)

/-- The angle of a point of the source is continuous.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem continuous_sourceAngle : Continuous sourceAngle :=
  Continuous.sumElim (continuous_sigma fun _ => continuous_id)
    (continuous_sigma fun e => (e : Empty).elim)

/-- The angle of a point of the source is injective (the source is one circle).
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem sourceAngle_injective : Function.Injective sourceAngle := by
  rintro (⟨i, θ⟩ | ⟨e, _⟩) (⟨j, θ'⟩ | ⟨e', _⟩) h
  · have hij : i = j := Subsingleton.elim (α := Fin 1) i j
    subst hij
    have hθ : θ = θ' := h
    rw [hθ]
  · exact (e' : Empty).elim
  · exact (e : Empty).elim
  · exact (e : Empty).elim

/-- The thickened unknot `S¹ × [0,1]² → S³`, `(θ, s, u) ↦ tubeMap (θ, s, u)`.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
def thickening : C((𝒦[threeSphere]).Source × I × I, threeSphere) :=
  ⟨fun x => tubeMap (sourceAngle x.1, x.2),
    continuous_tubeMap.comp ((continuous_sourceAngle.comp continuous_fst).prodMk continuous_snd)⟩

/-- The thickened unknot is injective.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem thickening_injective : Function.Injective thickening := by
  intro x y h
  have h' : tubeMap (sourceAngle x.1, x.2) = tubeMap (sourceAngle y.1, y.2) := h
  have h'' := tubeMap_injective h'
  simp only [Prod.mk.injEq] at h''
  exact Prod.ext (sourceAngle_injective h''.1) h''.2

/-- The unknot in `S³`: the great circle `θ ↦ (Re θ, Im θ, 0, 0)`, the core of `thickening`.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
def unknot : 𝒦[threeSphere].Link where
  toFun := thickening.comp ⟨fun x => (x, ½, ½), by fun_prop⟩
  toFun_boundaryPoint e := (e.1 : Empty).elim
  mem_interior x _ := by
    rw [ModelWithCorners.interior_eq_univ]
    exact mem_univ _
  tame := ⟨thickening, thickening_injective, fun _ => rfl, fun e => (e.1 : Empty).elim⟩

/-- The pair `(S³, unknot)`, an element of `MK`.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
def unknotPair : KnottedHomologySphere where
  sphere := threeSphere
  knot := unknot

/-- The knot of `(S³, unknot)` is injective: distinct points of the circle go to distinct points
of `S³` (so the knot is not a constant map).
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem unknotPair_knot_injective : Function.Injective unknotPair.knot.toFun := by
  intro x y h
  have h' : thickening (x, ½, ½) = thickening (y, ½, ½) := h
  exact congrArg Prod.fst (thickening_injective h')

/-- The knot of `(S³, unknot)` passes through the point `(1, 0, 0, 0)` of `S³` at `θ = 1`.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem unknotPair_knot_one :
    ((show ThreeSphere.S3 from unknotPair.knot.toFun (.inl ⟨(0 : Fin 1), 1⟩)) : ThreeSphere.E4) =
      !₂[1, 0, 0, 0] := by
  have hv : tubeVec (1, ½, ½) = !₂[1, 0, 0, 0] := by
    ext i
    fin_cases i <;> norm_num [tubeVec]
  have hn : ‖(!₂[1, 0, 0, 0] : ThreeSphere.E4)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    show √(‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = 1
    norm_num
  change ‖tubeVec (1, ½, ½)‖⁻¹ • tubeVec (1, ½, ½) = _
  rw [hv, hn, inv_one, one_smul]

/-- The sphere of `(S³, unknot)` is oriented in earnest: its orientation has a smooth oriented cube
chart.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem unknotPair_orientedCharts_nonempty :
    (SkeinCube.orientedCharts unknotPair.sphere.orientation).Nonempty :=
  ⟨ThreeSphere.cubeChart, ThreeSphere.cubeChart_mem_orientedCharts⟩

/-- The basis vector of `(S³, unknot)` in `ℤ(MK)` is not zero.
See more: ohtsuki-problems-invariants, p. 416, unnumbered.
Catalogue: qt-def-mk-pairs-of-an-integral-homology-3-sphere-and-a-knot. -/
theorem of_unknotPair_ne_zero : KnottedHomologySphereModule.of ℤ unknotPair ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero

end KnottedHomologySphereExample
