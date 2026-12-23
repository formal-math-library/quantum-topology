/-
Tests for spin structures on surfaces.
-/
import Canon.Surface.SpinStructure
import Canon.Lemmas.Surface.FlatTorusSpin
import Canon.Lemmas.Surface.SpinStructureChart
import Canon.Lemmas.Surface.SpinTorsorGeneral
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold.MoebiusStrip
import Canon.Lemmas.Surface.MoebiusSpin
import Canon.Lemmas.Surface.SpinDoubleCover
import Canon.Lemmas.Surface.SpinFrameBundle
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Manifold.SpinStructure

/-!
# Spin structures on surfaces: tests

Tests for `Surface.SpinStructureB`.  The examples are the plane `ℂ` and the punctured plane `ℂˣ`,
where the direction of a nonzero tangent vector is a map to the unit circle and its mod 2 winding
number is a spin structure, `Surface.SpinStructureSanity.chartSpin`.  The plane has exactly one
spin structure, with value `-1` on the tangent lift of every simple closed curve; the punctured
plane has exactly two, with values `-1` and `1` on the tangent lifts of the circles around the
puncture, and both with value `-1` on the simple closed curves that do not wind around it; in a
global chart any two spin structures differ by one class of the first cohomology mod 2 of the
surface; the trivial homomorphism is never a spin structure.  On every surface, a spin structure
has the value `-1` on the tangent lift of a curve bounding a coordinate disc.  The flat torus
`ℝ²/ℤ²`, a closed surface, has exactly four spin structures,
`Surface.SpinStructureSanity.torusSpin`, told apart by their values on the tangent lifts of the
two coordinate circles, and any two of them differ by one class of the first cohomology mod 2 of
the torus.  The open Möbius strip has no spin structure, being non-orientable, although some
class of its bundle of nonzero tangent vectors is `-1` on every fibre circle.  The surfaces are connected by hypothesis; on the disjoint union of two
planes, which is not connected, the fundamental group at a base vector would see one component
only.  A double covering of the bundle of nonzero
tangent vectors of an orientable surface that is connected over every punctured tangent plane
gives a spin structure, the
sign of its monodromy; every spin structure arises so, and two coverings give the same one
exactly when they are isomorphic.  On every surface two spin structures differ by exactly one
class of the first cohomology mod 2.  A homomorphism is the class of a spin structure
exactly when the surface is orientable and every fibre circle has a representative at the base
vector on which it takes the value `-1`: as the surface is connected, the condition on the fibres is not vacuous.  A class pulled back from the surface is never a spin structure.  A
last section links these spin structures with those of `Manifold.SpinStructureB`, classes on the
oriented frame bundle: on a connected oriented surface composition with the map sending a frame
to one of its vectors is a bijection, so there are as many of the one kind as of the other.
-/

noncomputable section

namespace Surface

namespace SpinStructureSanity

open scoped Manifold ContDiff Topology

open Manifold Manifold.PuncturedTangentBundle

attribute [local instance] Complex.finrank_real_complex_fact

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}

omit [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S] in
/-- Value. The fibre circle through `v` starts at `v`. -/
theorem fibreCircle_apply_one (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) : fibreCircle v e h 1 = v :=
  fibreCircle_one v e h

omit [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S] in
/-- Value. A quarter of the way around, the fibre circle through `v = (x, w)` in the direction
`e` is at the vector `e`: the circle turns from `w` towards `e`. -/
theorem fibreCircle_apply_I (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) :
    (fibreCircle v e h (Circle.exp (Real.pi / 2))).1 = ⟨v.1.1, e⟩ := by
  show (⟨v.1.1, ((Circle.exp (Real.pi / 2) : Circle) : ℂ).re • v.1.2 +
    ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im • e⟩ : TangentBundle I S) = ⟨v.1.1, e⟩
  have h1 : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [h1, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]

omit [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S] in
/-- The fibre circles lie in the fibres: their projection to the surface is constant. -/
theorem proj_fibreCircle (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]) (z : Circle) : proj (fibreCircle v e h z) = proj v :=
  rfl

/-- Non-example. The trivial homomorphism is not a spin structure on a surface: a spin
structure is nontrivial on the fibre circle through the base vector. -/
theorem spinStructure_ne_one (ξ : SpinStructureB I S v₀) (e : TangentSpace I v₀.1.1)
    (h : LinearIndependent ℝ ![v₀.1.2, e]) : ξ.1 ≠ 1 := by
  obtain ⟨g, hg⟩ := exists_representsLoop_fibreCircle v₀ e h
  intro h1
  have h2 := ξ.2 v₀ e h g hg
  rw [h1, MonoidHom.one_apply] at h2
  exact absurd h2 (by decide)

/-- A spin structure is onto `{1, -1}`: it restricts to the generator of the mod 2 cohomology of
the fibre. -/
theorem spinStructure_surjective (ξ : SpinStructureB I S v₀) (e : TangentSpace I v₀.1.1)
    (h : LinearIndependent ℝ ![v₀.1.2, e]) : Function.Surjective ξ.1 := by
  obtain ⟨g, hg⟩ := exists_representsLoop_fibreCircle v₀ e h
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨g, ξ.2 v₀ e h g hg⟩

/-- The value of a spin structure depends only on the free loop: two elements of the fundamental
group that represent the same free loop have the same value. -/
theorem spinStructure_eq_of_representsLoop (ξ : SpinStructureB I S v₀)
    {g g' : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    {c : C(Circle, PuncturedTangentBundle I S)} (hg : FundamentalGroup.RepresentsLoop g c)
    (hg' : FundamentalGroup.RepresentsLoop g' c) : ξ.1 g = ξ.1 g' := by
  obtain ⟨a, ha⟩ := isConj_iff.1 (hg.isConj hg')
  rw [← ha, map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

/-- A loop and the loop run backwards have the same value under a spin structure: the value is
a mod 2 class. -/
theorem spinStructure_inv (ξ : SpinStructureB I S v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) : ξ.1 g⁻¹ = ξ.1 g := by
  rw [map_inv, Int.units_inv_eq_self]

/-- The first cohomology of the surface with coefficients mod 2 acts on spin structures: the
product of a spin structure with the pull-back of a homomorphism from the fundamental group of
the surface to `{1, -1}` is a spin structure. -/
theorem exists_spinStructure_mul_comp_proj (ξ : SpinStructureB I S v₀)
    (α : FundamentalGroup S (proj v₀) →* ℤˣ) :
    ∃ ξ' : SpinStructureB I S v₀, ξ'.1 = ξ.1 * α.comp (FundamentalGroup.map proj v₀) :=
  ⟨⟨ξ.1 * α.comp (FundamentalGroup.map proj v₀), fun v e h g hg => by
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply,
      map_proj_eq_one_of_representsLoop_fibreCircle hg, map_one, mul_one]
    exact ξ.2 v e h g hg, ξ.isOrientable⟩, rfl⟩

/-- Two spin structures differ by a class that is trivial on the fibres: their product takes
the value `1` on every fibre circle. -/
theorem spinStructure_mul_of_representsLoop_fibreCircle (ξ ξ' : SpinStructureB I S v₀)
    {v : PuncturedTangentBundle I S} {e : TangentSpace I v.1.1}
    {h : LinearIndependent ℝ ![v.1.2, e]}
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (fibreCircle v e h)) : (ξ.1 * ξ'.1) g = 1 := by
  rw [MonoidHom.mul_apply, ξ.2 v e h g hg, ξ'.2 v e h g hg]
  rfl

/-- On every surface the spin structures at a base vector form a torsor under the first cohomology
group with coefficients mod 2: any two of them differ by the pull-back of exactly one homomorphism
from the fundamental group of the surface to `{1, -1}`, so there are as many of them as there are
such homomorphisms, once there is one. -/
theorem existsUnique_eq_mul_comp_proj_of_spinStructure (ξ ξ' : SpinStructureB I S v₀) :
    ∃! α : FundamentalGroup S (proj v₀) →* ℤˣ,
      ξ'.1 = ξ.1 * α.comp (FundamentalGroup.map proj v₀) := by
  obtain ⟨α, hα⟩ := SpinStructureB.exists_twist_eq ξ ξ'
  have hα' : ξ'.1 = ξ.1 * α.comp (FundamentalGroup.map proj v₀) := by
    rw [hα]
    rfl
  refine ⟨α, hα', fun β hβ => MonoidHom.ext fun γ => ?_⟩
  obtain ⟨g, rfl⟩ := surjective_fundamentalGroup_map_proj
    (Module.lt_rank_of_lt_finrank (by rw [Fact.out (p := Module.finrank ℝ E = 2)]; norm_num)) v₀ γ
  have h1 := DFunLike.congr_fun (hβ.symm.trans hα') g
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply] at h1
  exact mul_left_cancel h1

/-- The base vector is immaterial: along a path of nonzero tangent vectors from `v₀` to `v₁`,
the spin structures based at `v₀` are carried to spin structures based at `v₁`, with the same
values on corresponding elements. -/
theorem exists_spinStructure_of_path {v₁ : PuncturedTangentBundle I S} (q : Path v₀ v₁)
    (ξ : SpinStructureB I S v₀) :
    ∃ ξ' : SpinStructureB I S v₁,
      ∀ g, ξ'.1 (FundamentalGroup.fundamentalGroupMulEquivOfPath q g) = ξ.1 g := by
  refine ⟨⟨ξ.1.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.toMonoidHom,
    fun v e h g hg => ?_, ξ.isOrientable⟩, fun g => ?_⟩
  · refine ξ.2 v e h _ ?_
    have h1 := (FundamentalGroup.representsLoop_mulEquivOfPath_iff q
      (g := (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm g)
      (γ := fibreCircle v e h)).1
    exact h1 (by rw [MulEquiv.apply_symm_apply]; exact hg)
  · show ξ.1 ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q g)) = ξ.1 g
    rw [MulEquiv.symm_apply_apply]

/-- **Curves bounding a disc, on every surface.**  Let `ψ` be a smooth map of the plane into the
surface with invertible differentials, for instance a coordinate square, and let `γ` be the
image of the circle of radius `3/2`, the closed curve `z ↦ ψ (3/2 · z)`.  Every spin structure
has the value `-1` on the tangent lift of `γ`: shrinking the circle to its centre while keeping
the velocity vectors deforms the tangent lift into a fibre circle.  In terms of the quadratic
form of the spin structure, a curve bounding a disc has the value `0`. -/
theorem spinStructure_tangentLift_coordinateCircle (ξ : SpinStructureB I S v₀)
    {ψ : EuclideanSpace ℝ (Fin 2) → S} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x)) (γ : C(Circle, S))
    (hγ : ∀ z : Circle, γ z = ψ !₂[3 / 2 * (z : ℂ).re, 3 / 2 * (z : ℂ).im])
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hsm hreg)) : ξ.1 g = -1 := by
  have hγ' : γ = Skein.chartCircle ψ hψ.continuous := ContinuousMap.ext hγ
  subst hγ'
  exact ξ.apply_of_representsLoop_tangentLift_chartCircle hψ hbij hg

end General

section GlobalChart

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ ℂ H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] [HasGlobalChart H S]

variable (I S) in
/-- Example. On a connected surface with a global chart in the complex plane, the mod 2 winding
number of the direction `w / ‖w‖` of the nonzero tangent vectors `(x, w)` is a spin structure:
along a fibre circle the direction turns an odd number of times. -/
def chartSpin [ConnectedSpace S] (v₀ : PuncturedTangentBundle I S) : SpinStructureB I S v₀ :=
  ⟨FundamentalGroup.windingSign (direction I S) v₀, fun _ _ _ _ hg =>
    windingSign_direction_of_representsLoop_fibreCircle hg, isOrientable_of_hasGlobalChart I S⟩

/-- Value. The spin structure of a global chart sends an element that represents a free loop
`c` of nonzero tangent vectors to `(-1)^n`, where `n` is the number of turns of the direction of
the vectors along `c`. -/
theorem chartSpin_of_representsLoop [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    {c : C(Circle, PuncturedTangentBundle I S)} (hg : FundamentalGroup.RepresentsLoop g c) :
    (chartSpin I S v₀).1 g = (-1 : ℤˣ) ^ Circle.degree ((direction I S).comp c) :=
  FundamentalGroup.windingSign_of_representsLoop _ hg

/-- Value. A constant vector field along a loop of the surface has value `1` under the spin
structure of a global chart: it is the framing given by the chart. -/
theorem chartSpin_constSection [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀} (γ : C(Circle, S)) {w : ℂ}
    (hw : w ≠ 0)
    (hg : FundamentalGroup.RepresentsLoop g ((constSection I S w hw).comp γ)) :
    (chartSpin I S v₀).1 g = 1 := by
  rw [chartSpin_of_representsLoop hg]
  have h1 : (direction I S).comp ((constSection I S w hw).comp γ) =
      ContinuousMap.const Circle (direction I S (constSection I S w hw (γ 1))) := by
    ext z
    rfl
  rw [h1, Circle.degree_const]
  rfl

/-- Value. The spin structure of a global chart takes the value `-1` on the tangent lift of
every simple closed curve of the surface, whichever way the curve is run through: the velocity
of a simple closed curve of the plane turns an odd number of times.  It is the spin structure
that a planar surface inherits from the plane. -/
theorem chartSpin_tangentLift_of_injective [ConnectedSpace S]
    {v₀ : PuncturedTangentBundle I S} (γ : C(Circle, S)) (hinj : Function.Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg)) :
    (chartSpin I S v₀).1 g = -1 :=
  windingSign_direction_of_representsLoop_tangentLift hinj hg

/-- On a surface with a global chart in the complex plane the spin structures form a torsor
under the first cohomology group with coefficients mod 2: any two of them differ by the
pull-back of exactly one homomorphism from the fundamental group of the surface to `{1, -1}`. -/
theorem existsUnique_spinStructure_eq_mul_comp_proj [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (ξ ξ' : SpinStructureB I S v₀) :
    ∃! α : FundamentalGroup S (proj v₀) →* ℤˣ,
      ξ'.1 = ξ.1 * α.comp (FundamentalGroup.map proj v₀) := by
  obtain ⟨α, hα⟩ := SpinStructureB.exists_eq_mul_comp_proj ξ ξ'
  refine ⟨α, hα, fun β hβ => MonoidHom.ext fun γ => ?_⟩
  obtain ⟨g, rfl⟩ := map_proj_surjective v₀ γ
  have h1 := congrArg (fun f : FundamentalGroup (PuncturedTangentBundle I S) v₀ →* ℤˣ => f g)
    (hβ.symm.trans hα)
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply] at h1
  exact mul_left_cancel h1

end GlobalChart

section Plane

variable (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ)

/-- Example. The plane has a spin structure. -/
theorem nonempty_spinStructure_plane : Nonempty (SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) :=
  ⟨chartSpin 𝓘(ℝ, ℂ) ℂ v₀⟩

/-- The plane has only one spin structure: the fundamental group of the bundle of nonzero
tangent vectors of the plane is generated by a fibre circle. -/
theorem spinStructure_plane_eq (ξ ξ' : SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) : ξ = ξ' :=
  SpinStructureB.ext ((eq_windingSign_direction_of_plane ξ).trans
    (eq_windingSign_direction_of_plane ξ').symm)

/-- The spin structures of the plane are counted: there is exactly one. -/
theorem card_spinStructure_plane : Nat.card (SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) = 1 := by
  have : Subsingleton (SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) := ⟨spinStructure_plane_eq v₀⟩
  have : Nonempty (SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) := nonempty_spinStructure_plane v₀
  exact Nat.card_unique

/-- Non-example. The trivial homomorphism is not a spin structure on the plane. -/
theorem one_not_spinStructure_plane : ¬ ∃ ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀, ξ.1 = 1 := by
  rintro ⟨ξ, hξ⟩
  exact spinStructure_ne_one ξ (rotatedVector v₀) (linearIndependent_rotatedVector v₀) hξ

/-- Value. The spin structure of the plane takes the value `-1` on the tangent lift of every
round circle `z ↦ c + a z`: the velocity of a round circle turns once.  This is the monodromy of
the vertical framing of a contractible simple closed curve. -/
theorem spinStructure_tangentLift_circle (ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) (c : ℂ) {a : ℂ}
    (ha : a ≠ 0) (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) v₀)
    (hg : FundamentalGroup.RepresentsLoop g
      (tangentLift (I := 𝓘(ℝ, ℂ)) (fun z : Circle => c + a * (z : ℂ))
        (contMDiff_circleAffine c a) (mfderiv_circleAffine_ne_zero c ha))) :
    ξ.1 g = -1 := by
  rw [eq_windingSign_direction_of_plane ξ, FundamentalGroup.windingSign_of_representsLoop _ hg,
    degree_direction_comp_tangentLift_circleAffine c ha]
  rfl

/-- Value. The spin structure of the plane takes the value `-1` on the tangent lift of every
simple closed curve: the velocity of a simple closed curve of the plane turns an odd number of
times.  A simple closed curve of the plane bounds a disc, and the value `-1` says that its
vertical framing does not extend over the disc. -/
theorem spinStructure_plane_tangentLift_of_injective (ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀)
    (γ : C(Circle, ℂ)) (hinj : Function.Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) v₀)
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg)) : ξ.1 g = -1 := by
  rw [eq_windingSign_direction_of_plane ξ]
  exact windingSign_direction_of_representsLoop_tangentLift hinj hg

/-- Value. On a loop of nonzero tangent vectors of the plane, the spin structure is `(-1)^n`
for the number `n` of turns of the vectors. -/
theorem spinStructure_plane_of_representsLoop (ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀)
    {g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) v₀}
    {c : C(Circle, PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ)}
    (hg : FundamentalGroup.RepresentsLoop g c) :
    ξ.1 g = (-1 : ℤˣ) ^ Circle.degree ((direction 𝓘(ℝ, ℂ) ℂ).comp c) := by
  rw [eq_windingSign_direction_of_plane ξ, FundamentalGroup.windingSign_of_representsLoop _ hg]

end Plane

section PuncturedPlane

attribute [local instance] connectedSpace_units_complex

variable (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ)

/-- Example. The punctured plane has two different spin structures: the one of the chart, for
which the constant vector fields are the reference framing, and its product with the mod 2
winding number around the puncture. -/
theorem exists_spinStructure_units_ne : ∃ ξ ξ' : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ v₀, ξ ≠ ξ' := by
  obtain ⟨ξ', hξ'⟩ := exists_spinStructure_mul_comp_proj (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀)
    (FundamentalGroup.windingSign unitsDirection (proj v₀))
  refine ⟨chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀, ξ', fun h => ?_⟩
  obtain ⟨c, hc⟩ := exists_windingSign_unitsDirection_eq_neg_one (proj v₀)
  obtain ⟨g, rfl⟩ := map_proj_surjective v₀ c
  have h1 := congrArg (fun ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ v₀ => ξ.1 g) h
  simp only [hξ', MonoidHom.mul_apply, MonoidHom.comp_apply, hc] at h1
  rcases Int.units_eq_one_or ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).1 g) with h2 | h2 <;>
    rw [h2] at h1 <;> exact absurd h1 (by decide)

/-- Value. The punctured plane has exactly two spin structures, as many as there are classes
in its first cohomology group with coefficients mod 2. -/
theorem card_spinStructure_units : Nat.card (SpinStructureB 𝓘(ℝ, ℂ) ℂˣ v₀) = 2 := by
  obtain ⟨ξ', hξ'⟩ := exists_spinStructure_mul_comp_proj (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀)
    (FundamentalGroup.windingSign unitsDirection (proj v₀))
  obtain ⟨ξ₁, ξ₂, h12⟩ := exists_spinStructure_units_ne v₀
  have key : ∀ ξ : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ v₀, ξ = chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀ ∨ ξ = ξ' := by
    intro ξ
    obtain ⟨α, hα⟩ := SpinStructureB.exists_eq_mul_comp_proj (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀) ξ
    rcases eq_one_or_eq_windingSign_unitsDirection α with h | h
    · refine Or.inl (SpinStructureB.ext ?_)
      rw [hα, h]
      exact MonoidHom.ext fun g => mul_one _
    · exact Or.inr (SpinStructureB.ext (by rw [hα, h, hξ']))
  have hne : chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀ ≠ ξ' := by
    intro h
    rcases key ξ₁ with h1 | h1 <;> rcases key ξ₂ with h2 | h2
    · exact h12 (h1.trans h2.symm)
    · exact h12 (h1.trans (h.trans h2.symm))
    · exact h12 (h1.trans (h.symm.trans h2.symm))
    · exact h12 (h1.trans h2.symm)
  refine Nat.card_eq_two_iff.2 ⟨chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀, ξ', hne, ?_⟩
  ext ξ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact key ξ

/-- The foot points of the tangent lift of the circle `z ↦ u z` wind once around the puncture:
the elements that represent the lift project to elements of mod 2 winding number `-1`. -/
theorem windingSign_map_proj_of_representsLoop_tangentLift (u : ℂˣ)
    {g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) v₀}
    (hg : FundamentalGroup.RepresentsLoop g
      (tangentLift (I := 𝓘(ℝ, ℂ)) (fun z : Circle => u * Circle.toUnits z)
        (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u))) :
    FundamentalGroup.windingSign unitsDirection (proj v₀) (FundamentalGroup.map proj v₀ g) =
      -1 := by
  have h1 : FundamentalGroup.RepresentsLoop (FundamentalGroup.map proj v₀ g)
      (unitsCircleThrough u) := hg.map proj
  rw [FundamentalGroup.windingSign_of_representsLoop unitsDirection h1,
    Circle.degree_eq_one_of_eq_mul_const (unitsDirection u) (unitsDirection_unitsCircleThrough u)]
  rfl

/-- Value. On the punctured plane the two spin structures are told apart by the circles around
the puncture.  On the tangent lift of the circle `z ↦ u z`, the spin structure of the chart
takes the value `-1`: it is the restriction of the spin structure of the plane, where the circle
bounds a disc.  The other spin structure takes the value `1`. -/
theorem exists_spinStructure_units_tangentLift (u : ℂˣ) :
    ∃ ξ ξ' : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ v₀,
      ∀ g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) v₀,
        FundamentalGroup.RepresentsLoop g
          (tangentLift (I := 𝓘(ℝ, ℂ)) (fun z : Circle => u * Circle.toUnits z)
            (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u)) →
        ξ.1 g = -1 ∧ ξ'.1 g = 1 := by
  obtain ⟨ξ', hξ'⟩ := exists_spinStructure_mul_comp_proj (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀)
    (FundamentalGroup.windingSign unitsDirection (proj v₀))
  refine ⟨chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀, ξ', fun g hg => ?_⟩
  have h1 : (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).1 g = -1 := by
    rw [chartSpin_of_representsLoop hg]
    exact congrArg (fun n : ℤ => (-1 : ℤˣ) ^ n)
      (degree_direction_comp_tangentLift_unitsCircleThrough u)
  refine ⟨h1, ?_⟩
  rw [hξ', MonoidHom.mul_apply, MonoidHom.comp_apply, h1,
    windingSign_map_proj_of_representsLoop_tangentLift v₀ u hg]
  rfl

/-- Value. The two spin structures of the punctured plane on the simple closed curves.  The
spin structure of the chart takes the value `-1` on the tangent lift of every simple closed
curve `γ`.  The other one takes the value `-(-1)^n`, where `n` is the winding number of `γ`
around the puncture, the degree of the map `z ↦ γ z / ‖γ z‖` of the circle: `-1` on the curves
that do not wind around the puncture, `1` on those that wind once around it. -/
theorem exists_spinStructure_units_tangentLift_of_injective :
    ∃ ξ ξ' : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ v₀, ∀ γ : C(Circle, ℂˣ), Function.Injective γ →
      ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => γ (Circle.exp t))
        (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
        (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) v₀),
        FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg) →
        ξ.1 g = -1 ∧ ξ'.1 g = -(-1 : ℤˣ) ^ Circle.degree (unitsDirection.comp γ) := by
  obtain ⟨ξ', hξ'⟩ := exists_spinStructure_mul_comp_proj (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀)
    (FundamentalGroup.windingSign unitsDirection (proj v₀))
  refine ⟨chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀, ξ', fun γ hinj hγ hreg g hg => ?_⟩
  have h1 : (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).1 g = -1 :=
    chartSpin_tangentLift_of_injective γ hinj hγ hreg hg
  refine ⟨h1, ?_⟩
  have h2 : FundamentalGroup.RepresentsLoop (FundamentalGroup.map proj v₀ g) γ := hg.map proj
  rw [hξ', MonoidHom.mul_apply, MonoidHom.comp_apply, h1,
    FundamentalGroup.windingSign_of_representsLoop unitsDirection h2, neg_mul, one_mul]

/-- The two spin structures of the punctured plane take opposite values on the tangent lift of
every circle around the puncture. -/
theorem spinStructure_units_tangentLift_of_ne (u : ℂˣ) {ξ ξ' : SpinStructureB 𝓘(ℝ, ℂ) ℂˣ v₀}
    (h : ξ ≠ ξ') {g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) v₀}
    (hg : FundamentalGroup.RepresentsLoop g
      (tangentLift (I := 𝓘(ℝ, ℂ)) (fun z : Circle => u * Circle.toUnits z)
        (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u))) :
    ξ'.1 g = -ξ.1 g := by
  obtain ⟨α, hα⟩ := SpinStructureB.exists_eq_mul_comp_proj ξ ξ'
  rcases eq_one_or_eq_windingSign_unitsDirection α with h1 | h1
  · exact absurd (SpinStructureB.ext (by rw [hα, h1]; exact MonoidHom.ext fun g => mul_one _)).symm h
  · rw [hα, h1, MonoidHom.mul_apply, MonoidHom.comp_apply,
      windingSign_map_proj_of_representsLoop_tangentLift v₀ u hg, mul_neg, mul_one]

end PuncturedPlane

section Torus

open Manifold.FlatTorus

attribute [local instance] finrank_euclideanSpace_two_fact

variable (v₀ : PuncturedTangentBundle (𝓡 2) (FlatTorus 2))

/-- The flat torus is connected. -/
theorem connectedSpace_flatTorus : ConnectedSpace (FlatTorus 2) :=
  inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))

attribute [local instance] connectedSpace_flatTorus

/-- Example. A spin structure of the flat torus `ℝ²/ℤ²`, a closed surface, for each pair of signs
`ε₁`, `ε₂`: the class of a loop of nonzero tangent vectors along which the two coordinates of the
foot point wind `a` and `b` times around the circle and the direction of the vector winds `c`
times is sent to `ε₁^a ε₂^b (-1)^c`. -/
def torusSpin (ε₁ ε₂ : ℤˣ) : SpinStructureB (𝓡 2) (FlatTorus 2) v₀ :=
  ⟨spinHom ε₁ ε₂ v₀, fun _ _ _ _ hg => spinHom_of_representsLoop_fibreCircle ε₁ ε₂ hg,
    ⟨FlatTorus.orientation 2⟩⟩

/-- Value. The spin structure `torusSpin ε₁ ε₂` of the flat torus has the value `ε₁` on the
tangent lift of every first coordinate circle `z ↦ (z q₁, q₂)` and the value `ε₂` on the tangent
lift of every second coordinate circle `z ↦ (q₁, z q₂)`. -/
theorem torusSpin_tangentLift_circle (ε₁ ε₂ : ℤˣ) (q q' : FlatTorus 2)
    {g₁ g₂ : FundamentalGroup (PuncturedTangentBundle (𝓡 2) (FlatTorus 2)) v₀}
    (h₁ : FundamentalGroup.RepresentsLoop g₁
      (tangentLift (circleFst q) (contMDiff_circleFst q) (mfderiv_circleFst_ne_zero q)))
    (h₂ : FundamentalGroup.RepresentsLoop g₂
      (tangentLift (circleSnd q') (contMDiff_circleSnd q') (mfderiv_circleSnd_ne_zero q'))) :
    (torusSpin v₀ ε₁ ε₂).1 g₁ = ε₁ ∧ (torusSpin v₀ ε₁ ε₂).1 g₂ = ε₂ := by
  rw [tangentLift_circleFst] at h₁
  rw [tangentLift_circleSnd] at h₂
  exact ⟨spinHom_of_representsLoop_loopFst ε₁ ε₂ h₁, spinHom_of_representsLoop_loopSnd ε₁ ε₂ h₂⟩

/-- A spin structure of the flat torus is determined by its values on the tangent lifts of a
first and of a second coordinate circle: it is `torusSpin ε₁ ε₂` for these two values `ε₁`,
`ε₂`. -/
theorem spinStructure_torus_eq (ξ : SpinStructureB (𝓡 2) (FlatTorus 2) v₀) (q q' : FlatTorus 2)
    {g₁ g₂ : FundamentalGroup (PuncturedTangentBundle (𝓡 2) (FlatTorus 2)) v₀}
    (h₁ : FundamentalGroup.RepresentsLoop g₁
      (tangentLift (circleFst q) (contMDiff_circleFst q) (mfderiv_circleFst_ne_zero q)))
    (h₂ : FundamentalGroup.RepresentsLoop g₂
      (tangentLift (circleSnd q') (contMDiff_circleSnd q') (mfderiv_circleSnd_ne_zero q'))) :
    ξ = torusSpin v₀ (ξ.1 g₁) (ξ.1 g₂) := by
  rw [tangentLift_circleFst] at h₁
  rw [tangentLift_circleSnd] at h₂
  exact SpinStructureB.ext (eq_spinHom ξ.1 (fun g hg => ξ.2 _ _ _ g hg) h₁ h₂)

/-- On the flat torus, a closed surface, the spin structures form a torsor under the first
cohomology group with coefficients mod 2: any two of them differ by the pull-back of exactly one
homomorphism from the fundamental group of the torus to `{1, -1}`. -/
theorem existsUnique_spinStructure_torus_eq_mul_comp_proj
    (ξ ξ' : SpinStructureB (𝓡 2) (FlatTorus 2) v₀) :
    ∃! α : FundamentalGroup (FlatTorus 2) (PuncturedTangentBundle.proj v₀) →* ℤˣ,
      ξ'.1 = ξ.1 * α.comp (FundamentalGroup.map PuncturedTangentBundle.proj v₀) := by
  obtain ⟨α, hα⟩ := FlatTorus.exists_eq_mul_comp_proj ξ.1 ξ'.1 (fun g hg => ξ.2 _ _ _ g hg)
    (fun g hg => ξ'.2 _ _ _ g hg)
  refine ⟨α, hα, fun β hβ => MonoidHom.ext fun γ => ?_⟩
  obtain ⟨g, rfl⟩ := FlatTorus.map_proj_surjective v₀ γ
  have h1 := congrArg
    (fun f : FundamentalGroup (PuncturedTangentBundle (𝓡 2) (FlatTorus 2)) v₀ →* ℤˣ => f g)
    (hβ.symm.trans hα)
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply] at h1
  exact mul_left_cancel h1

/-- The flat torus, a closed surface of genus one, has exactly four spin structures, as many as
there are classes in its first cohomology mod 2. -/
theorem card_spinStructure_torus : Nat.card (SpinStructureB (𝓡 2) (FlatTorus 2) v₀) = 4 := by
  obtain ⟨g₁, h₁⟩ := FundamentalGroup.exists_representsLoop_of_eq (loopFst v₀) (loopFst_one v₀)
  obtain ⟨g₂, h₂⟩ := FundamentalGroup.exists_representsLoop_of_eq (loopSnd v₀) (loopSnd_one v₀)
  have e : ℤˣ × ℤˣ ≃ SpinStructureB (𝓡 2) (FlatTorus 2) v₀ :=
    { toFun := fun p => torusSpin v₀ p.1 p.2
      invFun := fun ξ => (ξ.1 g₁, ξ.1 g₂)
      left_inv := fun p => Prod.ext (spinHom_of_representsLoop_loopFst p.1 p.2 h₁)
        (spinHom_of_representsLoop_loopSnd p.1 p.2 h₂)
      right_inv := fun ξ =>
        (SpinStructureB.ext (eq_spinHom ξ.1 (fun g hg => ξ.2 _ _ _ g hg) h₁ h₂)).symm }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units_int]

end Torus

section Regime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] {v₀ : PuncturedTangentBundle I S}

/-- The plane `ℝ × ℝ` has dimension two. -/
theorem finrank_real_prod_fact : Fact (Module.finrank ℝ (ℝ × ℝ) = 2) :=
  ⟨by rw [Module.finrank_prod, Module.finrank_self]⟩

attribute [local instance] finrank_real_prod_fact

/-- Non-example. The open Möbius strip has no spin structure, as it is not orientable, although at
every base vector some homomorphism to `{1, -1}` takes the value `-1` on all the fibre circles:
the condition on the fibres alone does not exclude it.  `MoebiusStrip` is the quotient of the
plane by the glide reflection `(x, y) ↦ (x + 1, -y)`: there is a quotient map `π` of the plane
onto it whose fibres are the orbits, and read in the preferred chart at `π q₀`, the map `π` is
near `q₀` a power of the glide reflection.  It has no orientation, since an orientation of its
tangent planes would come back reversed after one turn around the core. -/
theorem exists_isQuotientMap_moebiusStrip_and_isEmpty_spinStructure :
    ∃ π : ℝ × ℝ → MoebiusStrip, Topology.IsQuotientMap π ∧
      (∀ q q', π q = π q' ↔ ∃ n : ℤ, q' = (q.1 + n, (-1 : ℝ) ^ n * q.2)) ∧
      (∀ q₀, ∃ n : ℤ, ∀ᶠ q in 𝓝 q₀,
        chartAt (ℝ × ℝ) (π q₀) (π q) = (q.1 - n, (-1 : ℝ) ^ n * q.2)) ∧
      ¬ Manifold.IsOrientableB 𝓘(ℝ, ℝ × ℝ) MoebiusStrip ∧
      ∀ v₀ : PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip,
        IsEmpty (SpinStructureB 𝓘(ℝ, ℝ × ℝ) MoebiusStrip v₀) ∧
          ∃ ξ : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip) v₀ →* ℤˣ,
            ∀ (v : PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip)
              (e : TangentSpace 𝓘(ℝ, ℝ × ℝ) v.1.1) (h : LinearIndependent ℝ ![v.1.2, e])
              (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip) v₀),
              FundamentalGroup.RepresentsLoop g (fibreCircle v e h) → ξ g = -1 := by
  have hno : ¬ Manifold.IsOrientableB 𝓘(ℝ, ℝ × ℝ) MoebiusStrip := fun ⟨o⟩ =>
    MoebiusStrip.not_exists_coherent_orientation ⟨o.toFun, o.locally_const⟩
  refine ⟨MoebiusStrip.proj, MoebiusStrip.isQuotientMap_proj,
    fun q q' => MoebiusStrip.proj_eq_proj_iff, fun q₀ => ?_, hno,
    fun v₀ => ⟨⟨fun ξ => hno ξ.isOrientable⟩, _, fun v e h g hg =>
      MoebiusStrip.spinPullback_frame_fibreCircle v₀ v e h g hg⟩⟩
  obtain ⟨n, hn⟩ := MoebiusStrip.eventuallyEq_chart_proj
    (chart_mem_atlas (ℝ × ℝ) (MoebiusStrip.proj q₀)) (mem_chart_source (ℝ × ℝ) _)
  exact ⟨n, hn⟩

/-- The disjoint union of two planes is not connected. -/
theorem not_connectedSpace_sum_plane : ¬ ConnectedSpace (ℂ ⊕ ℂ) := by
  intro h
  have h1 : Set.range (Sum.inl : ℂ → ℂ ⊕ ℂ) = Set.univ :=
    IsClopen.eq_univ isClopen_range_inl ⟨Sum.inl 0, 0, rfl⟩
  have h2 : (Sum.inr 0 : ℂ ⊕ ℂ) ∈ Set.range (Sum.inl : ℂ → ℂ ⊕ ℂ) := by
    rw [h1]
    exact Set.mem_univ _
  obtain ⟨z, hz⟩ := h2
  exact Sum.inl_ne_inr hz

/-- The fundamental group at a base vector sees one component only: on the disjoint union of two
planes, no element of the fundamental group based at a tangent vector of the first plane
represents a fibre circle over a point of the second plane.  So connectedness is a hypothesis of
the definition: a homomorphism at one base vector would say nothing on the second plane. -/
theorem not_representsLoop_fibreCircle_sum_plane
    {v₀ v : PuncturedTangentBundle 𝓘(ℝ, ℂ) (ℂ ⊕ ℂ)} (h₀ : proj v₀ ∈ Set.range Sum.inl)
    (hv : proj v ∈ Set.range Sum.inr) (e : TangentSpace 𝓘(ℝ, ℂ) v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e])
    (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) (ℂ ⊕ ℂ)) v₀) :
    ¬ FundamentalGroup.RepresentsLoop g (fibreCircle v e h) := by
  rintro ⟨q, -⟩
  -- the foot points of the connecting path stay in the first plane
  have hcl : IsClopen ((fun t => proj (q t)) ⁻¹' Set.range (Sum.inl : ℂ → ℂ ⊕ ℂ)) :=
    isClopen_range_inl.preimage (proj.continuous.comp q.continuous)
  have huniv := hcl.eq_univ ⟨0, by simpa using h₀⟩
  have h1 : proj (q 1) ∈ Set.range (Sum.inl : ℂ → ℂ ⊕ ℂ) := by
    have : (1 : unitInterval) ∈ (fun t => proj (q t)) ⁻¹' Set.range (Sum.inl : ℂ → ℂ ⊕ ℂ) := by
      rw [huniv]
      exact Set.mem_univ _
    exact this
  rw [q.target, proj_fibreCircle] at h1
  obtain ⟨z, hz⟩ := h1
  obtain ⟨z', hz'⟩ := hv
  exact Sum.inl_ne_inr (hz.trans hz'.symm)

omit [Fact (Module.finrank ℝ E = 2)] in
/-- The model vector space of a surface has dimension greater than one. -/
theorem one_lt_finrank [hE : Fact (Module.finrank ℝ E = 2)] : 1 < Module.finrank ℝ E := by
  rw [hE.out]
  exact Nat.one_lt_two

/-- A nonzero vector of the model plane is the first vector of a linearly independent pair. -/
theorem exists_linearIndependent_pair {w : E} (hw : w ≠ 0) :
    ∃ e : E, LinearIndependent ℝ ![w, e] :=
  exists_linearIndependent_pair_of_one_lt_finrank one_lt_finrank hw

/-- Non-example. A class pulled back from the surface is never a spin structure: the pull-back
of a homomorphism `α` from the fundamental group of the surface to `{1, -1}` takes the value `1`
on the fibre circles, which the projection contracts to points. -/
theorem spinStructure_ne_comp_proj [ConnectedSpace S] (ξ : SpinStructureB I S v₀)
    (α : FundamentalGroup S (proj v₀) →* ℤˣ) :
    ξ.1 ≠ α.comp (FundamentalGroup.map proj v₀) := by
  obtain ⟨e, h⟩ := exists_linearIndependent_pair (E := E) (w := v₀.1.2) v₀.2
  obtain ⟨g, hg⟩ := exists_representsLoop_fibreCircle v₀ e h
  intro h1
  have h2 := ξ.2 v₀ e h g hg
  rw [h1, MonoidHom.comp_apply, map_proj_eq_one_of_representsLoop_fibreCircle hg, map_one] at h2
  exact absurd h2 (by decide)

/-- On a connected surface every nonzero tangent vector is joined to the base vector by a path
of nonzero tangent vectors: lift a path of the surface, then move in the fibre. -/
theorem joined_of_connectedSpace [ConnectedSpace S] (v₀ v : PuncturedTangentBundle I S) :
    Joined v₀ v := by
  have hE : 1 < Module.rank ℝ E := by
    simpa using Module.lt_rank_of_lt_finrank (one_lt_finrank (E := E))
  have : PathConnectedSpace S := ChartedSpace.pathConnectedSpace_of_modelWithCorners I S
  let γ : Path (proj v₀) (proj v) := PathConnectedSpace.somePath _ _
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_lift (γ : C(unitInterval, S)) v₀ γ.source.symm
  obtain ⟨η, -⟩ := exists_path_forall_proj_eq hE (ℓ 1) v ((hℓ 1).trans γ.target)
  exact ⟨(⟨ℓ, hℓ0, rfl⟩ : Path v₀ (ℓ 1)).trans η⟩

/-- **Not vacuous on any fibre.**  A homomorphism from the fundamental group of the bundle of
nonzero tangent vectors of a connected surface at `v₀` to `{1, -1}` is the class of a spin
structure exactly when the surface is orientable and the circle in the fibre through every nonzero tangent vector, wherever
its foot point, is represented by an element at `v₀` on which the homomorphism takes the value
`-1`. -/
theorem exists_spinStructure_eq_iff [FiniteDimensional ℝ E] [ConnectedSpace S]
    (ξ : FundamentalGroup (PuncturedTangentBundle I S) v₀ →* ℤˣ) :
    (∃ ξ' : SpinStructureB I S v₀, ξ'.1 = ξ) ↔
      Manifold.IsOrientableB I S ∧
        ∀ (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
          (h : LinearIndependent ℝ ![v.1.2, e]),
          ∃ g : FundamentalGroup (PuncturedTangentBundle I S) v₀,
            FundamentalGroup.RepresentsLoop g (fibreCircle v e h) ∧ ξ g = -1 := by
  constructor
  · rintro ⟨ξ', rfl⟩
    refine ⟨ξ'.isOrientable, fun v e h => ?_⟩
    obtain ⟨q⟩ := joined_of_connectedSpace v₀ v
    have hg : FundamentalGroup.RepresentsLoop
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath
          (q.cast rfl (fibreCircle_one v e h))).symm (FundamentalGroup.circleClass _))
        (fibreCircle v e h) :=
      ⟨q.cast rfl (fibreCircle_one v e h), by rw [MulEquiv.apply_symm_apply]; rfl⟩
    exact ⟨_, hg, ξ'.2 v e h _ hg⟩
  · rintro ⟨ho, hξ⟩
    refine ⟨⟨ξ, fun v e h g hg => ?_, ho⟩, rfl⟩
    obtain ⟨g', hg', hval⟩ := hξ v e h
    obtain ⟨a, ha⟩ := isConj_iff.1 (hg'.isConj hg)
    rw [← ha, map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul, hval]

/-- Link with spin structures as double coverings.  A double covering of the bundle of nonzero
tangent vectors that is connected over every punctured tangent plane, a spin structure in the
sense of `Manifold.IsSpinStructure`, gives a spin structure in the sense of this file on a
connected orientable surface: the homomorphism that is `1` on the loops whose monodromy
fixes the two sheets over the base vector and `-1` on those that exchange them. -/
theorem exists_spinStructure_of_isSpinStructure [FiniteDimensional ℝ E] [ConnectedSpace S]
    (ho : Manifold.IsOrientableB I S) {P : Type*}
    [TopologicalSpace P] {p : P → PuncturedTangentBundle I S}
    (hp : Manifold.IsSpinStructure {v | v.2 ≠ 0} p) :
    ∃ ξ : SpinStructureB I S v₀, ∀ (g : FundamentalGroup (PuncturedTangentBundle I S) v₀)
      (y : p ⁻¹' {v₀}), ξ.1 g = 1 ↔ hp.isDoubleCovering.1.monodromy g y = y := by
  obtain ⟨ξ, hξ, -⟩ := exists_spinStructureB_of_isSpinStructure ho hp v₀
  exact ⟨ξ, fun g y => (hξ g y).symm⟩

/-- Link with spin structures as double coverings, the other way.  Every spin structure in the
sense of this file is the monodromy class of a double covering of the bundle of nonzero tangent
vectors that is a spin structure in the sense of `Manifold.IsSpinStructure`: it is `1` exactly on
the loops whose monodromy fixes the sheets over the base vector. -/
theorem exists_isSpinStructure_monodromy_eq.{u₁, u₂, u₃} {E : Type u₁} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)] {H : Type u₂} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type u₃} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (ξ : SpinStructureB I S v₀) :
    ∃ (P : Type (max u₁ u₃)) (_ : TopologicalSpace P) (p : P → PuncturedTangentBundle I S)
      (h : Manifold.IsSpinStructure {v | v.2 ≠ 0} p),
      ∀ g y, h.isDoubleCovering.1.monodromy g y = y ↔ ξ.1 g = 1 :=
  ξ.exists_isSpinStructure

/-- Spin structures in the sense of this file are the isomorphism classes of the double coverings
that are spin structures: two such coverings are isomorphic over the bundle of nonzero tangent
vectors exactly when their monodromy classes are equal. -/
theorem exists_homeomorph_iff_monodromy_eq [ConnectedSpace S] {P P' : Type*} [TopologicalSpace P]
    [TopologicalSpace P'] {p : P → PuncturedTangentBundle I S}
    {p' : P' → PuncturedTangentBundle I S} (h : Manifold.IsSpinStructure {v | v.2 ≠ 0} p)
    (h' : Manifold.IsSpinStructure {v | v.2 ≠ 0} p') {ξ ξ' : SpinStructureB I S v₀}
    (hξ : ∀ g y, h.isDoubleCovering.1.monodromy g y = y ↔ ξ.1 g = 1)
    (hξ' : ∀ g y, h'.isDoubleCovering.1.monodromy g y = y ↔ ξ'.1 g = 1) :
    (∃ φ : P ≃ₜ P', ∀ a, p' (φ a) = p a) ↔ ξ = ξ' :=
  exists_homeomorph_iff_of_isSpinStructure h h' hξ hξ'

end Regime

section FrameBundle

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] {o : Manifold.Orientation I S}

/-- The vectors of a frame are the values of a basis of the tangent space. -/
theorem exists_basis_vec (p : OrientedFrameBundle o) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p.1.1),
      ∀ i, OrientedFrameBundle.vec p i = b i ∧
        p.1.2 i = (⟨p.1.1, OrientedFrameBundle.vec p i⟩ : TangentBundle I S) := by
  obtain ⟨b, -, hv⟩ := p.2
  refine ⟨b, fun i => ?_⟩
  have h1 : OrientedFrameBundle.vec p i = b i := by
    have h2 := hv i
    change (p.1.2 i).2 = b i
    rw [h2]
  exact ⟨h1, by rw [h1]; exact hv i⟩

/-- Two different vectors of a frame are linearly independent. -/
theorem linearIndependent_vec (p : OrientedFrameBundle o) {i j : Fin (finrank ℝ E)}
    (h : i ≠ j) :
    LinearIndependent ℝ ![OrientedFrameBundle.vec p i, OrientedFrameBundle.vec p j] := by
  obtain ⟨b, hb⟩ := exists_basis_vec p
  rw [(hb i).1, (hb j).1]
  have h1 : Function.Injective ![i, j] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  have h2 := b.linearIndependent.comp ![i, j] h1
  have h3 : (⇑b ∘ ![i, j]) = ![b i, b j] := by
    funext x
    fin_cases x <;> rfl
  rw [h3] at h2
  exact h2

/-- Turning the plane of the `i`-th and `j`-th vectors of a frame moves its `i`-th vector along a
fibre circle, from the `i`-th towards the `j`-th vector. -/
theorem frameVector_comp_rotationLoop_left (p : OrientedFrameBundle o)
    (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    (frameVector o i).comp (OrientedFrameBundle.rotationLoop p i j h) =
      fibreCircle (frameVector o i p) (OrientedFrameBundle.vec p j)
        (linearIndependent_vec p h) := by
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  show (⟨p.1.1, OrientedFrameBundle.rotatedVec p i j z i⟩ : TangentBundle I S) =
    ⟨p.1.1, (z : ℂ).re • OrientedFrameBundle.vec p i + (z : ℂ).im • OrientedFrameBundle.vec p j⟩
  unfold OrientedFrameBundle.rotatedVec
  rw [if_pos rfl]

/-- A vector of a frame and the opposite of another one are linearly independent. -/
theorem linearIndependent_vec_neg (p : OrientedFrameBundle o) {i j : Fin (finrank ℝ E)}
    (h : i ≠ j) :
    LinearIndependent ℝ ![OrientedFrameBundle.vec p j, -OrientedFrameBundle.vec p i] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h1 := LinearIndependent.pair_iff.1 (linearIndependent_vec p h.symm) a (-b)
    (by rw [neg_smul, ← smul_neg]; exact hab)
  exact ⟨h1.1, neg_eq_zero.1 h1.2⟩

/-- Turning the plane of the `i`-th and `j`-th vectors of a frame moves its `j`-th vector along a
fibre circle, from the `j`-th vector towards the opposite of the `i`-th. -/
theorem frameVector_comp_rotationLoop_right (p : OrientedFrameBundle o)
    (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    (frameVector o j).comp (OrientedFrameBundle.rotationLoop p i j h) =
      fibreCircle (frameVector o j p) (-OrientedFrameBundle.vec p i)
        (linearIndependent_vec_neg p h) := by
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  show (⟨p.1.1, OrientedFrameBundle.rotatedVec p i j z j⟩ : TangentBundle I S) =
    ⟨p.1.1, (z : ℂ).re • OrientedFrameBundle.vec p j +
      (z : ℂ).im • -OrientedFrameBundle.vec p i⟩
  unfold OrientedFrameBundle.rotatedVec
  rw [if_neg h.symm, if_pos rfl, neg_smul, smul_neg, add_comm]

/-- Link with the spin structures of oriented manifolds of any dimension.  On a connected
oriented surface (dimension two), a spin structure in the sense of this file, a class on the
bundle of nonzero tangent vectors, gives a spin structure in the sense of
`Manifold.SpinStructureB`, a class on the oriented frame bundle, by composition with the map
sending a frame to one of its vectors: the loops turning a frame once around are sent to fibre
circles. -/
theorem exists_manifold_spinStructure_comp_frameVector [hdim : Fact (finrank ℝ E = 2)]
    [ConnectedSpace S] (i₀ : Fin (finrank ℝ E)) (p₀ : OrientedFrameBundle o)
    (ξ : SpinStructureB I S (frameVector o i₀ p₀)) :
    ∃ η : Manifold.SpinStructureB o p₀,
      η.1 = ξ.1.comp (FundamentalGroup.map (frameVector o i₀) p₀) := by
  refine ⟨⟨ξ.1.comp (FundamentalGroup.map (frameVector o i₀) p₀), fun p i j h g hg => ?_⟩, rfl⟩
  have h1 := hg.map (frameVector o i₀)
  have hk : i₀ = i ∨ i₀ = j := by
    have hd : finrank ℝ E = 2 := hdim.out
    have hi := i.isLt
    have hj := j.isLt
    have hk := i₀.isLt
    have hij : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    rcases Nat.lt_or_ge (i₀ : ℕ) 1 with h0 | h0
    · rcases Nat.lt_or_ge (i : ℕ) 1 with h2 | h2
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext (by omega))
    · rcases Nat.lt_or_ge (i : ℕ) 1 with h2 | h2
      · exact Or.inr (Fin.ext (by omega))
      · exact Or.inl (Fin.ext (by omega))
  rcases hk with rfl | rfl
  · rw [frameVector_comp_rotationLoop_left] at h1
    exact ξ.2 _ _ _ _ h1
  · rw [frameVector_comp_rotationLoop_right] at h1
    exact ξ.2 _ _ _ _ h1

/-- The definition gives the notion of the oriented case back.  On a connected oriented surface
composition with the map sending a frame to one of its vectors is a bijection from the spin
structures of this file to the spin structures on the oriented frame bundle: each of the latter
is the composition of exactly one of the former. -/
theorem existsUnique_spinStructure_comp_frameVector [Fact (finrank ℝ E = 2)] [ConnectedSpace S]
    (i₀ : Fin (finrank ℝ E)) (p₀ : OrientedFrameBundle o) (η : Manifold.SpinStructureB o p₀) :
    ∃! ξ : SpinStructureB I S (frameVector o i₀ p₀),
      ξ.1.comp (FundamentalGroup.map (frameVector o i₀) p₀) = η.1 :=
  SpinStructureB.existsUnique_comp_frameVector i₀ p₀ η

/-- On a connected oriented surface there are as many spin structures in the sense of this file
as spin structures on the oriented frame bundle. -/
theorem card_spinStructure_eq_card_manifold_spinStructure [Fact (finrank ℝ E = 2)]
    [ConnectedSpace S] (i₀ : Fin (finrank ℝ E)) (p₀ : OrientedFrameBundle o) :
    Nat.card (SpinStructureB I S (frameVector o i₀ p₀)) =
      Nat.card (Manifold.SpinStructureB o p₀) := by
  choose F hF using fun ξ => exists_manifold_spinStructure_comp_frameVector (o := o) i₀ p₀ ξ
  refine Nat.card_eq_of_bijective F ⟨fun ξ ξ' h => ?_, fun η => ?_⟩
  · exact (existsUnique_spinStructure_comp_frameVector i₀ p₀ (F ξ)).unique (hF ξ).symm
      (by rw [← hF ξ', h])
  · obtain ⟨ξ, hξ, -⟩ := existsUnique_spinStructure_comp_frameVector i₀ p₀ η
    exact ⟨ξ, Subtype.ext ((hF ξ).trans hξ)⟩

end FrameBundle

end SpinStructureSanity

end Surface

end
