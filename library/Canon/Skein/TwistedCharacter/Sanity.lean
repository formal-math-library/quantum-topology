/-
Tests for twisted characters of surfaces.
-/
import Canon.Skein.TwistedCharacter
import Canon.Skein.ClassicalShadow
import Canon.Surface.SpinStructure.Sanity
import Canon.Lemmas.Surface.SpinStructureChart
import Canon.Lemmas.CharacterVariety.SL2
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Skein.ChartCircle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Convex
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.Centre.CharacterIso
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.Torus
import Canon.Lemmas.Surface.SpinTorsorGeneral

/-!
# Twisted characters: tests

Tests for `Skein.TwistedCharacter`, `Skein.TwistedCharacter.trace` and
`Skein.TwistedCharacter.IsClassicalShadow`.  A twisted character is the class of a character `χ`
and a spin structure `ξ`; multiplying both by a class `α` of `H¹(S; ℤ/2)` does not change it.
The trace is `-(ξ g * χ (p g))`; it depends only on the free loop, is `2` on the fibre circles,
on the tangent lifts of the curves bounding a coordinate disc of any surface and of the simple
closed curves of the plane, and `-2` on the constant loops.  The examples are the plane, with
one twisted character, and the punctured plane, where the two spin structures identify twisted
characters with characters in two different ways and the trace on the tangent lift of a circle
around the puncture takes every complex value.  In a global chart, a spin structure identifies
the twisted characters with the characters, and for the spin structure of the chart the trace of
a twisted character on a simple closed curve is the trace of its character.

The first example of a classical shadow is the augmentation of the skein algebra at the sixth
root of unity `A = 1/2 + (√3/2) i`, where every link class acts as the identity on `ℂ`, `A ^ 2`
has order `3` and `T_3 (1) = -2`: its classical shadows are the twisted characters with trace
`2` on every simple closed curve.  On the plane this is the twisted character of the plane; on
the punctured plane, of the two twisted characters of the trivial character, it is the one of
the spin structure of the chart and not the other one.  Through the spin structure of a global
chart the relation is the one of `Skein.IsClassicalShadow` for characters.  The second example
is at `A = -1`, where `N = 1` and every framed knot acts by `-2`, with the same classical
shadows.  Both examples have `A ^ N = -1`: they test the relation, which does not depend on
this sign, and not the hypothesis `A ^ N = 1` of the theorem of Bonahon and Wong for twisted
characters.

On every surface a spin structure identifies the twisted characters with the characters, and the
twisted characters of the trivial character are as many as the spin structures: four on the flat
torus.  The open Möbius strip, which is not orientable, has no twisted character.

The third example has `A ^ N = 1`: at `A = 1` every twisted character of a closed oriented
surface is the classical shadow of an irreducible representation on `ℂ`, and the torus has such
pairs.

The tests on curves bounding a coordinate disc hold for every representation and every
parameter, `A ^ N = 1` included: there the relation reads `(-1) ^ N · 2 = -2`, so it holds when
the order `N` of `A ^ 2` is odd, and a twisted classical shadow on a nonzero space forces `N`
odd; there is none on the plane at even order or when `A ^ 2` is not a root of unity.
-/

noncomputable section

namespace Skein

namespace TwistedCharacterSanity

open scoped Manifold ContDiff

open Manifold Manifold.PuncturedTangentBundle Surface Surface.SpinStructureSanity

attribute [local instance] Complex.finrank_real_complex_fact connectedSpace_units_complex

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}

/-- The product `α · χ` of a character `χ` of a group with a homomorphism `α` to `{1, -1}`: the
character `γ ↦ α γ * χ γ` of the representation `γ ↦ α γ • ρ γ`, for `χ` the character of `ρ`. -/
def signTwist {G : Type*} [Group G] (α : G →* ℤˣ) (χ : CharacterVariety.characterSet G) :
    CharacterVariety.characterSet G :=
  ⟨fun γ => (((α γ : ℤˣ) : ℤ) : ℂ) * χ.1 γ, CharacterVariety.signTwist_mem_characterSet α χ.2⟩

/-- The twist of a spin structure by a class `α` multiplies its values by `α` of the projected
loop. -/
theorem twist_apply (α : FundamentalGroup S (proj v₀) →* ℤˣ) (ξ : SpinStructureB I S v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) :
    (ξ.twist α).1 g = ξ.1 g * α (FundamentalGroup.map proj v₀ g) :=
  rfl

/-- The twist by the trivial class is the identity. -/
theorem twist_one (ξ : SpinStructureB I S v₀) : ξ.twist 1 = ξ :=
  SpinStructureB.ext (MonoidHom.ext fun g => by rw [twist_apply, MonoidHom.one_apply, mul_one])

/-- The twists compose: the classes of `H¹(S; ℤ/2)` act on the spin structures. -/
theorem twist_twist (α β : FundamentalGroup S (proj v₀) →* ℤˣ) (ξ : SpinStructureB I S v₀) :
    (ξ.twist α).twist β = ξ.twist (α * β) :=
  SpinStructureB.ext (MonoidHom.ext fun g => by
    rw [twist_apply, twist_apply, twist_apply, MonoidHom.mul_apply, mul_assoc])

/-- Two pairs give the same twisted character exactly when a class `α` of `H¹(S; ℤ/2)` carries
the first to the second. -/
theorem mk_eq_mk_iff (χ χ' : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)))
    (ξ ξ' : SpinStructureB I S v₀) :
    TwistedCharacter.mk χ ξ = TwistedCharacter.mk χ' ξ' ↔
      ∃ α : FundamentalGroup S (proj v₀) →* ℤˣ, ξ' = ξ.twist α ∧ χ' = signTwist α χ := by
  constructor
  · intro h
    obtain ⟨α, h1, h2⟩ := Quotient.exact h
    exact ⟨α, h1, Subtype.ext (funext h2)⟩
  · rintro ⟨α, rfl, rfl⟩
    exact Quotient.sound ⟨α, rfl, fun γ => rfl⟩

/-- Multiplying the character and the spin structure by the same class of `H¹(S; ℤ/2)` does not
change the twisted character. -/
theorem mk_signTwist_twist (α : FundamentalGroup S (proj v₀) →* ℤˣ)
    (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)))
    (ξ : SpinStructureB I S v₀) :
    TwistedCharacter.mk (signTwist α χ) (ξ.twist α) = TwistedCharacter.mk χ ξ :=
  ((mk_eq_mk_iff χ (signTwist α χ) ξ (ξ.twist α)).2 ⟨α, rfl, rfl⟩).symm

/-- Every twisted character is the class of a character and a spin structure. -/
theorem exists_eq_mk (r : TwistedCharacter I S v₀) :
    ∃ χ ξ, r = TwistedCharacter.mk χ ξ := by
  induction r using Quotient.inductionOn with
  | _ p => exact ⟨p.1, p.2, rfl⟩

/-- Value. The trace of the class of `(χ, ξ)` on `g` is `-(ξ g * χ (p g))`. -/
theorem trace_mk (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)))
    (ξ : SpinStructureB I S v₀) (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) :
    (TwistedCharacter.mk χ ξ).trace g =
      -((((ξ.1 g : ℤˣ) : ℤ) : ℂ) * χ.1 (FundamentalGroup.map proj v₀ g)) :=
  rfl

/-- A character takes the value `2` at the trivial element. -/
theorem character_apply_one {G : Type*} [Group G] (χ : CharacterVariety.characterSet G) :
    χ.1 1 = 2 := by
  obtain ⟨ρ, hρ⟩ := χ.2
  rw [← hρ]
  show Matrix.trace (ρ 1).1 = 2
  rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
  simp

/-- Value. On the fibre circles every twisted character has trace `2`: the spin structure
contributes `-1`, the character `2`, and the sign of the trace turns `-2` into `2`. -/
theorem trace_of_representsLoop_fibreCircle (r : TwistedCharacter I S v₀)
    {v : PuncturedTangentBundle I S} {e : TangentSpace I v.1.1}
    {h : LinearIndependent ℝ ![v.1.2, e]}
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (fibreCircle v e h)) : r.trace g = 2 := by
  obtain ⟨χ, ξ, rfl⟩ := exists_eq_mk r
  rw [trace_mk, map_proj_eq_one_of_representsLoop_fibreCircle hg, character_apply_one,
    ξ.2 v e h g hg]
  norm_num

/-- Value. On the trivial element, the class of the constant loops, every twisted character has
trace `-2`. -/
theorem trace_one (r : TwistedCharacter I S v₀) : r.trace 1 = -2 := by
  obtain ⟨χ, ξ, rfl⟩ := exists_eq_mk r
  rw [trace_mk, map_one, map_one, character_apply_one]
  norm_num

/-- The value of a character is unchanged under conjugation. -/
theorem character_apply_conj {G : Type*} [Group G] (χ : CharacterVariety.characterSet G)
    (a g : G) : χ.1 (a * g * a⁻¹) = χ.1 g := by
  obtain ⟨ρ, hρ⟩ := χ.2
  rw [← hρ]
  show Matrix.trace (ρ (a * g * a⁻¹)).1 = Matrix.trace (ρ g).1
  have h : (ρ (a * g * a⁻¹)).1 = (ρ a).1 * (ρ g).1 * (ρ a⁻¹).1 := by
    rw [map_mul, map_mul]
    rfl
  have h2 : (ρ a⁻¹).1 * (ρ a).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- The trace of a twisted character is a class function. -/
theorem trace_conj (r : TwistedCharacter I S v₀)
    (a g : FundamentalGroup (PuncturedTangentBundle I S) v₀) :
    r.trace (a * g * a⁻¹) = r.trace g := by
  obtain ⟨χ, ξ, rfl⟩ := exists_eq_mk r
  have h1 : ξ.1 (a * g * a⁻¹) = ξ.1 g := by
    rw [map_mul, map_mul, map_inv, mul_comm (ξ.1 a), mul_assoc, mul_inv_cancel, mul_one]
  have h2 : FundamentalGroup.map proj v₀ (a * g * a⁻¹) =
      FundamentalGroup.map proj v₀ a * FundamentalGroup.map proj v₀ g *
        (FundamentalGroup.map proj v₀ a)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
  rw [trace_mk, trace_mk, h1, h2, character_apply_conj]

/-- The trace of a twisted character on a free loop of nonzero tangent vectors does not depend
on the element of the fundamental group chosen to represent the loop. -/
theorem trace_eq_of_representsLoop (r : TwistedCharacter I S v₀)
    {g g' : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    {c : C(Circle, PuncturedTangentBundle I S)} (hg : FundamentalGroup.RepresentsLoop g c)
    (hg' : FundamentalGroup.RepresentsLoop g' c) : r.trace g = r.trace g' := by
  obtain ⟨a, ha⟩ := isConj_iff.1 (hg.isConj hg')
  rw [← ha, trace_conj]

/-- The value of a character at an element and at its inverse agree. -/
theorem character_apply_inv {G : Type*} [Group G] (χ : CharacterVariety.characterSet G)
    (g : G) : χ.1 g⁻¹ = χ.1 g := by
  obtain ⟨ρ, hρ⟩ := χ.2
  rw [← hρ]
  show Matrix.trace (ρ g⁻¹).1 = Matrix.trace (ρ g).1
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [add_comm]

/-- The trace of a twisted character on a loop and on the loop run backwards agree: no
orientation of the curve is needed. -/
theorem trace_inv (r : TwistedCharacter I S v₀)
    (g : FundamentalGroup (PuncturedTangentBundle I S) v₀) : r.trace g⁻¹ = r.trace g := by
  obtain ⟨χ, ξ, rfl⟩ := exists_eq_mk r
  rw [trace_mk, trace_mk, map_inv, map_inv, character_apply_inv, Int.units_inv_eq_self]

/-- The base vector is immaterial: along a path of nonzero tangent vectors from `v₀` to `v₁`,
every twisted character based at `v₀` is carried to a twisted character based at `v₁`, with the
same traces on corresponding elements of the fundamental groups. -/
theorem exists_twistedCharacter_of_path {v₁ : PuncturedTangentBundle I S} (q : Path v₀ v₁)
    (r : TwistedCharacter I S v₀) :
    ∃ r' : TwistedCharacter I S v₁,
      ∀ g, r'.trace (FundamentalGroup.fundamentalGroupMulEquivOfPath q g) = r.trace g := by
  obtain ⟨χ, ξ, rfl⟩ := exists_eq_mk r
  obtain ⟨ξ', hξ'⟩ := exists_spinStructure_of_path q ξ
  obtain ⟨ρ, hρ⟩ := χ.2
  refine ⟨TwistedCharacter.mk (CharacterVariety.characterMapB (ρ.comp
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (q.map proj.continuous)).symm.toMonoidHom))
    ξ', fun g => ?_⟩
  rw [trace_mk, trace_mk, hξ', FundamentalGroup.map_fundamentalGroupMulEquivOfPath, ← hρ]
  show -(_ * Matrix.trace (ρ ((FundamentalGroup.fundamentalGroupMulEquivOfPath
    (q.map proj.continuous)).symm (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (q.map proj.continuous) (FundamentalGroup.map proj v₀ g)))).1) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- Value. **Curves bounding a disc, on every surface.**  Let `ψ` be a smooth map of the plane
into the surface with invertible differentials, for instance a coordinate square, and let `γ`
be the image of the circle of radius `3/2`, the closed curve `z ↦ ψ (3/2 · z)`.  Every twisted
character has trace `2` on the tangent lift of `γ`: the curve is contractible, so the character
contributes `2`, the spin structure contributes `-1` as on a fibre circle, and the sign of the
trace turns `-2` into `2`.  This is the source's normalisation: the trace function of the skein
algebra at `A = 1` sends the trivial knot to `-2`. -/
theorem trace_tangentLift_coordinateCircle (r : TwistedCharacter I S v₀)
    {ψ : EuclideanSpace ℝ (Fin 2) → S} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x)) (γ : C(Circle, S))
    (hγ : ∀ z : Circle, γ z = ψ !₂[3 / 2 * (z : ℂ).re, 3 / 2 * (z : ℂ).im])
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hsm hreg)) : r.trace g = 2 := by
  have hγ' : γ = chartCircle ψ hψ.continuous := ContinuousMap.ext hγ
  subst hγ'
  obtain ⟨χ, ξ, rfl⟩ := exists_eq_mk r
  rw [trace_mk, map_proj_eq_one_of_representsLoop_tangentLift_chartCircle hψ hbij hg,
    character_apply_one, ξ.apply_of_representsLoop_tangentLift_chartCircle hψ hbij hg]
  norm_num

end General

section GlobalChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S] [HasGlobalChart H S] {v₀ : PuncturedTangentBundle I S}

/-- A spin structure identifies characters with twisted characters: on a surface with a global
chart, for a fixed spin structure `ξ`, different characters give different twisted
characters. -/
theorem mk_left_injective (ξ : SpinStructureB I S v₀) :
    Function.Injective fun χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)) =>
      TwistedCharacter.mk χ ξ := by
  intro χ χ' h
  obtain ⟨α, h1, h2⟩ := (mk_eq_mk_iff χ χ' ξ ξ).1 h
  have h3 : α = 1 := by
    ext γ
    obtain ⟨g, rfl⟩ := map_proj_surjective v₀ γ
    have h4 := congrArg (fun ξ' : SpinStructureB I S v₀ => ξ'.1 g) h1
    simp only [twist_apply] at h4
    have h5 : α (FundamentalGroup.map proj v₀ g) = 1 := by
      have h6 : ξ.1 g * 1 = ξ.1 g * α (FundamentalGroup.map proj v₀ g) := by
        rw [mul_one]
        exact h4
      exact (mul_left_cancel h6).symm
    rw [h5]
    rfl
  rw [h2, h3]
  apply Subtype.ext
  funext γ
  show χ.1 γ = ((((1 : FundamentalGroup S (proj v₀) →* ℤˣ) γ : ℤˣ) : ℤ) : ℂ) * χ.1 γ
  simp

end GlobalChart

section GlobalChartPlane

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ ℂ H} {S : Type*}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S] [HasGlobalChart H S]
  {v₀ : PuncturedTangentBundle I S}

/-- The choice of a spin structure identifies the twisted characters with the characters: on a
surface with a global chart in the complex plane, for a fixed spin structure `ξ`, every twisted
character is the class of `(χ, ξ)` for exactly one character `χ`. -/
theorem mk_left_bijective (ξ : SpinStructureB I S v₀) :
    Function.Bijective fun χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)) =>
      TwistedCharacter.mk χ ξ := by
  refine ⟨mk_left_injective ξ, fun r => ?_⟩
  obtain ⟨χ, ξ', rfl⟩ := exists_eq_mk r
  obtain ⟨α, hα⟩ := SpinStructureB.exists_eq_mul_comp_proj ξ' ξ
  have h1 : ξ = ξ'.twist α := SpinStructureB.ext hα
  refine ⟨signTwist α χ, ?_⟩
  show TwistedCharacter.mk (signTwist α χ) ξ = TwistedCharacter.mk χ ξ'
  rw [h1]
  exact mk_signTwist_twist α χ ξ'

/-- Value. Through the spin structure of a global chart, the trace of a twisted character on a
simple closed curve is the trace of its character: the class of a character `χ` and of the spin
structure of the chart has trace `χ γ` on the tangent lift of every simple closed curve `γ`. -/
theorem trace_mk_chartSpin_tangentLift_of_injective
    (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀))) (γ : C(Circle, S))
    (hinj : Function.Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg)) :
    (TwistedCharacter.mk χ (chartSpin I S v₀)).trace g =
      χ.1 (FundamentalGroup.map proj v₀ g) := by
  rw [trace_mk, chartSpin_tangentLift_of_injective γ hinj hγ hreg hg]
  simp

end GlobalChartPlane

section Plane

variable (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ)

/-- The fundamental group of the plane is trivial. -/
theorem fundamentalGroup_plane_eq_one (x : ℂ) (g : FundamentalGroup ℂ x) : g = 1 := by
  induction g using Quotient.inductionOn with
  | _ γ => exact Quotient.sound (SimplyConnectedSpace.paths_homotopic γ (Path.refl x))

/-- Example. The plane has a twisted character. -/
theorem nonempty_twistedCharacter_plane : Nonempty (TwistedCharacter 𝓘(ℝ, ℂ) ℂ v₀) :=
  ⟨TwistedCharacter.mk (CharacterVariety.characterMapB 1) (chartSpin 𝓘(ℝ, ℂ) ℂ v₀)⟩

/-- The plane has only one twisted character: it has one character and one spin structure. -/
theorem twistedCharacter_plane_eq (r r' : TwistedCharacter 𝓘(ℝ, ℂ) ℂ v₀) : r = r' := by
  obtain ⟨χ, ξ, rfl⟩ := exists_eq_mk r
  obtain ⟨χ', ξ', rfl⟩ := exists_eq_mk r'
  have h1 : χ = χ' := by
    apply Subtype.ext
    funext γ
    rw [fundamentalGroup_plane_eq_one _ γ, character_apply_one, character_apply_one]
  rw [h1, spinStructure_plane_eq v₀ ξ ξ']

/-- Value. On a loop `c` of nonzero tangent vectors of the plane, the trace of the twisted
character of the plane is `-2 (-1)^n`, where `n` is the number of turns of the vectors
along `c`. -/
theorem trace_plane_of_representsLoop (r : TwistedCharacter 𝓘(ℝ, ℂ) ℂ v₀)
    {g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) v₀}
    {c : C(Circle, PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ)}
    (hg : FundamentalGroup.RepresentsLoop g c) :
    r.trace g =
      -(((((-1 : ℤˣ) ^ Circle.degree ((direction 𝓘(ℝ, ℂ) ℂ).comp c) : ℤˣ) : ℤ) : ℂ) * 2) := by
  obtain ⟨χ, ξ, rfl⟩ := exists_eq_mk r
  rw [trace_mk, fundamentalGroup_plane_eq_one _ (FundamentalGroup.map proj v₀ g),
    character_apply_one, spinStructure_plane_of_representsLoop v₀ ξ hg]

/-- Value. The twisted character of the plane has trace `2` on the tangent lift of every round
circle `z ↦ c + a z`: a contractible simple closed curve has trace `2`. -/
theorem trace_plane_tangentLift_circle (r : TwistedCharacter 𝓘(ℝ, ℂ) ℂ v₀) (c : ℂ) {a : ℂ}
    (ha : a ≠ 0) (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) v₀)
    (hg : FundamentalGroup.RepresentsLoop g
      (tangentLift (I := 𝓘(ℝ, ℂ)) (fun z : Circle => c + a * (z : ℂ))
        (contMDiff_circleAffine c a) (mfderiv_circleAffine_ne_zero c ha))) :
    r.trace g = 2 := by
  rw [trace_plane_of_representsLoop v₀ r hg, degree_direction_comp_tangentLift_circleAffine c ha]
  norm_num

/-- Value. The twisted character of the plane has trace `2` on the tangent lift of every simple
closed curve: a contractible simple closed curve has trace `2`. -/
theorem trace_plane_tangentLift_of_injective (r : TwistedCharacter 𝓘(ℝ, ℂ) ℂ v₀)
    (γ : C(Circle, ℂ)) (hinj : Function.Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) v₀)
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg)) : r.trace g = 2 := by
  obtain ⟨χ, ξ, rfl⟩ := exists_eq_mk r
  rw [trace_mk, fundamentalGroup_plane_eq_one _ (FundamentalGroup.map proj v₀ g),
    character_apply_one, spinStructure_plane_tangentLift_of_injective v₀ ξ γ hinj hγ hreg g hg]
  norm_num

/-- Value. The twisted character of the plane has trace `2` on the fibre circle through the
base vector `(x, w)` in the direction `i w`. -/
theorem trace_plane_fibreCircle (r : TwistedCharacter 𝓘(ℝ, ℂ) ℂ v₀)
    (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) v₀)
    (hg : FundamentalGroup.RepresentsLoop g
      (fibreCircle v₀ (rotatedVector v₀) (linearIndependent_rotatedVector v₀))) :
    r.trace g = 2 :=
  trace_of_representsLoop_fibreCircle r hg

end Plane

section PuncturedPlane

/-- Example. On the punctured plane, the trivial character with the spin structure of the chart
and its product with the mod 2 winding number `α` around the puncture, with the spin structure
twisted by `α`, are the same twisted character. -/
theorem mk_signTwist_twist_units :
    TwistedCharacter.mk
        (signTwist (FundamentalGroup.windingSign unitsDirection (proj unitsBase))
          (CharacterVariety.characterMapB 1))
        ((chartSpin 𝓘(ℝ, ℂ) ℂˣ unitsBase).twist
          (FundamentalGroup.windingSign unitsDirection (proj unitsBase))) =
      TwistedCharacter.mk (CharacterVariety.characterMapB 1) (chartSpin 𝓘(ℝ, ℂ) ℂˣ unitsBase) :=
  mk_signTwist_twist _ _ _

/-- On the punctured plane, the two spin structures identify the twisted characters with the
characters in two different ways: the trivial character gives two different twisted characters.
Their traces differ by a sign on the loops that wind once around the puncture. -/
theorem mk_twist_units_ne :
    TwistedCharacter.mk (CharacterVariety.characterMapB 1)
        ((chartSpin 𝓘(ℝ, ℂ) ℂˣ unitsBase).twist
          (FundamentalGroup.windingSign unitsDirection (proj unitsBase))) ≠
      TwistedCharacter.mk (CharacterVariety.characterMapB 1) (chartSpin 𝓘(ℝ, ℂ) ℂˣ unitsBase) := by
  intro h
  obtain ⟨g, hg⟩ := exists_windingSign_unitsDirection_map_proj
  have h1 := congrArg (fun r : TwistedCharacter 𝓘(ℝ, ℂ) ℂˣ unitsBase => r.trace g) h
  simp only [trace_mk, twist_apply, hg] at h1
  rcases Int.units_eq_one_or ((chartSpin 𝓘(ℝ, ℂ) ℂˣ unitsBase).1 g) with h2 | h2
  · rw [h2] at h1
    have h3 : (CharacterVariety.characterMapB (1 : FundamentalGroup ℂˣ (proj unitsBase) →*
        Matrix.SpecialLinearGroup (Fin 2) ℂ)).1 (FundamentalGroup.map proj unitsBase g) = 2 := by
      show Matrix.trace (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 2
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
      simp
    rw [h3] at h1
    norm_num at h1
  · rw [h2] at h1
    have h3 : (CharacterVariety.characterMapB (1 : FundamentalGroup ℂˣ (proj unitsBase) →*
        Matrix.SpecialLinearGroup (Fin 2) ℂ)).1 (FundamentalGroup.map proj unitsBase g) = 2 := by
      show Matrix.trace (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 2
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
      simp
    rw [h3] at h1
    norm_num at h1

/-- The winding number around the puncture, as a homomorphism from the fundamental group of the
punctured plane to the integers. -/
def unitsWinding (x₀ : ℂˣ) : FundamentalGroup ℂˣ x₀ →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (unitsDirection x₀)).toMonoidHom.comp
    (FundamentalGroup.map unitsDirection x₀)

/-- Example. The representation of the fundamental group of the punctured plane that sends a
loop winding `n` times around the puncture to the diagonal matrix with entries `t ^ n` and
`t ^ (-n)`. -/
def unitsRep (t : ℂ) (ht : t ≠ 0) (x₀ : ℂˣ) :
    FundamentalGroup ℂˣ x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  (zpowersHom _ (CharacterVariety.sl2Diag t t⁻¹ (mul_inv_cancel₀ ht))).comp (unitsWinding x₀)

/-- The loops of nonzero tangent vectors with foot point `z` and vector `1` at the point `z` of
the circle are the constant vector field `1` along the unit circle. -/
theorem eq_constSection_comp_unitsCircle {c : C(Circle, PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ)}
    (hc : ∀ z : Circle, ((c z).1.1 : ℂ) = z ∧ (c z).1.2 = (1 : ℂ)) :
    c = (constSection 𝓘(ℝ, ℂ) ℂˣ (1 : ℂ) one_ne_zero).comp unitsCircle := by
  ext1 z
  apply Subtype.ext
  have h1 : (c z).1.1 = unitsCircle z := Units.ext (hc z).1
  exact congrArg₂ (fun (a : ℂˣ) (b : ℂ) => (⟨a, b⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂˣ)) h1 (hc z).2

variable (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ)

/-- Value. On the punctured plane, take the character of `unitsRep t` and the spin structure of
the chart.  On the unit circle with a constant vector field, a loop of nonzero tangent vectors
whose foot point winds once around the puncture while the vector does not turn, the twisted
character has trace `-(t + t⁻¹)`. -/
theorem trace_units_constSection (t : ℂ) (ht : t ≠ 0)
    (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) v₀)
    (hg : FundamentalGroup.RepresentsLoop g
      ((constSection 𝓘(ℝ, ℂ) ℂˣ (1 : ℂ) one_ne_zero).comp unitsCircle)) :
    (TwistedCharacter.mk (CharacterVariety.characterMapB (unitsRep t ht (proj v₀)))
      (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀)).trace g = -(t + t⁻¹) := by
  have h1 : (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).1 g = 1 :=
    chartSpin_constSection unitsCircle one_ne_zero hg
  have h2 : FundamentalGroup.RepresentsLoop (FundamentalGroup.map proj v₀ g)
      unitsCircle := hg.map proj
  have h3 : unitsWinding (proj v₀) (FundamentalGroup.map proj v₀ g) =
      Multiplicative.ofAdd 1 := by
    have h4 := (Circle.representsLoop_iff _ _).1 (h2.map unitsDirection)
    have h5 : unitsDirection.comp unitsCircle = ContinuousMap.id Circle := by
      ext z
      exact congrArg _ (unitsDirection_unitsCircle z)
    rw [h5, Circle.degree_id] at h4
    exact h4
  have h6 : (CharacterVariety.characterMapB (unitsRep t ht (proj v₀))).1
      (FundamentalGroup.map proj v₀ g) = t + t⁻¹ := by
    show Matrix.trace (unitsRep t ht (proj v₀)
      (FundamentalGroup.map proj v₀ g)).1 = t + t⁻¹
    have h7 : unitsRep t ht (proj v₀) (FundamentalGroup.map proj v₀ g) =
        CharacterVariety.sl2Diag t t⁻¹ (mul_inv_cancel₀ ht) := by
      show zpowersHom _ (CharacterVariety.sl2Diag t t⁻¹ (mul_inv_cancel₀ ht))
        (unitsWinding (proj v₀) (FundamentalGroup.map proj v₀ g)) = _
      rw [h3]
      simp
    rw [h7, CharacterVariety.trace_sl2Diag]
  rw [trace_mk, h1, h6]
  simp

/-- Value. With the other spin structure of the punctured plane, the twist of the spin structure
of the chart by the mod 2 winding number around the puncture, the same character has the
opposite trace `t + t⁻¹` on the unit circle with a constant vector field. -/
theorem trace_units_constSection_twist (t : ℂ) (ht : t ≠ 0)
    (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) v₀)
    (hg : FundamentalGroup.RepresentsLoop g
      ((constSection 𝓘(ℝ, ℂ) ℂˣ (1 : ℂ) one_ne_zero).comp unitsCircle)) :
    (TwistedCharacter.mk (CharacterVariety.characterMapB (unitsRep t ht (proj v₀)))
      ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist
        (FundamentalGroup.windingSign unitsDirection (proj v₀)))).trace g =
      t + t⁻¹ := by
  have h0 := trace_units_constSection v₀ t ht g hg
  have h1 : (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).1 g = 1 :=
    chartSpin_constSection unitsCircle one_ne_zero hg
  have h2 : FundamentalGroup.RepresentsLoop (FundamentalGroup.map proj v₀ g)
      unitsCircle := hg.map proj
  have h3 : FundamentalGroup.windingSign unitsDirection (proj v₀)
      (FundamentalGroup.map proj v₀ g) = -1 := by
    rw [FundamentalGroup.windingSign_of_representsLoop unitsDirection h2]
    have h5 : unitsDirection.comp unitsCircle = ContinuousMap.id Circle := by
      ext z
      exact congrArg _ (unitsDirection_unitsCircle z)
    rw [h5, Circle.degree_id]
    rfl
  rw [trace_mk] at h0 ⊢
  rw [twist_apply, h3, h1]
  rw [h1] at h0
  have h4 : (((1 : ℤˣ) : ℤ) : ℂ) = 1 := by simp
  have h5 : ((((1 : ℤˣ) * (-1 : ℤˣ) : ℤˣ) : ℤ) : ℂ) = -1 := by simp
  rw [h4, one_mul] at h0
  rw [h5]
  linear_combination (-1 : ℂ) * h0

/-- Example. The punctured plane has twisted characters with any prescribed trace on the unit
circle with a constant vector field: for every `t ≠ 0` there are two twisted characters whose
traces on the loops of nonzero tangent vectors with foot point `z` and vector `1` at the point
`z` of the circle are `-(t + t⁻¹)` and `t + t⁻¹`.  They come from the representation sending a
loop around the puncture to the diagonal matrix with entries `t`, `t⁻¹`, with the two spin
structures of the punctured plane. -/
theorem exists_twistedCharacter_units_trace (t : ℂ) (ht : t ≠ 0) :
    ∃ r r' : TwistedCharacter 𝓘(ℝ, ℂ) ℂˣ v₀,
      ∀ c : C(Circle, PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ),
        (∀ z : Circle, ((c z).1.1 : ℂ) = z ∧ (c z).1.2 = (1 : ℂ)) →
        ∀ g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) v₀,
          FundamentalGroup.RepresentsLoop g c →
            r.trace g = -(t + t⁻¹) ∧ r'.trace g = t + t⁻¹ := by
  refine ⟨TwistedCharacter.mk (CharacterVariety.characterMapB (unitsRep t ht (proj v₀)))
      (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀),
    TwistedCharacter.mk (CharacterVariety.characterMapB (unitsRep t ht (proj v₀)))
      ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist (FundamentalGroup.windingSign unitsDirection (proj v₀))),
    fun c hc g hg => ?_⟩
  rw [eq_constSection_comp_unitsCircle hc] at hg
  exact ⟨trace_units_constSection v₀ t ht g hg, trace_units_constSection_twist v₀ t ht g hg⟩

/-- The character of `unitsRep t` takes the value `t + t⁻¹` on the loops that wind once around
the puncture. -/
theorem characterMap_unitsRep_of_representsLoop (t : ℂ) (ht : t ≠ 0) (u x₀ : ℂˣ)
    {γ : FundamentalGroup ℂˣ x₀}
    (hγ : FundamentalGroup.RepresentsLoop γ (unitsCircleThrough u)) :
    (CharacterVariety.characterMapB (unitsRep t ht x₀)).1 γ = t + t⁻¹ := by
  have h3 : unitsWinding x₀ γ = Multiplicative.ofAdd 1 := by
    have h4 := (Circle.representsLoop_iff _ _).1 (hγ.map unitsDirection)
    rw [Circle.degree_eq_one_of_eq_mul_const (unitsDirection u)
      (unitsDirection_unitsCircleThrough u)] at h4
    exact h4
  show Matrix.trace (unitsRep t ht x₀ γ).1 = t + t⁻¹
  have h7 : unitsRep t ht x₀ γ = CharacterVariety.sl2Diag t t⁻¹ (mul_inv_cancel₀ ht) := by
    show zpowersHom _ (CharacterVariety.sl2Diag t t⁻¹ (mul_inv_cancel₀ ht)) (unitsWinding x₀ γ) = _
    rw [h3]
    simp
  rw [h7, CharacterVariety.trace_sl2Diag]

/-- Example. Traces on a simple closed curve that is not contractible.  For every `t ≠ 0` the
punctured plane has two twisted characters whose traces on the tangent lift of the circle
`z ↦ u z` around the puncture are `t + t⁻¹` and `-(t + t⁻¹)`: the classes of the character of
the representation sending a loop around the puncture to the diagonal matrix with entries `t`,
`t⁻¹`, with the two spin structures of the punctured plane.  For the spin structure of the
chart, which extends over the plane, the trace is the trace `t + t⁻¹` of the matrix. -/
theorem exists_twistedCharacter_units_trace_tangentLift (t : ℂ) (ht : t ≠ 0) (u : ℂˣ) :
    ∃ r r' : TwistedCharacter 𝓘(ℝ, ℂ) ℂˣ v₀,
      ∀ g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) v₀,
        FundamentalGroup.RepresentsLoop g
          (tangentLift (I := 𝓘(ℝ, ℂ)) (fun z : Circle => u * Circle.toUnits z)
            (contMDiff_unitsCircleThrough u) (mfderiv_unitsCircleThrough_ne_zero u)) →
        r.trace g = t + t⁻¹ ∧ r'.trace g = -(t + t⁻¹) := by
  refine ⟨TwistedCharacter.mk (CharacterVariety.characterMapB (unitsRep t ht (proj v₀)))
      (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀),
    TwistedCharacter.mk (CharacterVariety.characterMapB (unitsRep t ht (proj v₀)))
      ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist (FundamentalGroup.windingSign unitsDirection (proj v₀))),
    fun g hg => ?_⟩
  have h1 : (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).1 g = -1 := by
    rw [chartSpin_of_representsLoop hg]
    exact congrArg (fun n : ℤ => (-1 : ℤˣ) ^ n)
      (degree_direction_comp_tangentLift_unitsCircleThrough u)
  have h2 : FundamentalGroup.RepresentsLoop (FundamentalGroup.map proj v₀ g)
      (unitsCircleThrough u) := hg.map proj
  have h3 := characterMap_unitsRep_of_representsLoop t ht u (proj v₀) h2
  have h4 := windingSign_map_proj_of_representsLoop_tangentLift v₀ u hg
  constructor
  · rw [trace_mk, h1, h3]
    simp
  · rw [trace_mk, twist_apply, h1, h4, h3]
    simp

end PuncturedPlane

/-! ### Classical shadows -/

section ClassicalShadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [ConnectedSpace S]
  {o : Manifold.Orientation I S} {A : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {v₀ : PuncturedTangentBundle I S}

/-- When `A ^ 2` is a primitive `N`-th root of unity, the classical shadow relation is the
relation of the theorem of Bonahon and Wong with the Chebyshev polynomial `T_N`, also in the
form `ρ (T_N [γ]) = -Tr r (γ) Id` where `T_N` is evaluated at the class `[γ]` in the skein
algebra. -/
theorem isClassicalShadow_iff_of_isPrimitiveRoot [T2Space S] {N : ℕ}
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N)
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : TwistedCharacter I S v₀) :
    r.IsClassicalShadow o A ρ ↔ ∀ γ : C(Circle, S), Function.Injective γ →
      ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
        (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
        (∀ z, I.IsInteriorPoint (γ z)) →
        ∀ h : FundamentalGroup (PuncturedTangentBundle I S) v₀,
          FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg) →
            ρ (Polynomial.aeval (curveClass o ℂ A (Set.range γ)) (Polynomial.Chebyshev.C ℂ N)) =
              -(r.trace h) • (1 : Module.End ℂ V) := by
  unfold TwistedCharacter.IsClassicalShadow
  rw [← hA.eq_orderOf]
  simp only [Polynomial.aeval_algHom_apply]

/-- On the zero space every twisted character is a classical shadow: the relation does not ask
the representation to be irreducible, which is a hypothesis of the theorem. -/
theorem isClassicalShadow_of_subsingleton [T2Space S] [Subsingleton V]
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : TwistedCharacter I S v₀) : r.IsClassicalShadow o A ρ := by
  intro γ _ hγ hreg _ h _
  exact LinearMap.ext fun v => Subsingleton.elim _ _

/-- Two classical shadows of a representation on a nonzero space have the same trace on every
simple closed curve. -/
theorem IsClassicalShadow.trace_eq [T2Space S] [Nontrivial V]
    {ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V}
    {r r' : TwistedCharacter I S v₀} (h : r.IsClassicalShadow o A ρ)
    (h' : r'.IsClassicalShadow o A ρ) {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    {g g' : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg))
    (hg' : FundamentalGroup.RepresentsLoop g' (tangentLift γ hγ hreg)) :
    r.trace g = r'.trace g' := by
  have e := (h γ hinj hγ hreg hint g hg).symm.trans (h' γ hinj hγ hreg hint g' hg')
  have e' : (r'.trace g' - r.trace g) • (1 : Module.End ℂ V) = 0 := by
    rw [sub_smul, sub_eq_zero]
    simpa using e.symm
  rcases smul_eq_zero.1 e' with h0 | h0
  · exact (sub_eq_zero.1 h0).symm
  · exact absurd h0 one_ne_zero

/-- Equivalent representations have the same classical shadows: conjugating a representation by
a linear isomorphism does not change them. -/
theorem isClassicalShadow_conj_iff [T2Space S] (e : V ≃ₗ[ℂ] W)
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : TwistedCharacter I S v₀) :
    r.IsClassicalShadow o A ((e.conjAlgEquiv ℂ).toAlgHom.comp ρ) ↔ r.IsClassicalShadow o A ρ := by
  have key : ∀ (x : SkeinModule (thickenedOrientation o) ℂ A) (p : Polynomial ℂ) (c : ℂ),
      Polynomial.aeval (((e.conjAlgEquiv ℂ).toAlgHom.comp ρ) x) p = c • (1 : Module.End ℂ W) ↔
        Polynomial.aeval (ρ x) p = c • (1 : Module.End ℂ V) := by
    intro x p c
    have h1 : Polynomial.aeval (((e.conjAlgEquiv ℂ).toAlgHom.comp ρ) x) p =
        e.conjAlgEquiv ℂ (Polynomial.aeval (ρ x) p) :=
      Polynomial.aeval_algHom_apply (e.conjAlgEquiv ℂ).toAlgHom (ρ x) p
    have h2 : c • (1 : Module.End ℂ W) = e.conjAlgEquiv ℂ (c • (1 : Module.End ℂ V)) := by
      rw [map_smul, map_one]
    rw [h1, h2]
    exact (e.conjAlgEquiv ℂ).injective.eq_iff
  constructor
  · intro h γ hinj hγ hreg hint g hg
    exact (key _ _ _).1 (h γ hinj hγ hreg hint g hg)
  · intro h γ hinj hγ hreg hint g hg
    exact (key _ _ _).2 (h γ hinj hγ hreg hint g hg)

/-- The base vector is immaterial: a twisted character based at `v₀` and its transport to `v₁`
along a path of nonzero tangent vectors are classical shadows of the same representations. -/
theorem isClassicalShadow_basePoint_iff [T2Space S] {v₁ : PuncturedTangentBundle I S}
    (q : Path v₀ v₁)
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : TwistedCharacter I S v₀) (r' : TwistedCharacter I S v₁)
    (hr : ∀ g, r'.trace (FundamentalGroup.fundamentalGroupMulEquivOfPath q g) = r.trace g) :
    r.IsClassicalShadow o A ρ ↔ r'.IsClassicalShadow o A ρ := by
  constructor
  · intro h γ hinj hγ hreg hint g hg
    obtain ⟨g₀, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath q).surjective g
    rw [hr]
    exact h γ hinj hγ hreg hint g₀ ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).1 hg)
  · intro h γ hinj hγ hreg hint g hg
    rw [← hr]
    exact h γ hinj hγ hreg hint _ ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 hg)

/-- Link with the classical shadows that are characters.  If a character `χ` is a classical
shadow of `ρ` in the sense of `Skein.IsClassicalShadow`, then on a surface with a global chart
in the complex plane the twisted character of `χ` and of the spin structure of the chart is a
classical shadow of `ρ`: on simple closed curves it has the traces of `χ`. -/
theorem isClassicalShadow_mk_chartSpin {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ ℂ H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [T2Space S] [HasGlobalChart H S] [ConnectedSpace S] {o : Manifold.Orientation I S}
    {ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V}
    {v₀ : PuncturedTangentBundle I S}
    {χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀))}
    (h : IsClassicalShadow o A ρ χ) :
    (TwistedCharacter.mk χ (chartSpin I S v₀)).IsClassicalShadow o A ρ := by
  intro γ hinj hγ hreg hint g hg
  rw [trace_mk_chartSpin_tangentLift_of_injective χ γ hinj hγ hreg hg]
  exact h.2.2 γ hinj hγ hreg hint _ (hg.map proj)

/-- Link with the classical shadows that are characters, converse.  On a surface with a global
chart in the complex plane whose bundle of nonzero tangent vectors is path-connected, if the
twisted character of a character `χ` and of the spin structure of the chart is a classical
shadow of `ρ`, then `χ` is a classical shadow of `ρ` in the sense of
`Skein.IsClassicalShadow`. -/
theorem isClassicalShadow_of_mk_chartSpin {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ ℂ H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [T2Space S] [HasGlobalChart H S] [ConnectedSpace S]
    [PathConnectedSpace (PuncturedTangentBundle I S)] {o : Manifold.Orientation I S}
    {ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V}
    {v₀ : PuncturedTangentBundle I S}
    {χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀))}
    (h : (TwistedCharacter.mk χ (chartSpin I S v₀)).IsClassicalShadow o A ρ) :
    IsClassicalShadow o A ρ χ := by
  refine ⟨Complex.finrank_real_complex, ChartedSpace.pathConnectedSpace_of_modelWithCorners I S,
    fun γ hinj hγ hreg hint g hg => ?_⟩
  obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop v₀ (tangentLift γ hγ hreg)
  have h1 := h γ hinj hγ hreg hint g' hg'
  rw [trace_mk_chartSpin_tangentLift_of_injective χ γ hinj hγ hreg hg'] at h1
  obtain ⟨a, ha⟩ := isConj_iff.1 ((hg'.map proj).isConj hg)
  rw [h1, ← ha, character_apply_conj]

/-- The curve `γ` is the circle of radius `3/2` of the coordinate square `ψ` of the surface `S`:
`ψ` is a smooth map of the plane into `S` with bijective differentials, injective on the closed
square of half-side `3`, and `γ z = ψ (3/2 · z)` for `z` on the unit circle. -/
abbrev IsCoordinateCircle (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] (ψ : EuclideanSpace ℝ (Fin 2) → S) (γ : C(Circle, S)) : Prop :=
  ContMDiff (𝓡 2) I ∞ ψ ∧ (∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x)) ∧
    Set.InjOn ψ {x | ∀ k, |x k| ≤ 3} ∧
    ∀ z : Circle, γ z = ψ !₂[3 / 2 * (z : ℂ).re, 3 / 2 * (z : ℂ).im]

/-- **On curves bounding a disc the relation holds for every representation, when `N` is odd.**
If the order `N` of `A ^ 2` is odd, then on the circle of radius `3/2` of a coordinate square
`ψ`, the relation `T_N (ρ [γ]) = -Tr r (γ) Id` holds for every representation `ρ` and every
twisted character `r`: the class of the curve is `-(A² + A⁻²)`, the trace of `r` on its tangent
lift is `2`, and `T_N (-(A² + A⁻²)) = -2`. -/
theorem aeval_curveClass_coordinateCircle_of_odd [T2Space S] (hN : Odd (orderOf ((A : ℂ) ^ 2)))
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : TwistedCharacter I S v₀) {ψ : EuclideanSpace ℝ (Fin 2) → S} {γ : C(Circle, S)}
    (h : IsCoordinateCircle I ψ γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hsm hreg)) :
    Polynomial.aeval (ρ (curveClass o ℂ A (Set.range γ)))
        (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))) =
      -(r.trace g) • (1 : Module.End ℂ V) := by
  obtain ⟨hψ, hbij, hinj, hγ⟩ := h
  rw [trace_tangentLift_coordinateCircle r hψ hbij γ hγ hsm hreg hg]
  have hγ' : γ = chartCircle ψ hψ.continuous := ContinuousMap.ext hγ
  rw [hγ', aeval_curveClass_range_chartCircle o A ρ hψ hbij hinj, hN.neg_one_pow]
  norm_num

/-- **The order must be odd.**  If a representation on a nonzero space of the skein algebra of a
surface containing a coordinate square has a twisted classical shadow, then the order `N` of
`A ^ 2` is odd; in particular `A ^ 2` is a root of unity.  On the circle of a coordinate square
the relation reads `(-1) ^ N · 2 = -2`. -/
theorem IsClassicalShadow.odd_orderOf [T2Space S] [Nontrivial V]
    [PathConnectedSpace (PuncturedTangentBundle I S)]
    {ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V}
    {r : TwistedCharacter I S v₀} (h : r.IsClassicalShadow o A ρ)
    {ψ : EuclideanSpace ℝ (Fin 2) → S} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3}) (hint : ∀ x, I.IsInteriorPoint (ψ x)) :
    Odd (orderOf ((A : ℂ) ^ 2)) := by
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀
    (tangentLift (chartCircle ψ hψ.continuous) (contMDiff_chartCircle_exp hψ)
      (mfderiv_chartCircle_exp_ne_zero hψ hbij))
  have e := h (chartCircle ψ hψ.continuous) (chartCircle_injective hψ.continuous hinj)
    (contMDiff_chartCircle_exp hψ) (mfderiv_chartCircle_exp_ne_zero hψ hbij)
    (fun z => hint _) g hg
  rw [aeval_curveClass_range_chartCircle o A ρ hψ hbij hinj,
    trace_tangentLift_coordinateCircle r hψ hbij (chartCircle ψ hψ.continuous) (fun z => rfl)
      (contMDiff_chartCircle_exp hψ) (mfderiv_chartCircle_exp_ne_zero hψ hbij) hg] at e
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  rw [hodd.neg_one_pow, one_mul] at e
  have e' : ((2 : ℂ) - -2) • (1 : Module.End ℂ V) = 0 := by rw [sub_smul, e, sub_self]
  rcases smul_eq_zero.1 e' with h0 | h0
  · norm_num at h0
  · exact absurd h0 one_ne_zero

/-- **The plane at a parameter of even order.**  On the plane, when the order of `A ^ 2` is
even, no representation on a nonzero space has a twisted classical shadow.  This covers `A = i`,
where `A ^ 2 = -1` has order `2`, and every `A` with `A ^ 2` not a root of unity, where the order
is `0` by convention and `T_0 = 2`. -/
theorem not_isClassicalShadow_plane_of_even [Nontrivial V] {A : ℂˣ}
    (hA : Even (orderOf ((A : ℂ) ^ 2))) (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) (r : TwistedCharacter 𝓘(ℝ, ℂ) ℂ v₀) :
    ¬ r.IsClassicalShadow o A ρ := by
  intro h
  have : PathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) := pathConnectedSpace
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  refine Nat.not_odd_iff_even.2 hA (IsClassicalShadow.odd_orderOf h (ψ := e)
    (contMDiff_iff_contDiff.2 e.contDiff) (fun x => ?_) e.injective.injOn
    (fun x => BoundarylessManifold.isInteriorPoint))
  rw [mfderiv_eq_fderiv, e.fderiv]
  exact e.bijective

/-- A representation at a parameter `A` with `A ^ 2` not a root of unity has no twisted classical
shadow on the plane, on a nonzero space: with `N = 0` the relation would read `2 = -2` on a
curve bounding a disc. -/
theorem not_isClassicalShadow_plane_of_not_isOfFinOrder [Nontrivial V] {A : ℂˣ}
    (hA : ¬ IsOfFinOrder ((A : ℂ) ^ 2)) (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) (r : TwistedCharacter 𝓘(ℝ, ℂ) ℂ v₀) :
    ¬ r.IsClassicalShadow o A ρ :=
  not_isClassicalShadow_plane_of_even (by rw [orderOf_eq_zero hA]; exact Even.zero) o ρ v₀ r

/-- **Example with `A ^ N = 1`.**  At `A = 1`, where `N = 1`, every twisted character of a closed
oriented surface is the classical shadow of an irreducible representation of the skein algebra
on `ℂ`: for the class of `(χ, ξ)`, the isomorphism given by `ξ` with the functions on the
characters, followed by the evaluation at `χ`, sends a simple closed curve `γ` to
`ξ (γ̃) χ (γ) = -Tr r (γ)`. -/
theorem exists_irreducible_isClassicalShadow_one [T2Space S] (o : Manifold.Orientation I S)
    {g : ℕ} (hS : Surface.IsOfType S g 0 0) (r : TwistedCharacter I S v₀) :
    ∃ ρ : SkeinModule (thickenedOrientation o) ℂ 1 →ₐ[ℂ] Module.End ℂ ℂ,
      Representation.IsIrreducible
        (ρ : SkeinModule (thickenedOrientation o) ℂ 1 →* Module.End ℂ ℂ) ∧
      ((1 : ℂˣ) : ℂ) ^ orderOf (((1 : ℂˣ) : ℂ) ^ 2) = 1 ∧ r.IsClassicalShadow o 1 ρ := by
  obtain ⟨χ, ξ, rfl⟩ := exists_eq_mk r
  obtain ⟨ψ, hψ⟩ :=
    SkeinAlgebra.exists_algEquiv_characterCoordinateRing_one o hS (proj v₀) ξ
  let ev : CharacterVariety.characterCoordinateRing (FundamentalGroup S (proj v₀)) →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ
      (fun _ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)) => ℂ) χ).comp
      (Subalgebra.val _)
  refine ⟨(Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (ev.comp ψ.toAlgHom),
    Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ), by simp,
    fun γ hinj hγ hreg _ h hh => ?_⟩
  have hloop : FundamentalGroup.RepresentsLoop (FundamentalGroup.map proj v₀ h) γ := hh.map proj
  rw [show orderOf (((1 : ℂˣ) : ℂ) ^ 2) = 1 by simp, Nat.cast_one, Polynomial.Chebyshev.C_one,
    Polynomial.aeval_X, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
    trace_mk, neg_neg]
  congr 1
  show (ψ (curveClass o ℂ 1 (Set.range γ)) :
    CharacterVariety.characterSet (FundamentalGroup S (proj v₀)) → ℂ) χ = _
  rw [hψ γ hinj hγ hreg _ h hloop hh]
  simp [CharacterVariety.traceFunction, zsmul_eq_mul]

end ClassicalShadow

/-! ### The augmentation at a sixth root of unity -/

section Augmentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [ConnectedSpace S]
  {v₀ : PuncturedTangentBundle I S}

omit [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S] in
/-- In the augmentation representation at `A = 1/2 + (√3/2) i`, where the class of every framed
link acts as the identity of `ℂ`, the Chebyshev polynomial `T_3` of the class of a curve is
`T_3 (1) = -2` times the identity: `A ^ 2` has order `3`. -/
theorem aeval_augmentationRep_curveClass [T2Space S] (o : Manifold.Orientation I S) (C : Set S) :
    Polynomial.aeval
        (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv
          (curveClass o ℂ SixthRoot.unit C))
        (Polynomial.Chebyshev.C ℂ (orderOf ((SixthRoot.unit : ℂ) ^ 2))) =
      (-2 : ℂ) • (1 : Module.End ℂ ℂ) := by
  have h1 : (1 : Module.End ℂ ℂ) = algebraMap ℂ (Module.End ℂ ℂ) 1 := (map_one _).symm
  rw [SkeinAlgebra.augmentationRep_curveClass, SixthRoot.orderOf_sq, Nat.cast_ofNat, h1,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, SixthRoot.eval_C_three_one,
    Algebra.algebraMap_eq_smul_one, ← h1]

/-- A twisted character is a classical shadow of the augmentation representation at
`A = 1/2 + (√3/2) i` exactly when its trace on every simple closed curve is `2`. -/
theorem isClassicalShadow_augmentationRep_iff [T2Space S] (o : Manifold.Orientation I S)
    (r : TwistedCharacter I S v₀) :
    r.IsClassicalShadow o SixthRoot.unit
        (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) ↔
      ∀ γ : C(Circle, S), Function.Injective γ →
        ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
          (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
          (∀ z, I.IsInteriorPoint (γ z)) →
          ∀ h : FundamentalGroup (PuncturedTangentBundle I S) v₀,
            FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg) → r.trace h = 2 := by
  have key : ∀ c : ℂ, (-2 : ℂ) • (1 : Module.End ℂ ℂ) = -c • (1 : Module.End ℂ ℂ) ↔ c = 2 := by
    intro c
    constructor
    · intro e
      have e' : (c - 2) • (1 : Module.End ℂ ℂ) = 0 := by
        rw [sub_smul, sub_eq_zero]
        have := congrArg (fun x : Module.End ℂ ℂ => -x) e
        simpa using this.symm
      rcases smul_eq_zero.1 e' with h0 | h0
      · exact sub_eq_zero.1 h0
      · exact absurd h0 one_ne_zero
    · rintro rfl
      rfl
  constructor
  · intro h γ hinj hγ hreg hint g hg
    have e := h γ hinj hγ hreg hint g hg
    rw [aeval_augmentationRep_curveClass] at e
    exact (key _).1 e
  · intro h γ hinj hγ hreg hint g hg
    rw [aeval_augmentationRep_curveClass]
    exact (key _).2 (h γ hinj hγ hreg hint g hg)

/-- The plane has an orientation. -/
theorem nonempty_orientation_plane : Nonempty (Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :=
  ⟨Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation⟩

/-- Example. On the plane, the twisted character is the classical shadow of the augmentation
representation at `A = 1/2 + (√3/2) i`, a representation of dimension one in which the class of
every framed link acts as the identity: every simple closed curve of the plane has trace `2`,
and `T_3 (1) = -2`. -/
theorem isClassicalShadow_augmentationRep_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) (r : TwistedCharacter 𝓘(ℝ, ℂ) ℂ v₀) :
    r.IsClassicalShadow o SixthRoot.unit
      (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) :=
  (isClassicalShadow_augmentationRep_iff o r).2 fun γ hinj hγ hreg _ h hh =>
    trace_plane_tangentLift_of_injective v₀ r γ hinj hγ hreg h hh

/-- Example. On a surface with a global chart in the complex plane, the twisted character of the
trivial character, of value `2` everywhere, and of the spin structure of the chart is a classical
shadow of the augmentation representation at `A = 1/2 + (√3/2) i`. -/
theorem isClassicalShadow_augmentationRep_mk_chartSpin {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ ℂ H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [T2Space S] [HasGlobalChart H S] [ConnectedSpace S] (o : Manifold.Orientation I S)
    {v₀ : PuncturedTangentBundle I S}
    (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀))) (hχ : ∀ g, χ.1 g = 2) :
    (TwistedCharacter.mk χ (chartSpin I S v₀)).IsClassicalShadow o SixthRoot.unit
      (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) :=
  (isClassicalShadow_augmentationRep_iff o _).2 fun γ hinj hγ hreg _ h hh => by
    rw [trace_mk_chartSpin_tangentLift_of_injective χ γ hinj hγ hreg hh, hχ]

/-- Non-example. On the punctured plane, the twisted character of the trivial character and of
the spin structure that does not extend over the plane, the twist of the spin structure of the
chart by the mod 2 winding number around the puncture, is not a classical shadow of the
augmentation representation at `A = 1/2 + (√3/2) i`: its trace on the circles around the
puncture is `-2`, not `2`. -/
theorem not_isClassicalShadow_augmentationRep_mk_twist_units
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ) (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) :
    ¬ (TwistedCharacter.mk (CharacterVariety.characterMapB 1)
        ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist
          (FundamentalGroup.windingSign unitsDirection (proj v₀)))).IsClassicalShadow o
      SixthRoot.unit
      (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) := by
  intro h
  have : PathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) := pathConnectedSpace
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀
    (tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough 1) (contMDiff_unitsCircleThrough 1)
      (mfderiv_unitsCircleThrough_ne_zero 1))
  have h1 := (isClassicalShadow_augmentationRep_iff o _).1 h (unitsCircleThrough 1)
    (unitsCircleThrough_injective 1) (contMDiff_unitsCircleThrough 1)
    (mfderiv_unitsCircleThrough_ne_zero 1) (fun _ => BoundarylessManifold.isInteriorPoint) g hg
  have h2 : (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).1 g = -1 :=
    chartSpin_tangentLift_of_injective (unitsCircleThrough 1) (unitsCircleThrough_injective 1)
      (contMDiff_unitsCircleThrough 1) (mfderiv_unitsCircleThrough_ne_zero 1) hg
  have h3 : (CharacterVariety.characterMapB (1 : FundamentalGroup ℂˣ (proj v₀) →*
      Matrix.SpecialLinearGroup (Fin 2) ℂ)).1 (FundamentalGroup.map proj v₀ g) = 2 := by
    show Matrix.trace (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 2
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
    simp
  rw [trace_mk, twist_apply, h2, windingSign_map_proj_of_representsLoop_tangentLift v₀ 1 hg,
    h3] at h1
  norm_num at h1

/-- Example. On the punctured plane, of the two twisted characters of the trivial character,
one for each spin structure, exactly one is a classical shadow of the augmentation
representation at `A = 1/2 + (√3/2) i`: the one of the spin structure of the chart. -/
theorem isClassicalShadow_augmentationRep_mk_units
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ) (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) :
    (TwistedCharacter.mk (CharacterVariety.characterMapB 1)
        (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀)).IsClassicalShadow o SixthRoot.unit
      (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) := by
  refine isClassicalShadow_augmentationRep_mk_chartSpin o _ fun g => ?_
  show Matrix.trace (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 2
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
  simp

end Augmentation

/-! ### Representations in which every framed knot acts by `-2`

At `A = -1` the skein algebra is commutative and the trivial character sends every framed knot
to `-2`.  The tests of this section hold for every representation in which the class of every
connected framed link acts by `-2`, at a parameter with `A ^ 2 = 1`, where `N = 1` and
`T_1 (x) = x`; such a representation exists at `A = -1`.  Here a knot does not act as the unit
does, and the index of the Chebyshev polynomial is not the one of the augmentation. -/

section Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [ConnectedSpace S]
  {o : Manifold.Orientation I S} {A : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {v₀ : PuncturedTangentBundle I S}

omit [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S] in
/-- If every framed knot acts by `-2` and `A ^ 2 = 1`, the class of every simple closed curve of
the surface acts by `-2`, and so does its Chebyshev polynomial `T_1`: the vertical band over the
curve is a connected framed link. -/
theorem aeval_curveClass_of_forall_isConnected_mk [T2Space S] (hA : (A : ℂ) ^ 2 = 1)
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsConnected (L : Set (S × ℝ)) →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = (-2 : ℂ) • (1 : Module.End ℂ V))
    {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    Polynomial.aeval (ρ (curveClass o ℂ A (Set.range γ)))
        (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))) = (-2 : ℂ) • (1 : Module.End ℂ V) := by
  have h1 : ρ (curveClass o ℂ A (Set.range γ)) = (-2 : ℂ) • (1 : Module.End ℂ V) := by
    rw [curveClass_of_forall_isInteriorPoint o ℂ A (by rintro _ ⟨z, rfl⟩; exact hint z)]
    refine hρ _ ?_
    rw [coe_ofSet_range_prod_Icc γ hinj hsm hreg hint (by norm_num : (-1 : ℝ) < 1)]
    exact (isConnected_range γ.continuous).prod (isConnected_Icc (by norm_num))
  rw [h1, hA, orderOf_one, Nat.cast_one, Polynomial.Chebyshev.C_one, Polynomial.aeval_X]

/-- If every framed knot acts by `-2` on a nonzero space and `A ^ 2 = 1`, the classical shadows
are the twisted characters with trace `2` on the tangent lift of every simple closed curve:
`N = 1` and `T_1 (-2) = -2`. -/
theorem isClassicalShadow_iff_of_forall_isConnected_mk [T2Space S] [Nontrivial V]
    (hA : (A : ℂ) ^ 2 = 1)
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsConnected (L : Set (S × ℝ)) →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = (-2 : ℂ) • (1 : Module.End ℂ V))
    (r : TwistedCharacter I S v₀) :
    r.IsClassicalShadow o A ρ ↔ ∀ γ : C(Circle, S), Function.Injective γ →
      ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
        (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0),
        (∀ z, I.IsInteriorPoint (γ z)) →
        ∀ h : FundamentalGroup (PuncturedTangentBundle I S) v₀,
          FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg) → r.trace h = 2 := by
  have key : ∀ c : ℂ, (-2 : ℂ) • (1 : Module.End ℂ V) = -c • (1 : Module.End ℂ V) ↔ c = 2 := by
    intro c
    constructor
    · intro e
      have e' : (c - 2) • (1 : Module.End ℂ V) = 0 := by
        rw [sub_smul, sub_eq_zero]
        have := congrArg (fun x : Module.End ℂ V => -x) e
        simpa using this.symm
      rcases smul_eq_zero.1 e' with h0 | h0
      · exact sub_eq_zero.1 h0
      · exact absurd h0 one_ne_zero
    · rintro rfl
      rfl
  constructor
  · intro h γ hinj hγ hreg hint g hg
    have e := h γ hinj hγ hreg hint g hg
    rw [aeval_curveClass_of_forall_isConnected_mk hA ρ hρ hinj hγ hreg hint] at e
    exact (key _).1 e
  · intro h γ hinj hγ hreg hint g hg
    rw [aeval_curveClass_of_forall_isConnected_mk hA ρ hρ hinj hγ hreg hint]
    exact (key _).2 (h γ hinj hγ hreg hint g hg)

omit [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S] in
/-- **An example at `A = -1`.**  On every oriented Hausdorff surface, at the parameter `A = -1`,
where `A ^ 2 = 1` has order `N = 1`, there is an irreducible representation of the skein algebra
on `ℂ` in which every framed knot acts by `-2`: a framed link with `k` components acts by
`(-2) ^ k`. -/
theorem exists_irreducible_forall_isConnected_mk [T2Space S] (o : Manifold.Orientation I S) :
    ∃ ρ : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] Module.End ℂ ℂ,
      Representation.IsIrreducible
        (ρ : SkeinModule (thickenedOrientation o) ℂ (-1) →* Module.End ℂ ℂ) ∧
      ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsConnected (L : Set (S × ℝ)) →
        ρ (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) =
          (-2 : ℂ) • (1 : Module.End ℂ ℂ) := by
  have h3 : (((-1 : ℂˣ) : ℂ)) ^ 3 = -1 := by
    rw [Units.val_neg, Units.val_one]
    norm_num
  refine ⟨(Algebra.ofId ℂ (Module.End ℂ ℂ)).comp
    (SkeinAlgebra.componentAugmentation o ℂ (-1) h3),
    Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ), fun L hL => ?_⟩
  have : ConnectedSpace ↥(L : Set (S × ℝ)) := isConnected_iff_connectedSpace.1 hL
  have hk : L.numComponentsB = 1 := Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
  rw [AlgHom.comp_apply, SkeinAlgebra.componentAugmentation_mk, hk, pow_one, inv_neg, inv_one,
    Units.val_neg, Units.val_one, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  norm_num

/-- Example. On the plane, the twisted character is the classical shadow of every representation
in which every framed knot acts by `-2`, at a parameter with `A ^ 2 = 1`: every simple closed
curve of the plane has trace `2`, and `T_1 (-2) = -2`. -/
theorem isClassicalShadow_plane_of_forall_isConnected_mk [Nontrivial V] {A : ℂˣ}
    (hA : (A : ℂ) ^ 2 = 1) (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ), IsConnected (L : Set (ℂ × ℝ)) →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = (-2 : ℂ) • (1 : Module.End ℂ V))
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) (r : TwistedCharacter 𝓘(ℝ, ℂ) ℂ v₀) :
    r.IsClassicalShadow o A ρ :=
  (isClassicalShadow_iff_of_forall_isConnected_mk hA ρ hρ r).2 fun γ hinj hγ hreg _ h hh =>
    trace_plane_tangentLift_of_injective v₀ r γ hinj hγ hreg h hh

/-- Example. On a surface with a global chart in the complex plane, the twisted character of the
trivial character, of value `2` everywhere, and of the spin structure of the chart is a classical
shadow of every representation in which every framed knot acts by `-2`, at a parameter with
`A ^ 2 = 1`. -/
theorem isClassicalShadow_mk_chartSpin_of_forall_isConnected_mk [Nontrivial V]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ ℂ H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] [HasGlobalChart H S]
    [ConnectedSpace S] {A : ℂˣ} (hA : (A : ℂ) ^ 2 = 1) (o : Manifold.Orientation I S)
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsConnected (L : Set (S × ℝ)) →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = (-2 : ℂ) • (1 : Module.End ℂ V))
    {v₀ : PuncturedTangentBundle I S}
    (χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀))) (hχ : ∀ g, χ.1 g = 2) :
    (TwistedCharacter.mk χ (chartSpin I S v₀)).IsClassicalShadow o A ρ :=
  (isClassicalShadow_iff_of_forall_isConnected_mk hA ρ hρ _).2 fun γ hinj hγ hreg _ h hh => by
    rw [trace_mk_chartSpin_tangentLift_of_injective χ γ hinj hγ hreg hh, hχ]

/-- Non-example. On the punctured plane, the twisted character of the trivial character and of
the spin structure that does not extend over the plane is not a classical shadow of a
representation on a nonzero space in which every framed knot acts by `-2`, at a parameter with
`A ^ 2 = 1`: its trace on the circles around the puncture is `-2`, not `2`. -/
theorem not_isClassicalShadow_mk_twist_units_of_forall_isConnected_mk [Nontrivial V] {A : ℂˣ}
    (hA : (A : ℂ) ^ 2 = 1) (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ)
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) (ℂˣ × ℝ), IsConnected (L : Set (ℂˣ × ℝ)) →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = (-2 : ℂ) • (1 : Module.End ℂ V))
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) :
    ¬ (TwistedCharacter.mk (CharacterVariety.characterMapB 1)
        ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist
          (FundamentalGroup.windingSign unitsDirection (proj v₀)))).IsClassicalShadow o A ρ := by
  intro h
  have : PathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) := pathConnectedSpace
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop v₀
    (tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough 1) (contMDiff_unitsCircleThrough 1)
      (mfderiv_unitsCircleThrough_ne_zero 1))
  have h1 := (isClassicalShadow_iff_of_forall_isConnected_mk hA ρ hρ _).1 h (unitsCircleThrough 1)
    (unitsCircleThrough_injective 1) (contMDiff_unitsCircleThrough 1)
    (mfderiv_unitsCircleThrough_ne_zero 1) (fun _ => BoundarylessManifold.isInteriorPoint) g hg
  have h2 : (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).1 g = -1 :=
    chartSpin_tangentLift_of_injective (unitsCircleThrough 1) (unitsCircleThrough_injective 1)
      (contMDiff_unitsCircleThrough 1) (mfderiv_unitsCircleThrough_ne_zero 1) hg
  have h3 : (CharacterVariety.characterMapB (1 : FundamentalGroup ℂˣ (proj v₀) →*
      Matrix.SpecialLinearGroup (Fin 2) ℂ)).1 (FundamentalGroup.map proj v₀ g) = 2 := by
    show Matrix.trace (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 2
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
    simp
  rw [trace_mk, twist_apply, h2, windingSign_map_proj_of_representsLoop_tangentLift v₀ 1 hg,
    h3] at h1
  norm_num at h1

/-- **An example of the kind of the theorem, at `A = -1`.**  On the punctured plane, at the
parameter `A = -1`, where `N = 1`, there is an irreducible representation of the skein algebra on
`ℂ` in which every framed knot acts by `-2`.  Of the two twisted characters of the trivial
character, one for each spin structure, the one of the spin structure of the chart is a classical
shadow of it, and the other one is not. -/
theorem exists_irreducible_isClassicalShadow_units (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ)
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) :
    ∃ ρ : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ] Module.End ℂ ℂ,
      Representation.IsIrreducible
        (ρ : SkeinModule (thickenedOrientation o) ℂ (-1) →* Module.End ℂ ℂ) ∧
      (TwistedCharacter.mk (CharacterVariety.characterMapB 1)
        (chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀)).IsClassicalShadow o (-1) ρ ∧
      ¬ (TwistedCharacter.mk (CharacterVariety.characterMapB 1)
        ((chartSpin 𝓘(ℝ, ℂ) ℂˣ v₀).twist
          (FundamentalGroup.windingSign unitsDirection (proj v₀)))).IsClassicalShadow o (-1) ρ := by
  obtain ⟨ρ, hirr, hρ⟩ := exists_irreducible_forall_isConnected_mk o
  have h2 : (((-1 : ℂˣ) : ℂ)) ^ 2 = 1 := by
    rw [Units.val_neg, Units.val_one]
    norm_num
  refine ⟨ρ, hirr, isClassicalShadow_mk_chartSpin_of_forall_isConnected_mk h2 o ρ hρ _ fun g => ?_,
    not_isClassicalShadow_mk_twist_units_of_forall_isConnected_mk h2 o ρ hρ v₀⟩
  show Matrix.trace (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 2
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
  simp

/-- The model space of the torus has dimension two. -/
theorem fact_finrank_torusModel :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp [Module.finrank_prod]⟩

attribute [local instance] fact_finrank_torusModel

/-- **The torus at `A = 1`.**  The torus has a twisted character which is the classical shadow of
an irreducible representation of its skein algebra at `A = 1`, where `A ^ N = 1`. -/
theorem exists_irreducible_isClassicalShadow_one_torus
    (v₀ : PuncturedTangentBundle ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ (r : TwistedCharacter ((𝓡 1).prod (𝓡 1)) (Circle × Circle) v₀)
      (ρ : SkeinModule (thickenedOrientation Surface.torusOrientation) ℂ 1 →ₐ[ℂ]
        Module.End ℂ ℂ),
      Representation.IsIrreducible
        (ρ : SkeinModule (thickenedOrientation Surface.torusOrientation) ℂ 1 →*
          Module.End ℂ ℂ) ∧ r.IsClassicalShadow Surface.torusOrientation 1 ρ := by
  obtain ⟨ξ, -⟩ := SkeinAlgebra.exists_spinStructureB_algEquiv_one_neg_one
    Surface.torusOrientation Surface.isOfType_torus v₀ ℂ
  obtain ⟨ρ, hρ, -, h⟩ := exists_irreducible_isClassicalShadow_one Surface.torusOrientation
    Surface.isOfType_torus (TwistedCharacter.mk (CharacterVariety.characterMapB 1) ξ)
  exact ⟨_, ρ, hρ, h⟩

end Knot

section AnySurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}

/-- The classes of `H¹(S; ℤ/2)` act freely on the spin structures of a surface: only the trivial
class fixes one. -/
theorem eq_one_of_twist_eq {ξ : SpinStructureB I S v₀}
    {α : FundamentalGroup S (proj v₀) →* ℤˣ} (h : ξ = ξ.twist α) : α = 1 := by
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  ext γ
  obtain ⟨g, rfl⟩ := surjective_fundamentalGroup_map_proj
    (Module.lt_rank_of_lt_finrank (by rw [hfin]; norm_num)) v₀ γ
  have h1 := congrArg (fun ζ : SpinStructureB I S v₀ => ζ.1 g) h
  simp only [twist_apply] at h1
  rw [left_eq_mul.1 h1]
  rfl

/-- On every surface, closed or not, the choice of a spin structure `ξ` identifies the twisted
characters with the characters: every twisted character is the class of `(χ, ξ)` for exactly one
character `χ`, as Bonahon and Wong note. -/
theorem mk_left_bijective_of_surface (ξ : SpinStructureB I S v₀) :
    Function.Bijective fun χ : CharacterVariety.characterSet (FundamentalGroup S (proj v₀)) =>
      TwistedCharacter.mk χ ξ := by
  refine ⟨fun χ χ' h => ?_, fun r => ?_⟩
  · obtain ⟨α, h1, h2⟩ := (mk_eq_mk_iff χ χ' ξ ξ).1 h
    rw [h2, eq_one_of_twist_eq h1]
    refine Subtype.ext (funext fun γ => ?_)
    show χ.1 γ = ((((1 : FundamentalGroup S (proj v₀) →* ℤˣ) γ : ℤˣ) : ℤ) : ℂ) * χ.1 γ
    simp
  · obtain ⟨χ, hχ⟩ := TwistedCharacter.exists_eq_mk ξ r
    exact ⟨χ, hχ.symm⟩

/-- The twisted characters of the trivial character are as many as the spin structures: no class
other than the trivial one fixes the trivial character, which has the value `2` everywhere. -/
theorem mk_trivial_injective :
    Function.Injective fun ξ : SpinStructureB I S v₀ =>
      TwistedCharacter.mk (CharacterVariety.characterMapB
        (1 : FundamentalGroup S (proj v₀) →* Matrix.SpecialLinearGroup (Fin 2) ℂ)) ξ := by
  intro ξ ξ' h
  obtain ⟨α, h1, h2⟩ := (mk_eq_mk_iff _ _ ξ ξ').1 h
  have h3 : α = 1 := by
    ext γ
    have h4 := congrArg (fun χ : CharacterVariety.characterSet _ => χ.1 γ) h2
    have h6 : (CharacterVariety.characterMapB
        (1 : FundamentalGroup S (proj v₀) →* Matrix.SpecialLinearGroup (Fin 2) ℂ)).1 γ = 2 := by
      show Matrix.trace (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 2
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
      simp
    simp only [signTwist] at h4
    rw [h6] at h4
    rcases Int.units_eq_one_or (α γ) with h5 | h5
    · rw [h5]
      rfl
    · rw [h5] at h4
      norm_num at h4
  rw [h1, h3, twist_one]

end AnySurface

section FlatTorus

attribute [local instance] Manifold.FlatTorus.finrank_euclideanSpace_two_fact connectedSpace_flatTorus

/-- Value. On the flat torus the trivial character gives four twisted characters, one for each
spin structure. -/
theorem card_range_mk_trivial_flatTorus
    (v₀ : PuncturedTangentBundle (𝓡 2) (Manifold.FlatTorus 2)) :
    Nat.card (Set.range fun ξ : SpinStructureB (𝓡 2) (Manifold.FlatTorus 2) v₀ =>
      TwistedCharacter.mk (CharacterVariety.characterMapB
        (1 : FundamentalGroup (Manifold.FlatTorus 2) (proj v₀) →*
          Matrix.SpecialLinearGroup (Fin 2) ℂ)) ξ) = 4 :=
  (Nat.card_range_of_injective mk_trivial_injective).trans (card_spinStructure_torus v₀)

end FlatTorus

section Moebius

attribute [local instance] finrank_real_prod_fact

/-- Non-example. The open Möbius strip, which is not orientable, has no twisted character: it has
no spin structure, although at every base vector some homomorphism to `{1, -1}` is `-1` on all
the fibre circles. -/
theorem isEmpty_twistedCharacter_moebiusStrip
    (v₀ : PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip) :
    IsEmpty (TwistedCharacter 𝓘(ℝ, ℝ × ℝ) MoebiusStrip v₀) := by
  obtain ⟨-, -, -, -, -, h⟩ := exists_isQuotientMap_moebiusStrip_and_isEmpty_spinStructure
  refine ⟨fun r => ?_⟩
  obtain ⟨-, ξ, -⟩ := TwistedCharacterSanity.exists_eq_mk r
  exact (h v₀).1.false ξ

end Moebius

end TwistedCharacterSanity

end Skein

end
