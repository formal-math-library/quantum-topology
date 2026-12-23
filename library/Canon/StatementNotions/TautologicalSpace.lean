/-
The total space of a sum of tautological lines over the projective line.
-/
import Canon.AlgebraicGeometry.GromovWitten.TautologicalPullback
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.LineForms
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.LimitsOver

/-!
# The total space of a sum of tautological lines

Over each of the two standard charts of the projective line a sum of copies of `O(-1)` is a trivial
bundle.  The two trivial bundles are glued along the common part of the charts, where the fibre
coordinates are multiplied by the ratio `x 1 / x 0` of the homogeneous coordinates.  For two
copies this is the resolved conifold.

## Main definitions

* `StatementNotions.GromovWitten.tautologicalSpace`: the total space over the projective line.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits GromovWitten

namespace StatementNotions.GromovWitten

section Scaling

variable (n : Type) {S T : Scheme.{0}}

/-- Multiplication of the coordinates of an affine space by a function on the base. -/
def fibreScaling (u : Γ(S, ⊤)) : 𝔸(n; S) ⟶ 𝔸(n; S) :=
  AffineSpace.homOfVector (𝔸(n; S) ↘ S) fun l =>
    (𝔸(n; S) ↘ S).appTop u * AffineSpace.coord S l

theorem fibreScaling_comp (u v : Γ(S, ⊤)) :
    fibreScaling n u ≫ fibreScaling n v = fibreScaling n (u * v) := by
  apply AffineSpace.hom_ext
  · simp [fibreScaling]
  · intro l
    simp only [fibreScaling, Scheme.Hom.comp_appTop]
    rw [CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord, map_mul,
      AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over, map_mul]
    ring

/-- Multiplication by an invertible function is invertible. -/
theorem isIso_fibreScaling {u : Γ(S, ⊤)} (hu : IsUnit u) : IsIso (fibreScaling n u) := by
  have h1 : fibreScaling n (1 : Γ(S, ⊤)) = 𝟙 _ := by
    apply AffineSpace.hom_ext <;> simp [fibreScaling]
  obtain ⟨u, rfl⟩ := hu
  exact ⟨fibreScaling n (u⁻¹ : Γ(S, ⊤)ˣ).1, by simp [fibreScaling_comp, h1],
    by simp [fibreScaling_comp, h1]⟩

instance isOpenImmersion_affineSpaceMap (f : S ⟶ T) [IsOpenImmersion f] :
    IsOpenImmersion (AffineSpace.map n f) :=
  MorphismProperty.of_isPullback (AffineSpace.isPullback_map f).flip inferInstance

end Scaling

variable (k : Type) [Field k] (n : Type)

/-- The part of the projective line where no homogeneous coordinate vanishes. -/
abbrev chartOverlap : (projectiveLine k).left.Opens := standardChart k 0 ⊓ standardChart k 1

/-- The ratio `x 1 / x 0` there. -/
def overlapRatio : Γ(chartOverlap k, ⊤) :=
  (chartOverlap k).ι.appLE (standardChart k 0) ⊤ (fun x _ => x.2.1) (coordinateRatio k 0 1)

theorem isUnit_overlapRatio : IsUnit (overlapRatio k) := by
  have h₀ : ⊤ ≤ (chartOverlap k).ι ⁻¹ᵁ standardChart k 0 := fun x _ => x.2.1
  have h₁ : ⊤ ≤ (chartOverlap k).ι ⁻¹ᵁ standardChart k 1 := fun x _ => x.2.2
  have h := isUnit_tautologicalTransition (chartOverlap k).ι 0 1 h₀ h₁
  rwa [restrictFun_tautologicalTransition _ 0 1 h₀ h₁] at h

/-- The trivial bundle over the overlap in the one over the first chart. -/
abbrev fibreInclusion : 𝔸(n; chartOverlap k) ⟶ 𝔸(n; standardChart k 0) :=
  AffineSpace.map n ((projectiveLine k).left.homOfLE inf_le_left)

/-- The trivial bundle over the overlap, with the fibre coordinates of the first chart, in the one
over the second chart: the fibre coordinates are multiplied by `x 1 / x 0`. -/
def fibreTransition : 𝔸(n; chartOverlap k) ⟶ 𝔸(n; standardChart k 1) :=
  fibreScaling n (overlapRatio k) ≫
    AffineSpace.map n ((projectiveLine k).left.homOfLE inf_le_right)

instance : IsOpenImmersion (fibreTransition k n) :=
  have := isIso_fibreScaling n (isUnit_overlapRatio k)
  inferInstanceAs (IsOpenImmersion (fibreScaling n (overlapRatio k) ≫ _))

/-- The **total space of `O(-1)^n`** over the projective line, `n` a set of copies, with its
projection: two trivial bundles `𝔸ⁿ × U i` over the standard charts glued over their common part,
where the fibre coordinates of the second chart are `x 1 / x 0` times those of the first.  A fibre
coordinate `s` in the chart `i` stands for the vector `s * (x 0 / x i, x 1 / x i)` of the
tautological line.  For two copies over `ℂ` it is the **resolved conifold**.

See more: dsv-large-n-duality p.5
See more: aganagic-vafa-large-n-duality p.4 -/
def tautologicalSpace : Over (projectiveLine k).left :=
  Over.mk (pushout.desc (f := fibreInclusion k n) (g := fibreTransition k n)
    (𝔸(n; standardChart k 0) ↘ standardChart k 0 ≫ (standardChart k 0).ι)
    (𝔸(n; standardChart k 1) ↘ standardChart k 1 ≫ (standardChart k 1).ι)
    (by simp [fibreTransition, fibreScaling]))

end StatementNotions.GromovWitten
