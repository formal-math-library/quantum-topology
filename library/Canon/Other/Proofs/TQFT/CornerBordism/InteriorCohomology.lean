import Canon.Other.Proofs.Manifold.Surface.CupForm
import Canon.Other.Proofs.TQFT.CornerBordism.InteriorClasses

/-!
# The form on the classes of a surface that vanish on its boundary

For a bordism `W` of one-manifolds, a compact oriented surface with boundary, the first real
cohomology classes that vanish on every boundary circle form the first cohomology of the surface
in which all circles are capped by discs. They carry the cup product form of that closed surface,
computed on representatives that vanish near the boundary.

## Main definitions

* `Canon.Bordism.interiorCupForm W`, the form on `Canon.Bordism.interiorCohomology W`.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.Bordism

variable {X Y : ClosedOrientedManifold 1} (W : Bordism X Y)

/-- A representative of a class that vanishes in the collars. -/
def interiorCochain (u : W.interiorCohomology) : SingularSimplex W.carrier 1 → ℝ :=
  (W.exists_isCollarNull_isRepresentedBy u.2).choose

theorem isRepresentedBy_interiorCochain (u : W.interiorCohomology) :
    (u : RealFirstCohomology W.carrier).IsRepresentedBy (W.interiorCochain u) :=
  (W.exists_isCollarNull_isRepresentedBy u.2).choose_spec.1

theorem isCollarNull_interiorCochain (u : W.interiorCohomology) :
    W.IsCollarNull (W.interiorCochain u) :=
  (W.exists_isCollarNull_isRepresentedBy u.2).choose_spec.2

/-- A chain representing the fundamental class away from the collars. -/
def awayChain : singularChains W.carrier 2 :=
  W.exists_isClassAway.choose

theorem isClassAway_awayChain : W.IsClassAway W.awayChain :=
  W.exists_isClassAway.choose_spec

/-- The value of the form at two classes, read off the chosen chain and cochains. -/
def interiorCupValue (u v : W.interiorCohomology) : ℝ :=
  evalChain (realCupCochain (W.interiorCochain u) (W.interiorCochain v)) W.awayChain

theorem interiorCupValue_eq {c : singularChains W.carrier 2} (hc : W.IsClassAway c)
    {u v : W.interiorCohomology} {a b : SingularSimplex W.carrier 1 → ℝ}
    (ha : (u : RealFirstCohomology W.carrier).IsRepresentedBy a)
    (hb : (v : RealFirstCohomology W.carrier).IsRepresentedBy b)
    (na : W.IsCollarNull a) :
    W.interiorCupValue u v = evalChain (realCupCochain a b) c := by
  rw [interiorCupValue, evalChain_cup_congr W.isClassAway_awayChain
    (W.isRepresentedBy_interiorCochain u) ha (W.isRepresentedBy_interiorCochain v) hb na
    (W.isCollarNull_interiorCochain v)]
  exact evalChain_cup_classAway_eq W.isClassAway_awayChain hc
    (isRealOneCocycle_of_cycleClass ha) (isRealOneCocycle_of_cycleClass hb) na

theorem interiorCupValue_add_left (u u' v : W.interiorCohomology) :
    W.interiorCupValue (u + u') v = W.interiorCupValue u v + W.interiorCupValue u' v := by
  rw [W.interiorCupValue_eq W.isClassAway_awayChain
    ((W.isRepresentedBy_interiorCochain u).add (W.isRepresentedBy_interiorCochain u'))
    (W.isRepresentedBy_interiorCochain v)
    ((W.isCollarNull_interiorCochain u).add (W.isCollarNull_interiorCochain u')),
    interiorCupValue, interiorCupValue,
    ← AddMonoidHom.add_apply, ← evalChain_add_cochain]
  congr 2
  funext σ
  simp [realCupCochain, add_mul]

theorem interiorCupValue_smul_left (r : ℝ) (u v : W.interiorCohomology) :
    W.interiorCupValue (r • u) v = r • W.interiorCupValue u v := by
  rw [W.interiorCupValue_eq W.isClassAway_awayChain
    ((W.isRepresentedBy_interiorCochain u).smul r) (W.isRepresentedBy_interiorCochain v)
    ((W.isCollarNull_interiorCochain u).smul r),
    interiorCupValue, show r • evalChain (realCupCochain (W.interiorCochain u)
      (W.interiorCochain v)) W.awayChain = (AddMonoidHom.mulLeft r).comp
        (evalChain (realCupCochain (W.interiorCochain u) (W.interiorCochain v)))
        W.awayChain from rfl, ← evalChain_smul_cochain]
  congr 2
  funext σ
  simp [realCupCochain, mul_assoc]

theorem interiorCupValue_swap (u v : W.interiorCohomology) :
    W.interiorCupValue v u = -W.interiorCupValue u v :=
  evalChain_cup_swap W.isClassAway_awayChain
    (isRealOneCocycle_of_cycleClass (W.isRepresentedBy_interiorCochain u))
    (isRealOneCocycle_of_cycleClass (W.isRepresentedBy_interiorCochain v))
    (W.isCollarNull_interiorCochain u)

/-- The cup product form of a surface with boundary on the classes that vanish on the boundary:
the cup product of representatives that vanish in the collars, evaluated on the fundamental class.


-/
def interiorCupForm : LinearMap.BilinForm ℝ W.interiorCohomology :=
  LinearMap.mk₂ ℝ W.interiorCupValue W.interiorCupValue_add_left W.interiorCupValue_smul_left
    (fun u v v' ↦ by
      rw [W.interiorCupValue_swap (v + v') u, interiorCupValue_add_left,
        W.interiorCupValue_swap u v, W.interiorCupValue_swap u v', neg_add, neg_neg, neg_neg])
    fun r u v ↦ by
      rw [W.interiorCupValue_swap (r • v) u, interiorCupValue_smul_left,
        W.interiorCupValue_swap u v, smul_neg, neg_neg]

/-- The form can be computed from any chain representing the fundamental class away from the
collars, in particular any relative fundamental cycle, and any cocycles, the first vanishing
in the collars below height one. -/
theorem interiorCupForm_eq_evalChain {c : singularChains W.carrier 2} (hc : W.IsClassAway c)
    {u v : W.interiorCohomology} {a b : SingularSimplex W.carrier 1 → ℝ}
    (ha : (u : RealFirstCohomology W.carrier).IsRepresentedBy a)
    (hb : (v : RealFirstCohomology W.carrier).IsRepresentedBy b)
    (na : W.IsCollarNull a) :
    W.interiorCupForm u v = evalChain (realCupCochain a b) c :=
  W.interiorCupValue_eq hc ha hb na

/-- The form is alternating. -/
theorem interiorCupForm_isAlt : W.interiorCupForm.IsAlt := fun u ↦ by
  have h : W.interiorCupValue u u = -W.interiorCupValue u u := W.interiorCupValue_swap u u
  show W.interiorCupValue u u = 0
  linarith

end Canon.Bordism

end
