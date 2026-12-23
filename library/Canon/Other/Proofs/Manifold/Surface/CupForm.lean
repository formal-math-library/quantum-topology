import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence
import Canon.Other.Proofs.Lemmas.Topology.CupCochain
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.RealFirstCohomology
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The cup product form of a closed oriented surface

On a closed oriented surface the cup product of two classes of the first real cohomology,
evaluated on the fundamental class, is a bilinear form.

## Main definitions

* `Canon.ClosedOrientedManifold.cupForm X`: the form of a closed oriented surface.
-/

noncomputable section

open scoped Manifold

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The real one-cochain `a` represents the class `u`: on every cycle it takes the value of `u` on
the homology class of the cycle. -/
def RealFirstCohomology.IsRepresentedBy (u : RealFirstCohomology X)
    (a : SingularSimplex X 1 → ℝ) : Prop :=
  ∀ z : singularCycles X 0, evalChain a z.1 = u (cycleClass X 0 z)

theorem evalChain_add_cochain {n : ℕ} (a b : SingularSimplex X n → ℝ) :
    evalChain (a + b) = evalChain a + evalChain b :=
  singularChains_addHom_ext fun σ => by simp

theorem evalChain_smul_cochain {n : ℕ} (r : ℝ) (a : SingularSimplex X n → ℝ) :
    evalChain (r • a) = (AddMonoidHom.mulLeft r).comp (evalChain a) :=
  singularChains_addHom_ext fun σ => by simp

namespace RealFirstCohomology.IsRepresentedBy

variable {u v : RealFirstCohomology X} {a b : SingularSimplex X 1 → ℝ}

theorem add (ha : u.IsRepresentedBy a) (hb : v.IsRepresentedBy b) :
    (u + v).IsRepresentedBy (a + b) := fun z => by
  rw [evalChain_add_cochain, AddMonoidHom.add_apply, ha z, hb z]
  rfl

theorem smul (r : ℝ) (ha : u.IsRepresentedBy a) : (r • u).IsRepresentedBy (r • a) := fun z => by
  rw [evalChain_smul_cochain, AddMonoidHom.comp_apply, ha z]
  rfl

end RealFirstCohomology.IsRepresentedBy

namespace ClosedOrientedManifold

variable (S : ClosedOrientedManifold 2)

/-- A fundamental cycle of the surface. -/
def surfaceCycle : singularChains S.carrier 2 :=
  (exists_isFundamentalCycle (m := 1) S.orientation).choose

theorem isFundamentalCycle_surfaceCycle : IsFundamentalCycle S.orientation S.surfaceCycle :=
  (exists_isFundamentalCycle (m := 1) S.orientation).choose_spec

/-- A cochain representing a class of the surface. -/
def representingCochain (u : RealFirstCohomology S.carrier) :
    SingularSimplex S.carrier 1 → ℝ :=
  (Classical.indefiniteDescription u.IsRepresentedBy (exists_cochain_eq_cycleClass u)).1

theorem isRepresentedBy_representingCochain (u : RealFirstCohomology S.carrier) :
    u.IsRepresentedBy (S.representingCochain u) :=
  (Classical.indefiniteDescription u.IsRepresentedBy (exists_cochain_eq_cycleClass u)).2

/-- The value of the cup product form at two classes, read off the chosen cycle and cochains. -/
def cupValue (u v : RealFirstCohomology S.carrier) : ℝ :=
  evalChain (realCupCochain (S.representingCochain u) (S.representingCochain v)) S.surfaceCycle

theorem cupValue_eq {c : singularChains S.carrier 2} (hc : IsFundamentalCycle S.orientation c)
    {u v : RealFirstCohomology S.carrier} {a b : SingularSimplex S.carrier 1 → ℝ}
    (ha : u.IsRepresentedBy a) (hb : v.IsRepresentedBy b) :
    S.cupValue u v = evalChain (realCupCochain a b) c := by
  have ha₀ := S.isRepresentedBy_representingCochain u
  have hb₀ := S.isRepresentedBy_representingCochain v
  obtain ⟨w, hw⟩ := S.isFundamentalCycle_surfaceCycle.exists_eq_add_boundary (m := 1) hc
  rw [hw, map_add, evalChain_realCupCochain_boundary (isRealOneCocycle_of_cycleClass ha)
    (isRealOneCocycle_of_cycleClass hb), add_zero]
  exact evalChain_realCupCochain_congr
    (fun z hz => (ha₀ ⟨z, hz⟩).trans (ha ⟨z, hz⟩).symm)
    (fun z hz => (hb₀ ⟨z, hz⟩).trans (hb ⟨z, hz⟩).symm) (isRealOneCocycle_of_cycleClass ha)
    (isRealOneCocycle_of_cycleClass hb₀)
    (isSingularCycle_succ.1 S.isFundamentalCycle_surfaceCycle.isSingularCycle)

theorem cupValue_add_left (u u' v : RealFirstCohomology S.carrier) :
    S.cupValue (u + u') v = S.cupValue u v + S.cupValue u' v := by
  rw [S.cupValue_eq S.isFundamentalCycle_surfaceCycle
    ((S.isRepresentedBy_representingCochain u).add (S.isRepresentedBy_representingCochain u'))
    (S.isRepresentedBy_representingCochain v), cupValue, cupValue, ← AddMonoidHom.add_apply,
    ← evalChain_add_cochain]
  congr 2
  funext σ
  simp [realCupCochain, add_mul]

theorem cupValue_add_right (u v v' : RealFirstCohomology S.carrier) :
    S.cupValue u (v + v') = S.cupValue u v + S.cupValue u v' := by
  rw [S.cupValue_eq S.isFundamentalCycle_surfaceCycle
    (S.isRepresentedBy_representingCochain u)
    ((S.isRepresentedBy_representingCochain v).add (S.isRepresentedBy_representingCochain v')),
    cupValue, cupValue, ← AddMonoidHom.add_apply, ← evalChain_add_cochain]
  congr 2
  funext σ
  simp [realCupCochain, mul_add]

theorem cupValue_smul_left (r : ℝ) (u v : RealFirstCohomology S.carrier) :
    S.cupValue (r • u) v = r • S.cupValue u v := by
  rw [S.cupValue_eq S.isFundamentalCycle_surfaceCycle
    ((S.isRepresentedBy_representingCochain u).smul r) (S.isRepresentedBy_representingCochain v),
    cupValue, show r • evalChain (realCupCochain (S.representingCochain u)
      (S.representingCochain v)) S.surfaceCycle = (AddMonoidHom.mulLeft r).comp
        (evalChain (realCupCochain (S.representingCochain u) (S.representingCochain v)))
        S.surfaceCycle from rfl, ← evalChain_smul_cochain]
  congr 2
  funext σ
  simp [realCupCochain, mul_assoc]

theorem cupValue_smul_right (r : ℝ) (u v : RealFirstCohomology S.carrier) :
    S.cupValue u (r • v) = r • S.cupValue u v := by
  rw [S.cupValue_eq S.isFundamentalCycle_surfaceCycle
    (S.isRepresentedBy_representingCochain u) ((S.isRepresentedBy_representingCochain v).smul r),
    cupValue, show r • evalChain (realCupCochain (S.representingCochain u)
      (S.representingCochain v)) S.surfaceCycle = (AddMonoidHom.mulLeft r).comp
        (evalChain (realCupCochain (S.representingCochain u) (S.representingCochain v)))
        S.surfaceCycle from rfl, ← evalChain_smul_cochain]
  congr 2
  funext σ
  simp [realCupCochain, mul_left_comm]

/-- The cup product form of a closed oriented surface on its first real cohomology: the cup product
of two classes evaluated on the fundamental class.

-/
def cupForm : LinearMap.BilinForm ℝ (RealFirstCohomology S.carrier) :=
  LinearMap.mk₂ ℝ S.cupValue S.cupValue_add_left S.cupValue_smul_left S.cupValue_add_right
    S.cupValue_smul_right

/-- The cup product form can be computed from any fundamental cycle and any cocycles. -/
theorem cupForm_eq_evalChain {c : singularChains S.carrier 2}
    (hc : IsFundamentalCycle S.orientation c) {u v : RealFirstCohomology S.carrier}
    {a b : SingularSimplex S.carrier 1 → ℝ} (ha : u.IsRepresentedBy a) (hb : v.IsRepresentedBy b) :
    S.cupForm u v = evalChain (realCupCochain a b) c :=
  S.cupValue_eq hc ha hb

end ClosedOrientedManifold

end Canon

end
