import Canon.Other.Proofs.Manifold.SingularChain
import Canon.Other.Proofs.TQFT.FiniteGauge.PartitionFunction
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Pulling back group cochains along principal bundles

A principal bundle with discrete structure group `G` has an equivariant labelling of the points of
its total space by elements of `G`; on singular simplices this is a classifying map into the
simplicial classifying space of `G`, along which an inhomogeneous group cochain pulls back to a
singular cochain of the base.
-/

noncomputable section

open CategoryTheory

namespace Canon.FiniteGauge

variable {G : Type} [Group G]

/-- The coefficient module of the theory: the circle group `U(1) ≅ ℝ/ℤ`, written additively, with
`G` acting trivially. -/
abbrev circleCoefficients (G : Type) [Group G] : Rep ℤ G :=
  Rep.trivial ℤ G (Additive Circle)

/-- An inhomogeneous `n`-cochain on `G` with values in the circle group: a function of
`n`-tuples. -/
abbrev CircleCochain (G : Type) (n : ℕ) : Type :=
  (Fin n → G) → Additive Circle

/-- A circle-valued inhomogeneous cochain is a cocycle when Mathlib's differential, for the trivial
action, kills it.


-/
def IsCircleCocycle {n : ℕ} (f : CircleCochain G n) : Prop :=
  inhomogeneousCochains.d (circleCoefficients G) n f = 0

/-- The labels of the edges `[0 1]`, `[1 2]`, … of a simplex whose vertices are labelled by
`x₀, …, xₙ`: the `k`-th is `xₖ xₖ₊₁⁻¹`, unchanged if all vertex labels are multiplied on the right
by one element. -/
def edgeLabels {n : ℕ} (x : Fin (n + 1) → G) : Fin n → G :=
  fun k ↦ x k.castSucc * (x k.succ)⁻¹

theorem edgeLabels_mul_right {n : ℕ} (x : Fin (n + 1) → G) (g : G) :
    edgeLabels (fun i ↦ x i * g) = edgeLabels x := by
  funext k
  simp [edgeLabels, mul_assoc]

namespace PrincipalBundle

variable {X : Type} [TopologicalSpace X] (P : PrincipalBundle G X)

/-- An equivariant labelling of the total space by `G`. Restricted to the vertices of simplices it
is a classifying map from the singular simplices of `P` to the total space of the simplicial
classifying space of `G`, whose simplices are the tuples of elements of `G`. -/
def IsLabelling (ψ : P.TotalSpace → G) : Prop :=
  ∀ (g : G) (p : P.TotalSpace), ψ (MulOpposite.op g • p) = ψ p * g

theorem exists_isLabelling : ∃ ψ, P.IsLabelling ψ := by
  have hq := P.isQuotientCoveringMap
  have := hq.isCancelSMul
  obtain ⟨s, hs⟩ := hq.surjective.hasRightInverse
  have h : ∀ p : P.TotalSpace, ∃ a : Gᵐᵒᵖ, a • s (P.proj p) = p := fun p ↦
    hq.apply_eq_iff_mem_orbit.mp (hs (P.proj p)).symm
  choose a ha using h
  refine ⟨fun p ↦ (a p).unop, fun g p ↦ ?_⟩
  have : a (MulOpposite.op g • p) = MulOpposite.op g * a p := by
    refine IsCancelSMul.right_cancel _ _ (s (P.proj p)) ?_
    rw [mul_smul, ha p]
    nth_rw 1 [← P.proj_smul (MulOpposite.op g) p]
    exact ha _
  simp [this]

variable {n : ℕ}

theorem exists_lift (σ : SingularSimplex X n) :
    ∃ τ : SingularSimplex P.TotalSpace n, ∀ t, P.proj (τ t) = σ t := by
  obtain ⟨p, hp⟩ := P.isQuotientCoveringMap.surjective (σ (simplexVertex 0))
  obtain ⟨τ, ⟨-, hτ⟩, -⟩ :=
    P.isCoveringMap.existsUnique_continuousMap_lifts σ (simplexVertex 0) p hp
  exact ⟨τ, congrFun hτ⟩

/-- A lift of a singular simplex of the base to the total space. -/
def lift (σ : SingularSimplex X n) : SingularSimplex P.TotalSpace n :=
  (P.exists_lift σ).choose

theorem proj_lift (σ : SingularSimplex X n) (t) : P.proj (P.lift σ t) = σ t :=
  (P.exists_lift σ).choose_spec t

/-- Any two lifts of a simplex differ by one element of the group. -/
theorem exists_smul_lift {σ : SingularSimplex X n} {τ : SingularSimplex P.TotalSpace n}
    (h : ∀ t, P.proj (τ t) = σ t) : ∃ g : Gᵐᵒᵖ, ∀ t, τ t = g • P.lift σ t := by
  have hq := P.isQuotientCoveringMap
  obtain ⟨g, hg : g • P.lift σ (simplexVertex 0) = τ (simplexVertex 0)⟩ :=
    hq.apply_eq_iff_mem_orbit.mp ((h _).trans (P.proj_lift σ (simplexVertex 0)).symm)
  refine ⟨g, congrFun (P.isCoveringMap.eq_of_comp_eq τ.continuous
    ((hq.continuous_const_smul g).comp (P.lift σ).continuous) (funext fun t ↦ ?_)
    (simplexVertex 0) hg.symm)⟩
  simp [Function.comp_apply, h, P.proj_smul, P.proj_lift]

/-- The pullback of an inhomogeneous cochain along the bundle, as a function of singular simplices
of the base: its value at the labels of the edges of any lift. -/
def pullbackCochain (f : CircleCochain G n) (ψ : P.TotalSpace → G) (σ : SingularSimplex X n) :
    Additive Circle :=
  f (edgeLabels fun i ↦ ψ (P.lift σ (simplexVertex i)))

theorem pullbackCochain_eq (f : CircleCochain G n) {ψ : P.TotalSpace → G} (hψ : P.IsLabelling ψ)
    {σ : SingularSimplex X n} {τ : SingularSimplex P.TotalSpace n}
    (h : ∀ t, P.proj (τ t) = σ t) :
    P.pullbackCochain f ψ σ = f (edgeLabels fun i ↦ ψ (τ (simplexVertex i))) := by
  obtain ⟨g, hg⟩ := P.exists_smul_lift h
  have : (fun i ↦ ψ (τ (simplexVertex i))) =
      fun i ↦ ψ (P.lift σ (simplexVertex i)) * g.unop := by
    funext i
    rw [hg, ← MulOpposite.op_unop g]
    exact hψ _ _
  rw [this, edgeLabels_mul_right]
  rfl

/-- The pullback cochain extended linearly to chains of the base. -/
def pullbackEval (f : CircleCochain G n) (ψ : P.TotalSpace → G) :
    singularChains X n →+ Additive Circle :=
  evalChain (P.pullbackCochain f ψ)

end PrincipalBundle

end Canon.FiniteGauge

end
