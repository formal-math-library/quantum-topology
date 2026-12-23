import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.CircleWinding
import Canon.Other.Proofs.Lemmas.Topology.HomologicalLogarithm
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityIso
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FirstCohomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.GermExtension
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.CoefficientSequence
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.RelativeVanishing
import Mathlib.Analysis.Complex.Tietze

/-!
# Homology of the complement of a circle in a space without first homology

Let `Y` be compact, Hausdorff and path connected with every integral one-cycle a boundary and let
`K` be a circle in it with small acyclic pairs, whose complement is dual, by capping with a cycle
of degree three, to its cochains that are locally zero at `K`; in the use a knot in an integral
homology sphere. Those cochains have no cohomology in degrees zero and one, and the coboundary of
an extension of the winding cocycle of `K` has infinite order in degree two. So the complement has
no homology in degrees two and three and a one-cycle of infinite order.

## Main results

* `Canon.subsingleton_homology_compl_circle`
* `Canon.exists_cycle_infinite_order_compl_circle`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {Y : Type} [TopologicalSpace Y] {R : Type} [CommRing R] {K : Set Y}

/-- A zero-cocycle takes one value on a path component. -/
lemma zeroCocycle_apply_eq {g : SingularSimplex Y 0 → R}
    (hg : (EdgeTwist.trivial Y R).coboundary 0 g = 0) {x y : Y} (h : Joined x y) :
    g (ContinuousMap.const _ y) = g (ContinuousMap.const _ x) := by
  have h' := (EdgeTwist.trivial Y R).linearCombination_boundary g
    (single (Hurewicz.pathSimplex h.somePath) 1)
  rw [trivial_boundary_pathSimplex, hg, map_sub, linearCombination_single, linearCombination_single,
    one_smul, one_smul, linearCombination_single, Pi.zero_apply, smul_zero, sub_eq_zero] at h'
  exact h'

section Vanishing

variable [T2Space Y] [PathConnectedSpace Y] (hK : IsCompact K) {x₀ : Y} (hx₀ : x₀ ∈ K)
include hK hx₀

/-- A zero-cocycle of the complement locally zero at a nonempty compact set vanishes. -/
theorem eq_zero_of_locallyZero_compl {φ : SingularSimplex ↥Kᶜ 0 → R}
    (hφ : φ ∈ locallyZero R (subtypeInclusion Kᶜ) K 0)
    (hd : (EdgeTwist.trivial ↥Kᶜ R).coboundary 0 φ = 0) : φ = 0 := by
  obtain ⟨c, hc, hcφ⟩ := (EdgeTwist.trivial Y R).exists_cocycle_sub_mem_locallyZero
    (f := ContinuousMap.id Y) (fun _ ↦ mem_univ _)
    (coboundary_extendCochain_mem_locallyZero hK.isClosed hφ hd)
  obtain rfl : extendCochain Kᶜ φ = c :=
    sub_eq_zero.1 (eq_zero_of_mem_locallyZero (K := univ) (fun _ ↦ mem_univ _) hcφ)
  refine funext fun τ ↦ ?_
  obtain ⟨U, hU, hU'⟩ := extendCochain_mem_locallyZero hφ x₀ hx₀
  rw [← extendCochain_incl Kᶜ φ τ, eq_const_vertex ((subtypeInclusion Kᶜ).comp τ),
    zeroCocycle_apply_eq hc (PathConnectedSpace.joined x₀ _),
    hU' _ (by rintro _ ⟨t, rfl⟩; exact mem_of_mem_nhds hU)]
  rfl

variable (hH : ∀ z : TwistedChains Y R 1, (EdgeTwist.trivial Y R).boundary 0 z = 0 →
  ∃ w, (EdgeTwist.trivial Y R).boundary 1 w = z)
include hH

/-- When every one-cycle bounds, a one-cocycle of the complement of a path-connected compact set
locally zero at it is the coboundary of such a cochain. -/
theorem exists_locallyZero_coboundary_eq_compl (hpair : HasAcyclicPairs R K)
    (hKc : IsPathConnected K) {φ : SingularSimplex ↥Kᶜ 1 → R}
    (hφ : φ ∈ locallyZero R (subtypeInclusion Kᶜ) K 1)
    (hd : (EdgeTwist.trivial ↥Kᶜ R).coboundary 1 φ = 0) :
    ∃ ψ ∈ locallyZero R (subtypeInclusion Kᶜ) K 0,
      (EdgeTwist.trivial ↥Kᶜ R).coboundary 0 ψ = φ := by
  obtain ⟨c, hc, hcφ⟩ := (EdgeTwist.trivial Y R).exists_cocycle_sub_mem_locallyZero
    (f := ContinuousMap.id Y) (fun _ ↦ mem_univ _)
    (coboundary_extendCochain_mem_locallyZero hK.isClosed hφ hd)
  obtain ⟨g, rfl⟩ := exists_coboundary_eq_of_boundary_surjective hH hc
  have hgK : (EdgeTwist.trivial Y R).coboundary 0 g ∈
      locallyZero R (ContinuousMap.id Y) K 1 := by
    simpa using sub_mem (extendCochain_mem_locallyZero hφ)
      (locallyZero_anti (subset_univ K) hcφ)
  set h : SingularSimplex Y 0 → R := fun τ ↦ g τ - g (ContinuousMap.const _ x₀)
  have hh : (EdgeTwist.trivial Y R).coboundary 0 h = (EdgeTwist.trivial Y R).coboundary 0 g :=
    funext fun σ ↦ by
      simp [h, EdgeTwist.coboundary_apply, EdgeTwist.trivial, EdgeTwist.height, EdgeTwist.segment,
        Fin.sum_univ_two]
      ring
  have hres : (fun τ ↦ h ((subtypeInclusion K).comp τ)) ∈
      locallyZero R (subtypeInclusion K) K 0 := by
    have hd' : (EdgeTwist.trivial K R).coboundary 0 (fun τ ↦ g ((subtypeInclusion K).comp τ)) ∈
        locallyZero R (subtypeInclusion K) K 1 := by
      have := comp_mem_locallyZero (f' := subtypeInclusion K) (subtypeInclusion K) rfl hgK
      rwa [← EdgeTwist.coboundary_comap] at this
    obtain ⟨e, he, hge⟩ := (EdgeTwist.trivial K R).exists_cocycle_sub_mem_locallyZero
      (fun y : K ↦ y.2) hd'
    have hge' := sub_eq_zero.1 (eq_zero_of_mem_locallyZero (fun y : K ↦ y.2) hge)
    have : PathConnectedSpace K := isPathConnected_iff_pathConnectedSpace.1 hKc
    convert zero_mem (locallyZero R (subtypeInclusion K) K 0) with τ
    have h₁ := zeroCocycle_apply_eq he (PathConnectedSpace.joined (⟨x₀, hx₀⟩ : K)
      (τ (simplexVertex 0)))
    rw [← eq_const_vertex, ← hge'] at h₁
    exact sub_eq_zero.2 h₁
  have hloc : h ∈ locallyZero R (ContinuousMap.id Y) K 0 :=
    isGermNull_of_restrict_mem_locallyZero hK hpair hx₀ hres (by rwa [hh])
  exact exists_locallyZero_coboundary_eq_of_extend hd hloc (by rwa [hh])

end Vanishing

section InfiniteOrder

/-- The integral cocycle of the winding of a nowhere zero function: the increase of its logarithm
beyond the difference of the principal values at the ends, in turns. -/
lemma exists_winding_cocycle (a : C(Y, {z : ℂ // z ≠ 0})) :
    ∃ ψ : SingularSimplex Y 1 → ℤ, (EdgeTwist.trivial Y ℤ).coboundary 1 ψ = 0 ∧
      ∀ (x : Y) (p : Path x x) (L : C(stdSimplex ℝ (Fin 2), ℂ)) (m : ℤ),
        (∀ q, Complex.exp (L q) = a (Hurewicz.pathSimplex p q)) →
        L (simplexVertex 1) - L (simplexVertex 0) = m * (2 * Real.pi * Complex.I) →
        ψ (Hurewicz.pathSimplex p) = m := by
  have hex : ∀ σ : SingularSimplex Y 1, ∃ m : ℤ,
      logIncrement a σ 0 1 - (Complex.log (a (σ (simplexVertex 1))) -
        Complex.log (a (σ (simplexVertex 0)))) = m * (2 * Real.pi * Complex.I) := fun σ ↦ by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (logIncrement a σ 0 1 -
        (Complex.log (a (σ (simplexVertex 1))) - Complex.log (a (σ (simplexVertex 0))))) = 1 by
      rw [logIncrement, Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, exp_simplexLog,
        exp_simplexLog, Complex.exp_log (a _).2, Complex.exp_log (a _).2]
      exact div_self (div_ne_zero (a _).2 (a _).2))
    exact ⟨m, hm⟩
  choose ψ hψ using hex
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨ψ, funext fun σ ↦ ?_, fun x p L m hL hm ↦ ?_⟩
  · rw [EdgeTwist.coboundary_apply]
    show ∑ i : Fin 3, _ = _
    simp only [EdgeTwist.trivial, EdgeTwist.height, EdgeTwist.segment, Units.val_one, mul_one,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul,
      neg_one_mul, even_two.neg_one_pow, Pi.zero_apply]
    refine Int.cast_injective (α := ℂ) ((mul_left_inj' hpi).1 ?_)
    have hv : ∀ (i : Fin 3) (j : Fin 2),
        (SingularSimplex.face σ i) (simplexVertex j) = σ (simplexVertex (i.succAbove j)) :=
      fun i j ↦ congrArg σ (stdSimplex.map_vertex _ _)
    push_cast
    rw [add_mul, add_mul, neg_mul, ← hψ, ← hψ, ← hψ]
    rw [logIncrement_face, logIncrement_face, logIncrement_face]
    simp only [hv, Fin.succAbove, Fin.lt_def, logIncrement]
    simp
    ring
  · have h := hψ (Hurewicz.pathSimplex p)
    have e1 : Hurewicz.pathSimplex p (simplexVertex 1) = x := by
      simp [Hurewicz.pathSimplex, simplexVertex, stdSimplex.vertex]
    have e0 : Hurewicz.pathSimplex p (simplexVertex 0) = x := by
      simp [Hurewicz.pathSimplex, simplexVertex, stdSimplex.vertex]
    rw [logIncrement_eq a _ L hL, hm, e0, e1, sub_self, sub_zero] at h
    exact_mod_cast (mul_left_injective₀ hpi h).symm

/-- A closed circle in a normal space has a neighbourhood with an integral one-cocycle of value one
on a loop of the circle. -/
lemma exists_cocycle_near_circle [NormalSpace Y] (hK : IsClosed K) (e : K ≃ₜ Circle) :
    ∃ (U : Set Y) (w : SingularSimplex U 1 → ℤ) (x : Y) (p : Path x x), IsOpen U ∧ K ⊆ U ∧
      (EdgeTwist.trivial U ℤ).coboundary 1 w = 0 ∧ range p ⊆ K ∧
      extendCochain U w (Hurewicz.pathSimplex p) = 1 := by
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hK
    (⟨fun y ↦ (e y : ℂ), by fun_prop⟩ : C(K, ℂ))
  have hfe : ∀ y : K, f y = (e y : ℂ) := fun y ↦ DFunLike.congr_fun hf y
  let U : Set Y := f ⁻¹' {z | z ≠ 0}
  have hKU : K ⊆ U := fun y hy ↦ by
    show f y ≠ 0
    rw [hfe ⟨y, hy⟩]
    exact Circle.coe_ne_zero _
  let a : C(U, {z : ℂ // z ≠ 0}) := ⟨fun y ↦ ⟨f y, y.2⟩, by fun_prop⟩
  obtain ⟨w, hw, hwp⟩ := exists_winding_cocycle a
  let q : Path (e.symm 1) (e.symm 1) := (Circle.powerLoop 1).map e.symm.continuous
  let p : Path (e.symm 1 : Y) (e.symm 1 : Y) := q.map continuous_subtype_val
  have hp : range p ⊆ K := by rintro _ ⟨t, rfl⟩; exact (q t).2
  let pU : Path (⟨_, hKU (e.symm 1).2⟩ : U) ⟨_, hKU (e.symm 1).2⟩ :=
    q.map (f := fun y : K ↦ (⟨y, hKU y.2⟩ : U)) (by fun_prop)
  refine ⟨U, w, _, p, isOpen_ne.preimage f.continuous, hKU, hw, hp, ?_⟩
  rw [show Hurewicz.pathSimplex p = (subtypeInclusion U).comp (Hurewicz.pathSimplex pU) from rfl,
    extendCochain_incl]
  refine hwp _ pU ⟨fun s ↦ 2 * Real.pi * Complex.I * (stdSimplexHomeomorphUnitInterval s : ℝ),
    by fun_prop⟩ 1 (fun s ↦ ?_) ?_
  · set t := stdSimplexHomeomorphUnitInterval s with ht
    show Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) = f (q t : Y)
    rw [hfe, show e (q t) = Circle.powerLoop 1 t from e.apply_symm_apply _,
      show Circle.powerLoop 1 t = Circle.exp (2 * Real.pi * ((1 : ℤ) : ℝ) * t) from rfl,
        Circle.coe_exp]
    push_cast
    ring_nf
  · simp [simplexVertex, stdSimplex.vertex]

variable [T2Space Y] (hK : IsCompact K)
  (hH : ∀ z : TwistedChains Y ℤ 1, (EdgeTwist.trivial Y ℤ).boundary 0 z = 0 →
    ∃ w, (EdgeTwist.trivial Y ℤ).boundary 1 w = z)
include hK hH

/-- The coboundary of an extension of a cocycle near `K` of value one on a loop of `K` has
infinite order among the cocycles of the complement locally zero at `K`. -/
theorem exists_locallyZero_cocycle_infinite_order {U : Set Y} (hU : IsOpen U) (hKU : K ⊆ U)
    {w : SingularSimplex U 1 → ℤ} (hw : (EdgeTwist.trivial U ℤ).coboundary 1 w = 0) {x : Y}
    {p : Path x x} (hp : range p ⊆ K) (hwp : extendCochain U w (Hurewicz.pathSimplex p) = 1) :
    ∃ c ∈ locallyZero ℤ (subtypeInclusion Kᶜ) K 2,
      (EdgeTwist.trivial ↥Kᶜ ℤ).coboundary 2 c = 0 ∧
        ∀ m : ℤ, ∀ χ ∈ locallyZero ℤ (subtypeInclusion Kᶜ) K 1,
          (EdgeTwist.trivial ↥Kᶜ ℤ).coboundary 1 χ = m • c → m = 0 := by
  set ψ := extendCochain U w with hψ
  have hψd : (EdgeTwist.trivial Y ℤ).coboundary 1 ψ ∈
      locallyZero ℤ (ContinuousMap.id Y) K 2 := fun y hy ↦ by
    refine ⟨U, hU.mem_nhds (hKU hy), fun σ hσ ↦ ?_⟩
    let τ : SingularSimplex U 2 := ⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    have h := congrFun ((EdgeTwist.trivial Y ℤ).coboundary_comap (subtypeInclusion U) ψ) τ
    simp only [hψ, extendCochain_incl] at h
    exact h.symm.trans (congrFun hw τ)
  let c : SingularSimplex ↥Kᶜ 2 → ℤ := fun τ ↦
    (EdgeTwist.trivial Y ℤ).coboundary 1 ψ ((subtypeInclusion Kᶜ).comp τ)
  have hc : (EdgeTwist.trivial ↥Kᶜ ℤ).coboundary 2 c = 0 :=
    funext fun τ ↦ (congrFun ((EdgeTwist.trivial Y ℤ).coboundary_comap (subtypeInclusion Kᶜ)
      ((EdgeTwist.trivial Y ℤ).coboundary 1 ψ)) τ).trans
      (congrFun ((EdgeTwist.trivial Y ℤ).coboundary_coboundary ψ) _)
  refine ⟨c, comp_mem_locallyZero _ rfl hψd, hc, fun m χ hχ hχd ↦ ?_⟩
  set η := m • ψ - extendCochain Kᶜ χ
  have hη : (EdgeTwist.trivial Y ℤ).coboundary 1 η ∈
      locallyZero ℤ (ContinuousMap.id Y) univ 2 := fun y _ ↦ by
    by_cases hy : y ∈ K
    · exact (show (EdgeTwist.trivial Y ℤ).coboundary 1 η ∈ locallyZero ℤ _ K 2 by
        rw [map_sub, map_smul]
        exact sub_mem (Submodule.smul_mem _ m hψd) (coboundary_mem_locallyZero _
          (extendCochain_mem_locallyZero hχ))) y hy
    · refine ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hy, fun σ hσ ↦ ?_⟩
      let τ : SingularSimplex ↥Kᶜ 2 := ⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
      have h := congrFun ((EdgeTwist.trivial Y ℤ).coboundary_comap (subtypeInclusion Kᶜ)
        (extendCochain Kᶜ χ)) τ
      simp only [extendCochain_incl] at h
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, sub_eq_zero]
      exact (congrFun hχd τ).symm.trans h
  obtain ⟨d, hd, hdη⟩ := (EdgeTwist.trivial Y ℤ).exists_cocycle_sub_mem_locallyZero
    (f := ContinuousMap.id Y) (fun _ ↦ mem_univ _) hη
  have hdψ : m • ψ - d ∈ locallyZero ℤ (ContinuousMap.id Y) K 1 := by
    have := add_mem (extendCochain_mem_locallyZero hχ) (locallyZero_anti (subset_univ K) hdη)
    convert this using 1
    simp only [η]
    abel
  have hcoc : ∀ g : SingularSimplex Y 1 → ℤ,
      (EdgeTwist.trivial Y ℤ).coboundary 1 g ∈ locallyZero ℤ (ContinuousMap.id Y) K 2 →
      (EdgeTwist.trivial K ℤ).coboundary 1 (fun τ ↦ g ((subtypeInclusion K).comp τ)) ∈
        locallyZero ℤ (subtypeInclusion K) K 2 := fun g hg ↦ by
    have := comp_mem_locallyZero (f' := subtypeInclusion K) (subtypeInclusion K) rfl hg
    rwa [← EdgeTwist.coboundary_comap] at this
  let qK : Path (⟨x, hp ⟨0, p.source⟩⟩ : K) ⟨x, hp ⟨0, p.source⟩⟩ :=
    { toFun := fun t ↦ ⟨p t, hp ⟨t, rfl⟩⟩
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  set g : SingularSimplex K 1 → ℤ := fun τ ↦ (m • ψ - d) ((subtypeInclusion K).comp τ)
  have hg : g ∈ locallyZero ℤ (subtypeInclusion K) K 1 := comp_mem_locallyZero _ rfl hdψ
  have hgd : (EdgeTwist.trivial K ℤ).coboundary 1 g = 0 := funext fun τ ↦ by
    let τU : SingularSimplex U 2 :=
      ⟨fun t ↦ ⟨τ t, hKU (τ t).2⟩, (continuous_subtype_val.comp τ.continuous).subtype_mk _⟩
    refine (congrFun ((EdgeTwist.trivial Y ℤ).coboundary_comap (subtypeInclusion K) (m • ψ - d))
      τ).trans ?_
    rw [map_sub, map_smul, hd, sub_zero, Pi.smul_apply, Pi.zero_apply]
    have h := congrFun ((EdgeTwist.trivial Y ℤ).coboundary_comap (subtypeInclusion U) ψ) τU
    simp only [hψ, extendCochain_incl] at h
    rw [show (subtypeInclusion K).comp τ = (subtypeInclusion U).comp τU from rfl]
    exact smul_eq_zero_of_right _ (h.symm.trans (congrFun hw τU))
  obtain ⟨ξ, -, hξ⟩ := (EdgeTwist.trivial K ℤ).exists_locallyZero_coboundary_eq
    (fun y : K ↦ y.2) hg hgd
  have hval : g (Hurewicz.pathSimplex qK) = 0 := by
    have h := (EdgeTwist.trivial K ℤ).linearCombination_boundary ξ
      (single (Hurewicz.pathSimplex qK) 1)
    rw [trivial_boundary_pathSimplex, sub_self, map_zero, hξ, linearCombination_single,
      one_smul] at h
    exact h.symm
  have hdp : d (Hurewicz.pathSimplex p) = 0 := by
    obtain ⟨v, hv⟩ := hH (single (Hurewicz.pathSimplex p) 1)
      (by rw [trivial_boundary_pathSimplex, sub_self])
    have h := (EdgeTwist.trivial Y ℤ).linearCombination_boundary d v
    rw [hv, hd, linearCombination_single, one_smul] at h
    simpa [linearCombination_apply] using h
  have : g (Hurewicz.pathSimplex qK) = m := by
    show (m • ψ - d) (Hurewicz.pathSimplex p) = m
    rw [Pi.sub_apply, Pi.smul_apply, hwp, hdp, sub_zero, smul_eq_mul, mul_one]
  exact this.symm.trans hval

end InfiniteOrder

section Complement

variable [T2Space Y] [CompactSpace Y] [PathConnectedSpace Y] {μ : TwistedChains Y ℤ 3}
  (e : K ≃ₜ Circle) (hW : IsOpen Kᶜ)
  (hμ : (EdgeTwist.trivial Y ℤ).boundary 2 μ ∈ twistedWithin ℤ (∅ : Set Y) 2)
  (hac : ((EdgeTwist.trivial ↥Kᶜ ℤ).capTheory μ hW hμ).IsAcyclicOn univ)
  (hH : ∀ z : TwistedChains Y ℤ 1, (EdgeTwist.trivial Y ℤ).boundary 0 z = 0 →
    ∃ w, (EdgeTwist.trivial Y ℤ).boundary 1 w = z)
include e hac hH

/-- The complement of a circle has no homology in degrees two and three. -/
theorem subsingleton_homology_compl_circle (hpair : HasAcyclicPairs ℤ K) {j : ℕ} (hj : 2 ≤ j)
    (hj' : j ≤ 3) : Subsingleton ((EdgeTwist.trivial ↥Kᶜ ℤ).Homology univ j) := by
  have hx₀ : (e.symm 1 : Y) ∈ K := (e.symm 1).2
  have hKc : IsPathConnected K := isPathConnected_iff_pathConnectedSpace.2
    (e.symm.surjective.pathConnectedSpace e.symm.continuous)
  have hsub : Subsingleton ((EdgeTwist.trivial ↥Kᶜ ℤ).SupportedCohomology (3 - j)) := by
    refine subsingleton_of_forall_eq 0 fun a ↦ ?_
    obtain ⟨⟨φ, hφ, hd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [Submodule.Quotient.mk_eq_zero]
    show φ ∈ (EdgeTwist.trivial ↥Kᶜ ℤ).supportedCoboundaries (3 - j)
    rw [EdgeTwist.trivial_inv, SetLike.mem_coe, LinearMap.mem_ker] at hd
    rw [SetLike.mem_coe, compl_compl] at hφ
    obtain rfl | rfl : j = 3 ∨ j = 2 := by omega
    · exact (Submodule.mem_bot ℤ).2 (eq_zero_of_locallyZero_compl
        (isOpen_compl_iff.1 hW).isCompact hx₀ hφ hd)
    · obtain ⟨ψ, hψ, rfl⟩ :=
        exists_locallyZero_coboundary_eq_compl (isOpen_compl_iff.1 hW).isCompact hx₀ hH hpair hKc hφ
          hd
      exact ⟨ψ, (compl_compl K).symm ▸ hψ, by rw [EdgeTwist.trivial_inv]⟩
  have h := ((EdgeTwist.trivial ↥Kᶜ ℤ).capHomology_bijective hW hμ hac
    (show 3 - j + j = 2 + 1 by omega)).2.subsingleton
  rw [preimage_empty] at h
  exact ((EdgeTwist.trivial ↥Kᶜ ℤ).homologyEquivEmpty univ j).injective.subsingleton

omit [PathConnectedSpace Y] in
/-- The complement of a circle has a one-cycle no positive multiple of which bounds. -/
theorem exists_cycle_infinite_order_compl_circle :
    ∃ z : TwistedChains ↥Kᶜ ℤ 1, (EdgeTwist.trivial ↥Kᶜ ℤ).boundary 0 z = 0 ∧
      ∀ (m : ℤ) (w : TwistedChains ↥Kᶜ ℤ 2),
        (EdgeTwist.trivial ↥Kᶜ ℤ).boundary 1 w = m • z → m = 0 := by
  obtain ⟨U, w, x, p, hU, hKU, hw, hp, hwp⟩ := exists_cocycle_near_circle (isOpen_compl_iff.1 hW) e
  obtain ⟨c, hc, hcd, hord⟩ :=
    exists_locallyZero_cocycle_infinite_order (isOpen_compl_iff.1 hW).isCompact hH hU hKU hw hp hwp
  have hcs : c ∈ (EdgeTwist.trivial ↥Kᶜ ℤ).supportedCocycles 2 :=
    ⟨(compl_compl K).symm ▸ hc, by rw [EdgeTwist.trivial_inv]; exact hcd⟩
  let F := (EdgeTwist.trivial ↥Kᶜ ℤ).capHomology hW hμ (show 2 + 1 = 2 + 1 from rfl)
  obtain ⟨⟨z, hz⟩, hz'⟩ := relClass_surjective (F (Submodule.Quotient.mk ⟨c, hcs⟩))
  refine ⟨z, ?_, fun m v hv ↦ ?_⟩
  · have h : (EdgeTwist.trivial ↥Kᶜ ℤ).boundary 0 z ∈
        twistedWithin ℤ (Subtype.val ⁻¹' (∅ : Set Y) : Set ↥Kᶜ) 0 := hz.2
    rwa [preimage_empty, twistedWithin_empty, Submodule.mem_bot] at h
  · have h0 : F (m • Submodule.Quotient.mk ⟨c, hcs⟩) = 0 := by
      rw [map_smul, ← hz', ← map_smul]
      refine relClass_eq_zero.2 ⟨v, twistedWithin_univ (R := ℤ).ge trivial, ?_⟩
      rw [Submodule.coe_smul, hv, sub_self]
      exact zero_mem _
    rw [← map_zero F] at h0
    have h1 := ((EdgeTwist.trivial ↥Kᶜ ℤ).capHomology_bijective hW hμ hac rfl).1 h0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨χ, hχ, hχd⟩ :=
      (show m • c ∈ (EdgeTwist.trivial ↥Kᶜ ℤ).supportedCoboundaries 2 from h1)
    rw [EdgeTwist.trivial_inv] at hχd
    rw [SetLike.mem_coe, compl_compl] at hχ
    exact hord m χ hχ hχd

end Complement

end Canon
