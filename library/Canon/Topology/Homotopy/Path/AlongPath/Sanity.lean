import Canon.Topology.Homotopy.Path.AlongPath
import Mathlib.SetTheory.Cardinal.Finite

universe u v

open CategoryTheory Limits Simplicial unitInterval

namespace ZerothHomotopy.Sanity

/-- `π₀(S⁰)` has exactly two elements, for the 0-sphere `S⁰ = {-1, 1}`, the unit sphere
of `ℝ` with the subspace topology. Catches a `π₀` that collapses components (connected
components of a totally disconnected space are fine, but a one-point quotient is not).
Catalogue: ht-not-set-of-path-components. -/
theorem card_sphere_zero : Nat.card (ZerothHomotopy (Metric.sphere (0 : ℝ) 1)) = 2 := by
  let pos : Metric.sphere (0 : ℝ) 1 := ⟨1, by rw [Metric.mem_sphere, Real.dist_eq]; simp⟩
  let neg : Metric.sphere (0 : ℝ) 1 := ⟨-1, by rw [Metric.mem_sphere, Real.dist_eq]; simp⟩
  let φ : Bool → ZerothHomotopy (Metric.sphere (0 : ℝ) 1) :=
    fun b ↦ ZerothHomotopy.mk (if b then pos else neg)
  have hne : ZerothHomotopy.mk neg ≠ ZerothHomotopy.mk pos := by
    intro h
    have hj : Joined neg pos := Quotient.exact h
    let γ := hj.somePath
    have hγ : Continuous fun t : I ↦ ((γ t : Metric.sphere (0 : ℝ) 1) : ℝ) :=
      continuous_subtype_val.comp γ.continuous
    have h0 : (0 : ℝ) ∈ Set.Icc ((γ 0 : Metric.sphere (0 : ℝ) 1) : ℝ) (γ 1 : ℝ) := by
      simp [γ, neg, pos]
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hγ h0
    have hm := (γ t).2
    rw [Metric.mem_sphere, Real.dist_eq, sub_zero] at hm
    simp only at ht
    rw [ht] at hm
    simp at hm
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      cases a <;> cases b
      · rfl
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · rfl
    · intro z
      induction z using Quotient.inductionOn with
      | h x =>
        have hx : |(x : ℝ)| = 1 := by
          have h := x.2
          rw [Metric.mem_sphere, Real.dist_eq, sub_zero] at h
          exact h
        rcases (abs_eq zero_le_one).1 hx with h | h
        · exact ⟨true, congrArg ZerothHomotopy.mk (Subtype.ext h.symm)⟩
        · exact ⟨false, congrArg ZerothHomotopy.mk (Subtype.ext h.symm)⟩
  rw [← Nat.card_eq_of_bijective φ hbij, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Degenerate: `π₀(∅) = ∅`. Catches a `π₀` that adjoins a base class (reduced `π₀`).
Catalogue: ht-not-set-of-path-components. -/
theorem isEmpty_empty : IsEmpty (ZerothHomotopy Empty) :=
  ⟨fun z ↦ Quotient.inductionOn z fun x ↦ x.elim⟩

end ZerothHomotopy.Sanity

namespace ContinuousMap.Sanity

/-- The path `t ↦ t` from `0` to `1` in `ℝ`. -/
def inclPath : Path (0 : ℝ) 1 where
  toFun t := t
  continuous_toFun := continuous_subtype_val
  source' := rfl
  target' := rfl

/-- The constant maps of a point at `0` and at `1` in `ℝ` are freely homotopic along the
path `t ↦ t`. Catches a track that runs backwards (`F (t, x₀) = u (1 - t)`) or a relation that
forces the track to be constant (based homotopy for every `u`).
Catalogue: ht-def-freely-homotopic-along-a-path. -/
theorem homotopicAlongPath_const_inclPath :
    HomotopicAlongPath () (ContinuousMap.const Unit (0 : ℝ)) (ContinuousMap.const Unit 1)
      inclPath := by
  refine ⟨{ toFun := fun p ↦ (p.1 : ℝ)
            continuous_toFun := continuous_subtype_val.comp continuous_fst
            map_zero_left := fun _ ↦ rfl
            map_one_left := fun _ ↦ rfl }, fun t ↦ ?_⟩
  rfl

/-- Degenerate: for `X` a point, any two maps are homotopic along every path between their
values (the homotopy is the path itself). Catches a reversed track or a relation that ignores
the path's interior only at the wrong time parameter.
Catalogue: ht-def-freely-homotopic-along-a-path. -/
theorem homotopicAlongPath_point {Y : Type v} [TopologicalSpace Y] (f₀ f₁ : C(Unit, Y))
    (u : Path (f₀ ()) (f₁ ())) : HomotopicAlongPath () f₀ f₁ u :=
  ⟨{ toFun := fun p ↦ u p.1
     continuous_toFun := u.continuous.comp continuous_fst
     map_zero_left := fun _ ↦ u.source
     map_one_left := fun _ ↦ u.target }, fun _ ↦ rfl⟩

/-- Agreement: two maps agreeing at `x₀` are homotopic along the constant path at `f₀ x₀` iff
they are based homotopic (homotopic rel `{x₀}`, Mathlib's `HomotopicRel`). Catches a track
checked only at the ends `t = 0, 1` (plain free homotopy).
Catalogue: ht-def-freely-homotopic-along-a-path. -/
theorem homotopicAlongPath_refl_iff_homotopicRel {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (x₀ : X) (f₀ f₁ : C(X, Y)) (h : f₀ x₀ = f₁ x₀) :
    HomotopicAlongPath x₀ f₀ f₁ ((Path.refl (f₀ x₀)).cast rfl h.symm) ↔
      f₀.HomotopicRel f₁ {x₀} := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨{ toHomotopy := F, prop' := fun t x hx ↦ ?_ }⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simpa using hF t
  · rintro ⟨F⟩
    refine ⟨F.toHomotopy, fun t ↦ ?_⟩
    simpa using F.eq_fst t (Set.mem_singleton x₀)

end ContinuousMap.Sanity

namespace Path.Sanity

variable {X : Type u} [TopologicalSpace X]

/-- Characterisation: the boundary of a path `f`, as a singular 1-chain, is `f(1) - f(0)`
(Hatcher's orientation of `Δ¹ = I`). Catches a simplex that runs `Δ¹ → I` backwards.
Catalogue: ht-not-homologous-paths-f-g. -/
theorem ιChainComplex_toSingularSimplex_d (f : C(I, X)) :
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ (ULift.{u} ℤ))
        (toSingularSimplex f) ≫
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))).d 1 0 =
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (TopCat.toSSetObj₀Equiv.symm (f 1)) -
        (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (TopCat.toSSetObj₀Equiv.symm (f 0)) := by
  have h₀ : (TopCat.toSSet.obj (TopCat.of X)).δ 0 (toSingularSimplex f) =
      TopCat.toSSetObj₀Equiv.symm (f 1) :=
    TopCat.δ_zero_toSSetObj₁Equiv.symm _
  have h₁ : (TopCat.toSSet.obj (TopCat.of X)).δ 1 (toSingularSimplex f) =
      TopCat.toSSetObj₀Equiv.symm (f 0) :=
    TopCat.δ_one_toSSetObj₁Equiv.symm _
  rw [SSet.ιChainComplex_d (n := 0)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [h₀, h₁, sub_eq_add_neg]

/-- Degenerate: every path is homologous to itself (`f - f = 0 = ∂0`). Catches `f + g` in
place of `f - g`. Catalogue: ht-not-homologous-paths-f-g. -/
theorem homologous_refl (f : C(I, X)) : Homologous f f :=
  ⟨0, by simp⟩

/-- The constant singular 2-simplex at `x`. -/
noncomputable def constTwoSimplex (x : X) : TopCat.toSSet.obj (TopCat.of X) _⦋2⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) _).symm (ContinuousMap.const _ x)

/-- Every face of the constant 2-simplex is the constant path. -/
lemma δ_constTwoSimplex (x : X) (i : Fin 3) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (constTwoSimplex x) =
      toSingularSimplex (ContinuousMap.const I x) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) _).injective
  ext p
  rfl

/-- Test (Hatcher §2.A (i)): constant paths at any two points `x, y` are homologous, even in
different path components, since each is the boundary of the constant 2-simplex. Catches a
relation that also asks for a common endpoint or a path between the paths.
Catalogue: ht-not-homologous-paths-f-g. -/
theorem homologous_const_const (x y : X) :
    Homologous (ContinuousMap.const I x) (ContinuousMap.const I y) := by
  refine ⟨(TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (constTwoSimplex x) -
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (constTwoSimplex y), ?_⟩
  rw [Preadditive.sub_comp, SSet.ιChainComplex_d (n := 1), SSet.ιChainComplex_d (n := 1)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, δ_constTwoSimplex]
  simp

/-- Non-instance: the path `t ↦ t` from `0` to `1` in `ℝ` is not homologous to the constant
path at `0`, since their difference has boundary `[1] - [0] ≠ 0`. Catches a relation that drops
the boundary condition (every pair of paths related).
Catalogue: ht-not-homologous-paths-f-g. -/
theorem not_homologous_inclPath_const :
    ¬ Homologous (X := ℝ) ContinuousMap.Sanity.inclPath.toContinuousMap
      (ContinuousMap.const I 0) := by
  classical
  rintro ⟨c, hc⟩
  obtain ⟨e, he⟩ : ∃ e : ((TopCat.toSSet.obj (TopCat.of ℝ)).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).X 0 ⟶ ModuleCat.of ℤ (ULift.{0} ℤ),
      ∀ x, (TopCat.toSSet.obj (TopCat.of ℝ)).ιChainComplex x ≫ e =
        if x = TopCat.toSSetObj₀Equiv.symm (1 : ℝ) then 𝟙 _ else 0 :=
    ⟨_, Cofan.IsColimit.fac
      ((TopCat.toSSet.obj (TopCat.of ℝ)).isColimitChainComplexXCofan _ 0) _⟩
  have h := congrArg (· ≫ ((TopCat.toSSet.obj (TopCat.of ℝ)).chainComplex
    (ModuleCat.of ℤ (ULift.{0} ℤ))).d 1 0 ≫ e) hc
  simp only [Category.assoc, HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero,
    Preadditive.sub_comp, reassoc_of% (ιChainComplex_toSingularSimplex_d (X := ℝ)), he] at h
  simp at h
  have h1 := congrArg (fun g ↦ ModuleCat.Hom.hom g (ULift.up (1 : ℤ))) h
  exact zero_ne_one (α := ℤ) (congrArg ULift.down h1)

end Path.Sanity
