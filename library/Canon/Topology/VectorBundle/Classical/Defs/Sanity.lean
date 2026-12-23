import Canon.Topology.VectorBundle.Classical.Defs
import Mathlib.Topology.VectorBundle.Basic
import Canon.Topology.FiberBundle.Classical
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

open Bundle Set
open scoped ContinuousMap unitInterval

universe u

namespace Bundle.IsLocallyTrivialVectorBundle.Sanity

/-- Agreement: a vector bundle with constant model fibre `𝕜ⁿ` in Mathlib's sense (an `n`-plane
bundle) is a vector bundle; `n = 0`, the zero bundle, is included. -/
theorem of_vectorBundle {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] (n : ℕ)
    (E : B → Type*) [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
    [TopologicalSpace (TotalSpace (Fin n → 𝕜) E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle (Fin n → 𝕜) E] [VectorBundle 𝕜 (Fin n → 𝕜) E] :
    IsLocallyTrivialVectorBundle 𝕜 (Fin n → 𝕜) E := fun b =>
  ⟨n, trivializationAt (Fin n → 𝕜) E b, mem_baseSet_trivializationAt _ _ b,
    fun _ hx => (trivializationAt (Fin n → 𝕜) E b).linear 𝕜 hx⟩

/-- The family over the discrete space `Bool` with fibre `ℝ¹` over `true` and `ℝ⁰` over
`false`. -/
abbrev StepBundle : Bool → Type := fun b => Fin (cond b 1 0) → ℝ

/-- The embedding of the total space of `StepBundle` into `Bool × ℝ`. -/
def stepMap (p : TotalSpace ℝ StepBundle) : Bool × ℝ := (p.1, ∑ j, p.2 j)

instance : TopologicalSpace (TotalSpace ℝ StepBundle) :=
  TopologicalSpace.induced stepMap inferInstance

/-- Summing the coordinates of `v : StepBundle b` and spreading the sum back over every
coordinate returns `v` (the fibres have dimension at most `1`). -/
lemma sum_const_eq : ∀ (b : Bool) (v : StepBundle b), (fun _ => ∑ j, v j) = v
  | false, _ => funext fun i => Fin.elim0 i
  | true, v => funext fun i => (Fin.sum_univ_one (show Fin 1 → ℝ from v)).trans
      (congrArg v (Subsingleton.elim (α := Fin 1) 0 i))

/-- The embedding `stepMap` is continuous (the topology on the total space is induced by it). -/
lemma continuous_stepMap : Continuous stepMap := continuous_induced_dom

/-- The trivialization of `StepBundle` over the open point `{b}`. -/
def stepTriv (b : Bool) : Trivialization (Fin (cond b 1 0) → ℝ) (π ℝ StepBundle) where
  toFun p := (p.1, fun _ => ∑ j, p.2 j)
  invFun q := ⟨b, q.2⟩
  source := π ℝ StepBundle ⁻¹' {b}
  target := {b} ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ _ := rfl
  left_inv' := by
    rintro ⟨b', v⟩ (rfl : b' = b)
    exact congrArg (TotalSpace.mk b') (sum_const_eq b' v)
  right_inv' := by
    rintro ⟨b', w⟩ ⟨(rfl : b' = b), -⟩
    exact Prod.ext rfl (sum_const_eq b' w)
  open_source := (isOpen_discrete {b}).preimage (continuous_fst.comp continuous_stepMap)
  open_target := (isOpen_discrete {b}).prod isOpen_univ
  continuousOn_toFun :=
    ((continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)).comp
      continuous_stepMap).continuousOn
  continuousOn_invFun := by
    refine Continuous.continuousOn (continuous_induced_rng.2 ?_)
    show Continuous fun q : Bool × (Fin (cond b 1 0) → ℝ) => (b, ∑ j, q.2 j)
    exact continuous_const.prodMk
      (continuous_finsetSum (Finset.univ : Finset (Fin (cond b 1 0))) fun j _ =>
        (continuous_apply j).comp continuous_snd)
  baseSet := {b}
  open_baseSet := isOpen_discrete _
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The rank is only locally constant: the family over `Bool` with fibres `ℝ¹` over `true` and
`ℝ⁰` over `false` is a vector bundle. -/
theorem stepBundle : IsLocallyTrivialVectorBundle ℝ ℝ StepBundle := by
  intro b
  refine ⟨cond b 1 0, stepTriv b, mem_singleton b, ?_⟩
  intro x hx
  have hx : x = b := hx
  subst hx
  have h : (fun v : StepBundle x => (stepTriv x ⟨x, v⟩).2) = id :=
    funext fun v => sum_const_eq x v
  rw [h]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The line `ℝ` over a point. -/
abbrev LineOverPoint : Unit → Type := fun _ => ℝ

instance : TopologicalSpace (TotalSpace ℝ LineOverPoint) := ⊤

/-- Non-instance: a line over a point whose total space carries the indiscrete topology is not a
vector bundle, although its fibre is a one-dimensional vector space: no chart is a
homeomorphism onto `pt × ℝⁿ`. -/
theorem not_lineOverPoint_indiscrete : ¬ IsLocallyTrivialVectorBundle ℝ ℝ LineOverPoint := by
  intro h
  obtain ⟨n, e, he, -⟩ := h ()
  have hmem : ∀ v : ℝ, (⟨(), v⟩ : TotalSpace ℝ LineOverPoint) ∈ e.source :=
    fun _ => e.mem_source.2 he
  have hne : e ⟨(), (0 : ℝ)⟩ ≠ e ⟨(), (1 : ℝ)⟩ := fun heq =>
    zero_ne_one (congrArg (fun p : TotalSpace ℝ LineOverPoint => (p.2 : ℝ))
      (e.toOpenPartialHomeomorph.injOn (hmem 0) (hmem 1) heq))
  have hopen := e.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    e.open_source (isOpen_compl_singleton (x := e ⟨(), (1 : ℝ)⟩))
  rcases (TopologicalSpace.isOpen_top_iff _).1 hopen with h0 | h1
  · have h : (⟨(), (0 : ℝ)⟩ : TotalSpace ℝ LineOverPoint) ∈
        e.source ∩ e.toOpenPartialHomeomorph ⁻¹' {e ⟨(), (1 : ℝ)⟩}ᶜ := ⟨hmem 0, hne⟩
    rw [h0] at h
    exact h
  · have h : (⟨(), (1 : ℝ)⟩ : TotalSpace ℝ LineOverPoint) ∈
        e.source ∩ e.toOpenPartialHomeomorph ⁻¹' {e ⟨(), (1 : ℝ)⟩}ᶜ := h1 ▸ mem_univ _
    exact h.2 rfl

end Bundle.IsLocallyTrivialVectorBundle.Sanity

namespace IsSphericalFibration.Sanity

/-- The fibre `{a} × Y` of the projection `A × Y → A` is homeomorphic to `Y`. -/
def fstFiberHomeomorph {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] (a : A) :
    (Prod.fst ⁻¹' {a} : Set (A × Y)) ≃ₜ Y where
  toFun z := z.1.2
  invFun y := ⟨(a, y), rfl⟩
  left_inv := by
    rintro ⟨⟨a', y⟩, (rfl : a' = a)⟩
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- A point of `Sᵏ ⊆ ℝᵏ⁺¹`. -/
def spherePt (k : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  ⟨PiLp.single 2 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

/-- Agreement: the trivial sphere bundle, the projection `B × Sᵏ → B`, is a `k`-spherical
fibration. -/
theorem fst (k : ℕ) (B : Type u) [TopologicalSpace B] :
    IsSphericalFibration k
      (Prod.fst : B × Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → B) where
  continuous := continuous_fst
  isHFibration X _ f₀ H hH :=
    ⟨⟨fun y => (H y, (f₀ y.1).2), by fun_prop⟩, fun x => Prod.ext (hH x) rfl, fun _ => rfl⟩
  fiber_homotopyEquiv b := ⟨(fstFiberHomeomorph b).toHomotopyEquiv⟩

/-- Non-instance: the map from the empty space to a point is not a `k`-spherical fibration for
any `k` (its fibre is empty, not a sphere). -/
theorem not_empty (k : ℕ) : ¬ IsSphericalFibration k (fun e : Empty => e.elim : Empty → Unit) :=
  fun h => (h.fiber_homotopyEquiv ()).elim fun g => (g.invFun (spherePt k)).1.elim

/-- The unit interval with the discrete topology. -/
def DiscreteInterval : Type := I

instance : TopologicalSpace DiscreteInterval := ⊥

instance : DiscreteTopology DiscreteInterval := ⟨rfl⟩

/-- The identity `D → I`, continuous since `D` is discrete. -/
def DiscreteInterval.toI (t : DiscreteInterval) : I := t

/-- Non-instance: the projection `D × Sᵏ → I`, `D` the discrete unit interval, is not a
`k`-spherical fibration: each fibre is a copy of `Sᵏ` and the map is continuous, but the path
`t ↦ t` in `I` has no lift. -/
theorem not_discreteInterval (k : ℕ) :
    ¬ IsSphericalFibration k (fun z : DiscreteInterval ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 => z.1.toI) := by
  intro h
  obtain ⟨H', -, hp⟩ := h.isHFibration Unit
    (ContinuousMap.const _ ((show DiscreteInterval from (0 : I)), spherePt k))
    ⟨fun y => y.2, continuous_snd⟩ (fun _ => rfl)
  have hc := PreconnectedSpace.constant (inferInstance : PreconnectedSpace (Unit × I))
    (continuous_fst.comp H'.continuous) (x := ((), 0)) (y := ((), 1))
  have h0 : (H' ((), 0)).1.toI = 0 := hp ((), 0)
  have h1 : (H' ((), 1)).1.toI = 1 := hp ((), 1)
  have h01 : (0 : I) = 1 := h0.symm.trans ((congrArg DiscreteInterval.toI hc).trans h1)
  simpa using congrArg Subtype.val h01

end IsSphericalFibration.Sanity

namespace IsSphericalFibration.Sanity.SqMap

noncomputable section

/-- The punctured complex plane `ℂ \ {0}`. -/
abbrev PuncturedPlane : Type := {z : ℂ // z ≠ 0}

/-- The squaring map `z ↦ z²` of the punctured plane. -/
def squareMap (z : PuncturedPlane) : PuncturedPlane := ⟨(z : ℂ) ^ 2, pow_ne_zero 2 z.2⟩

/-- The squaring map is a (two-sheeted) covering map. -/
theorem isCoveringMap_squareMap : IsCoveringMap squareMap :=
  isCoveringMap_npow (𝕜 := ℂ) 2 two_ne_zero

/-- The `0`-sphere `S⁰ = {±1} ⊆ ℝ¹`. -/
abbrev ZeroSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1

/-- The point `±1` of `S⁰`, the sign given by a boolean. -/
def zeroSpherePt (b : Bool) : ZeroSphere :=
  ⟨EuclideanSpace.single 0 (if b then 1 else -1), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
    cases b <;> simp⟩

/-- A point of `S⁰ ⊆ ℝ¹` has coordinate `1` or `-1`. -/
lemma zeroSphere_coord (x : ZeroSphere) : x.1 0 = 1 ∨ x.1 0 = -1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs] at h
  exact (abs_eq zero_le_one).1 h

/-- `S⁰` is the two-point set `{1, -1}`. -/
def zeroSphereEquiv : ZeroSphere ≃ Bool where
  toFun x := if 0 < x.1 0 then true else false
  invFun := zeroSpherePt
  left_inv x := by
    apply Subtype.ext
    ext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rcases zeroSphere_coord x with h | h <;> simp [zeroSpherePt, h]
  right_inv b := by cases b <;> simp [zeroSpherePt]

/-- A square root of a point of the punctured plane. -/
def sqrtPt (w : PuncturedPlane) : PuncturedPlane :=
  ⟨(w : ℂ) ^ ((2 : ℕ) : ℂ)⁻¹, fun h => w.2 (by
    rw [← Complex.cpow_nat_inv_pow (w : ℂ) two_ne_zero, h, zero_pow two_ne_zero])⟩

lemma sqrtPt_sq (w : PuncturedPlane) : ((sqrtPt w : ℂ)) ^ 2 = w :=
  Complex.cpow_nat_inv_pow (w : ℂ) two_ne_zero

lemma neg_sqrtPt_ne (w : PuncturedPlane) : -(sqrtPt w : ℂ) ≠ sqrtPt w := fun h =>
  (sqrtPt w).2 (by linear_combination -h / 2)

/-- The fibre of the squaring map over `w` is the pair `{r, -r}`, `r = √w`. -/
def squareFiberEquiv (w : PuncturedPlane) : squareMap ⁻¹' {w} ≃ Bool where
  toFun z := if (z.1 : ℂ) = sqrtPt w then true else false
  invFun b := ⟨if b then sqrtPt w else ⟨-(sqrtPt w : ℂ), neg_ne_zero.2 (sqrtPt w).2⟩, by
    cases b
    · exact Subtype.ext (by simp [squareMap, sqrtPt_sq])
    · exact Subtype.ext (by simp [squareMap, sqrtPt_sq])⟩
  left_inv z := by
    obtain ⟨z, hz⟩ := z
    have hz' : (z : ℂ) ^ 2 = (sqrtPt w : ℂ) ^ 2 := by
      rw [sqrtPt_sq]; exact congrArg Subtype.val hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz' with h | h
    · apply Subtype.ext
      simp only [h, ↓reduceIte]
      exact Subtype.ext h.symm
    · apply Subtype.ext
      simp only [h, neg_sqrtPt_ne, Bool.false_eq_true, ↓reduceIte]
      exact Subtype.ext h.symm
  right_inv b := by cases b <;> simp [neg_sqrtPt_ne]

end

end IsSphericalFibration.Sanity.SqMap

namespace IsSphericalFibration.Sanity

open SqMap in
/-- The squaring map `ℂ \ {0} → ℂ \ {0}`, `z ↦ z²`, is a `0`-spherical fibration: a covering
map (so a Hurewicz fibration, Hatcher Prop. 1.30) whose fibres `{r, -r}` are copies of
`S⁰ ⊆ ℝ¹`. Up to homotopy it is the double cover `S¹ → S¹`, the sphere bundle of the Möbius
line bundle; its total space is connected, so it is not the product `B × S⁰ → B`.
Catalogue: ht-def-spherical-fibration-2. -/
theorem squareMap_prepWitness : IsSphericalFibration 0 squareMap where
  continuous := isCoveringMap_squareMap.continuous
  isHFibration Z _ e h hh := by
    let swap : C(Z × I, I × Z) := ⟨Prod.swap, continuous_swap⟩
    let H : C(I × Z, PuncturedPlane) := h.comp ⟨Prod.swap, continuous_swap⟩
    have H0 : ∀ z, H (0, z) = squareMap (e z) := fun z => hh z
    refine ⟨(isCoveringMap_squareMap.liftHomotopy H e H0).comp swap, fun z => ?_, fun w => ?_⟩
    · exact isCoveringMap_squareMap.liftHomotopy_zero H e H0 z
    · exact congr_fun (isCoveringMap_squareMap.liftHomotopy_lifts H e H0) (w.2, w.1)
  fiber_homotopyEquiv w := by
    have : Finite (squareMap ⁻¹' {w}) := Finite.of_equiv _ (squareFiberEquiv w).symm
    have : Finite ZeroSphere := Finite.of_equiv _ zeroSphereEquiv.symm
    exact ⟨Homeomorph.toHomotopyEquiv
      { toEquiv := (squareFiberEquiv w).trans zeroSphereEquiv.symm
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }⟩

end IsSphericalFibration.Sanity

namespace Bundle.ProjectiveBundle.Sanity

open scoped LinearAlgebra.Projectivization

/-- Agreement: the library's `Bundle.ProjectiveBundle K E` is the source's projective bundle
`P(E)`. Its fibre over `b` is the projective space `ℙ K (E b)` of lines through the origin of
`E b`; two nonzero vectors of one fibre have the same image under
`ProjectiveBundle.mk : E ∖ E₀ → P(E)` exactly when they differ by a nonzero scalar, i.e. lie in
one orbit of the fibrewise action of `Kˣ`; and `ProjectiveBundle.mk` is a quotient map, so the
total space of `P(E)` is the orbit space of `E ∖ E₀` with the quotient topology.
Catalogue: ht-def-projective-bundle. -/
theorem projectiveBundle_agreement {B K F : Type*} [DivisionRing K] [AddCommGroup F]
    [Module K F] (E : B → Type*) [∀ b, AddCommGroup (E b)] [∀ b, Module K (E b)]
    [TopologicalSpace (TotalSpace F E)] :
    (∀ b, ProjectiveBundle K E b = ℙ K (E b)) ∧
    (∀ (b : B) (u v : E b) (hu : u ≠ 0) (hv : v ≠ 0),
      ProjectiveBundle.mk (K := K) (⟨⟨b, u⟩, hu⟩ : {w : TotalSpace F E // w.2 ≠ 0}) =
        ProjectiveBundle.mk (⟨⟨b, v⟩, hv⟩ : {w : TotalSpace F E // w.2 ≠ 0}) ↔
        ∃ a : Kˣ, a • v = u) ∧
    Topology.IsQuotientMap (ProjectiveBundle.mk (K := K) (F := F) (E := E)) := by
  refine ⟨fun _ => rfl, fun b u v hu hv => ?_, ⟨⟨rfl⟩, fun p => ?_⟩⟩
  · show (⟨b, Projectivization.mk K u hu⟩ : TotalSpace (ℙ K F) (ProjectiveBundle K E)) =
        ⟨b, Projectivization.mk K v hv⟩ ↔ _
    exact TotalSpace.mk_inj.trans (Projectivization.mk_eq_mk_iff K u v hu hv)
  · refine ⟨⟨⟨p.proj, Projectivization.rep (K := K) (V := E p.proj) p.2⟩,
      Projectivization.rep_nonzero (K := K) (V := E p.proj) p.2⟩, ?_⟩
    exact congrArg (TotalSpace.mk p.proj) (Projectivization.mk_rep (K := K) (V := E p.proj) p.2)

end Bundle.ProjectiveBundle.Sanity
