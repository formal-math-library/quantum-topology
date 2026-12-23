import Canon.Topology.CoordinateFreePrespectrum
import Canon.Lemmas.Topology.WeakHomotopyEquivComponents
import Canon.Lemmas.Topology.OnePointProdLift
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Tests for coordinate-free prespectra and Ω-spectra

## Prespectra

* `sphere`: the sphere prespectrum `V ↦ S^V`, whose structure maps `S^V ∧ S^{W-V} → S^W` add
  the two vectors (`sphere_map_coe`) and are injective away from the base point
  (`sphere_map_coe_injective`); `sphere_adjoint_bot_apply` gives its adjoint structure maps at
  the subspace `0`.
* `adjoint_apply_apply`, `adjoint_base_apply`, `adjoint_adjoint_apply`: the adjoint structure
  map sends `x` to `a ↦ σ (x ∧ a)`, it is a based map, and the adjoint structure maps are
  transitive.
* `isWeakHomotopyEquiv_adjoint_refl`: for `V = W` the adjoint structure map is a homeomorphism
  `X(V) ≃ Ω^0 X(V)`, for every prespectrum.
* `map_eq_base_of_subsingleton`: if `X(W)` is a point for some `V ⊆ W ⊆ Z`, the structure map
  of `V ⊆ Z` is constant, by transitivity.

## Ω-spectra

* `isOmegaSpectrum_point`: the prespectrum of points is an Ω-spectrum.
* `lines`, `isOmegaSpectrum_lines`, `exists_isOmegaSpectrum_forall_injective_adjoint`: the
  prespectrum of lines with the structure maps `x ∧ a ↦ exp (-‖a‖²) x` is an Ω-spectrum.
* `IsOmegaSpectrum.isPositiveOmegaSpectrum`: an Ω-spectrum is a positive Ω-spectrum.
* `IsOmegaSpectrum.pathConnectedSpace_of_totallyDisconnectedSpace`: in an Ω-spectrum, a space
  below a totally disconnected space is path connected.
* `skyscraper`: the prespectrum with a based space `Y` at one subspace `V₀` and points
  elsewhere; `sphereAt`, `circleAt` and `skyscraper ℝ 0` are the cases of `S^0`, of the circle
  and of the line.
* `not_isWeakHomotopyEquiv_adjoint_sphereAt`: the adjoint structure maps of `sphereAt V₀` out
  of `V₀` are not weak homotopy equivalences.
* `sphereAtZero`, `exists_isPositiveOmegaSpectrum_not_isOmegaSpectrum`: the prespectrum with
  `S^0` at the subspace `0` and points elsewhere is a positive Ω-spectrum and is not an
  Ω-spectrum, unless `U = 0` (`isOmegaSpectrum_sphereAtZero_iff`); over the universe `0` every
  prespectrum is an Ω-spectrum (`isOmegaSpectrum_of_subsingleton`).
* `not_isPositiveOmegaSpectrum_sphereAt`, `exists_not_isPositiveOmegaSpectrum`: the prespectrum
  with `S^0` at a line is not a positive Ω-spectrum.

## Weak homotopy equivalences

* `isOmegaSpectrum_skyscraper_real`, `exists_isOmegaSpectrum_not_injective_adjoint`,
  `exists_isPositiveOmegaSpectrum_not_injective_adjoint`: the line at one subspace and points
  elsewhere form an Ω-spectrum whose adjoint structure maps out of that subspace are constant;
  the adjoint structure maps of an Ω-spectrum, or of a positive one, need not be injective.
* `IsOmegaSpectrum.subsingleton_homotopyGroup_of_totallyDisconnectedSpace`,
  `IsPositiveOmegaSpectrum.subsingleton_homotopyGroup_of_totallyDisconnectedSpace`: in an
  Ω-spectrum all the homotopy groups of a space below a totally disconnected space are trivial.
* `not_isWeakHomotopyEquiv_adjoint_circleAt`, `exists_pathConnectedSpace_not_isOmegaSpectrum`,
  `exists_pathConnectedSpace_not_isPositiveOmegaSpectrum`: the circle at one subspace and points
  elsewhere have adjoint structure maps that are bijections on path components and are not weak
  homotopy equivalences, since the fundamental group of the circle is `ℤ`.

## Ω-spectra with a space that is not path connected

* `isOmegaSpectrum_skyscraper_of_forall_le`, `isOmegaSpectrum_sphereAt_iff`,
  `isPositiveOmegaSpectrum_sphereAt_iff`: the prespectrum with `S^0` at a subspace `V₀` and
  points elsewhere is an Ω-spectrum exactly when `V₀` is the largest indexing space, and a
  positive Ω-spectrum exactly when `V₀` is `0` or the largest indexing space.
* `exists_isOmegaSpectrum_not_pathConnectedSpace`,
  `exists_isPositiveOmegaSpectrum_not_pathConnectedSpace`: over a finite-dimensional universe
  `U`, the prespectrum with `S^0` at the subspace `U` and points elsewhere is an Ω-spectrum
  whose space at `U` has two path components.
-/

namespace Topology.CoordinateFreePrespectrumSanity

open Topology CoordinateFreePrespectrum

open scoped OnePoint

universe u v

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-! ### The structure map of a subspace in itself -/

/-- The orthogonal complement of a subspace in itself is zero. -/
theorem subsingleton_orthogonal_inf_self (V : Submodule ℝ U) : Subsingleton ↥(Vᗮ ⊓ V) := by
  have h : Vᗮ ⊓ V = ⊥ := by rw [inf_comm, Submodule.inf_orthogonal_eq_bot]
  exact ⟨fun a b => Subtype.ext (((Submodule.eq_bot_iff _).mp h a a.2).trans
    ((Submodule.eq_bot_iff _).mp h b b.2).symm)⟩

/-- For `V = W` the adjoint structure map `σ̃ : X(V) → Ω^0 X(V)` of every coordinate-free
prespectrum is a homeomorphism, with inverse the evaluation at `0`. -/
noncomputable def adjointReflHomeomorph (X : CoordinateFreePrespectrum.{u, v} U) (V : IndexingSpace U) :
    X.space V ≃ₜ X.Loops V V where
  toFun := X.adjoint (le_refl V)
  invFun f := f.1 ((0 : ↥(V.1ᗮ ⊓ V.1)) : OnePoint ↥(V.1ᗮ ⊓ V.1))
  left_inv x := X.map_zero V x
  right_inv f := by
    have := subsingleton_orthogonal_inf_self V.1
    refine Subtype.ext (ContinuousMap.ext fun p => ?_)
    rcases OnePoint.eq_infty_or_eq_coe (0 : ↥(V.1ᗮ ⊓ V.1)) p with rfl | rfl
    · exact (X.map_infty _ _).trans f.2.symm
    · exact X.map_zero V _
  continuous_toFun := (X.adjoint (le_refl V)).continuous
  continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val

/-- For `V = W` the adjoint structure map of every coordinate-free prespectrum is a weak
homotopy equivalence: the condition on an Ω-spectrum only concerns the pairs `V ⊊ W`. -/
theorem isWeakHomotopyEquiv_adjoint_refl (X : CoordinateFreePrespectrum.{u, v} U)
    (V : IndexingSpace U) : (X.adjoint (le_refl V)).IsWeakHomotopyEquiv :=
  Homeomorph.isWeakHomotopyEquiv (adjointReflHomeomorph X V)

/-- The adjoint structure map sends `x` to the map `a ↦ σ (x ∧ a)`. -/
theorem adjoint_apply_apply (X : CoordinateFreePrespectrum.{u, v} U) {V W : IndexingSpace U}
    (h : V ≤ W) (x : X.space V) (a : OnePoint ↥(V.1ᗮ ⊓ W.1)) :
    (X.adjoint h x).1 a = X.map h (x, a) := rfl

/-- The adjoint structure map is a based map: it sends the base point of `X(V)` to the constant
map at the base point of `X(W)`. -/
theorem adjoint_base_apply (X : CoordinateFreePrespectrum.{u, v} U) {V W : IndexingSpace U}
    (h : V ≤ W) (a : OnePoint ↥(V.1ᗮ ⊓ W.1)) : (X.adjoint h (X.base V)).1 a = X.base W :=
  X.map_base h a

/-- The adjoint structure maps are transitive: for `V ⊆ W ⊆ Z`, `a` in `W - V` and `b` in
`Z - W`, the map `σ̃ x` of `V ⊆ Z` takes at `a + b` the value at `b` of the map `σ̃ (σ̃ x a)` of
`W ⊆ Z`. -/
theorem adjoint_adjoint_apply (X : CoordinateFreePrespectrum.{u, v} U) {V W Z : IndexingSpace U}
    (hVW : V ≤ W) (hWZ : W ≤ Z) (x : X.space V) (a : ↥(V.1ᗮ ⊓ W.1)) (b : ↥(W.1ᗮ ⊓ Z.1)) :
    (X.adjoint hWZ ((X.adjoint hVW x).1 a)).1 b =
      (X.adjoint (hVW.trans hWZ) x).1 ((⟨(a : U) + b, Submodule.add_mem _
        ⟨a.2.1, hWZ a.2.2⟩ ⟨Submodule.orthogonal_le hVW b.2.1, b.2.2⟩⟩ : ↥(V.1ᗮ ⊓ Z.1)) :
          OnePoint ↥(V.1ᗮ ⊓ Z.1)) :=
  X.map_map hVW hWZ x a b _ rfl

/-- If `X(W)` is a point for some `V ⊆ W ⊆ Z`, then the structure map
`σ : Σ^{Z-V} X(V) → X(Z)` is constant: a vector of `Z - V` is the sum of a vector of `W - V`
and a vector of `Z - W`, so that by transitivity `σ` factors through `Σ^{Z-W} X(W)`, a point. -/
theorem map_eq_base_of_subsingleton (X : CoordinateFreePrespectrum.{u, v} U)
    {V W Z : IndexingSpace U} (hVW : V ≤ W) (hWZ : W ≤ Z) [Subsingleton (X.space W)]
    (p : X.space V × OnePoint ↥(V.1ᗮ ⊓ Z.1)) : X.map (hVW.trans hWZ) p = X.base Z := by
  obtain ⟨x, c⟩ := p
  induction c using OnePoint.rec with
  | infty => exact X.map_infty _ x
  | coe c =>
    have := W.2
    have h1 : W.1.starProjection (c : U) ∈ W.1 := Submodule.starProjection_apply_mem _ _
    have h2 : (c : U) - W.1.starProjection (c : U) ∈ W.1ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal _
    have h3 : W.1.starProjection (c : U) ∈ V.1ᗮ := by
      have h4 := Submodule.sub_mem _ c.2.1 (Submodule.orthogonal_le hVW h2)
      rwa [sub_sub_cancel] at h4
    rw [← X.map_map hVW hWZ x ⟨W.1.starProjection (c : U), h3, h1⟩
      ⟨(c : U) - W.1.starProjection (c : U), h2, Submodule.sub_mem _ c.2.2 (hWZ h1)⟩ c
      (add_sub_cancel _ _).symm,
      Subsingleton.elim (X.map hVW _) (X.base W)]
    exact X.map_base hWZ _

/-! ### Ω-spectra and positive Ω-spectra -/

/-- An Ω-spectrum is a positive Ω-spectrum. -/
theorem IsOmegaSpectrum.isPositiveOmegaSpectrum {X : CoordinateFreePrespectrum.{u, v} U}
    (h : X.IsOmegaSpectrum) : X.IsPositiveOmegaSpectrum :=
  fun V W hVW _ => h V W hVW

/-- The prespectrum all of whose spaces are points. -/
def point (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    CoordinateFreePrespectrum.{u, v} U where
  space _ := PUnit
  base _ := PUnit.unit
  map _ := ContinuousMap.const _ PUnit.unit
  map_base _ _ := rfl
  map_infty _ _ := rfl
  map_zero _ _ := rfl
  map_map _ _ _ _ _ _ _ := rfl

/-- The prespectrum all of whose spaces are points is an Ω-spectrum. -/
theorem isOmegaSpectrum_point : (point.{u, v} U).IsOmegaSpectrum := by
  intro V W h
  have : Unique ((point.{u, v} U).space V) := inferInstanceAs (Unique PUnit)
  have : Unique ((point.{u, v} U).Loops V W) :=
    { default := ⟨ContinuousMap.const _ PUnit.unit, rfl⟩
      uniq := fun f => Subtype.ext (ContinuousMap.ext fun _ => rfl) }
  exact ContinuousMap.isWeakHomotopyEquiv_of_unique _

/-- For `V ⊊ W` the orthogonal complement of `V` in `W` is not zero. -/
theorem nontrivial_orthogonal_inf {V W : IndexingSpace U} (h : V ≤ W) (hne : V ≠ W) :
    Nontrivial ↥(V.1ᗮ ⊓ W.1) := by
  have := W.2
  have hlt : V.1 < W.1 := lt_of_le_of_ne h fun h' => hne (Subtype.ext h')
  have h1 := Submodule.finrank_add_inf_finrank_orthogonal (𝕜 := ℝ) (K₁ := V.1) (K₂ := W.1) h
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  have h3 : 0 < Module.finrank ℝ ↥(V.1ᗮ ⊓ W.1) := by omega
  exact Module.finrank_pos_iff.mp h3

/-- For `V ⊊ W` with `X(W)` totally disconnected, the space `Ω^{W-V} X(W)` is a point: the
sphere `S^{W-V}` is connected. -/
theorem subsingleton_loops_of_totallyDisconnectedSpace (X : CoordinateFreePrespectrum.{u, v} U)
    {V W : IndexingSpace U} (h : V ≤ W) (hne : V ≠ W) [TotallyDisconnectedSpace (X.space W)] :
    Subsingleton (X.Loops V W) := by
  have := nontrivial_orthogonal_inf h hne
  refine ⟨fun f g => Subtype.ext (ContinuousMap.ext fun p => ?_)⟩
  have hf := (isPreconnected_range f.1.continuous).subsingleton ⟨p, rfl⟩ ⟨∞, rfl⟩
  have hg := (isPreconnected_range g.1.continuous).subsingleton ⟨p, rfl⟩ ⟨∞, rfl⟩
  rw [hf, hg, f.2, g.2]

/-- If the space `X(W)` of an Ω-spectrum is totally disconnected, then the space `X(V)` of
every smaller subspace `V ⊊ W` is path connected: the sphere `S^{W-V}` is connected, so that
`Ω^{W-V} X(W)` is a point. -/
theorem IsOmegaSpectrum.pathConnectedSpace_of_totallyDisconnectedSpace
    {X : CoordinateFreePrespectrum.{u, v} U} (hX : X.IsOmegaSpectrum) {V W : IndexingSpace U}
    (h : V ≤ W) (hne : V ≠ W) [TotallyDisconnectedSpace (X.space W)] :
    PathConnectedSpace (X.space V) := by
  have := subsingleton_loops_of_totallyDisconnectedSpace X h hne
  refine ⟨⟨X.base V⟩, fun x y => ?_⟩
  exact (hX V W h).joined_of_joined_apply (Subsingleton.elim (X.adjoint h x) _ ▸ Joined.refl _)

/-! ### An Ω-spectrum of lines -/

/-- The function `a ↦ exp (-‖a‖²)` on the sphere `S^{W-V}`, with the value `0` at infinity. -/
noncomputable def gaussian (V W : IndexingSpace U) : C(OnePoint ↥(V.1ᗮ ⊓ W.1), ℝ) :=
  haveI := W.2
  OnePoint.continuousMapMk ⟨fun a => Real.exp (-‖a‖ ^ 2), by fun_prop⟩ 0 (by
    rw [Filter.coclosedCompact_eq_cocompact]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop))

/-- The prespectrum of lines: every space is the real line, pointed by `0`, and the structure
map sends `x ∧ a` to `exp (-‖a‖²) x`. -/
noncomputable def lines (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    CoordinateFreePrespectrum.{u, 0} U where
  space _ := ℝ
  base _ := 0
  map {V W} _ :=
    { toFun := fun p => gaussian V W p.2 * p.1
      continuous_toFun := ((gaussian V W).continuous.comp continuous_snd).mul continuous_fst }
  map_base _ _ := mul_zero _
  map_infty _ _ := zero_mul _
  map_zero V x := by
    change Real.exp (-‖(0 : ↥(V.1ᗮ ⊓ V.1))‖ ^ 2) * x = x
    simp
  map_map {V W Z} _ _ x a b c hc := by
    change Real.exp (-‖b‖ ^ 2) * (Real.exp (-‖a‖ ^ 2) * x) = Real.exp (-‖c‖ ^ 2) * x
    have hn : ‖c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      have h0 := norm_add_sq_eq_norm_sq_add_norm_sq_real
        (Submodule.inner_right_of_mem_orthogonal a.2.2 b.2.1)
      rw [← hc] at h0
      simpa [sq] using h0
    rw [hn, neg_add, Real.exp_add]
    ring

/-- The structure map of the prespectrum of lines sends `x ∧ a` to `exp (-‖a‖²) x`. -/
theorem lines_map_coe {V W : IndexingSpace U} (h : V ≤ W) (x : ℝ) (a : ↥(V.1ᗮ ⊓ W.1)) :
    (lines U).map h (x, (a : OnePoint ↥(V.1ᗮ ⊓ W.1))) = Real.exp (-‖a‖ ^ 2) * x := rfl

/-- The prespectrum of lines is an Ω-spectrum: the line and the space of the based maps from a
sphere to the line are contractible. -/
theorem isOmegaSpectrum_lines : (lines U).IsOmegaSpectrum := by
  intro V W h
  have : ContractibleSpace ((lines U).space V) := inferInstanceAs (ContractibleSpace ℝ)
  have : ContractibleSpace ((lines U).Loops V W) :=
    ContinuousMap.contractibleSpace_subtype_apply_eq_zero (OnePoint ↥(V.1ᗮ ⊓ W.1)) ℝ ∞
  exact ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace _

/-- There is an Ω-spectrum all of whose spaces are lines and whose adjoint structure maps are
injective: a weak homotopy equivalence need not be a bijection. -/
theorem exists_isOmegaSpectrum_forall_injective_adjoint :
    ∃ X : CoordinateFreePrespectrum.{u, 0} U, X.IsOmegaSpectrum ∧
      (∀ V, Nonempty (X.space V ≃ₜ ℝ)) ∧
      ∀ (V W : IndexingSpace U) (h : V ≤ W), Function.Injective (X.adjoint h) := by
  refine ⟨lines U, isOmegaSpectrum_lines, fun V => ⟨Homeomorph.refl ℝ⟩, ?_⟩
  intro V W h (x : ℝ) (y : ℝ) hxy
  have h0 : Real.exp (-‖(0 : ↥(V.1ᗮ ⊓ W.1))‖ ^ 2) * x =
      Real.exp (-‖(0 : ↥(V.1ᗮ ⊓ W.1))‖ ^ 2) * y :=
    congrArg (fun f : (lines U).Loops V W =>
      f.1 ((0 : ↥(V.1ᗮ ⊓ W.1)) : OnePoint ↥(V.1ᗮ ⊓ W.1))) hxy
  have h1 : x = y := by simpa using h0
  exact h1

/-! ### The sphere prespectrum -/

/-- The sum map `V × (W - V) → W`, for `V ⊆ W`. -/
noncomputable def orthogonalSum {V W : Submodule ℝ U} (h : V ≤ W) : (↥V × ↥(Vᗮ ⊓ W)) →ₗ[ℝ] ↥W :=
  LinearMap.codRestrict W (V.subtype.coprod (Vᗮ ⊓ W).subtype)
    fun p => W.add_mem (h p.1.2) p.2.2.2

/-- The sum map sends `(v, a)` to `v + a`. -/
theorem orthogonalSum_apply {V W : Submodule ℝ U} (h : V ≤ W) (p : ↥V × ↥(Vᗮ ⊓ W)) :
    (orthogonalSum h p : U) = p.1 + p.2 := rfl

/-- The sum map `V × (W - V) → W` is injective. -/
theorem ker_orthogonalSum {V W : Submodule ℝ U} (h : V ≤ W) :
    LinearMap.ker (orthogonalSum h) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr ?_
  rintro ⟨v, a⟩ hva
  have h0 : (v : U) + a = 0 := congrArg Subtype.val hva
  have hv : (v : U) ∈ V ⊓ Vᗮ := by
    refine ⟨v.2, ?_⟩
    rw [eq_neg_of_add_eq_zero_left h0]
    exact Submodule.neg_mem _ a.2.1
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hv
  have ha : (a : U) = 0 := by rwa [hv, zero_add] at h0
  exact Prod.ext (Subtype.ext hv) (Subtype.ext ha)

/-- The sphere prespectrum: its space at `V` is the one-point compactification `S^V` of `V`,
and the structure map `S^V ∧ S^{W-V} → S^W` adds the two vectors. -/
noncomputable def sphere (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    CoordinateFreePrespectrum.{u, u} U where
  space V := OnePoint ↥V.1
  base _ := ∞
  map {V W} h :=
    { toFun := OnePoint.prodLift (orthogonalSum h)
      continuous_toFun := by
        have := V.2
        have := W.2
        exact OnePoint.continuous_prodLift (orthogonalSum h).continuous_of_finiteDimensional
          fun K hK => (LinearMap.isClosedEmbedding_of_injective
            (ker_orthogonalSum h)).isCompact_preimage hK }
  map_base _ _ := rfl
  map_infty _ x := OnePoint.prodLift_infty_right _ x
  map_zero V x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg _ (Subtype.ext (add_zero _))
  map_map hVW hWZ x a b c hc := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v =>
      refine congrArg OnePoint.some (Subtype.ext ?_)
      change ((v : U) + a) + b = v + c
      rw [hc, add_assoc]

/-- The structure map of the sphere prespectrum sends `v ∧ a` to `v + a`. -/
theorem sphere_map_coe {V W : IndexingSpace U} (h : V ≤ W) (v : ↥V.1) (a : ↥(V.1ᗮ ⊓ W.1)) :
    (sphere U).map h ((v : OnePoint ↥V.1), (a : OnePoint ↥(V.1ᗮ ⊓ W.1))) =
      ((⟨(v : U) + a, W.1.add_mem (h v.2) a.2.2⟩ : ↥W.1) : OnePoint ↥W.1) := rfl

/-- The structure map `S^V ∧ S^{W-V} → S^W` of the sphere prespectrum is injective away from
the base point: a vector of `W` is the sum of a vector of `V` and a vector of `W - V` in at
most one way. -/
theorem sphere_map_coe_injective {V W : IndexingSpace U} (h : V ≤ W) (v v' : ↥V.1)
    (a a' : ↥(V.1ᗮ ⊓ W.1))
    (hva : (sphere U).map h ((v : OnePoint ↥V.1), (a : OnePoint ↥(V.1ᗮ ⊓ W.1))) =
      (sphere U).map h ((v' : OnePoint ↥V.1), (a' : OnePoint ↥(V.1ᗮ ⊓ W.1)))) :
    v = v' ∧ a = a' := by
  have h1 : orthogonalSum h (v, a) = orthogonalSum h (v', a') := OnePoint.coe_injective hva
  have h2 := LinearMap.ker_eq_bot.mp (ker_orthogonalSum h) h1
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- The adjoint structure map of the sphere prespectrum at the subspace `0` sends the point `0`
of `S^0` to the inclusion of `S^{W-0}` in `S^W` and the base point to the constant map. -/
theorem sphere_adjoint_bot_apply (W : IndexingSpace U)
    (a : ↥((⊥ : Submodule ℝ U)ᗮ ⊓ W.1)) :
    ((sphere U).adjoint (V := ⟨⊥, inferInstance⟩) (W := W) (bot_le (a := W.1))
        (((0 : ↥(⊥ : Submodule ℝ U)) : OnePoint ↥(⊥ : Submodule ℝ U)))).1
          (a : OnePoint ↥((⊥ : Submodule ℝ U)ᗮ ⊓ W.1)) =
      ((⟨(a : U), a.2.2⟩ : ↥W.1) : OnePoint ↥W.1) ∧
    ((sphere U).adjoint (V := ⟨⊥, inferInstance⟩) (W := W) (bot_le (a := W.1)) ∞).1
      (a : OnePoint ↥((⊥ : Submodule ℝ U)ᗮ ⊓ W.1)) = ∞ :=
  ⟨congrArg OnePoint.some (Subtype.ext (zero_add _)), rfl⟩

/-! ### The prespectra with one space that is not a point -/

open Classical in
/-- The prespectrum with the based space `Y` at the subspace `V₀` and a point at every other
subspace; all the structure maps between different subspaces are constant. -/
noncomputable def skyscraper (Y : Type v) [TopologicalSpace Y] (y₀ : Y) (V₀ : IndexingSpace U) :
    CoordinateFreePrespectrum.{u, v} U where
  space V := {y : Y // V ≠ V₀ → y = y₀}
  base _ := ⟨y₀, fun _ => rfl⟩
  map {V W} _ :=
    { toFun := fun p => ⟨if V = W ∧ p.2 ≠ ∞ then p.1.1 else y₀, fun hW => by
        split_ifs with hc
        · exact p.1.2 (hc.1 ▸ hW)
        · rfl⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        by_cases hVW : V = W
        · subst hVW
          have := subsingleton_orthogonal_inf_self V.1
          have := OnePoint.discreteTopology_of_subsingleton (S := ↥(V.1ᗮ ⊓ V.1))
          refine continuous_prod_of_discrete_right.mpr fun a => ?_
          by_cases ha : a = ∞
          · simp only [ha, ne_eq, not_true_eq_false, and_false, if_false]
            exact continuous_const
          · simp only [ha, ne_eq, not_false_eq_true, and_self, if_true]
            exact continuous_subtype_val
        · simp only [hVW, false_and, if_false]
          exact continuous_const }
  map_base _ _ := Subtype.ext (ite_self _)
  map_infty _ _ := Subtype.ext (if_neg fun hc => hc.2 rfl)
  map_zero _ _ := Subtype.ext (if_pos ⟨rfl, OnePoint.coe_ne_infty _⟩)
  map_map {V W Z} hVW hWZ x a b c _ := by
    refine Subtype.ext ?_
    change (if W = Z ∧ (b : OnePoint ↥(W.1ᗮ ⊓ Z.1)) ≠ ∞ then
        (if V = W ∧ (a : OnePoint ↥(V.1ᗮ ⊓ W.1)) ≠ ∞ then x.1 else y₀) else y₀) =
      if V = Z ∧ (c : OnePoint ↥(V.1ᗮ ⊓ Z.1)) ≠ ∞ then x.1 else y₀
    by_cases h1 : V = W
    · subst h1
      by_cases h2 : V = Z
      · subst h2
        simp [OnePoint.coe_ne_infty]
      · simp [h2]
    · have h3 : V ≠ Z := fun h => h1 (le_antisymm hVW (h ▸ hWZ))
      simp [h1, h3]

section Skyscraper

variable {Y : Type v} [TopologicalSpace Y] {y₀ : Y} {V₀ : IndexingSpace U}

/-- The space of `skyscraper Y y₀ V₀` at a subspace other than `V₀` is a point. -/
theorem subsingleton_skyscraper_space {V : IndexingSpace U} (hV : V ≠ V₀) :
    Subsingleton ((skyscraper Y y₀ V₀).space V) :=
  ⟨fun a b => Subtype.ext ((a.2 hV).trans (b.2 hV).symm)⟩

variable (Y y₀ V₀) in
/-- The space of `skyscraper Y y₀ V₀` at the subspace `V₀` is `Y`. -/
def skyscraperHomeomorph : (skyscraper Y y₀ V₀).space V₀ ≃ₜ Y where
  toFun := Subtype.val
  invFun y := ⟨y, fun h => absurd rfl h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- The based maps from a sphere into a space with one point form a space with one point. -/
theorem subsingleton_loops (X : CoordinateFreePrespectrum.{u, v} U) (V W : IndexingSpace U)
    [Subsingleton (X.space W)] : Subsingleton (X.Loops V W) :=
  ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- For `V ⊆ W` both different from `V₀`, the adjoint structure map of `skyscraper Y y₀ V₀` is a
weak homotopy equivalence: it is a map between points. -/
theorem isWeakHomotopyEquiv_adjoint_skyscraper {V W : IndexingSpace U} (h : V ≤ W)
    (hV : V ≠ V₀) (hW : W ≠ V₀) : ((skyscraper Y y₀ V₀).adjoint h).IsWeakHomotopyEquiv := by
  have := subsingleton_skyscraper_space (Y := Y) (y₀ := y₀) hV
  have := subsingleton_skyscraper_space (Y := Y) (y₀ := y₀) hW
  have := subsingleton_loops (skyscraper Y y₀ V₀) V W
  have : Unique ((skyscraper Y y₀ V₀).space V) :=
    { default := (skyscraper Y y₀ V₀).base V, uniq := fun _ => Subsingleton.elim _ _ }
  have : Unique ((skyscraper Y y₀ V₀).Loops V W) :=
    { default := (skyscraper Y y₀ V₀).adjoint h default, uniq := fun _ => Subsingleton.elim _ _ }
  exact ContinuousMap.isWeakHomotopyEquiv_of_unique _

/-- The spaces of `skyscraper Y y₀ V₀` are path connected when `Y` is. -/
theorem pathConnectedSpace_skyscraper_space [PathConnectedSpace Y] (V : IndexingSpace U) :
    PathConnectedSpace ((skyscraper Y y₀ V₀).space V) := by
  by_cases hV : V = V₀
  · subst hV
    exact (skyscraperHomeomorph Y y₀ V).symm.surjective.pathConnectedSpace
      (skyscraperHomeomorph Y y₀ V).symm.continuous
  · have := subsingleton_skyscraper_space (Y := Y) (y₀ := y₀) hV
    have : Nonempty ((skyscraper Y y₀ V₀).space V) := ⟨(skyscraper Y y₀ V₀).base V⟩
    infer_instance

/-- For `V ⊆ W`, the space `Ω^{W-V} X(W)` of `X = skyscraper Y y₀ V₀` is path connected when
`Y` is, unless `V ⊊ W = V₀`: it is a point for `W ≠ V₀`, and `Ω^0 Y = Y` for `V = W = V₀`. -/
theorem pathConnectedSpace_skyscraper_loops [PathConnectedSpace Y] {V W : IndexingSpace U}
    (h : V ≤ W) (hV₀ : W = V₀ → V = V₀) :
    PathConnectedSpace ((skyscraper Y y₀ V₀).Loops V W) := by
  by_cases hW : W = V₀
  · obtain rfl : V = W := (hV₀ hW).trans hW.symm
    have := pathConnectedSpace_skyscraper_space (Y := Y) (y₀ := y₀) (V₀ := V₀) V
    exact (adjointReflHomeomorph (skyscraper Y y₀ V₀) V).surjective.pathConnectedSpace
      (adjointReflHomeomorph (skyscraper Y y₀ V₀) V).continuous
  · have := subsingleton_skyscraper_space (Y := Y) (y₀ := y₀) hW
    have := subsingleton_loops (skyscraper Y y₀ V₀) V W
    have : Nonempty ((skyscraper Y y₀ V₀).Loops V W) :=
      ⟨(skyscraper Y y₀ V₀).adjoint h ((skyscraper Y y₀ V₀).base V)⟩
    infer_instance

end Skyscraper

/-! ### The prespectra with `S^0` at one subspace -/

/-- The prespectrum with the two-point discrete space `S^0` at the subspace `V₀` and a point at
every other subspace; all the structure maps between different subspaces are constant. -/
noncomputable abbrev sphereAt (V₀ : IndexingSpace U) : CoordinateFreePrespectrum.{u, 0} U :=
  skyscraper Bool true V₀

/-- For `V₀ ⊊ W` the adjoint structure map of `sphereAt V₀` is not a weak homotopy equivalence:
the map from the two-point space at `V₀` to the space of the based maps into a point is not
injective on path components. -/
theorem not_isWeakHomotopyEquiv_adjoint_sphereAt {V₀ W : IndexingSpace U} (h : V₀ ≤ W)
    (hne : V₀ ≠ W) : ¬((sphereAt V₀).adjoint h).IsWeakHomotopyEquiv := by
  intro hw
  have := subsingleton_skyscraper_space (Y := Bool) (y₀ := true) (V₀ := V₀) (V := W) (Ne.symm hne)
  have := subsingleton_loops (sphereAt V₀) V₀ W
  let x : (sphereAt V₀).space V₀ := ⟨true, fun _ => rfl⟩
  let y : (sphereAt V₀).space V₀ := ⟨false, fun hV => absurd rfl hV⟩
  have hj : Joined x y :=
    hw.joined_of_joined_apply (Subsingleton.elim ((sphereAt V₀).adjoint h x) _ ▸ Joined.refl _)
  have : TotallyDisconnectedSpace ((sphereAt V₀).space V₀) :=
    inferInstanceAs (TotallyDisconnectedSpace {b : Bool // V₀ ≠ V₀ → b = true})
  exact Bool.noConfusion (congrArg Subtype.val hj.eq_in_totallyDisconnectedSpace)

/-! ### A positive Ω-spectrum that is not an Ω-spectrum -/

/-- The prespectrum with `S^0` at the subspace `0` and points elsewhere. -/
noncomputable abbrev sphereAtZero (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    CoordinateFreePrespectrum.{u, 0} U :=
  sphereAt ⟨⊥, inferInstance⟩

/-- The prespectrum `sphereAtZero` is a positive Ω-spectrum. -/
theorem isPositiveOmegaSpectrum_sphereAtZero : (sphereAtZero U).IsPositiveOmegaSpectrum := by
  intro V W h hV
  have hW : W.1 ≠ ⊥ := fun hW => hV (le_bot_iff.mp (hW ▸ h))
  exact isWeakHomotopyEquiv_adjoint_skyscraper h (fun hh => hV (congrArg Subtype.val hh))
    fun hh => hW (congrArg Subtype.val hh)

/-- In a universe that is not zero, the line of a nonzero vector is an indexing space other
than `0`. -/
theorem exists_indexingSpace_ne_bot [Nontrivial U] :
    ∃ W : IndexingSpace U, (⟨⊥, inferInstance⟩ : IndexingSpace U) ≠ W := by
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  refine ⟨⟨Submodule.span ℝ {v}, inferInstance⟩, fun hh => ?_⟩
  exact hv ((Submodule.eq_bot_iff _).mp (congrArg Subtype.val hh).symm v
    (Submodule.mem_span_singleton_self v))

/-- The prespectrum `sphereAtZero` is not an Ω-spectrum when `U` is not zero: the map from the
two-point space at `0` to the space of the based maps into a point is not injective on path
components. -/
theorem not_isOmegaSpectrum_sphereAtZero [Nontrivial U] : ¬(sphereAtZero U).IsOmegaSpectrum := by
  intro h
  obtain ⟨W, hne⟩ := exists_indexingSpace_ne_bot (U := U)
  exact not_isWeakHomotopyEquiv_adjoint_sphereAt (bot_le (a := W.1)) hne (h _ W _)

/-- Over a universe that is not zero there is a positive Ω-spectrum that is not an
Ω-spectrum. -/
theorem exists_isPositiveOmegaSpectrum_not_isOmegaSpectrum [Nontrivial U] :
    ∃ X : CoordinateFreePrespectrum.{u, 0} U, X.IsPositiveOmegaSpectrum ∧ ¬X.IsOmegaSpectrum :=
  ⟨sphereAtZero U, isPositiveOmegaSpectrum_sphereAtZero, not_isOmegaSpectrum_sphereAtZero⟩

/-- Over the universe `0` every prespectrum is an Ω-spectrum: the only pair is `0 ⊆ 0`. -/
theorem isOmegaSpectrum_of_subsingleton [Subsingleton U]
    (X : CoordinateFreePrespectrum.{u, v} U) : X.IsOmegaSpectrum := by
  intro V W h
  obtain rfl : V = W := Subtype.ext (Subsingleton.elim _ _)
  exact isWeakHomotopyEquiv_adjoint_refl X V

/-- The prespectrum with `S^0` at the subspace `0` and points elsewhere is an Ω-spectrum exactly
over the universe `0`, where it is an Ω-spectrum whose only space has two points. -/
theorem isOmegaSpectrum_sphereAtZero_iff : (sphereAtZero U).IsOmegaSpectrum ↔ Subsingleton U := by
  refine ⟨fun h => ?_, fun _ => isOmegaSpectrum_of_subsingleton _⟩
  by_contra hU
  have := not_subsingleton_iff_nontrivial.mp hU
  exact not_isOmegaSpectrum_sphereAtZero h

/-! ### A prespectrum that is not a positive Ω-spectrum -/

/-- The prespectrum with `S^0` at a subspace `V₀ ≠ 0` is not a positive Ω-spectrum when some
finite-dimensional subspace is strictly larger than `V₀`. -/
theorem not_isPositiveOmegaSpectrum_sphereAt {V₀ W : IndexingSpace U} (hV₀ : V₀.1 ≠ ⊥)
    (h : V₀ ≤ W) (hne : V₀ ≠ W) : ¬(sphereAt V₀).IsPositiveOmegaSpectrum := fun hX =>
  not_isWeakHomotopyEquiv_adjoint_sphereAt h hne (hX V₀ W h hV₀)

/-- Over a universe with two linearly independent vectors `v` and `w`, the line of `v` is an
indexing space other than `0` that is strictly contained in the plane of `v` and `w`, and whose
only nonzero subspace is the line itself. -/
theorem exists_indexingSpace_lt {v w : U} (hv : v ≠ 0) (hw : w ∉ Submodule.span ℝ {v}) :
    ∃ V₀ W : IndexingSpace U, V₀.1 ≠ ⊥ ∧ V₀ ≤ W ∧ V₀ ≠ W ∧
      ∀ V : IndexingSpace U, V ≤ V₀ → V.1 ≠ ⊥ → V = V₀ := by
  refine ⟨⟨Submodule.span ℝ {v}, inferInstance⟩,
    ⟨Submodule.span ℝ {v, w}, FiniteDimensional.span_of_finite ℝ (Set.toFinite {v, w})⟩,
    fun h0 => hv ((Submodule.eq_bot_iff _).mp h0 v (Submodule.mem_span_singleton_self v)),
    Submodule.span_mono (by simp), fun hh => hw ?_, fun V hV hV0 => Subtype.ext ?_⟩
  · have h1 : Submodule.span ℝ {v} = Submodule.span ℝ {v, w} := congrArg Subtype.val hh
    rw [h1]
    exact Submodule.subset_span (by simp)
  · refine le_antisymm hV ?_
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff V.1).mp hV0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hV hx)
    have hc : c ≠ 0 := fun hc => hx0 (by rw [hc, zero_smul])
    have h1 : v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    change Submodule.span ℝ {v} ≤ V.1
    rw [Submodule.span_singleton_le_iff_mem, h1]
    exact V.1.smul_mem _ hx

/-- Over a universe with two linearly independent vectors `v` and `w`, the prespectrum with
`S^0` at the line of `v` and points elsewhere is not a positive Ω-spectrum: its adjoint
structure map from the line of `v` to the plane of `v` and `w` is not a weak homotopy
equivalence. -/
theorem exists_not_isPositiveOmegaSpectrum {v w : U} (hv : v ≠ 0)
    (hw : w ∉ Submodule.span ℝ {v}) :
    ∃ X : CoordinateFreePrespectrum.{u, 0} U, ¬X.IsPositiveOmegaSpectrum := by
  obtain ⟨V₀, W, hV₀, hle, hne, -⟩ := exists_indexingSpace_lt hv hw
  exact ⟨sphereAt V₀, not_isPositiveOmegaSpectrum_sphereAt hV₀ hle hne⟩

/-! ### Weak homotopy equivalences that are not injective -/

/-- The prespectrum with the real line at the subspace `V₀` and points elsewhere is an
Ω-spectrum: the line, a point, and the spaces of the based maps from a sphere to them are
contractible. -/
theorem isOmegaSpectrum_skyscraper_real (V₀ : IndexingSpace U) :
    (skyscraper ℝ 0 V₀).IsOmegaSpectrum := by
  intro V W h
  -- the space at each subspace is a linear subspace of the line
  let K : IndexingSpace U → Submodule ℝ ℝ := fun V =>
    { carrier := {y | V ≠ V₀ → y = 0}
      add_mem' := fun ha hb hV => by rw [ha hV, hb hV, add_zero]
      zero_mem' := fun _ => rfl
      smul_mem' := fun c _ hx hV => by rw [hx hV, smul_zero] }
  have : ContractibleSpace ((skyscraper ℝ 0 V₀).space V) :=
    inferInstanceAs (ContractibleSpace ↥(K V))
  have : ContractibleSpace ((skyscraper ℝ 0 V₀).Loops V W) :=
    ContinuousMap.contractibleSpace_subtype_apply_eq_zero (OnePoint ↥(V.1ᗮ ⊓ W.1)) ↥(K W) ∞
  exact ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace _

/-- For `V₀ ⊊ W` the adjoint structure map of the prespectrum with the real line at `V₀` and
points elsewhere is constant, so it is not injective. -/
theorem not_injective_adjoint_skyscraper_real {V₀ W : IndexingSpace U} (h : V₀ ≤ W)
    (hne : V₀ ≠ W) : ¬Function.Injective ((skyscraper ℝ 0 V₀).adjoint h) := by
  intro hinj
  have := subsingleton_skyscraper_space (Y := ℝ) (y₀ := 0) (V₀ := V₀) (V := W) (Ne.symm hne)
  have := subsingleton_loops (skyscraper ℝ 0 V₀) V₀ W
  have h01 : (skyscraperHomeomorph ℝ 0 V₀).symm 0 = (skyscraperHomeomorph ℝ 0 V₀).symm 1 :=
    hinj (Subsingleton.elim _ _)
  exact zero_ne_one ((skyscraperHomeomorph ℝ 0 V₀).symm.injective h01)

/-- Over a universe that is not zero there is an Ω-spectrum one of whose adjoint structure maps
is not injective: a weak homotopy equivalence need not be injective. -/
theorem exists_isOmegaSpectrum_not_injective_adjoint [Nontrivial U] :
    ∃ X : CoordinateFreePrespectrum.{u, 0} U, X.IsOmegaSpectrum ∧
      ∃ (V W : IndexingSpace U) (h : V ≤ W), ¬Function.Injective (X.adjoint h) := by
  obtain ⟨W, hne⟩ := exists_indexingSpace_ne_bot (U := U)
  exact ⟨skyscraper ℝ 0 _, isOmegaSpectrum_skyscraper_real _, _, W, bot_le (a := W.1),
    not_injective_adjoint_skyscraper_real _ hne⟩

/-- Over a universe with two linearly independent vectors there is a positive Ω-spectrum one of
whose adjoint structure maps out of a subspace `V ≠ 0` is not injective. -/
theorem exists_isPositiveOmegaSpectrum_not_injective_adjoint {v w : U} (hv : v ≠ 0)
    (hw : w ∉ Submodule.span ℝ {v}) :
    ∃ X : CoordinateFreePrespectrum.{u, 0} U, X.IsPositiveOmegaSpectrum ∧
      ∃ (V W : IndexingSpace U) (h : V ≤ W), V.1 ≠ ⊥ ∧ ¬Function.Injective (X.adjoint h) := by
  obtain ⟨V₀, W, hV₀, hle, hne, -⟩ := exists_indexingSpace_lt hv hw
  exact ⟨skyscraper ℝ 0 V₀, IsOmegaSpectrum.isPositiveOmegaSpectrum
    (isOmegaSpectrum_skyscraper_real V₀), V₀, W, hle, hV₀,
    not_injective_adjoint_skyscraper_real hle hne⟩

/-! ### The homotopy groups above the path components -/

/-- If the adjoint structure map `σ̃ : X(V) → Ω^{W-V} X(W)` is a weak homotopy equivalence for
some `V ⊊ W` with `X(W)` totally disconnected, then all the homotopy groups of `X(V)` are
trivial: the sphere `S^{W-V}` is connected, so that `Ω^{W-V} X(W)` is a point. -/
theorem subsingleton_homotopyGroup_of_isWeakHomotopyEquiv_adjoint
    {X : CoordinateFreePrespectrum.{u, v} U} {V W : IndexingSpace U} (h : V ≤ W) (hne : V ≠ W)
    [TotallyDisconnectedSpace (X.space W)] (hw : (X.adjoint h).IsWeakHomotopyEquiv) (n : ℕ)
    (x : X.space V) : Subsingleton (π_ n (X.space V) x) := by
  have := subsingleton_loops_of_totallyDisconnectedSpace X h hne
  have hpi : Subsingleton (π_ n (X.Loops V W) (X.adjoint h x)) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | _ p => ?_
    induction b using Quotient.inductionOn with | _ q => ?_
    exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))
  exact (hw.2 n x).injective.subsingleton

/-- If the space `X(W)` of an Ω-spectrum is totally disconnected, then all the homotopy groups
of the space `X(V)` of every smaller subspace `V ⊊ W` are trivial. -/
theorem IsOmegaSpectrum.subsingleton_homotopyGroup_of_totallyDisconnectedSpace
    {X : CoordinateFreePrespectrum.{u, v} U} (hX : X.IsOmegaSpectrum) {V W : IndexingSpace U}
    (h : V ≤ W) (hne : V ≠ W) [TotallyDisconnectedSpace (X.space W)] (n : ℕ) (x : X.space V) :
    Subsingleton (π_ n (X.space V) x) :=
  subsingleton_homotopyGroup_of_isWeakHomotopyEquiv_adjoint h hne (hX V W h) n x

/-- If the space `X(W)` of a positive Ω-spectrum is totally disconnected, then all the homotopy
groups of the space `X(V)` of every smaller subspace `0 ≠ V ⊊ W` are trivial. -/
theorem IsPositiveOmegaSpectrum.subsingleton_homotopyGroup_of_totallyDisconnectedSpace
    {X : CoordinateFreePrespectrum.{u, v} U} (hX : X.IsPositiveOmegaSpectrum)
    {V W : IndexingSpace U} (h : V ≤ W) (hne : V ≠ W) (hV : V.1 ≠ ⊥)
    [TotallyDisconnectedSpace (X.space W)] (n : ℕ) (x : X.space V) :
    Subsingleton (π_ n (X.space V) x) :=
  subsingleton_homotopyGroup_of_isWeakHomotopyEquiv_adjoint h hne (hX V W h hV) n x

/-- The prespectrum with the circle at the subspace `V₀` and a point at every other subspace. -/
noncomputable abbrev circleAt (V₀ : IndexingSpace U) : CoordinateFreePrespectrum.{u, 0} U :=
  skyscraper Circle 1 V₀

/-- For `V₀ ⊊ W` the adjoint structure map of `circleAt V₀` is not a weak homotopy equivalence,
although it is a bijection on path components: the fundamental group of the circle is `ℤ`, and
that of a point is trivial. -/
theorem not_isWeakHomotopyEquiv_adjoint_circleAt {V₀ W : IndexingSpace U} (h : V₀ ≤ W)
    (hne : V₀ ≠ W) : ¬((circleAt V₀).adjoint h).IsWeakHomotopyEquiv := by
  intro hw
  have := subsingleton_skyscraper_space (Y := Circle) (y₀ := 1) (V₀ := V₀) (V := W) (Ne.symm hne)
  have h1 : Subsingleton (π_ 1 Circle (1 : Circle)) :=
    HomotopyGroup.subsingleton_of_homeomorph (skyscraperHomeomorph Circle 1 V₀)
      (subsingleton_homotopyGroup_of_isWeakHomotopyEquiv_adjoint h hne hw 1
        ((circleAt V₀).base V₀))
  have h2 : Subsingleton (Multiplicative ℤ) :=
    ((Circle.fundamentalGroupEquiv (1 : Circle)).toEquiv.symm.trans
      HomotopyGroup.pi1EquivFundamentalGroup.symm).injective.subsingleton
  exact one_ne_zero (Multiplicative.ofAdd.injective (Subsingleton.elim
    (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd 0)))

/-- The prespectrum with the circle at the subspace `0` and points elsewhere is not an
Ω-spectrum when `U` is not zero. -/
theorem not_isOmegaSpectrum_circleAt_bot [Nontrivial U] :
    ¬(circleAt (⟨⊥, inferInstance⟩ : IndexingSpace U)).IsOmegaSpectrum := by
  intro h
  obtain ⟨W, hne⟩ := exists_indexingSpace_ne_bot (U := U)
  exact not_isWeakHomotopyEquiv_adjoint_circleAt (bot_le (a := W.1)) hne (h _ W _)

/-- Over a universe that is not zero there is a prespectrum that is not an Ω-spectrum although
all its spaces `X(V)` and `Ω^{W-V} X(W)` are path connected, so that all its adjoint structure
maps are bijections on path components: the circle at the subspace `0` and points elsewhere.
An Ω-spectrum asks for bijections on the homotopy groups as well. -/
theorem exists_pathConnectedSpace_not_isOmegaSpectrum [Nontrivial U] :
    ∃ X : CoordinateFreePrespectrum.{u, 0} U,
      (∀ V W : IndexingSpace U, V ≤ W →
        PathConnectedSpace (X.space V) ∧ PathConnectedSpace (X.Loops V W)) ∧
      ¬X.IsOmegaSpectrum :=
  ⟨circleAt ⟨⊥, inferInstance⟩, fun V W h => ⟨pathConnectedSpace_skyscraper_space V,
    pathConnectedSpace_skyscraper_loops h fun hW => Subtype.ext (le_bot_iff.mp (by
      have h1 : V.1 ≤ W.1 := h
      rwa [congrArg Subtype.val hW] at h1))⟩,
    not_isOmegaSpectrum_circleAt_bot⟩

/-- The prespectrum with the circle at a subspace `V₀ ≠ 0` is not a positive Ω-spectrum when
some finite-dimensional subspace is strictly larger than `V₀`. -/
theorem not_isPositiveOmegaSpectrum_circleAt {V₀ W : IndexingSpace U} (hV₀ : V₀.1 ≠ ⊥)
    (h : V₀ ≤ W) (hne : V₀ ≠ W) : ¬(circleAt V₀).IsPositiveOmegaSpectrum := fun hX =>
  not_isWeakHomotopyEquiv_adjoint_circleAt h hne (hX V₀ W h hV₀)

/-- Over a universe with two linearly independent vectors there is a prespectrum that is not a
positive Ω-spectrum although all its spaces `X(V)` and `Ω^{W-V} X(W)` with `V ≠ 0` are path
connected, so that all its adjoint structure maps out of the subspaces `V ≠ 0` are bijections
on path components: the circle at a line and points elsewhere. -/
theorem exists_pathConnectedSpace_not_isPositiveOmegaSpectrum {v w : U} (hv : v ≠ 0)
    (hw : w ∉ Submodule.span ℝ {v}) :
    ∃ X : CoordinateFreePrespectrum.{u, 0} U,
      (∀ V W : IndexingSpace U, V ≤ W → V.1 ≠ ⊥ →
        PathConnectedSpace (X.space V) ∧ PathConnectedSpace (X.Loops V W)) ∧
      ¬X.IsPositiveOmegaSpectrum := by
  obtain ⟨V₀, W, hV₀, hle, hne, hmin⟩ := exists_indexingSpace_lt hv hw
  exact ⟨circleAt V₀, fun V W' h hV => ⟨pathConnectedSpace_skyscraper_space V,
    pathConnectedSpace_skyscraper_loops h fun hW => hmin V (hW ▸ h) hV⟩,
    not_isPositiveOmegaSpectrum_circleAt hV₀ hle hne⟩

/-! ### Ω-spectra with a space that is not path connected -/

/-- If `V₀` is the largest indexing space, which happens when `U` is finite-dimensional and
`V₀ = U`, and `Y` is totally disconnected, then `skyscraper Y y₀ V₀` is an Ω-spectrum: for
`V ⊊ V₀` the sphere `S^{V₀-V}` is connected, so that `Ω^{V₀-V} Y` is a point, as is the space
at `V`. -/
theorem isOmegaSpectrum_skyscraper_of_forall_le (Y : Type v) [TopologicalSpace Y]
    [TotallyDisconnectedSpace Y] (y₀ : Y) {V₀ : IndexingSpace U}
    (hV₀ : ∀ W : IndexingSpace U, W ≤ V₀) : (skyscraper Y y₀ V₀).IsOmegaSpectrum := by
  intro V W h
  by_cases hVW : V = W
  · subst hVW
    exact isWeakHomotopyEquiv_adjoint_refl _ V
  have hV : V ≠ V₀ := fun hV => hVW (le_antisymm h (hV ▸ hV₀ W))
  by_cases hW : W = V₀
  · subst hW
    have := subsingleton_skyscraper_space (Y := Y) (y₀ := y₀) hV
    have : TotallyDisconnectedSpace ((skyscraper Y y₀ W).space W) :=
      inferInstanceAs (TotallyDisconnectedSpace {y : Y // W ≠ W → y = y₀})
    have := subsingleton_loops_of_totallyDisconnectedSpace (skyscraper Y y₀ W) h hVW
    have : Unique ((skyscraper Y y₀ W).space V) :=
      { default := (skyscraper Y y₀ W).base V, uniq := fun _ => Subsingleton.elim _ _ }
    have : Unique ((skyscraper Y y₀ W).Loops V W) :=
      { default := (skyscraper Y y₀ W).adjoint h default, uniq := fun _ => Subsingleton.elim _ _ }
    exact ContinuousMap.isWeakHomotopyEquiv_of_unique _
  · exact isWeakHomotopyEquiv_adjoint_skyscraper h hV hW

/-- The prespectrum with `S^0` at the subspace `V₀` and points elsewhere is an Ω-spectrum
exactly when `V₀` is the largest indexing space. -/
theorem isOmegaSpectrum_sphereAt_iff (V₀ : IndexingSpace U) :
    (sphereAt V₀).IsOmegaSpectrum ↔ ∀ W : IndexingSpace U, W ≤ V₀ := by
  refine ⟨fun h W => ?_, isOmegaSpectrum_skyscraper_of_forall_le Bool true⟩
  by_contra hW
  have := V₀.2
  have := W.2
  have hle : V₀ ≤ (⟨V₀.1 ⊔ W.1, inferInstance⟩ : IndexingSpace U) := le_sup_left (a := V₀.1)
  refine not_isWeakHomotopyEquiv_adjoint_sphereAt hle (fun hh => hW ?_) (h _ _ hle)
  have h1 : W.1 ≤ V₀.1 ⊔ W.1 := le_sup_right
  have h2 : V₀.1 = V₀.1 ⊔ W.1 := congrArg Subtype.val hh
  rwa [← h2] at h1

/-- The prespectrum with `S^0` at the subspace `V₀` and points elsewhere is a positive
Ω-spectrum exactly when `V₀` is `0` or the largest indexing space. -/
theorem isPositiveOmegaSpectrum_sphereAt_iff (V₀ : IndexingSpace U) :
    (sphereAt V₀).IsPositiveOmegaSpectrum ↔ V₀.1 = ⊥ ∨ ∀ W : IndexingSpace U, W ≤ V₀ := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hc
    obtain ⟨h0, W, hW⟩ : V₀.1 ≠ ⊥ ∧ ∃ W : IndexingSpace U, ¬W ≤ V₀ := by
      simpa [not_or] using hc
    have := V₀.2
    have := W.2
    have hle : V₀ ≤ (⟨V₀.1 ⊔ W.1, inferInstance⟩ : IndexingSpace U) := le_sup_left (a := V₀.1)
    refine not_isPositiveOmegaSpectrum_sphereAt h0 hle (fun hh => hW ?_) h
    have h1 : W.1 ≤ V₀.1 ⊔ W.1 := le_sup_right
    have h2 : V₀.1 = V₀.1 ⊔ W.1 := congrArg Subtype.val hh
    rwa [← h2] at h1
  · rintro (h0 | h)
    · obtain rfl : V₀ = ⟨⊥, inferInstance⟩ := Subtype.ext h0
      exact isPositiveOmegaSpectrum_sphereAtZero
    · exact IsOmegaSpectrum.isPositiveOmegaSpectrum ((isOmegaSpectrum_sphereAt_iff V₀).mpr h)

/-- The two-point space `S^0` is not path connected. -/
theorem not_pathConnectedSpace_sphereAt_space (V₀ : IndexingSpace U) :
    ¬PathConnectedSpace ((sphereAt V₀).space V₀) := by
  intro h
  have : TotallyDisconnectedSpace ((sphereAt V₀).space V₀) :=
    inferInstanceAs (TotallyDisconnectedSpace {b : Bool // V₀ ≠ V₀ → b = true})
  have hj : Joined ((skyscraperHomeomorph Bool true V₀).symm true)
      ((skyscraperHomeomorph Bool true V₀).symm false) := PathConnectedSpace.joined _ _
  exact Bool.noConfusion ((skyscraperHomeomorph Bool true V₀).symm.injective
    hj.eq_in_totallyDisconnectedSpace)

/-- Over a finite-dimensional universe `U` there is an Ω-spectrum whose space at the subspace
`U` is the two-point space `S^0`, which has two path components: the spaces of an Ω-spectrum
need not be weakly contractible. -/
theorem exists_isOmegaSpectrum_not_pathConnectedSpace [FiniteDimensional ℝ U] :
    ∃ X : CoordinateFreePrespectrum.{u, 0} U, X.IsOmegaSpectrum ∧
      Nonempty (X.space ⟨⊤, inferInstance⟩ ≃ₜ Bool) ∧
      ¬PathConnectedSpace (X.space ⟨⊤, inferInstance⟩) :=
  ⟨sphereAt ⟨⊤, inferInstance⟩,
    (isOmegaSpectrum_sphereAt_iff _).mpr fun W => le_top (a := W.1),
    ⟨skyscraperHomeomorph Bool true _⟩, not_pathConnectedSpace_sphereAt_space _⟩

/-- Over a finite-dimensional universe `U` that is not zero there is a positive Ω-spectrum
with a space at a subspace `V ≠ 0` that is not path connected. -/
theorem exists_isPositiveOmegaSpectrum_not_pathConnectedSpace [FiniteDimensional ℝ U]
    [Nontrivial U] :
    ∃ X : CoordinateFreePrespectrum.{u, 0} U, X.IsPositiveOmegaSpectrum ∧
      ∃ V : IndexingSpace U, V.1 ≠ ⊥ ∧ ¬PathConnectedSpace (X.space V) :=
  ⟨sphereAt ⟨⊤, inferInstance⟩,
    (isPositiveOmegaSpectrum_sphereAt_iff _).mpr (Or.inr fun W => le_top (a := W.1)),
    ⟨⊤, inferInstance⟩, top_ne_bot, not_pathConnectedSpace_sphereAt_space _⟩

end Topology.CoordinateFreePrespectrumSanity
