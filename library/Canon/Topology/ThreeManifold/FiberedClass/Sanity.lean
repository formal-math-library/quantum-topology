import Canon.Topology.ThreeManifold.FiberedClass
import Canon.Manifold3.FibersOverCircle
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Topology.CircleClass
import Mathlib.Topology.Algebra.Order.Floor

namespace FibersOverCircle

open Real

universe u

/-- A locally trivial bundle map is open. -/
theorem isOpenMap_of_isFiberBundle {F Z B : Type*} [TopologicalSpace F] [TopologicalSpace Z]
    [TopologicalSpace B] {p : Z → B} (h : Bundle.IsFiberBundle F p) : IsOpenMap p := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨e, he⟩ := h (p u)
  rw [← e.map_proj_nhds (e.mem_source.2 he)]
  exact Filter.image_mem_map (hU.mem_nhds hu)

/-- `expCovering` is injective on intervals of length less than `1`. -/
theorem expCovering_ne {a b : ℝ} (h0 : 0 < a - b) (h1 : a - b < 1) :
    Circle.expCovering a ≠ Circle.expCovering b := by
  intro h
  rw [Circle.expCovering_apply, Circle.expCovering_apply, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have h2 : (a - b - m) * (2 * π) = 0 := by linear_combination hm
  have hpi : (2 * π) ≠ 0 := by positivity
  have h3 : a - b = m := by
    have := (mul_eq_zero.mp h2).resolve_right hpi
    linarith
  rw [h3] at h0 h1
  have h4 : 0 < m := by exact_mod_cast h0
  have h5 : m < 1 := by exact_mod_cast h1
  omega

/-- `expCovering` has period `1`. -/
theorem expCovering_fract (t : ℝ) :
    Circle.expCovering (Int.fract t) = Circle.expCovering t := by
  rw [Circle.expCovering_apply, Circle.expCovering_apply, Circle.exp_eq_exp]
  exact ⟨-⌊t⌋, by simp only [Int.fract]; push_cast; ring⟩

/-- `Circle.exp : ℝ → S¹` is a bundle with fibre `exp⁻¹(1) = 2πℤ`. Each of its fibres is
identified with `exp⁻¹(1)` through the deck group. -/
theorem isFiberBundle_exp : Bundle.IsFiberBundle (Circle.exp ⁻¹' {1}) Circle.exp := by
  intro z
  have hq := Circle.isAddQuotientCoveringMap_exp
  have hc : IsEvenlyCovered Circle.exp z (Circle.exp ⁻¹' {z}) := Circle.isCoveringMap_exp z
  obtain ⟨s, hs⟩ := hq.toIsQuotientMap.surjective z
  have : Nonempty (Circle.exp ⁻¹' {z}) := ⟨⟨s, hs⟩⟩
  have := hc.discreteTopology_fiber
  have := (Circle.isCoveringMap_exp 1).discreteTopology_fiber
  let E : Circle.exp ⁻¹' {z} ≃ Circle.exp ⁻¹' {1} :=
    (hq.fiberEquivAddGroup ⟨s, hs⟩).trans (hq.fiberEquivAddGroup ⟨0, Circle.exp_zero⟩).symm
  exact ⟨hc.toTrivialization.transFiberHomeomorph E.toHomeomorphOfDiscrete,
    hc.mem_toTrivialization_baseSet⟩

/-- A trivialisation of `p` with fibre `F` gives one of `p ∘ Prod.fst : Z × G → B` with fibre
`F × G`. -/
def prodTriv {F Z B G : Type*} [TopologicalSpace F] [TopologicalSpace Z] [TopologicalSpace B]
    [TopologicalSpace G] {p : Z → B} (e : Bundle.Trivialization F p) :
    Bundle.Trivialization (F × G) (fun z : Z × G => p z.1) where
  toOpenPartialHomeomorph :=
    (e.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl G)).transHomeomorph
      (Homeomorph.prodAssoc B F G)
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := by ext ⟨z, g⟩; simp [e.source_eq]
  target_eq := by ext ⟨b, y, g⟩; simp [e.target_eq]; rfl
  proj_toFun := by
    rintro ⟨z, g⟩ hz
    have hz' : z ∈ e.source := by simpa using hz
    exact e.coe_fst hz'

/-- If `f = exp ∘ g` for a real function `g`, then `f ∘ γ` lifts along every loop `γ`, and the
lift closes up. -/
theorem exists_lift_of_eq_exp {N : Type*} [TopologicalSpace N] {x : N} (f : C(N, Circle))
    (g : C(N, ℝ)) (hfg : ∀ n, f n = Circle.exp (g n)) (γ : Path x x) :
    ∃ l : C(unitInterval, ℝ), ContinuousMap.IsPathLift Circle.expCovering l
      (f.comp γ.toContinuousMap) ∧ l 1 - l 0 = 0 := by
  have hpi : (2 * π) ≠ 0 := by positivity
  refine ⟨⟨fun t => (2 * π)⁻¹ * g (γ t), by fun_prop⟩, ?_, ?_⟩
  · rw [ContinuousMap.isPathLift_iff]
    funext t
    rw [Function.comp_apply, ContinuousMap.comp_apply, hfg, Circle.expCovering_apply]
    simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, mul_inv_cancel_left₀ hpi]
  · simp

/-- The loop `s ↦ expCovering s` at `1`, which goes once around the circle. -/
noncomputable def windingLoop : Path (1 : Circle) 1 where
  toFun t := Circle.expCovering t
  continuous_toFun := Circle.expCovering.continuous.comp continuous_subtype_val
  source' := by simp [Circle.expCovering_apply]
  target' := by simp [Circle.expCovering_apply, Circle.exp_two_pi]

/-- The identity of `S¹` trivialised over all of `S¹`, with fibre a point. -/
noncomputable def idTriv : Bundle.Trivialization Unit (id : Circle → Circle) where
  toOpenPartialHomeomorph := (Homeomorph.prodPUnit Circle).symm.toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun := by intro z _; rfl

/-- The identity of `S¹` is a bundle with fibre a point. -/
theorem isFiberBundle_id : Bundle.IsFiberBundle Unit (id : Circle → Circle) :=
  fun _ => ⟨idTriv, Set.mem_univ _⟩

/-- Every path in `S¹` has a lift through `Circle.expCovering`. -/
theorem exists_isPathLift (ω : C(unitInterval, Circle)) :
    ∃ l : C(unitInterval, ℝ), ContinuousMap.IsPathLift Circle.expCovering l ω := by
  have hpi : (2 * π) ≠ 0 := by positivity
  set L := Circle.isCoveringMap_exp.liftPath ω (Complex.arg (ω 0)) (by simp)
  refine ⟨⟨fun t => (2 * π)⁻¹ * L t, by fun_prop⟩, ?_⟩
  rw [ContinuousMap.isPathLift_iff]
  funext t
  have hL := congrFun (Circle.isCoveringMap_exp.liftPath_lifts ω (Complex.arg (ω 0)) (by simp)) t
  simp only [Function.comp_apply, Circle.expCovering_apply, ContinuousMap.coe_mk,
    mul_inv_cancel_left₀ hpi]
  exact hL

/-- Every element of `π₁(N, x)` is the class of a loop. -/
theorem exists_mk_eq {N : Type*} [TopologicalSpace N] {x : N}
    (c : FundamentalGroup.Concat N x) : ∃ γ : Path x x, FundamentalGroup.Concat.mk γ = c := by
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath c.unop)
  exact ⟨γ, MulOpposite.unop_injective hγ⟩

/-- The induced class at `[γ]` is the winding number of the loop `f ∘ γ`. -/
theorem inducedClassOfMap_mk {N : Type*} [TopologicalSpace N] {x : N} (f : C(N, Circle))
    (γ : Path x x) :
    Circle.inducedClassOfMap f x (FundamentalGroup.Concat.mk γ) =
      Circle.windingNumber (f x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map f.continuous))) :=
  rfl

/-- The winding number read off a lift through `Circle.expCovering`: for a loop `γ` and a lift
`l`, it is `k` exactly when `l 1 − l 0 = k`. -/
theorem windingNumber_eq_iff_lift {z : Circle} (γ : Path z z) (l : C(unitInterval, ℝ))
    (hl : ContinuousMap.IsPathLift Circle.expCovering l γ.toContinuousMap) (k : ℤ) :
    Circle.windingNumber z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k ↔ l 1 - l 0 = k := by
  have hl' := (ContinuousMap.isPathLift_iff _ _ _).1 hl
  have hΓ : ∀ t, Circle.exp ((⟨fun t => 2 * π * l t, by fun_prop⟩ : C(unitInterval, ℝ)) t) =
      γ t := fun t => congrFun hl' t
  have h1 : Circle.windingNumber z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Circle.fundamentalGroupEquiv z
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
    Circle.ofAdd_round_monodromy_exp z _
  have hpi : (2 * π) ≠ 0 := by positivity
  rw [h1, Circle.fundamentalGroupEquiv_apply_eq_iff γ _ hΓ k]
  simp only [ContinuousMap.coe_mk]
  constructor
  · intro h
    apply mul_left_cancel₀ hpi
    linarith
  · intro h
    have : l 1 = l 0 + k := by linarith
    rw [this]; ring

/-- A trivialisation of `p` with fibre `F` gives one of `h ∘ p`, for a homeomorphism `h` of the
base. -/
def baseTriv {F Z B : Type*} [TopologicalSpace F] [TopologicalSpace Z] [TopologicalSpace B]
    {p : Z → B} (h : B ≃ₜ B) (e : Bundle.Trivialization F p) :
    Bundle.Trivialization F (fun z => h (p z)) where
  toOpenPartialHomeomorph :=
    e.toOpenPartialHomeomorph.transHomeomorph (h.prodCongr (Homeomorph.refl F))
  baseSet := h.symm ⁻¹' e.baseSet
  open_baseSet := e.open_baseSet.preimage h.symm.continuous
  source_eq := by ext z; simp [e.source_eq]
  target_eq := by ext ⟨b, y⟩; simp [e.target_eq]
  proj_toFun := by
    intro z hz
    have hz' : z ∈ e.source := by simpa using hz
    simp [e.coe_fst hz']

/-- The identity of the circle induces the class that sends the counter-clockwise loop
`s ↦ e^{2πis}` at `1` to `1`. -/
theorem inducedClassOfMap_id_counterclockwise :
    ∃ γ : Path (1 : Circle) 1, (∀ t, γ t = Circle.expCovering t) ∧
      Circle.inducedClassOfMap (ContinuousMap.id Circle) 1 (FundamentalGroup.Concat.mk γ) =
        Multiplicative.ofAdd 1 := by
  refine ⟨windingLoop, fun _ => rfl, ?_⟩
  rw [inducedClassOfMap_mk]
  exact (windingNumber_eq_iff_lift (windingLoop.map (ContinuousMap.id Circle).continuous)
    ⟨Subtype.val, continuous_subtype_val⟩ (by rw [ContinuousMap.isPathLift_iff]; rfl) 1).2
    (by simp)

/-- The form by lifting: for every loop `γ` at `x` and every lift `l` of `f ∘ γ` through
`Circle.expCovering`, `l 1 − l 0` is the induced class of `f` at `[γ]`. -/
theorem toAdd_inducedClassOfMap_mk {N : Type*} [TopologicalSpace N] {x : N} (f : C(N, Circle))
    (γ : Path x x) (l : C(unitInterval, ℝ))
    (hl : ContinuousMap.IsPathLift Circle.expCovering l (f.comp γ.toContinuousMap)) :
    ((Multiplicative.toAdd (Circle.inducedClassOfMap f x (FundamentalGroup.Concat.mk γ)) :
      ℤ) : ℝ) = l 1 - l 0 :=
  ((windingNumber_eq_iff_lift (γ.map f.continuous) l hl _).1 rfl).symm

/-- The values on the circle: for the power map `z ↦ z ^ n`, the counterclockwise loop
`s ↦ e^{2πis}` at `1` goes to `n`. -/
theorem inducedClassOfMap_zpow_counterclockwise (n : ℤ) :
    ∃ γ : Path (1 : Circle) 1, (∀ t, γ t = Circle.expCovering t) ∧
      Circle.inducedClassOfMap
          (⟨fun z => z ^ n, continuous_zpow n⟩ : C(Circle, Circle)) 1
          (FundamentalGroup.Concat.mk γ) = Multiplicative.ofAdd n := by
  refine ⟨windingLoop, fun _ => rfl, Multiplicative.toAdd.injective ?_⟩
  have h := toAdd_inducedClassOfMap_mk (⟨fun z => z ^ n, continuous_zpow n⟩ : C(Circle, Circle))
    windingLoop ⟨fun t => n * (t : ℝ), by fun_prop⟩ (by
      rw [ContinuousMap.isPathLift_iff]
      funext t
      show Circle.exp (2 * π * (n * (t : ℝ))) = (Circle.exp (2 * π * t)) ^ n
      rw [← Circle.exp_intCast_mul]
      ring_nf)
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero,
    sub_zero] at h
  exact_mod_cast h

/-- A product of loop classes goes to the sum: the value on `[γ] * [δ]`, the class of `γ` followed
by `δ`, is the sum of the two values. -/
theorem toAdd_inducedClassOfMap_mk_trans {N : Type*} [TopologicalSpace N] {x : N}
    (f : C(N, Circle)) (γ δ : Path x x) :
    Multiplicative.toAdd (Circle.inducedClassOfMap f x (FundamentalGroup.Concat.mk (γ.trans δ))) =
      Multiplicative.toAdd (Circle.inducedClassOfMap f x (FundamentalGroup.Concat.mk γ)) +
        Multiplicative.toAdd (Circle.inducedClassOfMap f x (FundamentalGroup.Concat.mk δ)) := by
  rw [← FundamentalGroup.Concat.mk_mul_mk, map_mul, toAdd_mul]

/-- Homotopic maps induce the same class. -/
theorem inducedClassOfMap_eq_of_homotopic {N : Type*} [TopologicalSpace N] {f g : C(N, Circle)}
    (h : f.Homotopic g) (x : N) :
    Circle.inducedClassOfMap f x = Circle.inducedClassOfMap g x := by
  refine MonoidHom.ext fun c => ?_
  exact ((Circle.ofAdd_round_monodromy_exp _ _).trans
    (Circle.fundamentalGroupEquiv_map_eq_of_homotopic h x c.unop)).trans
    (Circle.ofAdd_round_monodromy_exp _ _).symm

/-- The class determines the homotopy class of the map when `N` is path connected and locally
path connected, as a connected manifold is. -/
theorem homotopic_of_inducedClassOfMap_eq {N : Type*} [TopologicalSpace N] [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] {f g : C(N, Circle)} (x : N)
    (h : Circle.inducedClassOfMap f x = Circle.inducedClassOfMap g x) : f.Homotopic g :=
  Circle.homotopic_of_fundamentalGroupEquiv_map_eq f g x fun c =>
    ((Circle.ofAdd_round_monodromy_exp _ _).symm.trans
      (DFunLike.congr_fun h (MulOpposite.op c))).trans (Circle.ofAdd_round_monodromy_exp _ _)

/-- The induced class is `φ` if and only if, for every loop `γ` at `x`, some lift `l` of `f ∘ γ`
through `Circle.expCovering` has `l 1 − l 0 = φ [γ]`. -/
theorem inducedClassOfMap_eq_iff {N : Type*} [TopologicalSpace N] {x : N} (f : C(N, Circle))
    (φ : FundamentalGroup.Concat N x →* Multiplicative ℤ) :
    Circle.inducedClassOfMap f x = φ ↔ ∀ γ : Path x x, ∃ l : C(unitInterval, ℝ),
      ContinuousMap.IsPathLift Circle.expCovering l (f.comp γ.toContinuousMap) ∧
        l 1 - l 0 = ((Multiplicative.toAdd (φ (FundamentalGroup.Concat.mk γ)) : ℤ) : ℝ) := by
  constructor
  · rintro rfl γ
    obtain ⟨l, hl⟩ := exists_isPathLift (f.comp γ.toContinuousMap)
    exact ⟨l, hl, (toAdd_inducedClassOfMap_mk f γ l hl).symm⟩
  · intro h
    ext c
    obtain ⟨γ, rfl⟩ := exists_mk_eq c
    obtain ⟨l, hl, hd⟩ := h γ
    have h2 := toAdd_inducedClassOfMap_mk f γ l hl
    rw [hd] at h2
    exact_mod_cast h2

/-- The predicate written by lifting: some lift of `f ∘ γ` has `l 1 − l 0 = φ [γ]` for every
loop `γ` at `x`. -/
theorem fibersOverCircle_iff_exists_lift (N : Type u) [TopologicalSpace N] (x : N)
    (φ : FundamentalGroup.Concat N x →* Multiplicative ℤ) :
    FibersOverCircle N x φ ↔
      ∃ (F : Type u) (_ : TopologicalSpace F) (f : C(N, Circle)), Bundle.IsFiberBundle F f ∧
        ∀ γ : Path x x, ∃ l : C(unitInterval, ℝ),
          ContinuousMap.IsPathLift Circle.expCovering l (f.comp γ.toContinuousMap) ∧
            l 1 - l 0 = ((Multiplicative.toAdd (φ (FundamentalGroup.Concat.mk γ)) : ℤ) : ℝ) := by
  simp only [FibersOverCircle, inducedClassOfMap_eq_iff]

/-- The sign: `(N, φ)` fibers over the circle if and only if `(N, φ⁻¹)` does. -/
theorem fibersOverCircle_inv_iff (N : Type u) [TopologicalSpace N] (x : N)
    (φ : FundamentalGroup.Concat N x →* Multiplicative ℤ) :
    FibersOverCircle N x φ ↔ FibersOverCircle N x φ⁻¹ := by
  suffices H : ∀ ψ : FundamentalGroup.Concat N x →* Multiplicative ℤ,
      FibersOverCircle N x ψ → FibersOverCircle N x ψ⁻¹ from
    ⟨H φ, fun h => by simpa using H _ h⟩
  rintro ψ ⟨F, _, f, hf, hψ⟩
  refine ⟨F, inferInstance, (⟨fun z => z⁻¹, continuous_inv⟩ : C(Circle, Circle)).comp f,
    fun b => ?_, ?_⟩
  · obtain ⟨e, he⟩ := hf b⁻¹
    exact ⟨baseTriv (Homeomorph.inv Circle) e, by simpa [baseTriv] using he⟩
  · rw [inducedClassOfMap_eq_iff] at hψ ⊢
    intro γ
    obtain ⟨l, hl, hd⟩ := hψ γ
    refine ⟨-l, ?_, ?_⟩
    · rw [ContinuousMap.isPathLift_iff] at hl ⊢
      funext t
      have := congrFun hl t
      simp only [Function.comp_apply, ContinuousMap.comp_apply] at this
      simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        ContinuousMap.neg_apply, Circle.expCovering_apply, mul_neg, Circle.exp_neg]
      rw [← Circle.expCovering_apply, this]
    · simp only [MonoidHom.inv_apply, toAdd_inv, Int.cast_neg, ContinuousMap.neg_apply]
      linarith

/-- `(ℝ, 0, 1)` fibers over the circle, by `Circle.exp` with fibre `2πℤ`. -/
theorem fibersOverCircle_real : FibersOverCircle ℝ 0 1 :=
  ⟨Circle.exp ⁻¹' {1}, inferInstance, Circle.exp, isFiberBundle_exp,
    (inducedClassOfMap_eq_iff _ _).2 fun γ => by
    obtain ⟨l, hl, hd⟩ := exists_lift_of_eq_exp Circle.exp (ContinuousMap.id ℝ) (fun _ => rfl) γ
    exact ⟨l, hl, by simpa using hd⟩⟩

/-- `(ℝ × ℝ, 0, 1)` fibers over the circle, by `(s, t) ↦ exp s` with fibre `2πℤ × ℝ`. The
fibre is not discrete. -/
theorem fibersOverCircle_realProd : FibersOverCircle (ℝ × ℝ) 0 1 := by
  refine ⟨(Circle.exp ⁻¹' {1}) × ℝ, inferInstance, Circle.exp.comp ContinuousMap.fst, ?_,
    (inducedClassOfMap_eq_iff _ _).2 fun γ => ?_⟩
  · intro z
    obtain ⟨e, he⟩ := isFiberBundle_exp z
    exact ⟨prodTriv e, he⟩
  · obtain ⟨l, hl, hd⟩ :=
      exists_lift_of_eq_exp (Circle.exp.comp ContinuousMap.fst) ContinuousMap.fst
        (fun _ => rfl) γ
    exact ⟨l, hl, by simpa using hd⟩

/-- `(S¹, 1, winding number)` fibers over the circle, by the identity with fibre a point. The
class `φ` is onto `ℤ`. -/
theorem exists_surjective_fibersOverCircle_circle :
    ∃ φ : FundamentalGroup.Concat Circle 1 →* Multiplicative ℤ,
      Function.Surjective φ ∧ FibersOverCircle Circle 1 φ := by
  refine ⟨Circle.inducedClassOfMap (ContinuousMap.id Circle) 1, fun z => ?_, Unit, inferInstance,
    ContinuousMap.id Circle, isFiberBundle_id, rfl⟩
  obtain ⟨γ, -, hγ⟩ := inducedClassOfMap_id_counterclockwise
  refine ⟨FundamentalGroup.Concat.mk γ ^ Multiplicative.toAdd z, ?_⟩
  rw [map_zpow, hγ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

/-- Example on a 3-manifold: the projection of the 3-torus onto its first circle is a bundle
with fibre a torus. The class that it induces is `1` on the loop round the first circle and `0`
on every loop whose first coordinate is constant, and the pair fibers over the circle. -/
theorem inducedClassOfMap_fst_threeTorus :
    let f : C(Circle × (Circle × Circle), Circle) := ContinuousMap.fst
    Circle.inducedClassOfMap f (1, 1)
        (FundamentalGroup.Concat.mk (windingLoop.prod (Path.refl (1 : Circle × Circle)))) =
      Multiplicative.ofAdd 1 ∧
    (∀ δ : Path (1 : Circle × Circle) 1,
      Circle.inducedClassOfMap f (1, 1)
        (FundamentalGroup.Concat.mk ((Path.refl (1 : Circle)).prod δ)) = 1) ∧
    FibersOverCircle (Circle × (Circle × Circle)) (1, 1)
      (Circle.inducedClassOfMap f (1, 1)) := by
  intro f
  refine ⟨Multiplicative.toAdd.injective ?_, fun δ => Multiplicative.toAdd.injective ?_, ?_⟩
  · have h := toAdd_inducedClassOfMap_mk f (windingLoop.prod (Path.refl (1 : Circle × Circle)))
      ⟨Subtype.val, continuous_subtype_val⟩ (by rw [ContinuousMap.isPathLift_iff]; rfl)
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, sub_zero] at h
    exact_mod_cast h
  · have h := toAdd_inducedClassOfMap_mk f ((Path.refl (1 : Circle)).prod δ)
      (ContinuousMap.const _ 0) (by
        rw [ContinuousMap.isPathLift_iff]
        funext t
        show Circle.exp (2 * π * 0) = 1
        simp)
    simp only [ContinuousMap.const_apply, sub_zero] at h
    exact_mod_cast h
  · exact ⟨Unit × (Circle × Circle), inferInstance, f,
      fun _ => ⟨prodTriv idTriv, Set.mem_univ _⟩, rfl⟩

/-- No pair on a one-point space fibers over the circle. -/
theorem not_fibersOverCircle_unit (φ : FundamentalGroup.Concat Unit () →* Multiplicative ℤ) :
    ¬ FibersOverCircle Unit () φ := by
  rintro ⟨F, _, f, hf, -⟩
  obtain ⟨z, hz⟩ : ∃ z : Circle, z ≠ f () := by
    by_cases h : f () = Circle.expCovering 0
    · exact ⟨Circle.expCovering (1 / 2), by
        rw [h]; exact expCovering_ne (by norm_num) (by norm_num)⟩
    · exact ⟨Circle.expCovering 0, Ne.symm h⟩
  obtain ⟨e, he⟩ := hf z
  have hF : IsEmpty F := ⟨fun y => by
    have hmem : ((z, y) : Circle × F) ∈ e.target := e.mem_target.2 he
    exact hz (e.proj_symm_apply hmem).symm⟩
  exact hF.false (e ()).2

/-- No pair on the closed interval `[0, 1]` fibers over the circle. A bundle map `[0, 1] → S¹`
is open and has a real lift; at a maximum of the lift it is not open. The interval is neither
empty nor a point. Its `π₁` is trivial: the example tests the bundle clause alone.
Catalogue: qt-def-fibered-class-over-the-circle. -/
theorem not_fibersOverCircle_unitInterval
    (φ : FundamentalGroup.Concat unitInterval 0 →* Multiplicative ℤ) :
    ¬ FibersOverCircle unitInterval 0 φ := by
  rintro ⟨F, _, f, hf, -⟩
  obtain ⟨l, hl⟩ := exists_isPathLift f
  have hl' := (ContinuousMap.isPathLift_iff _ _ _).mp hl
  obtain ⟨t₀, -, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty l.continuous.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.continuousAt_iff.mp l.continuous.continuousAt (1 / 4) (by norm_num)
  have hW : IsOpen (f '' Metric.ball t₀ δ) :=
    isOpenMap_of_isFiberBundle hf _ Metric.isOpen_ball
  have hMW : Circle.expCovering (l t₀) ∈ f '' Metric.ball t₀ δ :=
    ⟨t₀, Metric.mem_ball_self hδ, (congrFun hl' t₀).symm⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (hW.preimage Circle.expCovering.continuous) _ hMW
  set M := l t₀ with hM
  have hηpos : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have hmemb : M + min (ε / 2) (1 / 4) ∈ Metric.ball M ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hηpos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨t, ht, hw⟩ := hball hmemb
  have hw' : Circle.expCovering (l t) = Circle.expCovering (M + min (ε / 2) (1 / 4)) :=
    (congrFun hl' t).trans hw
  have h1 := hδ' ht
  rw [Real.dist_eq, abs_lt] at h1
  have hle : l t ≤ M := isMaxOn_iff.mp hmax t (Set.mem_univ t)
  have hη4 : min (ε / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  exact expCovering_ne (a := M + min (ε / 2) (1 / 4)) (b := l t)
    (by linarith) (by linarith [h1.1]) hw'.symm

/-- `(S¹, 1, 1)` does not fiber over the circle. A bundle map `S¹ → S¹` with `f_* = 0` has
a real lift, and at a maximum of the lift it is not open. -/
theorem not_fibersOverCircle_circle_one : ¬ FibersOverCircle Circle 1 1 := by
  rintro ⟨F, _, f, hf, hl⟩
  rw [inducedClassOfMap_eq_iff] at hl
  obtain ⟨l, hlift, hd⟩ := hl windingLoop
  have hlift' := (ContinuousMap.isPathLift_iff _ _ _).mp hlift
  have h01 : l 1 = l 0 := by
    have : l 1 - l 0 = 0 := by simpa using hd
    linarith
  set g : ℝ → ℝ := Set.IccExtend (zero_le_one' ℝ) l with hgdef
  have hg : Continuous g := l.continuous.Icc_extend'
  have hg01 : g 0 = g 1 := by
    rw [hgdef, Set.IccExtend_of_mem _ _ (Set.left_mem_Icc.2 zero_le_one),
      Set.IccExtend_of_mem _ _ (Set.right_mem_Icc.2 zero_le_one)]
    exact h01.symm
  have hfL : ∀ t : ℝ, f (Circle.expCovering t) = Circle.expCovering (g (Int.fract t)) := by
    intro t
    have hmem : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [hgdef, Set.IccExtend_of_mem _ _ hmem, ← expCovering_fract t]
    exact (congrFun hlift' ⟨Int.fract t, hmem⟩).symm
  have hL : Continuous (g ∘ Int.fract) := ContinuousOn.comp_fract'' hg.continuousOn hg01
  obtain ⟨t₀, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (Set.nonempty_Icc.2 zero_le_one) hL.continuousOn
  have hbound : ∀ t : ℝ, g (Int.fract t) ≤ g (Int.fract t₀) := by
    intro t
    have hmem : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have := isMaxOn_iff.mp hmax (Int.fract t) hmem
    simpa only [Function.comp_apply, Int.fract_fract] using this
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hL.continuousAt (1 / 4) (by norm_num)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hopenExp : IsOpenMap Circle.expCovering := by
    have : (Circle.expCovering : ℝ → Circle) =
        Circle.exp ∘ (Homeomorph.mulLeft₀ (2 * π) hpi) := by
      funext s; rfl
    rw [this]
    exact Circle.isCoveringMap_exp.isOpenMap.comp (Homeomorph.mulLeft₀ _ hpi).isOpenMap
  have hW : IsOpen (f '' (Circle.expCovering '' Metric.ball t₀ δ)) :=
    isOpenMap_of_isFiberBundle hf _ (hopenExp _ Metric.isOpen_ball)
  have hMW : Circle.expCovering (g (Int.fract t₀)) ∈
      f '' (Circle.expCovering '' Metric.ball t₀ δ) :=
    ⟨Circle.expCovering t₀, ⟨t₀, Metric.mem_ball_self hδ, rfl⟩, hfL t₀⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (hW.preimage Circle.expCovering.continuous) _ hMW
  set M := g (Int.fract t₀) with hM
  have hηpos : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have hmemb : M + min (ε / 2) (1 / 4) ∈ Metric.ball M ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hηpos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨w, ⟨t, ht, rfl⟩, hw⟩ := hball hmemb
  rw [hfL t] at hw
  have h1 := hδ' ht
  rw [Real.dist_eq, abs_lt] at h1
  simp only [Function.comp_apply] at h1
  have hη4 : min (ε / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  exact expCovering_ne (a := M + min (ε / 2) (1 / 4)) (b := g (Int.fract t))
    (by linarith [hbound t]) (by linarith [h1.1]) hw.symm

/-- The 3-torus `S¹ × S¹ × S¹` fibers over the circle with a class `φ ≠ 1`: the induced class of
the first projection, a bundle with fibre `S¹ × S¹` (written a point times `S¹ × S¹`). -/
theorem exists_ne_one_fibersOverCircle_torus :
    ∃ φ : FundamentalGroup.Concat (Circle × Circle × Circle) 1 →* Multiplicative ℤ,
      φ ≠ 1 ∧ FibersOverCircle (Circle × Circle × Circle) 1 φ := by
  refine ⟨Circle.inducedClassOfMap ContinuousMap.fst 1, fun h => ?_,
    Unit × (Circle × Circle), inferInstance, ContinuousMap.fst,
    fun b => ⟨prodTriv idTriv, Set.mem_univ b⟩, rfl⟩
  let γ : Path (1 : Circle × Circle × Circle) 1 :=
    { toFun := fun t => (Circle.expCovering t, 1)
      continuous_toFun := by fun_prop
      source' := by simp [Circle.expCovering_apply]
      target' := by simp [Circle.expCovering_apply, Circle.exp_two_pi] }
  have h1 := toAdd_inducedClassOfMap_mk
    (ContinuousMap.fst : C(Circle × Circle × Circle, Circle)) γ
    ⟨Subtype.val, continuous_subtype_val⟩ (by rw [ContinuousMap.isPathLift_iff]; rfl)
  rw [h] at h1
  simp at h1

/-- The fibre is an arbitrary space: it need not be discrete, nor even T1. The product of the
circle with the Sierpiński space `Prop`, whose only nontrivial open set is `{True}`, fibers over
the circle by the first projection. -/
theorem exists_fibersOverCircle_sierpinski :
    ∃ φ, FibersOverCircle (Circle × Prop) (1, False) φ :=
  ⟨Circle.inducedClassOfMap ContinuousMap.fst (1, False), Unit × Prop, inferInstance,
    ContinuousMap.fst, fun b => ⟨prodTriv idTriv, Set.mem_univ b⟩, rfl⟩

/-- The induced class does not see the base point beyond the change of base point: for a path `p`
from `x` to `y` and a loop `γ` at `x`, the induced class at `y` of `[p⁻¹ · γ · p]` is the induced
class at `x` of `[γ]`. A lift of `f ∘ (p⁻¹ · γ · p)` through `Circle.expCovering` is a lift of
`f ∘ p` run backwards, then one of `f ∘ γ`, then a shifted lift of `f ∘ p`; the two lifts of
`f ∘ p` cancel.
Catalogue: qt-def-cohomology-class-induced-by-a-map-to-the-circle. -/
theorem inducedClassOfMap_mk_conj {N : Type u} [TopologicalSpace N] (f : C(N, Circle)) {x y : N}
    (p : Path x y) (γ : Path x x) :
    Circle.inducedClassOfMap f y (FundamentalGroup.Concat.mk (p.symm.trans (γ.trans p))) =
      Circle.inducedClassOfMap f x (FundamentalGroup.Concat.mk γ) := by
  have hpi : (2 * π) ≠ 0 := by positivity
  have per : ∀ (s : ℝ) (n : ℤ), Circle.expCovering (s + n) = Circle.expCovering s := by
    intro s n
    rw [Circle.expCovering_apply, Circle.expCovering_apply, Circle.exp_eq_exp]
    exact ⟨n, by ring⟩
  have shift : ∀ s t : ℝ, Circle.expCovering s = Circle.expCovering t → ∃ n : ℤ, s = t + n := by
    intro s t h
    rw [Circle.expCovering_apply, Circle.expCovering_apply, Circle.exp_eq_exp] at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, mul_left_cancel₀ hpi (by linear_combination hn)⟩
  obtain ⟨a, ha⟩ := exists_isPathLift (f.comp p.toContinuousMap)
  obtain ⟨g, hg⟩ := exists_isPathLift (f.comp γ.toContinuousMap)
  have ha' := (ContinuousMap.isPathLift_iff _ _ _).1 ha
  have hg' := (ContinuousMap.isPathLift_iff _ _ _).1 hg
  have ea : ∀ t, Circle.expCovering (a t) = f (p t) := fun t => congrFun ha' t
  have eg : ∀ t, Circle.expCovering (g t) = f (γ t) := fun t => congrFun hg' t
  obtain ⟨m, hm⟩ : ∃ m : ℤ, g 0 = a 0 + m := shift _ _ (by rw [ea, eg, Path.source, Path.source])
  obtain ⟨k, hk⟩ : ∃ k : ℤ, g 1 = g 0 + k := shift _ _ (by rw [eg, eg, Path.source, Path.target])
  let A : Path (a 0 + m) (a 1 + m) :=
    { toFun := fun t => a t + m
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let B : Path (g 0) (g 1) :=
    { toFun := g
      continuous_toFun := g.continuous
      source' := rfl
      target' := rfl }
  let C : Path (a 0 + m + k) (a 1 + m + k) :=
    { toFun := fun t => a t + m + k
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  have hk' : g 1 = a 0 + m + k := by rw [hk, hm]
  let L : Path (a 1 + m) (a 1 + m + k) :=
    (A.symm.cast rfl hm).trans (B.trans (C.cast hk' rfl))
  have hL : ContinuousMap.IsPathLift Circle.expCovering L.toContinuousMap
      (f.comp (p.symm.trans (γ.trans p)).toContinuousMap) := by
    rw [ContinuousMap.isPathLift_iff]
    funext t
    simp only [Function.comp_apply, ContinuousMap.comp_apply, Path.coe_toContinuousMap, L,
      Path.trans_apply, Path.symm_apply, Path.cast_coe]
    split_ifs
    · simp only [A, Path.coe_mk_mk]
      rw [per, ea]
    · simp only [B, Path.coe_mk_mk]
      rw [eg]
    · simp only [C, Path.coe_mk_mk]
      rw [per, per, ea]
  have h1 := toAdd_inducedClassOfMap_mk f _ L.toContinuousMap hL
  have h2 := toAdd_inducedClassOfMap_mk f γ g hg
  have h3 : ((Multiplicative.toAdd (Circle.inducedClassOfMap f y
      (FundamentalGroup.Concat.mk (p.symm.trans (γ.trans p)))) : ℤ) : ℝ) =
      ((Multiplicative.toAdd (Circle.inducedClassOfMap f x (FundamentalGroup.Concat.mk γ)) :
        ℤ) : ℝ) := by
    rw [h1, h2, Path.coe_toContinuousMap, L.target, L.source, hk]
    ring
  exact Multiplicative.toAdd.injective (by exact_mod_cast h3)

/-- Independence of the base point, as a composite: the induced class at `y`, composed with the
change of base point along a path `p` from `x` to `y`, is the induced class at `x`.
Catalogue: qt-def-cohomology-class-induced-by-a-map-to-the-circle. -/
theorem inducedClassOfMap_comp_ofPath {N : Type u} [TopologicalSpace N] (f : C(N, Circle))
    {x y : N} (p : Path x y) :
    (Circle.inducedClassOfMap f y).comp
        (MulEquiv.op (FundamentalGroup.fundamentalGroupMulEquivOfPath p)).toMonoidHom =
      Circle.inducedClassOfMap f x := by
  ext c
  obtain ⟨γ, rfl⟩ := exists_mk_eq c
  exact inducedClassOfMap_mk_conj f p γ

/-- The predicate does not depend on the base point: along a path `p` from `x` to `y`, `(N, φ)`
fibers over the circle at `y` if and only if `(N, φ ∘ p_*)` does at `x`, where `p_*` is the
change of base point along `p`.
Catalogue: qt-def-fibered-class-over-the-circle. -/
theorem fibersOverCircle_comp_ofPath_iff (N : Type u) [TopologicalSpace N] {x y : N}
    (p : Path x y) (φ : FundamentalGroup.Concat N y →* Multiplicative ℤ) :
    FibersOverCircle N x
        (φ.comp (MulEquiv.op (FundamentalGroup.fundamentalGroupMulEquivOfPath p)).toMonoidHom) ↔
      FibersOverCircle N y φ := by
  constructor
  · rintro ⟨F, _, f, hf, hφ⟩
    refine ⟨F, inferInstance, f, hf, ?_⟩
    rw [← inducedClassOfMap_comp_ofPath f p] at hφ
    ext c
    obtain ⟨d, rfl⟩ :=
      (MulEquiv.op (FundamentalGroup.fundamentalGroupMulEquivOfPath p)).surjective c
    exact DFunLike.congr_fun hφ d
  · rintro ⟨F, _, f, hf, rfl⟩
    exact ⟨F, inferInstance, f, hf, (inducedClassOfMap_comp_ofPath f p).symm⟩

/-- The circle fibers over itself with a class that is neither trivial nor onto: the squaring map
`z ↦ z²`, a bundle with fibre `{z | z² = 1}`, induces twice the winding number (used in the proof;
the statement names no witness). So the predicate does not force `φ` to be primitive, and on `S¹`
it holds for a class that is neither trivial nor a generator.
Catalogue: qt-def-fibered-class-over-the-circle. -/
theorem exists_ne_one_not_surjective_fibersOverCircle_circle :
    ∃ φ : FundamentalGroup.Concat Circle 1 →* Multiplicative ℤ,
      φ ≠ 1 ∧ ¬ Function.Surjective φ ∧ FibersOverCircle Circle 1 φ := by
  let P : Circle →* Circle := powMonoidHom 2
  have hc : Continuous P := continuous_pow 2
  let sq : C(Circle, Circle) := ⟨P, hc⟩
  have hsq : ∀ t : ℝ, sq (Circle.expCovering t) = Circle.expCovering (2 * t) := by
    intro t
    show Circle.expCovering t ^ 2 = _
    rw [Circle.expCovering_apply, Circle.expCovering_apply, pow_two, ← Circle.exp_add]
    ring_nf
  have hlift : ∀ (ω : C(unitInterval, Circle)) (l : C(unitInterval, ℝ)),
      ContinuousMap.IsPathLift Circle.expCovering l ω →
      ContinuousMap.IsPathLift Circle.expCovering ⟨fun t => 2 * l t, by fun_prop⟩
        (sq.comp ω) := by
    intro ω l hl
    rw [ContinuousMap.isPathLift_iff] at hl ⊢
    funext t
    have ht := congrFun hl t
    simp only [Function.comp_apply] at ht
    show Circle.expCovering (2 * l t) = sq (ω t)
    rw [← ht, hsq]
  have hsurj : Function.Surjective P := fun z =>
    ⟨Circle.exp (Complex.arg z / 2), by
      show Circle.exp (Complex.arg z / 2) ^ 2 = z
      rw [pow_two, ← Circle.exp_add, add_halves, Circle.exp_arg]⟩
  have hQ : Topology.IsQuotientMap P := hc.isClosedMap.isQuotientMap hc hsurj
  have hfin : {w : ℂ | w ^ 2 = 1}.Finite := by
    refine (Polynomial.nthRoots 2 (1 : ℂ)).toFinset.finite_toSet.subset fun w hw => ?_
    simp only [Multiset.mem_toFinset, Finset.mem_coe]
    exact (Polynomial.mem_nthRoots (by norm_num)).2 hw
  have hD : IsDiscrete (P.ker : Set Circle) := by
    refine Set.Finite.isDiscrete ((hfin.preimage Circle.coe_injective.injOn).subset
      fun z hz => ?_)
    have hz' : z ^ 2 = 1 := hz
    have h2 := congrArg (fun w : Circle => (w : ℂ)) hz'
    simpa [pow_two] using h2
  have hq := hQ.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hD
  have hcm : IsCoveringMap P := IsQuotientCoveringMap.isCoveringMap _ _ hq
  have hbun : Bundle.IsFiberBundle (P ⁻¹' {1}) sq := by
    intro z
    have hcov : IsEvenlyCovered P z (P ⁻¹' {z}) := hcm z
    obtain ⟨s, hs⟩ := hq.toIsQuotientMap.surjective z
    have : Nonempty (P ⁻¹' {z}) := ⟨⟨s, hs⟩⟩
    have := hcov.discreteTopology_fiber
    have := (hcm 1).discreteTopology_fiber
    let E : P ⁻¹' {z} ≃ P ⁻¹' {1} :=
      (hq.fiberEquivGroup ⟨s, hs⟩).trans (hq.fiberEquivGroup ⟨1, map_one P⟩).symm
    exact ⟨hcov.toTrivialization.transFiberHomeomorph E.toHomeomorphOfDiscrete,
      hcov.mem_toTrivialization_baseSet⟩
  refine ⟨Circle.inducedClassOfMap sq 1, fun h => ?_, fun hs => ?_,
    P ⁻¹' {1}, inferInstance, sq, hbun, rfl⟩
  · have h1 := toAdd_inducedClassOfMap_mk sq windingLoop _
      (hlift windingLoop.toContinuousMap ⟨Subtype.val, continuous_subtype_val⟩
        (by rw [ContinuousMap.isPathLift_iff]; rfl))
    rw [h] at h1
    norm_num at h1
  · obtain ⟨c, hc1⟩ := hs (Multiplicative.ofAdd 1)
    obtain ⟨γ, rfl⟩ := exists_mk_eq c
    obtain ⟨g, hg⟩ := exists_isPathLift γ.toContinuousMap
    have h1 := toAdd_inducedClassOfMap_mk sq γ _ (hlift _ g hg)
    have h2 := toAdd_inducedClassOfMap_mk (ContinuousMap.id Circle) γ g hg
    rw [hc1] at h1
    simp only [ContinuousMap.coe_mk, toAdd_ofAdd, Int.cast_one] at h1
    have h3 : ((1 : ℤ) : ℝ) = ((2 * Multiplicative.toAdd (Circle.inducedClassOfMap (ContinuousMap.id Circle) 1
        (FundamentalGroup.Concat.mk γ)) : ℤ) : ℝ) := by
      push_cast
      linarith
    have h4 : (1 : ℤ) = 2 * Multiplicative.toAdd (Circle.inducedClassOfMap (ContinuousMap.id Circle) 1
        (FundamentalGroup.Concat.mk γ)) := by exact_mod_cast h3
    omega

/-! ### The other wordings of the library

`Topology.FibersOverCircle` states the same condition with Mathlib's fundamental group, and with the
actual fibres `f⁻¹(b)` in place of one fibre `F`; `Manifold3.FibersOverCircle` asks in addition that the fibres
be compact orientable surfaces. -/

/-- The winding number of the image under `f` of a loop `γ` at `x`, read off a lift `l` of
`f ∘ γ` through `Circle.expCovering`: it is `k` exactly when `l 1 − l 0 = k`. -/
theorem windingNumber_map_eq_iff {N : Type u} [TopologicalSpace N] {x : N} (f : C(N, Circle))
    (γ : Path x x) (l : C(unitInterval, ℝ))
    (hl : ContinuousMap.IsPathLift Circle.expCovering l (f.comp γ.toContinuousMap)) (k : ℤ) :
    Circle.windingNumber (f x) (FundamentalGroup.map f x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = Multiplicative.ofAdd k ↔
      l 1 - l 0 = k :=
  windingNumber_eq_iff_lift (γ.map f.continuous) l hl k

/-- Agreement with `Topology.FibersOverCircle`: when the class `φ` on `FundamentalGroup.Concat`
and the class `φ'` on Mathlib's fundamental group take the same value on every loop at `x`, the
pair `(N, φ)` fibers over the circle in the sense of this file if and only if `(N, φ')` does in
the sense of `Topology.FibersOverCircle`.  From left to right the fibre `F` is replaced by the
actual fibres; from right to left one fibre serves for all points because the circle is
connected. -/
theorem fibersOverCircle_iff_topology_fibersOverCircle (N : Type u) [TopologicalSpace N] (x : N)
    (φ : FundamentalGroup.Concat N x →* Multiplicative ℤ)
    (φ' : FundamentalGroup N x →* Multiplicative ℤ)
    (h : ∀ γ : Path x x, φ (FundamentalGroup.Concat.mk γ) =
      φ' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) :
    FibersOverCircle N x φ ↔ Topology.FibersOverCircle φ' := by
  rw [fibersOverCircle_iff_exists_lift]
  constructor
  · rintro ⟨F, _, f, hf, hφ⟩
    refine ⟨f, fun b => ?_, fun c => ?_⟩
    · obtain ⟨e, he⟩ := hf b
      obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
      exact ⟨e', he' ▸ he⟩
    · obtain ⟨γ, rfl⟩ : ∃ γ : Path x x,
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = c := by
        obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath c)
        exact ⟨γ, by rw [show Path.Homotopic.Quotient.mk γ = FundamentalGroup.toPath c from hγ]⟩
      obtain ⟨l, hl, hd⟩ := hφ γ
      rw [← h γ]
      exact (windingNumber_map_eq_iff f γ l hl _).2 hd
  · rintro ⟨f, hf, hφ'⟩
    refine ⟨f ⁻¹' {1}, inferInstance, f, fun b => ?_, fun γ => ?_⟩
    · obtain ⟨e, he⟩ := hf b
      obtain ⟨g⟩ := Bundle.Trivialization.nonempty_homeomorph_fiber hf b 1
      exact ⟨e.transFiberHomeomorph g, he⟩
    · obtain ⟨l, hl⟩ := exists_isPathLift (f.comp γ.toContinuousMap)
      refine ⟨l, hl, ?_⟩
      rw [h γ]
      exact (windingNumber_map_eq_iff f γ l hl _).1 (hφ' _)

/-- `Manifold3.FibersOverCircle` is the condition of this file together with a condition on the
fibres: for classes `φ` and `φ'` that take the same value on every loop at `x`, if `(N, φ')`
fibers over the circle with compact orientable surfaces as fibres, then `(N, φ)` fibers over the
circle in the sense of this file. -/
theorem fibersOverCircle_of_manifold3_fibersOverCircle (N : Type u) [TopologicalSpace N] (x : N)
    (φ : FundamentalGroup.Concat N x →* Multiplicative ℤ)
    (φ' : FundamentalGroup N x →* Multiplicative ℤ)
    (h : ∀ γ : Path x x, φ (FundamentalGroup.Concat.mk γ) =
      φ' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
    (hφ' : Manifold3.FibersOverCircle φ') : FibersOverCircle N x φ := by
  obtain ⟨f, hf, -, hφ⟩ := hφ'
  exact (fibersOverCircle_iff_topology_fibersOverCircle N x φ φ' h).2 ⟨f, hf, hφ⟩

end FibersOverCircle
