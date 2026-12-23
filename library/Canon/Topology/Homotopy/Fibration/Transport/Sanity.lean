import Canon.Topology.Homotopy.Fibration.Transport
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Homotopy.Lifting

universe u

open Metric Set ContinuousMap unitInterval

local notation "𝕊" n:max => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "𝔻" n:max => closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "∂𝔻" n:max =>
  (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

namespace ContinuousMap.TransportSanity

/-- Every topological group is a topological monoid.
Catalogue: ht-def-topological-monoid. -/
theorem continuousMul_of_isTopologicalGroup (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : ContinuousMul G :=
  inferInstance

/-- Non-instance of ⸢homeomorphism⸣: the constant map at `0` is a self-homotopy-equivalence of
the contractible interval `I`.
Catalogue: ht-def-aut-x-topological-monoid-of-self-homotopy-equivalences. -/
theorem exists_homotopyAut_const_unitInterval :
    ∃ f : HomotopyAut I, f.1 = ContinuousMap.const I 0 := by
  have H : ((ContinuousMap.const I (0 : I)).comp (ContinuousMap.const I 0)).Homotopic
      (ContinuousMap.id I) :=
    ⟨{ toFun := fun p => ⟨(p.1 : ℝ) * p.2, unitInterval.mul_mem p.1.2 p.2.2⟩
       continuous_toFun := (by fun_prop : Continuous fun p : I × I => (p.1 : ℝ) * p.2).subtype_mk _
       map_zero_left := fun x => by ext; simp
       map_one_left := fun x => by ext; simp }⟩
  exact ⟨⟨_, ⟨⟨ContinuousMap.const I 0, ContinuousMap.const I 0, H, H⟩, rfl⟩⟩, rfl⟩

/-- Non-instance: the constant self-map of the two-point discrete space `Bool` is not a homotopy
equivalence, so it is not in `Aut(Bool)`.
Catalogue: ht-def-aut-x-topological-monoid-of-self-homotopy-equivalences. -/
theorem not_exists_homotopyAut_const_bool :
    ¬ ∃ f : HomotopyAut Bool, f.1 = ContinuousMap.const Bool true := by
  rintro ⟨⟨g, e, he⟩, rfl⟩
  obtain ⟨H⟩ := e.left_inv
  have h : ∀ b, H (0, b) = H (1, b) := fun b =>
    PreconnectedSpace.constant inferInstance (f := fun t : I => H (t, b)) (by fun_prop)
  have h1 := h true
  have h2 := h false
  simp only [Homotopy.apply_zero, Homotopy.apply_one, ContinuousMap.comp_apply, he,
    ContinuousMap.const_apply, ContinuousMap.id_apply] at h1 h2
  exact Bool.false_ne_true (h2.symm.trans h1)

/-- A transposition of the discrete three-point space, as an element of `Aut(Fin 3)`. -/
def swapAut (i j : Fin 3) : HomotopyAut (Fin 3) :=
  ⟨_, ⟨(Homeomorph.mk (Equiv.swap i j) continuous_of_discreteTopology
    continuous_of_discreteTopology).toHomotopyEquiv, rfl⟩⟩

/-- Characterisation (product is composition `f ∘ g`): `((0 1) * (1 2))(1) = (0 1)(2) = 2`,
whereas the opposite order gives `(1 2)(0) = 0`.
Catalogue: ht-def-aut-x-topological-monoid-of-self-homotopy-equivalences. -/
theorem swapAut_mul_apply : (swapAut 0 1 * swapAut 1 2).1 1 = 2 := by
  show Equiv.swap (0 : Fin 3) 1 (Equiv.swap (1 : Fin 3) 2 1) = 2
  decide

/-- Degenerate: `Aut(∅)` and `Aut(pt)` are the one-element monoid (every self-map of the empty
space and of the point is the identity).
Catalogue: ht-def-aut-x-topological-monoid-of-self-homotopy-equivalences. -/
theorem subsingleton_homotopyAut_empty_punit :
    Subsingleton (HomotopyAut Empty) ∧ Subsingleton (HomotopyAut PUnit) :=
  ⟨⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun x => x.elim)⟩,
    ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩⟩

/-- The height map `Sⁿ → I`, `v ↦ (1 - v₀) / 2`: `0` at `e₀`, `1` at `-e₀`. -/
noncomputable def sphereHeight (n : ℕ) : C(𝕊 n, I) :=
  ⟨fun v => Set.projIcc 0 1 zero_le_one ((1 - (v : EuclideanSpace ℝ (Fin (n + 1))) 0) / 2),
    continuous_projIcc.comp (by fun_prop)⟩

/-- Characterisation: the fiber of `I^{Sⁿ} → I` over `0` contains the non-constant height map
(a based map, not a constant one).
Catalogue: ht-con-free-mapping-space-evaluation-fibration. -/
theorem sphereHeight_mem_sphereEvalFiber (n : ℕ) :
    sphereHeight n ∈ sphereEvalFiber n I 0 ∧ sphereHeight n ≠ ContinuousMap.const _ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · simp [sphereEvalFiber, sphereEval, sphereHeight]
  · have := congrArg (fun f : C(𝕊 n, I) => (f ⟨-EuclideanSpace.single 0 1, by simp⟩ : ℝ)) h
    norm_num [sphereHeight] at this

/-- Non-instance: the fiber over `x` contains the constant map at `x` and not the constant map at
any other point.
Catalogue: ht-con-free-mapping-space-evaluation-fibration. -/
theorem const_mem_sphereEvalFiber_iff (n : ℕ) {X : Type u} [TopologicalSpace X] (x y : X) :
    ContinuousMap.const (𝕊 n) y ∈ sphereEvalFiber n X x ↔ y = x := by
  simp [sphereEvalFiber, sphereEval]

/-- On `S⁰ ⊂ ℝ` the coordinate of a point is `±1`, so it is never `0`. -/
theorem sphere_zero_coord_ne_zero (v : 𝕊 0) : (v : EuclideanSpace ℝ (Fin 1)) 0 ≠ 0 := by
  intro h
  have hv : ‖(v : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, h] at hv
  norm_num at hv

/-- Degenerate (`n = 0`): the fiber of `X^{S⁰} → X` over `x` is a copy of `X`; evaluation at the
other point `-e₀` of `S⁰` maps it onto `X`.
Catalogue: ht-con-free-mapping-space-evaluation-fibration. -/
theorem exists_mem_sphereEvalFiber_zero {X : Type u} [TopologicalSpace X] (x y : X) :
    ∃ f ∈ sphereEvalFiber 0 X x, f ⟨-EuclideanSpace.single 0 1, by simp⟩ = y := by
  have hc : IsClopen {v : 𝕊 0 | 0 < (v : EuclideanSpace ℝ (Fin 1)) 0} := by
    refine ⟨?_, isOpen_lt continuous_const (by fun_prop)⟩
    have : {v : 𝕊 0 | 0 < (v : EuclideanSpace ℝ (Fin 1)) 0} =
        {v : 𝕊 0 | 0 ≤ (v : EuclideanSpace ℝ (Fin 1)) 0} :=
      Set.ext fun v => by
        simp only [mem_ofPred_eq]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (sphere_zero_coord_ne_zero v).symm⟩
    rw [this]
    exact isClosed_le continuous_const (by fun_prop)
  refine ⟨⟨fun v => if 0 < (v : EuclideanSpace ℝ (Fin 1)) 0 then x else y,
    continuous_if (by simp [hc.frontier_eq]) continuousOn_const continuousOn_const⟩, ?_, ?_⟩
  · simp [sphereEvalFiber, sphereEval]
  · simp

/-- Non-instance: the height map `Dⁿ⁺¹ → I` sends `e₀` to `0` but `-e₀ ∈ Sⁿ` to `1`, so it is not
a map of pairs `(Dⁿ⁺¹, Sⁿ) → (I, {0})`.
Catalogue: ht-con-relative-evaluation-fibration-x-a-cs-n-1-s-n-1-a. -/
theorem diskHeight_not_mem_mapsOfPairs (n : ℕ) :
    (⟨fun v => Set.projIcc 0 1 zero_le_one ((1 - (v : EuclideanSpace ℝ (Fin (n + 1))) 0) / 2),
      continuous_projIcc.comp (by fun_prop)⟩ : C(𝔻 n, I)) ∉
      mapsOfPairs (∂𝔻 n) ({0} : Set I) := by
  intro h
  have := congrArg Subtype.val (h (x := ⟨-EuclideanSpace.single 0 1, by simp⟩) (by simp))
  norm_num at this

/-- Characterisation: the tent map `v ↦ 1 - ‖v‖` is a map of pairs `(Dⁿ⁺¹, Sⁿ) → (I, {0})`
(the condition is imposed on `Sⁿ` only) and lies over `0` for the relative evaluation.
Catalogue: ht-con-relative-evaluation-fibration-x-a-cs-n-1-s-n-1-a. -/
theorem diskTent_mem_diskEvalOfPairsFiber (n : ℕ) :
    ∃ h : (⟨fun v => Set.projIcc 0 1 zero_le_one (1 - ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖),
      continuous_projIcc.comp (by fun_prop)⟩ : C(𝔻 n, I)) ∈ mapsOfPairs (∂𝔻 n) ({0} : Set I),
      ⟨_, h⟩ ∈ diskEvalOfPairsFiber n ({0} : Set I) ⟨0, rfl⟩ ∧
      ¬ MapsTo (fun v : 𝔻 n => Set.projIcc (0 : ℝ) 1 zero_le_one
        (1 - ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖)) univ ({0} : Set I) := by
  refine ⟨fun v hv => ?_, Subsingleton.elim _ _, fun h => ?_⟩
  · simp only [mem_preimage, mem_sphere_iff_norm, sub_zero] at hv
    simp [hv]
  · have := congrArg Subtype.val (h (x := ⟨0, by simp⟩) (mem_univ _))
    norm_num at this

/-- Degenerate: for `A = ∅` there is no map of pairs `(Dⁿ⁺¹, Sⁿ) → (X, ∅)`, since `Sⁿ` is
nonempty.
Catalogue: ht-con-relative-evaluation-fibration-x-a-cs-n-1-s-n-1-a. -/
theorem mapsOfPairs_empty (n : ℕ) (X : Type u) [TopologicalSpace X] :
    mapsOfPairs (∂𝔻 n) (∅ : Set X) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hf =>
    hf (x := ⟨EuclideanSpace.single 0 1, by simp⟩) (by simp)

/-- On `D¹ ⊂ ℝ`, the boundary `S⁰` consists of `±1`. -/
theorem boundary_disk_zero {v : 𝔻 0} (hv : v ∈ ∂𝔻 0) :
    (v : EuclideanSpace ℝ (Fin 1)) 0 = 1 ∨ (v : EuclideanSpace ℝ (Fin 1)) 0 = -1 := by
  have key : ‖(v : EuclideanSpace ℝ (Fin 1))‖ = |(v : EuclideanSpace ℝ (Fin 1)) 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hv' : ‖(v : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simpa using hv
  rw [key] at hv'
  exact abs_eq zero_le_one |>.1 hv'

/-- The lift `D¹ → ℝ`, `v ↦ (1 + v₀) / 2`, of the winding map. -/
noncomputable def windLift : C(𝔻 0, ℝ) :=
  ⟨fun v => (1 + (v : EuclideanSpace ℝ (Fin 1)) 0) / 2, by fun_prop⟩

/-- The quotient `ℝ → S¹ = ℝ/ℤ`. -/
def circleCoe : C(ℝ, AddCircle (1 : ℝ)) :=
  ⟨(↑), (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩

/-- The winding map `(D¹, S⁰) → (S¹, 0)`. -/
theorem windLift_mem : circleCoe.comp windLift ∈ mapsOfPairs (∂𝔻 0)
    ({((0 : ℝ) : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) := fun v hv => by
  rcases boundary_disk_zero hv with h | h <;>
    simp [circleCoe, windLift, h, AddCircle.coe_period]

/-- The constant map `(D¹, S⁰) → (S¹, 0)`. -/
theorem constLift_mem : circleCoe.comp (ContinuousMap.const (𝔻 0) (0 : ℝ)) ∈ mapsOfPairs (∂𝔻 0)
    ({((0 : ℝ) : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) := fun _ _ => rfl

/-- Test (`π₁(S¹) ≠ 0` in the cone model): the winding map `(D¹, S⁰) → (S¹, 0)` and the
constant map are not homotopic rel `S⁰`, though they are freely homotopic (`D¹` is contractible).
Catalogue: ht-not-n-1-x-x-as-relative-homotopy-classes-of-maps-cs-s-x-x. -/
theorem coneClasses_wind_ne_const :
    (⟦⟨_, windLift_mem⟩⟧ : HomotopyGroup.ConeClasses 0 (AddCircle (1 : ℝ)) ((0 : ℝ) : _)) ≠
      ⟦⟨_, constLift_mem⟩⟧ := by
  intro h
  have : PreconnectedSpace (𝔻 0) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_closedBall
  have h' : (circleCoe.comp windLift).HomotopicRel
      (circleCoe.comp (ContinuousMap.const (𝔻 0) (0 : ℝ))) (∂𝔻 0) := Quotient.exact h
  have e₀ : (⟨EuclideanSpace.single 0 1, by simp⟩ : 𝔻 0) ∈ ∂𝔻 0 := by simp
  have e₁ : (⟨-EuclideanSpace.single 0 1, by simp⟩ : 𝔻 0) ∈ ∂𝔻 0 := by simp
  have hl := ((AddCircle.isCoveringMap_coe (1 : ℝ)).homotopicRel_iff_comp
    (f₀ := windLift) (f₁ := ContinuousMap.const (𝔻 0) (0 : ℝ)) (S := ∂𝔻 0)
    ⟨_, e₁, by norm_num [windLift]⟩).2 h'
  have := hl.fst_eq_snd e₀
  norm_num [windLift] at this

/-- Degenerate: `πₙ₊₁(pt)` in the cone model has one element.
Catalogue: ht-not-n-1-x-x-as-relative-homotopy-classes-of-maps-cs-s-x-x. -/
theorem subsingleton_coneClasses_punit (n : ℕ) :
    Subsingleton (HomotopyGroup.ConeClasses n PUnit.{u + 1} PUnit.unit) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound <| by
    rw [show f = g from Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)]⟩

/-- Characterisation (contractible target): `πₙ₊₁(ℝ, 0)` in the cone model has one element, by
the straight-line homotopy, which is rel `Sⁿ` since both maps send `Sⁿ` to `0`.
Catalogue: ht-not-n-1-x-x-as-relative-homotopy-classes-of-maps-cs-s-x-x. -/
theorem subsingleton_coneClasses_real (n : ℕ) :
    Subsingleton (HomotopyGroup.ConeClasses n ℝ 0) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound ?_⟩
  refine ⟨{ toHomotopy := Homotopy.affine _ _, prop' := fun t y hy => ?_ }⟩
  have hf : f.1 y = 0 := f.2 hy
  have hg : g.1 y = 0 := g.2 hy
  simp [hf, hg]

/-- Nonemptiness: `πₙ₊₁(X, x)` in the cone model contains the class of the constant map.
Catalogue: ht-not-n-1-x-x-as-relative-homotopy-classes-of-maps-cs-s-x-x. -/
theorem nonempty_coneClasses (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) :
    Nonempty (HomotopyGroup.ConeClasses n X x) :=
  ⟨Quotient.mk (HomotopyGroup.coneSetoid n X x) ⟨ContinuousMap.const _ x, fun _ _ => rfl⟩⟩

/-- Non-instance of ⸢group⸣: the unit interval `I` under multiplication is a topological monoid
(the product `I × I → I` is continuous), yet `0` has no inverse in it, so a topological monoid
need not be a topological group.
Catalogue: ht-def-topological-monoid. -/
theorem continuousMul_unitInterval_not_isUnit_zero : ContinuousMul I ∧ ¬ IsUnit (0 : I) :=
  ⟨⟨((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩,
    not_isUnit_zero⟩

/-- Non-instance of ⸢jointly continuous⸣: on `ℤ` written multiplicatively (the product
of `m` and `n` is `m + n`), with the cofinite topology, each translation `x ↦ a * x`, `x ↦ x * a`
is continuous (it is injective), but the product `ℤ × ℤ → ℤ` is not: every product neighbourhood
of `(1, 0)` meets the antidiagonal `{(m, -m)}`, where the product is the unit `0`.
Catalogue: ht-def-topological-monoid. -/
theorem separatelyContinuousMul_not_continuousMul_cofinite :
    (letI : TopologicalSpace (Multiplicative ℤ) := .cofinite;
      SeparatelyContinuousMul (Multiplicative ℤ) ∧ ¬ ContinuousMul (Multiplicative ℤ)) := by
  let _ : TopologicalSpace (Multiplicative ℤ) := .cofinite
  have hopen : ∀ s : Set (Multiplicative ℤ), IsOpen s ↔ (s.Nonempty → sᶜ.Finite) :=
    fun _ => Iff.rfl
  have hinj : ∀ f : Multiplicative ℤ → Multiplicative ℤ, Function.Injective f →
      Continuous f := fun f hf => continuous_def.2 fun s hs => (hopen _).2 fun ⟨x, hx⟩ => by
    rw [← Set.preimage_compl]
    exact ((hopen s).1 hs ⟨_, hx⟩).preimage hf.injOn
  refine ⟨⟨fun {a} => hinj _ (mul_right_injective a), fun {a} => hinj _ (mul_left_injective a)⟩,
    fun h => ?_⟩
  have h1 : IsOpen ({1}ᶜ : Set (Multiplicative ℤ)) := (hopen _).2 fun _ => by simp
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := isOpen_prod_iff.1 (h1.preimage h.continuous_mul)
    (Multiplicative.ofAdd 1) 1 (by simp)
  obtain ⟨x, hx⟩ := (((hopen u).1 hu ⟨_, hau⟩).union
    (((hopen v).1 hv ⟨_, hbv⟩).preimage inv_injective.injOn)).infinite_compl.nonempty
  simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage] at hx
  have := huv (Set.mk_mem_prod (not_not.1 hx.1) (not_not.1 hx.2))
  simp at this

end ContinuousMap.TransportSanity
