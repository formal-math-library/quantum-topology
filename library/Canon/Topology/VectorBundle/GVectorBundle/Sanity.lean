import Canon.Topology.VectorBundle.GVectorBundle
import Canon.Lemmas.Topology.VectorBundle.IdempotentLine
import Canon.Lemmas.Topology.VectorBundle.TrivializationOfEquiv
import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Instances.Int

/-!
# Tests for `G`-vector bundles
-/

namespace Topology.GVectorBundle

open Bundle Module

universe u v w

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The projection `p` is a `G`-map: `p (g ξ) = g p(ξ)`. -/
theorem proj_smul (E : GVectorBundle.{u, v, w} G X) (g : G) (z : TotalSpace ℂ E.Fiber) :
    (g • z).proj = g • z.proj := by
  obtain ⟨x, v⟩ := z
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x
  rw [hL]

/-- The projection `p` is continuous. -/
theorem continuous_proj (E : GVectorBundle.{u, v, w} G X) : Continuous (π ℂ E.Fiber) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨n, e, hx, -⟩ := E.exists_trivialization z.proj
  exact e.continuousAt_proj (e.mem_source.2 hx)

/-- The total space is a `G`-space: the action is jointly continuous. -/
theorem continuous_smul_prod (E : GVectorBundle.{u, v, w} G X) :
    Continuous fun p : G × TotalSpace ℂ E.Fiber => p.1 • p.2 :=
  continuous_smul

/-- The orbit map of a point of the total space is continuous. -/
theorem continuous_smul_left (E : GVectorBundle.{u, v, w} G X) (z : TotalSpace ℂ E.Fiber) :
    Continuous fun g : G => g • z :=
  continuous_id.smul continuous_const

/-- The action on the total space is an action: `g (h ξ) = (g h) ξ`. -/
theorem smul_smul_mk (E : GVectorBundle.{u, v, w} G X) (g h : G) (z : TotalSpace ℂ E.Fiber) :
    g • h • z = (g * h) • z :=
  smul_smul g h z

/-- Translation by `g` from `E_x` to `E_{g x}` commutes with multiplication by complex scalars. -/
theorem smul_mk_smul (E : GVectorBundle.{u, v, w} G X) (g : G) (x : X) (c : ℂ) (v : E.Fiber x) :
    ∃ w : E.Fiber (g • x), g • (⟨x, v⟩ : TotalSpace ℂ E.Fiber) = ⟨g • x, w⟩ ∧
      g • (⟨x, c • v⟩ : TotalSpace ℂ E.Fiber) = ⟨g • x, c • w⟩ := by
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x
  exact ⟨L v, hL v, by rw [hL, map_smul]⟩

/-- Translation by `g` from `E_x` to `E_{g x}` is additive. -/
theorem smul_mk_add (E : GVectorBundle.{u, v, w} G X) (g : G) (x : X) (v v' : E.Fiber x) :
    ∃ w w' : E.Fiber (g • x), g • (⟨x, v⟩ : TotalSpace ℂ E.Fiber) = ⟨g • x, w⟩ ∧
      g • (⟨x, v'⟩ : TotalSpace ℂ E.Fiber) = ⟨g • x, w'⟩ ∧
      g • (⟨x, v + v'⟩ : TotalSpace ℂ E.Fiber) = ⟨g • x, w + w'⟩ := by
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x
  exact ⟨L v, L v', hL v, hL v', by rw [hL, map_add]⟩

/-- Translation by `g` carries the zero of `E_x` to the zero of `E_{g x}`: the zero section is
`G`-invariant. -/
theorem smul_mk_zero (E : GVectorBundle.{u, v, w} G X) (g : G) (x : X) :
    g • (⟨x, 0⟩ : TotalSpace ℂ E.Fiber) = ⟨g • x, 0⟩ := by
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x
  rw [hL, map_zero]

/-- A trivialization that is linear on the fibre over a point `y` of its base set is
injective on that fibre. -/
theorem injective_trivialization_snd (E : GVectorBundle.{u, v, w} G X) {n : ℕ}
    (e : Trivialization (Fin n → ℂ) (π ℂ E.Fiber)) {y : X} (hy : y ∈ e.baseSet) :
    Function.Injective fun v : E.Fiber y => (e ⟨y, v⟩).2 := by
  intro v w h
  have hv : (⟨y, v⟩ : TotalSpace ℂ E.Fiber) ∈ e.source := e.mem_source.2 hy
  have hw : (⟨y, w⟩ : TotalSpace ℂ E.Fiber) ∈ e.source := e.mem_source.2 hy
  exact TotalSpace.mk_inj.1
    (e.injOn hv hw (Prod.ext ((e.coe_fst hv).trans (e.coe_fst hw).symm) h))

/-- A trivialization is onto `ℂⁿ` on the fibre over a point `y` of its base set. -/
theorem surjective_trivialization_snd (E : GVectorBundle.{u, v, w} G X) {n : ℕ}
    (e : Trivialization (Fin n → ℂ) (π ℂ E.Fiber)) {y : X} (hy : y ∈ e.baseSet) :
    Function.Surjective fun v : E.Fiber y => (e ⟨y, v⟩).2 := by
  intro c
  have ht : (y, c) ∈ e.target := by rw [e.target_eq]; exact ⟨hy, Set.mem_univ _⟩
  have hp : (e.toOpenPartialHomeomorph.symm (y, c)).proj = y := e.proj_symm_apply ht
  have h : e (e.toOpenPartialHomeomorph.symm (y, c)) = (y, c) := e.apply_symm_apply ht
  generalize e.toOpenPartialHomeomorph.symm (y, c) = z at hp h
  obtain ⟨y', u⟩ := z
  obtain rfl : y' = y := hp
  exact ⟨u, congrArg Prod.snd h⟩

/-- The fibre over a point of the base set of a trivialization with fibre `ℂⁿ` has dimension
`n`. -/
theorem finrank_fiber_eq (E : GVectorBundle.{u, v, w} G X) {n : ℕ}
    (e : Trivialization (Fin n → ℂ) (π ℂ E.Fiber)) {y : X} (hy : y ∈ e.baseSet)
    (hlin : IsLinearMap ℂ fun v : E.Fiber y => (e ⟨y, v⟩).2) : finrank ℂ (E.Fiber y) = n := by
  have h := (LinearEquiv.ofBijective (hlin.mk' _)
    ⟨injective_trivialization_snd E e hy, surjective_trivialization_snd E e hy⟩).finrank_eq
  rwa [finrank_fin_fun] at h

/-- Every fibre is a finite-dimensional complex vector space. -/
theorem finiteDimensional_fiber (E : GVectorBundle.{u, v, w} G X) (x : X) :
    FiniteDimensional ℂ (E.Fiber x) := by
  obtain ⟨n, e, hx, hlin⟩ := E.exists_trivialization x
  exact Module.Finite.of_injective ((hlin x hx).mk' _) (injective_trivialization_snd E e hx)

/-- The rank `x ↦ dim E_x` is locally constant. -/
theorem isLocallyConstant_finrank (E : GVectorBundle.{u, v, w} G X) :
    IsLocallyConstant fun x => finrank ℂ (E.Fiber x) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  obtain ⟨n, e, hx, hlin⟩ := E.exists_trivialization x
  refine ⟨e.baseSet, e.open_baseSet, hx, fun y hy => ?_⟩
  rw [finrank_fiber_eq E e hy (hlin y hy), finrank_fiber_eq E e hx (hlin x hx)]

/-- The fibres over the points of an orbit have the same dimension. -/
theorem finrank_fiber_smul (E : GVectorBundle.{u, v, w} G X) (g : G) (x : X) :
    finrank ℂ (E.Fiber (g • x)) = finrank ℂ (E.Fiber x) := by
  have key : ∀ (h : G) (y : X), finrank ℂ (E.Fiber y) ≤ finrank ℂ (E.Fiber (h • y)) := by
    intro h y
    obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk h y
    have := finiteDimensional_fiber E (h • y)
    refine LinearMap.finrank_le_finrank_of_injective (f := L) fun v w hvw => ?_
    have : h • (⟨y, v⟩ : TotalSpace ℂ E.Fiber) = h • ⟨y, w⟩ := by rw [hL, hL, hvw]
    exact TotalSpace.mk_inj.1 (MulAction.injective h this)
  refine le_antisymm ?_ (key g x)
  have h := key g⁻¹ (g • x)
  rwa [inv_smul_smul] at h

/-- Multiplication by scalars is continuous as a map `ℂ × E → E`: the complex structure of the
fibres varies continuously from point to point. -/
theorem continuous_mk_smul_snd (E : GVectorBundle.{u, v, w} G X) :
    Continuous fun p : ℂ × TotalSpace ℂ E.Fiber =>
      (⟨p.2.proj, p.1 • p.2.snd⟩ : TotalSpace ℂ E.Fiber) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨n, e, hx, hlin⟩ := E.exists_trivialization p.2.proj
  have hs : p.2 ∈ e.source := e.mem_source.2 hx
  have he : ContinuousAt (fun q : ℂ × TotalSpace ℂ E.Fiber => e q.2) p :=
    (e.toOpenPartialHomeomorph.continuousAt hs).comp continuousAt_snd
  have hc : ContinuousAt (fun q : ℂ × TotalSpace ℂ E.Fiber =>
      e.toOpenPartialHomeomorph.symm ((e q.2).1, q.1 • (e q.2).2)) p :=
    ContinuousAt.comp (g := e.toOpenPartialHomeomorph.symm)
      (e.toOpenPartialHomeomorph.continuousAt_symm
        (e.mem_target.2 ((e.coe_fst hs).symm ▸ hx)))
      ((continuousAt_fst.comp he).prodMk (continuousAt_fst.smul (continuousAt_snd.comp he)))
  refine hc.congr (Filter.eventually_of_mem
    ((e.open_source.preimage continuous_snd).mem_nhds hs) fun ⟨c, y, v⟩ hq => ?_)
  have hy : y ∈ e.baseSet := e.mem_source.1 hq
  have h := e.symm_apply_mk_proj
    (e.mem_source.2 hy : (⟨y, c • v⟩ : TotalSpace ℂ E.Fiber) ∈ e.source)
  rw [(hlin y hy).map_smul] at h
  simpa [e.coe_fst hq] using h

/-- Multiplication by scalars is continuous in each fibre, for the topology of the total
space. -/
theorem continuous_mk_smul (E : GVectorBundle.{u, v, w} G X) (x : X) (v : E.Fiber x) :
    Continuous fun c : ℂ => (⟨x, c • v⟩ : TotalSpace ℂ E.Fiber) :=
  (continuous_mk_smul_snd E).comp (Continuous.prodMk_left (⟨x, v⟩ : TotalSpace ℂ E.Fiber))

/-- The zero section `x ↦ 0 ∈ E_x` is continuous. -/
theorem continuous_zeroSection (E : GVectorBundle.{u, v, w} G X) :
    Continuous fun x : X => (⟨x, 0⟩ : TotalSpace ℂ E.Fiber) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨n, e, hx, hlin⟩ := E.exists_trivialization x
  have hc : ContinuousAt (fun y => e.toOpenPartialHomeomorph.symm (y, (0 : Fin n → ℂ))) x :=
    (e.toOpenPartialHomeomorph.continuousAt_symm
      (by rw [e.target_eq]; exact ⟨hx, Set.mem_univ _⟩)).comp
      (continuousAt_id.prodMk continuousAt_const)
  refine hc.congr (Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy => ?_)
  have h := e.symm_apply_mk_proj
    (e.mem_source.2 hy : (⟨y, 0⟩ : TotalSpace ℂ E.Fiber) ∈ e.source)
  rwa [(hlin y hy).map_zero] at h

/-- Over a fixed point `x` of `G` the fibre `E_x` is a `G`-module: the action on `E_x` is a
representation of `G`.  In particular a `G`-vector bundle on a one-point space is a
finite-dimensional `G`-module. -/
theorem exists_representation_of_fixed (E : GVectorBundle.{u, v, w} G X) (x : X)
    (hx : ∀ g : G, g • x = x) : ∃ ρ : Representation ℂ G (E.Fiber x),
      ∀ (g : G) (v : E.Fiber x), g • (⟨x, v⟩ : TotalSpace ℂ E.Fiber) = ⟨x, ρ g v⟩ := by
  have key : ∀ g : G, ∃ L : E.Fiber x →ₗ[ℂ] E.Fiber x,
      ∀ v : E.Fiber x, g • (⟨x, v⟩ : TotalSpace ℂ E.Fiber) = ⟨x, L v⟩ := by
    intro g
    obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x
    have hgx := hx g
    generalize g • x = y at L hL hgx
    subst hgx
    exact ⟨L, hL⟩
  choose ρ hρ using key
  refine ⟨{ toFun := ρ, map_one' := ?_, map_mul' := ?_ }, hρ⟩
  · refine LinearMap.ext fun v => (TotalSpace.mk_inj (F := ℂ)).1 ?_
    show (⟨x, ρ 1 v⟩ : TotalSpace ℂ E.Fiber) = ⟨x, v⟩
    rw [← hρ, one_smul]
  · intro g h
    refine LinearMap.ext fun v => (TotalSpace.mk_inj (F := ℂ)).1 ?_
    show (⟨x, ρ (g * h) v⟩ : TotalSpace ℂ E.Fiber) = ⟨x, ρ g (ρ h v)⟩
    rw [← hρ, mul_smul, hρ h, hρ g]

/-- Non-example: no element of `G` acts from a fibre to its image fibre, read in linear
coordinates of the two fibres, by complex conjugation: the action must be complex linear and not
only additive. -/
theorem not_smul_mk_eq_conj (E : GVectorBundle.{u, v, w} G X) (g : G) (x : X)
    (a : E.Fiber x ≃ₗ[ℂ] ℂ) (b : E.Fiber (g • x) ≃ₗ[ℂ] ℂ) :
    ¬ ∀ v : E.Fiber x, g • (⟨x, v⟩ : TotalSpace ℂ E.Fiber) =
      ⟨g • x, b.symm (starRingEnd ℂ (a v))⟩ := by
  intro h
  obtain ⟨w, h1, h2⟩ := smul_mk_smul E g x Complex.I (a.symm 1)
  rw [h] at h1 h2
  have e1 := congrArg b (TotalSpace.mk_inj.1 h1)
  have e2 := congrArg b (TotalSpace.mk_inj.1 h2)
  simp only [LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul, mul_one, map_one,
    Complex.conj_I] at e1 e2
  rw [← e1, mul_one] at e2
  have h3 := congrArg Complex.im e2
  norm_num at h3

/-- On a preconnected base all fibres have the same dimension. -/
theorem finrank_fiber_eq_of_preconnectedSpace [PreconnectedSpace X]
    (E : GVectorBundle.{u, v, w} G X) (x y : X) :
    finrank ℂ (E.Fiber x) = finrank ℂ (E.Fiber y) :=
  (isLocallyConstant_finrank E).apply_eq_of_preconnectedSpace x y

/-- Non-example: on the real line no `G`-vector bundle has a line as its fibre over `0` and zero
fibres over all other points; such a family of vector spaces is not locally trivial at `0`. -/
theorem not_exists_finrank_fiber_eq_ite [MulAction G ℝ] [ContinuousSMul G ℝ] :
    ¬ ∃ E : GVectorBundle.{u, 0, w} G ℝ,
      ∀ x : ℝ, finrank ℂ (E.Fiber x) = if x = 0 then 1 else 0 := by
  rintro ⟨E, hE⟩
  have h := finrank_fiber_eq_of_preconnectedSpace E 0 1
  rw [hE, hE] at h
  simp at h

end General

section Examples

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The bijection from the total space of the constant family with fibre `F` over `X`
onto `X × F`. -/
def prodEquiv (X : Type v) (F : Type w) : TotalSpace ℂ (fun _ : X => F) ≃ X × F where
  toFun z := (z.proj, z.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The product bundle `X × ℂⁿ` on which `G` acts by `g (x, v) = (g x, ρ(g) v)`, for a
continuous representation `ρ` of `G` on `ℂⁿ`. -/
noncomputable def trivial (X : Type v) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ))
    (hρ : Continuous fun p : G × (Fin n → ℂ) => ρ p.1 p.2) : GVectorBundle.{u, v, 0} G X :=
  letI : TopologicalSpace (TotalSpace ℂ fun _ : X => Fin n → ℂ) :=
    TopologicalSpace.induced (prodEquiv X (Fin n → ℂ)) inferInstance
  have hz : Continuous (prodEquiv X (Fin n → ℂ)) := continuous_induced_dom
  letI : MulAction G (TotalSpace ℂ fun _ : X => Fin n → ℂ) :=
    { smul g z := ⟨g • z.proj, ρ g z.snd⟩
      one_smul z := by
        show (⟨(1 : G) • z.proj, ρ 1 z.snd⟩ : TotalSpace ℂ fun _ : X => Fin n → ℂ) = z
        rw [one_smul, map_one]
        rfl
      mul_smul g h z := by
        show (⟨(g * h) • z.proj, ρ (g * h) z.snd⟩ : TotalSpace ℂ fun _ : X => Fin n → ℂ) =
          ⟨g • h • z.proj, ρ g (ρ h z.snd)⟩
        rw [mul_smul, map_mul]
        rfl }
  { Fiber := fun _ => Fin n → ℂ
    continuousSMul := ⟨continuous_induced_rng.2 <|
      (continuous_fst.smul (continuous_fst.comp (hz.comp continuous_snd))).prodMk
        (hρ.comp (continuous_fst.prodMk (continuous_snd.comp (hz.comp continuous_snd))))⟩
    exists_linearMap_smul_mk g _ := ⟨ρ g, fun _ => rfl⟩
    exists_trivialization x :=
      ⟨n, Trivialization.ofEquivProd (prodEquiv X (Fin n → ℂ)) fun _ => rfl, Set.mem_univ x,
        fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩ }

variable {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {n : ℕ}
  (ρ : Representation ℂ G (Fin n → ℂ)) (hρ : Continuous fun p : G × (Fin n → ℂ) => ρ p.1 p.2)

/-- In the product bundle `X × ℂⁿ` the group acts by `g (x, v) = (g x, ρ(g) v)`. -/
theorem smul_mk_trivial (g : G) (x : X) (v : Fin n → ℂ) :
    g • (⟨x, v⟩ : TotalSpace ℂ (trivial X n ρ hρ).Fiber) = ⟨g • x, ρ g v⟩ :=
  rfl

/-- The fibres of the product bundle `X × ℂⁿ` have dimension `n`. -/
theorem finrank_fiber_trivial (x : X) : finrank ℂ ((trivial X n ρ hρ).Fiber x) = n :=
  finrank_fin_fun ℂ

/-- The total space of the product bundle is `X × ℂⁿ` with the product topology. -/
theorem exists_homeomorph_trivial :
    ∃ h : TotalSpace ℂ (trivial X n ρ hρ).Fiber ≃ₜ X × (Fin n → ℂ), ∀ z, h z = (z.proj, z.snd) :=
  ⟨@Equiv.toHomeomorphOfIsInducing _ _ (trivial X n ρ hρ).topologicalSpace _
    (prodEquiv X (Fin n → ℂ)) ⟨rfl⟩, fun _ => rfl⟩

/-- The representation of `ℂˣ` on `ℂ¹` by multiplication. -/
def scalarRep : Representation ℂ ℂˣ (Fin 1 → ℂ) :=
  (algebraMap ℂ (Module.End ℂ (Fin 1 → ℂ)) : ℂ →* Module.End ℂ (Fin 1 → ℂ)).comp (Units.coeHom ℂ)

theorem continuous_scalarRep : Continuous fun p : ℂˣ × (Fin 1 → ℂ) => scalarRep p.1 p.2 :=
  (Units.continuous_val.comp continuous_fst).smul continuous_snd

/-- Example: the line bundle `ℂ × ℂ` on the plane, on which `ℂˣ` acts by `g (x, v) = (g x, g v)`. -/
theorem smul_mk_trivial_scalarRep (g : ℂˣ) (x : ℂ) (v : Fin 1 → ℂ) :
    g • (⟨x, v⟩ : TotalSpace ℂ (trivial ℂ 1 scalarRep continuous_scalarRep).Fiber) =
      ⟨(g : ℂ) * x, (g : ℂ) • v⟩ :=
  rfl

/-- In this example the fibre over the fixed point `0` is the `ℂˣ`-module `ℂ¹` with `g` acting
by multiplication by `g`, which is not the identity for `g = -1`. -/
theorem neg_one_smul_mk_trivial_scalarRep_ne :
    (-1 : ℂˣ) • (⟨0, fun _ => 1⟩ : TotalSpace ℂ (trivial ℂ 1 scalarRep continuous_scalarRep).Fiber)
      ≠ ⟨0, fun _ => 1⟩ := by
  rw [smul_mk_trivial_scalarRep]
  intro h
  have h1 := congrFun (eq_of_heq (TotalSpace.mk.inj h).2) 0
  norm_num at h1

end Examples

section Support

variable {X : Type v}

/-- The line `ℂ` for `x` in `A`, and the zero subspace of `ℂ` for `x` outside `A`. -/
def lineOnFiber (A : Set X) (x : X) : Submodule ℂ ℂ where
  carrier := {c | x ∉ A → c = 0}
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c _ ha h := by rw [ha h, smul_zero]

/-- The inclusion `(x, c) ↦ (x, c)` of the total space of the family `lineOnFiber A` in
`X × ℂ`. -/
def lineOnIncl (A : Set X) (z : TotalSpace ℂ fun x => lineOnFiber A x) : X × ℂ :=
  (z.proj, (z.snd : ℂ))

theorem lineOnIncl_injective (A : Set X) : Function.Injective (lineOnIncl A) := by
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  obtain rfl : x = y := congrArg Prod.fst h
  exact congrArg (TotalSpace.mk x) (Subtype.ext (congrArg Prod.snd h))

variable [TopologicalSpace X]

/-- The chart over an open set `A` of the family `lineOnFiber A`, with fibre `ℂ¹`, for
the topology of the total space as a subspace of `X × ℂ`. -/
noncomputable def lineOnChart (A : Set X) (hA : IsOpen A) :
    @Trivialization X (Fin 1 → ℂ) (TotalSpace ℂ fun x => lineOnFiber A x) _ _
      (TopologicalSpace.induced (lineOnIncl A) inferInstance) (π ℂ fun x => lineOnFiber A x) :=
  letI : TopologicalSpace (TotalSpace ℂ fun x => lineOnFiber A x) :=
    TopologicalSpace.induced (lineOnIncl A) inferInstance
  have hι : Continuous (lineOnIncl A) := continuous_induced_dom
  { toFun := fun z => (z.proj, fun _ => (z.snd : ℂ))
    invFun := fun p =>
      ⟨p.1, ⟨A.indicator (fun _ => p.2 0) p.1, fun hn => Set.indicator_of_notMem hn _⟩⟩
    source := π ℂ (fun x => lineOnFiber A x) ⁻¹' A
    target := A ×ˢ Set.univ
    map_source' := fun z hz => ⟨hz, Set.mem_univ _⟩
    map_target' := fun p hp => hp.1
    left_inv' := fun z hz => by
      obtain ⟨x, v⟩ := z
      exact congrArg (TotalSpace.mk x)
        (Subtype.ext (Set.indicator_of_mem (show x ∈ A from hz) fun _ => (v : ℂ)))
    right_inv' := fun p hp => Prod.ext rfl <| funext fun i => by
      rw [Subsingleton.elim i 0]
      exact Set.indicator_of_mem (show p.1 ∈ A from hp.1) fun _ => p.2 0
    open_source := hA.preimage (continuous_fst.comp hι)
    open_target := hA.prod isOpen_univ
    continuousOn_toFun := Continuous.continuousOn <|
      (continuous_fst.comp hι).prodMk (continuous_pi fun _ => continuous_snd.comp hι)
    continuousOn_invFun := (Topology.IsInducing.continuousOn_iff ⟨rfl⟩).2 <|
      (Continuous.continuousOn (continuous_fst.prodMk
        ((continuous_apply 0).comp continuous_snd))).congr fun p hp =>
          Prod.ext rfl (Set.indicator_of_mem (show p.1 ∈ A from hp.1) fun _ => p.2 0)
    baseSet := A
    open_baseSet := hA
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }

/-- The chart over the complement of a closed set `A` of the family `lineOnFiber A`,
with fibre `ℂ⁰`. -/
noncomputable def lineOnChartCompl (A : Set X) (hA : IsClosed A) :
    @Trivialization X (Fin 0 → ℂ) (TotalSpace ℂ fun x => lineOnFiber A x) _ _
      (TopologicalSpace.induced (lineOnIncl A) inferInstance) (π ℂ fun x => lineOnFiber A x) :=
  letI : TopologicalSpace (TotalSpace ℂ fun x => lineOnFiber A x) :=
    TopologicalSpace.induced (lineOnIncl A) inferInstance
  have hι : Continuous (lineOnIncl A) := continuous_induced_dom
  { toFun := fun z => (z.proj, 0)
    invFun := fun p => ⟨p.1, 0⟩
    source := π ℂ (fun x => lineOnFiber A x) ⁻¹' Aᶜ
    target := Aᶜ ×ˢ Set.univ
    map_source' := fun z hz => ⟨hz, Set.mem_univ _⟩
    map_target' := fun p hp => hp.1
    left_inv' := fun z hz => by
      obtain ⟨x, v⟩ := z
      exact congrArg (TotalSpace.mk x) (Subtype.ext (v.2 hz).symm)
    right_inv' := fun p _ => Prod.ext rfl (Subsingleton.elim _ _)
    open_source := hA.isOpen_compl.preimage (continuous_fst.comp hι)
    open_target := hA.isOpen_compl.prod isOpen_univ
    continuousOn_toFun := Continuous.continuousOn <|
      (continuous_fst.comp hι).prodMk continuous_const
    continuousOn_invFun := Continuous.continuousOn <| continuous_induced_rng.2 <|
      show Continuous fun p : X × (Fin 0 → ℂ) => (p.1, (0 : ℂ)) from
        continuous_fst.prodMk continuous_const
    baseSet := Aᶜ
    open_baseSet := hA.isOpen_compl
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [ContinuousSMul G X]

/-- The line bundle supported on a closed and open subset `A` of `X` that `G` maps to
itself: the fibre is `ℂ` over the points of `A` and zero over the other points, the total space
is the subspace of the pairs `(x, c)` of `X × ℂ` with `x ∈ A` or `c = 0`, and
`g (x, c) = (g x, c)`.  It has one chart over `A` and one over the complement of `A`. -/
noncomputable def lineOn (A : Set X) (hA : IsClopen A)
    (hinv : ∀ (g : G) (x : X), g • x ∈ A ↔ x ∈ A) : GVectorBundle.{u, v, 0} G X :=
  letI : TopologicalSpace (TotalSpace ℂ fun x => lineOnFiber A x) :=
    TopologicalSpace.induced (lineOnIncl A) inferInstance
  have hι : Continuous (lineOnIncl A) := continuous_induced_dom
  letI : MulAction G (TotalSpace ℂ fun x => lineOnFiber A x) :=
    { smul g z := ⟨g • z.proj, ⟨z.snd, fun h => z.snd.2 fun h' => h ((hinv g z.proj).2 h')⟩⟩
      one_smul z := lineOnIncl_injective A (Prod.ext (one_smul G z.proj) rfl)
      mul_smul g h z := lineOnIncl_injective A (Prod.ext (mul_smul g h z.proj) rfl) }
  { Fiber := fun x => lineOnFiber A x
    continuousSMul := ⟨continuous_induced_rng.2 <|
      (continuous_fst.smul (continuous_fst.comp (hι.comp continuous_snd))).prodMk
        (continuous_snd.comp (hι.comp continuous_snd))⟩
    exists_linearMap_smul_mk g x :=
      ⟨Submodule.inclusion fun c hc h => hc fun h' => h ((hinv g x).2 h'), fun _ => rfl⟩
    exists_trivialization x := by
      by_cases hx : x ∈ A
      · exact ⟨1, lineOnChart A hA.isOpen, hx, fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
      · exact ⟨0, lineOnChartCompl A hA.isClosed, hx, fun _ _ =>
          ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩ }

variable (A : Set X) (hA : IsClopen A) (hinv : ∀ (g : G) (x : X), g • x ∈ A ↔ x ∈ A)

/-- Over the points of `A` the fibres of the line bundle supported on `A` are lines. -/
theorem finrank_fiber_lineOn_of_mem {x : X} (hx : x ∈ A) :
    finrank ℂ ((lineOn A hA hinv).Fiber x) = 1 := by
  have h : lineOnFiber A x = ⊤ := Submodule.eq_top_iff'.2 fun c h => absurd hx h
  show finrank ℂ (lineOnFiber A x) = 1
  rw [h, finrank_top, finrank_self]

/-- Over the points outside `A` its fibres are zero: the rank of a `G`-vector bundle need not be
the same at all points, and its charts need not have the same fibre `ℂⁿ`. -/
theorem finrank_fiber_lineOn_of_notMem {x : X} (hx : x ∉ A) :
    finrank ℂ ((lineOn A hA hinv).Fiber x) = 0 := by
  have h : lineOnFiber A x = ⊥ := (Submodule.eq_bot_iff _).2 fun c hc => hc hx
  show finrank ℂ (lineOnFiber A x) = 0
  rw [h, finrank_bot]

/-- In the line bundle supported on `A` the group acts by `g (x, c) = (g x, c)`. -/
theorem lineOnIncl_smul_mk (g : G) (x : X) (v : (lineOn A hA hinv).Fiber x) :
    lineOnIncl A (g • (⟨x, v⟩ : TotalSpace ℂ (lineOn A hA hinv).Fiber)) =
      (g • x, (lineOnIncl A ⟨x, v⟩).2) :=
  rfl

/-- The total space of the line bundle supported on `A` is a subspace of `X × ℂ`. -/
theorem isEmbedding_lineOnIncl :
    Topology.IsEmbedding fun z : TotalSpace ℂ (lineOn A hA hinv).Fiber => lineOnIncl A z :=
  ⟨⟨rfl⟩, lineOnIncl_injective A⟩

omit [TopologicalSpace X] in
/-- That subspace is the set of the pairs `(x, c)` with `x ∈ A` or `c = 0`. -/
theorem range_lineOnIncl : Set.range (lineOnIncl A) = {p : X × ℂ | p.1 ∈ A ∨ p.2 = 0} := by
  ext p
  constructor
  · rintro ⟨⟨x, v⟩, rfl⟩
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr (v.2 hx)
  · intro h
    exact ⟨⟨p.1, ⟨p.2, fun hn => h.resolve_left hn⟩⟩, rfl⟩

/-- Example: on the integers, on which the signs `±1` act by multiplication, there is a
`G`-vector bundle with a line as its fibre over `0` and zero fibres over all other points;
compare `not_exists_finrank_fiber_eq_ite` on the real line.  Its rank is not constant. -/
theorem exists_finrank_fiber_eq_ite_int :
    ∃ E : GVectorBundle.{0, 0, 0} ℤˣ ℤ,
      ∀ x : ℤ, finrank ℂ (E.Fiber x) = if x = 0 then 1 else 0 := by
  refine ⟨lineOn {0} (isClopen_discrete _) fun g x => ?_, fun x => ?_⟩
  · simp [Units.smul_def]
  · by_cases hx : x = 0
    · rw [if_pos hx]
      exact finrank_fiber_lineOn_of_mem _ _ _ hx
    · rw [if_neg hx]
      exact finrank_fiber_lineOn_of_notMem _ _ _ hx

/-- On the integers, with the signs `±1` acting by multiplication, there is a `G`-vector bundle
that is not a product bundle: none of its trivializations that are linear on the fibres has the
whole base as its base set. -/
theorem exists_forall_baseSet_ne_univ_int :
    ∃ E : GVectorBundle.{0, 0, 0} ℤˣ ℤ,
      ∀ (n : ℕ) (e : Trivialization (Fin n → ℂ) (π ℂ E.Fiber)),
        (∀ y ∈ e.baseSet, IsLinearMap ℂ fun v : E.Fiber y => (e ⟨y, v⟩).2) →
          e.baseSet ≠ Set.univ := by
  obtain ⟨E, hE⟩ := exists_finrank_fiber_eq_ite_int
  refine ⟨E, fun n e hlin he => ?_⟩
  have h0 : (0 : ℤ) ∈ e.baseSet := he ▸ Set.mem_univ _
  have h1 : (1 : ℤ) ∈ e.baseSet := he ▸ Set.mem_univ _
  have e0 := finrank_fiber_eq E e h0 (hlin 0 h0)
  have e1 := finrank_fiber_eq E e h1 (hlin 1 h1)
  rw [hE] at e0 e1
  simp at e0 e1
  omega

end Support

section IdempotentLines

open IdempotentLine

attribute [local instance] conjAction

/-- The line bundle of the images of the idempotent complex `2 × 2` matrices of trace one,
with the general linear group acting by `g (P, v) = (g P g⁻¹, g v)`. -/
noncomputable def idempotentLines :
    GVectorBundle.{0, 0, 0} (Matrix.GeneralLinearGroup (Fin 2) ℂ) Idem where
  Fiber P := line P
  exists_linearMap_smul_mk g _ :=
    ⟨g.1.mulVecLin.restrict fun _ hv => mulVec_mem_line g hv, fun _ => rfl⟩
  exists_trivialization P := by
    obtain ⟨i, hi⟩ := P.exists_apply_ne_zero
    exact ⟨1, chart i, hi, fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- Example: a twisted `G`-vector bundle on a homogeneous space.  The general linear group acts
transitively on the idempotent complex `2 × 2` matrices of trace one by conjugation, and over them
there is a `G`-vector bundle that is not a product bundle: none of its trivializations that are
linear on the fibres has the whole base as its base set, so none has a `G`-invariant base set. -/
theorem exists_forall_baseSet_ne_univ_idem :
    ∃ E : GVectorBundle.{0, 0, 0} (Matrix.GeneralLinearGroup (Fin 2) ℂ) Idem,
      ∀ (n : ℕ) (e : Trivialization (Fin n → ℂ) (π ℂ E.Fiber)),
        (∀ y ∈ e.baseSet, IsLinearMap ℂ fun v : E.Fiber y => (e ⟨y, v⟩).2) →
          e.baseSet ≠ Set.univ := by
  refine ⟨idempotentLines, fun n e hlin he => ?_⟩
  have hb : ∀ P, P ∈ e.baseSet := fun P => he ▸ Set.mem_univ P
  have ht : ∀ q, q ∈ e.target := fun q => e.mem_target.2 (hb q.1)
  -- the section with the constant value `(1, …, 1)` in the trivialization
  let c : Fin n → ℂ := fun _ => 1
  have hproj : ∀ P, (e.toOpenPartialHomeomorph.symm (P, c)).proj = P := fun P =>
    e.proj_symm_apply (ht _)
  have hcont : Continuous fun P => incl (e.toOpenPartialHomeomorph.symm (P, c)) :=
    continuous_incl.comp ((continuousOn_univ.1 ((Set.eq_univ_of_forall ht) ▸
      e.toOpenPartialHomeomorph.continuousOn_symm)).comp (continuous_id.prodMk continuous_const))
  obtain ⟨P, hP⟩ := exists_section_eq_zero (continuous_snd.comp hcont) fun P => by
    have h : ∀ v : Fin 2 → ℂ, v ∈ line (e.toOpenPartialHomeomorph.symm (P, c)).proj → v ∈ line P :=
      fun v => (hproj P).symm ▸ id
    exact h _ (e.toOpenPartialHomeomorph.symm (P, c)).snd.2
  have h0 : e.toOpenPartialHomeomorph.symm (P, c) = ⟨P, 0⟩ := incl_injective (Prod.ext (hproj P) hP)
  have h1 : (e ⟨P, 0⟩ : Idem × (Fin n → ℂ)) = (P, c) := by
    rw [← h0]
    exact e.apply_symm_apply (ht _)
  have hc : c = 0 := by
    have := (hlin P (hb P)).map_zero
    rw [h1] at this
    exact this
  obtain ⟨i, hi⟩ := Idem.exists_apply_ne_zero P
  have h2 : (⟨(1 : ℂ) • fun j => P.1 j i, smul_col_mem_line P 1 i⟩ : line P) = 0 :=
    injective_trivialization_snd idempotentLines e (hb P) (funext fun a =>
      absurd (congrFun hc a) one_ne_zero)
  exact hi ((one_mul _).symm.trans (congrFun (congrArg Subtype.val h2) i))

end IdempotentLines

end Topology.GVectorBundle
