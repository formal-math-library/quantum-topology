import Canon.Topology.MappingTorus
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tests for mapping tori

The tests pin down the three definitions of `Canon.Topology.MappingTorus`.

* The gluing: `(x, 0)` and `(φ x, 1)` have the same class, the cylinder `X × [0, 1]` maps onto
  the mapping torus by a quotient map, and its only identifications are those of its two ends.
  This is the classical description of the mapping torus.
* The quotient map `X × ℝ → MappingTorusB φ` is a covering map and a local homeomorphism, and the
  mapping torus is characterised by it up to a unique homeomorphism.  The mapping torus of a
  manifold is a manifold of one dimension more.
* The projection to the circle is a locally trivial bundle with fibre `X`, and going once around
  the circle carries `x` to `φ⁻¹ x`.
* Concrete mapping tori: the identity and time-one maps of flows give `X × Circle`, the swap of
  two points gives a circle wrapped twice.
* What a mapping torus cannot be: the mapping torus of a path-connected space is never simply
  connected.
-/

namespace MappingTorusB.Sanity

open Set Topology Real Bundle

universe u v

variable {X : Type u} [TopologicalSpace X] (φ : X ≃ₜ X)

/-! ### The gluing -/

/-- Value. The two ends of the cylinder are glued through `φ`: the point `(x, 0)` of the bottom
and the point `(φ x, 1)` of the top have the same class. -/
theorem mk_zero_eq_mk_one (x : X) : mk φ (x, 0) = mk φ (φ x, 1) := by
  have h := (isPresentation_mk φ).apply_apply_add_one x 0
  rw [zero_add] at h
  exact h.symm

/-- Value. For the translation `x ↦ x + 1` of the real line, the point `(0, 0)` is glued to
`(1, 1)` and not to `(-1, 1)`: going up by one applies the homeomorphism, not its inverse. -/
theorem mk_addRight_one :
    mk (Homeomorph.addRight (1 : ℝ)) (0, 0) = mk (Homeomorph.addRight (1 : ℝ)) (1, 1) ∧
      mk (Homeomorph.addRight (1 : ℝ)) (0, 0) ≠ mk (Homeomorph.addRight (1 : ℝ)) (-1, 1) := by
  constructor
  · simpa using mk_zero_eq_mk_one (Homeomorph.addRight (1 : ℝ)) 0
  · intro h
    rw [(isPresentation_mk _).apply_eq_iff_of_mem_Icc ⟨le_refl 0, zero_le_one⟩
      ⟨zero_le_one, le_refl 1⟩] at h
    norm_num at h

/-- Property. Raising the real coordinate by one is the same as applying the inverse of `φ`. -/
theorem mk_add_one_eq (x : X) (t : ℝ) : mk φ (x, t + 1) = mk φ (φ.symm x, t) :=
  MappingTorusB.mk_add_one φ x t

/-- Property. Every point of the mapping torus has a representative in the cylinder
`X × [0, 1]`. -/
theorem exists_mk_eq_of_mem_Icc (m : MappingTorusB φ) :
    ∃ (x : X) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ mk φ (x, t) = m :=
  (isPresentation_mk φ).exists_mem_Icc m

/-- Property. Two points of the cylinder `X × [0, 1]` have the same class only if they are equal
or are a point `(x, 0)` of the bottom and the point `(φ x, 1)` of the top. -/
theorem mk_eq_mk_iff_of_mem_Icc {x y : X} {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    mk φ (x, t) = mk φ (y, s) ↔
      (x = y ∧ t = s) ∨ (t = 0 ∧ s = 1 ∧ y = φ x) ∨ (t = 1 ∧ s = 0 ∧ x = φ y) :=
  (isPresentation_mk φ).apply_eq_iff_of_mem_Icc ht hs

/-- Property. The classical mapping torus is recovered: the cylinder `X × [0, 1]` maps onto the
mapping torus by a topological quotient map.  With the description of its fibres in
`mk_eq_mk_iff_of_mem_Icc`, the mapping torus is the cylinder with each `(x, 0)` glued to
`(φ x, 1)`, in the quotient topology. -/
theorem isQuotientMap_mk_restrict_Icc :
    IsQuotientMap fun a : X × Icc (0 : ℝ) 1 => mk φ (a.1, (a.2 : ℝ)) :=
  (isPresentation_mk φ).isQuotientMap_restrict_Icc

/-! ### The quotient map -/

/-- Property. The mapping torus is the quotient of `X × ℝ` by a free action of the integers: two
points have the same class exactly when an integer translate `(x, t) ↦ (φ ^ n x, t + n)`
carries the first to the second, and then this integer is unique. -/
theorem mk_eq_mk_iff_existsUnique {a b : X × ℝ} :
    mk φ a = mk φ b ↔ ∃! n : ℤ, b = ((φ ^ n) a.1, a.2 + n) := by
  rw [mk_eq_mk_iff]
  refine ⟨fun ⟨n, hn⟩ => ⟨n, hn, fun m hm => ?_⟩, fun h => h.exists⟩
  have h2 : a.2 + (m : ℝ) = a.2 + (n : ℝ) := (congrArg Prod.snd hm).symm.trans
    (congrArg Prod.snd hn)
  exact_mod_cast add_left_cancel h2

/-- Property. The quotient map from `X × ℝ` is a covering map. -/
theorem isCoveringMap_mk : IsCoveringMap (mk φ) :=
  (isPresentation_mk φ).isCoveringMap

/-- Property. The quotient map is a local homeomorphism, so the mapping torus looks locally like
`X × ℝ`. -/
theorem isLocalHomeomorph_mk : IsLocalHomeomorph (mk φ) :=
  (isPresentation_mk φ).isLocalHomeomorph

/-- Property, the setting of the sources. If `X` is a manifold modelled on `H`, the mapping torus
is a manifold modelled on `H × ℝ`, of one dimension more: it is Hausdorff and second countable
when `X` is, and every point lies in a chart with values in `H × ℝ`, namely a chart of `X × ℝ`
read through a local inverse of the quotient map.  For a surface `X`, modelled on the plane,
the mapping torus is a three-manifold. -/
theorem nonempty_chartedSpace {H : Type v} [TopologicalSpace H] [ChartedSpace H X] [T2Space X]
    [SecondCountableTopology X] :
    T2Space (MappingTorusB φ) ∧ SecondCountableTopology (MappingTorusB φ) ∧
      Nonempty (ChartedSpace (ModelProd H ℝ) (MappingTorusB φ)) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  choose e he using fun a : X × ℝ => (isPresentation_mk φ).isLocalHomeomorph a
  choose r hr using mk_surjective φ
  refine ⟨{ atlas := range fun m => (e (r m)).symm.trans (chartAt (ModelProd H ℝ) (r m))
            chartAt := fun m => (e (r m)).symm.trans (chartAt (ModelProd H ℝ) (r m))
            mem_chart_source := fun m => ?_
            chart_mem_atlas := fun m => ⟨m, rfl⟩ }⟩
  have h1 : m = e (r m) (r m) := by rw [← (he (r m)).2, hr]
  have h2 : (e (r m)).symm m = r m := by
    nth_rewrite 2 [h1]
    exact (e (r m)).left_inv (he (r m)).1
  have h3 : m ∈ (e (r m)).target := by
    have h := (e (r m)).map_source (he (r m)).1
    rwa [← h1] at h
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨h3, ?_⟩
  rw [mem_preimage, h2]
  exact mem_chart_source _ _

/-- Property. Each strip `X × [s, s + 1)` is a fundamental domain: the quotient map carries it
bijectively onto the mapping torus. -/
theorem bijOn_mk_Ico (s : ℝ) : BijOn (mk φ) {a : X × ℝ | a.2 ∈ Ico s (s + 1)} univ :=
  (isPresentation_mk φ).bijOn_Ico s

/-- Property. Maps out of the mapping torus: a continuous map on `X × ℝ` that takes the same
value at `(x, t)` and `(φ x, t + 1)` factors through the quotient map by exactly one continuous
map. -/
theorem existsUnique_continuous_factor {Y : Type v} [TopologicalSpace Y] (f : X × ℝ → Y)
    (hf : Continuous f) (h : ∀ a : X × ℝ, f (φ a.1, a.2 + 1) = f a) :
    ∃! g : MappingTorusB φ → Y, Continuous g ∧ ∀ a, g (mk φ a) = f a := by
  have hinv : ∀ (n : ℤ) (a : X × ℝ), f (shift φ n a) = f a := apply_shift_of_invariant φ h
  refine ⟨(isPresentation_mk φ).desc f,
    ⟨(isPresentation_mk φ).continuous_desc hf hinv, (isPresentation_mk φ).desc_apply hinv⟩, ?_⟩
  rintro g ⟨-, hg⟩
  exact (isPresentation_mk φ).hom_ext fun a => by
    rw [hg, (isPresentation_mk φ).desc_apply hinv]

/-- Property. The mapping torus is determined by its quotient map: every topological quotient
map `q` from `X × ℝ` onto a space `M` that identifies two points exactly when an integer
translate `(x, t) ↦ (φ ^ n x, t + n)` carries one to the other comes from a homeomorphism of
the mapping torus onto `M`. -/
theorem exists_homeomorph_of_isQuotientMap {M : Type v} [TopologicalSpace M] {q : X × ℝ → M}
    (hq : IsQuotientMap q)
    (h : ∀ a b : X × ℝ, q a = q b ↔ ∃ n : ℤ, b = ((φ ^ n) a.1, a.2 + n)) :
    ∃ e : MappingTorusB φ ≃ₜ M, ∀ a, e (mk φ a) = q a := by
  have hq' : IsPresentation φ q := ⟨hq, h⟩
  exact ⟨(isPresentation_mk φ).homeomorph hq', (isPresentation_mk φ).homeomorph_apply hq'⟩

/-! ### The projection to the circle -/

/-- Value. The projection sends the slice at height one quarter to the point `i` of the unit
circle: the real coordinate runs around the circle once, counterclockwise. -/
theorem coe_proj_mk_quarter (x : X) : ((proj φ (mk φ (x, 1 / 4)) : Circle) : ℂ) = Complex.I := by
  rw [proj_mk, Circle.coe_exp]
  have h : ((2 * π * (1 / 4) : ℝ) : ℂ) * Complex.I = (π / 2 : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

/-- Value. The slices at integer heights are sent to the point `1` of the circle. -/
theorem proj_mk_intCast (x : X) (n : ℤ) : proj φ (mk φ (x, n)) = 1 := by
  rw [proj_mk, Circle.exp_two_pi_mul_int]

/-- Property. The fibre of the projection over the point `exp (2πit)` is the slice of the
mapping torus at height `t`. -/
theorem proj_preimage_singleton (t : ℝ) :
    proj φ ⁻¹' {Circle.exp (2 * π * t)} = range fun x : X => mk φ (x, t) :=
  (isPresentation_mk φ).preimage_singleton_exp (p := proj φ) (fun a => proj_mk φ a.1 a.2) t

/-- Property. Each slice `x ↦ mk φ (x, t)` is an embedding: with `proj_preimage_singleton`, the
fibres of the projection are copies of `X`. -/
theorem isEmbedding_mk_slice (t : ℝ) : IsEmbedding fun x : X => mk φ (x, t) :=
  (isPresentation_mk φ).isEmbedding_slice t

/-- Property. The projection to the circle is a locally trivial fibre bundle with fibre `X`:
every point of the circle has a neighbourhood over which the projection is trivial. -/
theorem exists_trivialization_proj (z : Circle) :
    ∃ e : Trivialization X (proj φ), z ∈ e.baseSet :=
  (isPresentation_mk φ).exists_trivialization (p := proj φ) (fun a => proj_mk φ a.1 a.2) z

/-- Property. The monodromy is the inverse of `φ`: there is a path in the mapping torus that
starts at the point `x` of the fibre at height `t`, projects to the loop running once around the
circle counterclockwise, and ends at the point `φ⁻¹ x` of the same fibre. -/
theorem exists_path_proj_eq (x : X) (t : ℝ) :
    ∃ γ : Path (mk φ (x, t)) (mk φ (φ.symm x, t)),
      ∀ s : unitInterval, proj φ (γ s) = Circle.exp (2 * π * (t + s)) := by
  refine ⟨{ toFun := fun s => mk φ (x, t + s)
            continuous_toFun := (continuous_mk φ).comp (by fun_prop)
            source' := by simp
            target' := by
              rw [← MappingTorusB.mk_add_one]
              simp }, fun s => ?_⟩
  exact proj_mk φ x (t + s)

/-! ### Concrete mapping tori -/

/-- Degenerate case. The mapping torus of the identity is the product `X × Circle`, and the
projection to the circle becomes the second coordinate. -/
theorem exists_homeomorph_prod_circle_refl :
    ∃ e : MappingTorusB (Homeomorph.refl X) ≃ₜ X × Circle,
      (∀ (x : X) (t : ℝ),
        e (mk (Homeomorph.refl X) (x, t)) = (x, Circle.exp (2 * π * t))) ∧
      ∀ m, (e m).2 = proj (Homeomorph.refl X) m := by
  have h := isPresentation_mk (Homeomorph.refl X)
  have h' := isPresentation_prod_circle X
  refine ⟨h.homeomorph h', fun x t => h.homeomorph_apply h' (x, t), fun m => ?_⟩
  obtain ⟨a, rfl⟩ := mk_surjective _ m
  rw [h.homeomorph_apply h', proj_mk]

/-- Example. The mapping torus of the time-one map of a flow `ψ` on `X` is the product
`X × Circle`: the class of `(x, t)` corresponds to `(ψ (-t) x, exp (2πit))`.  Rotations of a
disc, of a sphere or of the plane are time-one maps of flows. -/
theorem exists_homeomorph_prod_circle_of_flow (ψ : Flow ℝ X) :
    ∃ e : MappingTorusB (ψ.toHomeomorph 1) ≃ₜ X × Circle,
      (∀ (x : X) (t : ℝ),
        e (mk (ψ.toHomeomorph 1) (x, t)) = (ψ (-t) x, Circle.exp (2 * π * t))) ∧
      ∀ m, (e m).2 = proj (ψ.toHomeomorph 1) m := by
  have h := isPresentation_mk (ψ.toHomeomorph 1)
  have h' := isPresentation_flow ψ
  refine ⟨h.homeomorph h', fun x t => h.homeomorph_apply h' (x, t), fun m => ?_⟩
  obtain ⟨a, rfl⟩ := mk_surjective _ m
  rw [h.homeomorph_apply h', proj_mk]

/-- Example. The mapping torus of a rotation of a disc is a solid torus: for the rotation `ρ`
of the closed unit disc of the complex plane through the angle `θ`, the mapping torus is
homeomorphic to the product of the disc and the circle, the class of `(z, t)` corresponding to
the point `(exp (-itθ) z, exp (2πit))`. -/
theorem exists_homeomorph_solidTorus (θ : ℝ) :
    ∃ (ρ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1)
      (e : MappingTorusB ρ ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      (∀ z, (ρ z : ℂ) = Circle.exp θ * z) ∧
        ∀ (z : Metric.closedBall (0 : ℂ) 1) (t : ℝ),
          ((e (mk ρ (z, t))).1 : ℂ) = Circle.exp (-(t * θ)) * z ∧
            (e (mk ρ (z, t))).2 = Circle.exp (2 * π * t) := by
  obtain ⟨q, hq, hq'⟩ := exists_isPresentation_discRotation θ
  have h := isPresentation_mk (discRotation θ)
  refine ⟨discRotation θ, h.homeomorph hq, coe_discRotation_apply θ, fun z t => ?_⟩
  rw [h.homeomorph_apply hq]
  exact hq' z t

/-- Example. The mapping torus of the swap of a two-point space is a circle, and the projection
to the circle becomes the squaring map: the two sheets are joined into one circle that covers
the base twice. -/
theorem exists_homeomorph_circle_boolNot :
    ∃ e : MappingTorusB (Equiv.boolNot.toHomeomorphOfDiscrete : Bool ≃ₜ Bool) ≃ₜ Circle,
      ∀ m, proj (Equiv.boolNot.toHomeomorphOfDiscrete : Bool ≃ₜ Bool) m = e m ^ 2 := by
  have h := isPresentation_mk (Equiv.boolNot.toHomeomorphOfDiscrete : Bool ≃ₜ Bool)
  refine ⟨h.homeomorph isPresentation_boolNot, fun m => ?_⟩
  obtain ⟨a, rfl⟩ := mk_surjective _ m
  rw [h.homeomorph_apply isPresentation_boolNot, boolNot_model_sq, proj_mk]

/-- Example. The mapping torus of the translation `n ↦ n + 1` of the integers is the real line,
the class of `(n, t)` corresponding to `t - n`: the lines `{n} × ℝ` are laid end to end. -/
theorem exists_homeomorph_real_int :
    ∃ e : MappingTorusB (Homeomorph.addRight (1 : ℤ)) ≃ₜ ℝ,
      ∀ (n : ℤ) (t : ℝ), e (mk (Homeomorph.addRight (1 : ℤ)) (n, t)) = t - n := by
  have h := isPresentation_mk (Homeomorph.addRight (1 : ℤ))
  exact ⟨h.homeomorph isPresentation_int, fun n t => h.homeomorph_apply isPresentation_int (n, t)⟩

/-- Non-example. The homeomorphism matters: the mapping torus of the swap of a two-point space
is connected, so it is not homeomorphic to the mapping torus of the identity of that space,
which is a pair of circles. -/
theorem not_nonempty_homeomorph_boolNot_refl :
    ¬ Nonempty (MappingTorusB (Equiv.boolNot.toHomeomorphOfDiscrete : Bool ≃ₜ Bool) ≃ₜ
      MappingTorusB (Homeomorph.refl Bool)) := by
  rintro ⟨e⟩
  have h1 : ConnectedSpace (MappingTorusB (Equiv.boolNot.toHomeomorphOfDiscrete : Bool ≃ₜ Bool)) :=
    (isPresentation_mk _).connectedSpace_of_boolNot
  exact (isPresentation_mk (Homeomorph.refl Bool)).not_connectedSpace_of_refl_bool
    (e.surjective.connectedSpace e.continuous)

/-! ### Dependence on the homeomorphism -/

/-- Property. Conjugate homeomorphisms have the same mapping torus. -/
theorem exists_homeomorph_conj (g : X ≃ₜ X) :
    ∃ e : MappingTorusB (g * φ * g⁻¹) ≃ₜ MappingTorusB φ,
      ∀ (x : X) (t : ℝ), e (mk (g * φ * g⁻¹) (x, t)) = mk φ (g.symm x, t) := by
  have h := isPresentation_mk (g * φ * g⁻¹)
  have h' := (isPresentation_mk φ).conj g
  exact ⟨h.homeomorph h', fun x t => h.homeomorph_apply h' (x, t)⟩

/-- Property. The other gluing convention: in the mapping torus of the inverse of `φ` the point
`(x, 1)` is glued to `(φ x, 0)`. -/
theorem mk_inv_one_eq_mk_inv_zero (x : X) : mk φ⁻¹ (x, 1) = mk φ⁻¹ (φ x, 0) := by
  rw [mk_zero_eq_mk_one φ⁻¹ (φ x)]
  congr 2
  exact (φ.symm_apply_apply x).symm

/-- Property. The convention is harmless: reversing the real line is a homeomorphism from the
mapping torus of the inverse of `φ` onto the mapping torus of `φ`. -/
theorem exists_homeomorph_inv :
    ∃ e : MappingTorusB φ⁻¹ ≃ₜ MappingTorusB φ,
      ∀ (x : X) (t : ℝ), e (mk φ⁻¹ (x, t)) = mk φ (x, -t) := by
  have h := isPresentation_mk φ⁻¹
  have h' := (isPresentation_mk φ).inv
  exact ⟨h.homeomorph h', fun x t => h.homeomorph_apply h' (x, t)⟩

/-! ### Topology of the mapping torus -/

/-- Property. The mapping torus of a compact space is compact. -/
theorem compactSpace_of_compactSpace [CompactSpace X] : CompactSpace (MappingTorusB φ) :=
  (isPresentation_mk φ).compactSpace

/-- Property. The mapping torus of a Hausdorff space is Hausdorff. -/
theorem t2Space_of_t2Space [T2Space X] : T2Space (MappingTorusB φ) :=
  (isPresentation_mk φ).t2Space

/-- Property. The mapping torus of a path-connected space is path-connected. -/
theorem pathConnectedSpace_of_pathConnectedSpace [PathConnectedSpace X] :
    PathConnectedSpace (MappingTorusB φ) :=
  (isPresentation_mk φ).pathConnectedSpace

/-- Property. The inclusion of `X` at height `0` is homotopic to its composite with `φ`: the
homotopy pushes the slice once around the mapping torus. -/
theorem exists_homotopy_mk_zero :
    ∃ H : C(unitInterval × X, MappingTorusB φ),
      (∀ x, H (0, x) = mk φ (φ x, 0)) ∧ ∀ x, H (1, x) = mk φ (x, 0) := by
  refine ⟨⟨fun c => mk φ (φ c.2, (c.1 : ℝ)), (continuous_mk φ).comp (by fun_prop)⟩,
    fun x => rfl, fun x => ?_⟩
  exact (mk_zero_eq_mk_one φ x).symm

/-- Property. The fundamental group of the mapping torus of a path-connected space maps onto
the integers. -/
theorem exists_surjective_fundamentalGroup [PathConnectedSpace X] (m : MappingTorusB φ) :
    ∃ f : FundamentalGroup (MappingTorusB φ) m →* Multiplicative ℤ, Function.Surjective f :=
  (isPresentation_mk φ).exists_surjective_fundamentalGroup m

/-- Value. The fundamental group of the mapping torus of a simply connected space is infinite
cyclic; the solid torus, the mapping torus of a rotation of a disc, is an instance. -/
theorem nonempty_fundamentalGroup_mulEquiv [SimplyConnectedSpace X] (m : MappingTorusB φ) :
    Nonempty (FundamentalGroup (MappingTorusB φ) m ≃* Multiplicative ℤ) :=
  (isPresentation_mk φ).nonempty_fundamentalGroup_mulEquiv m

/-- Non-example. A simply connected space is not the mapping torus of a homeomorphism of a
path-connected space. -/
theorem not_nonempty_homeomorph_of_simplyConnectedSpace [PathConnectedSpace X] (Y : Type v)
    [TopologicalSpace Y] [SimplyConnectedSpace Y] : ¬ Nonempty (MappingTorusB φ ≃ₜ Y) := by
  rintro ⟨e⟩
  exact (isPresentation_mk φ).not_simplyConnectedSpace
    (e.toHomotopyEquiv.simplyConnectedSpace)

/-- Non-example. The closed unit disc is not the mapping torus of a homeomorphism of a
path-connected space. -/
theorem not_nonempty_homeomorph_closedBall [PathConnectedSpace X] :
    ¬ Nonempty (MappingTorusB φ ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  have hc : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hs : SimplyConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    SimplyConnectedSpace.ofContractible _
  exact not_nonempty_homeomorph_of_simplyConnectedSpace φ _

end MappingTorusB.Sanity
