/-
Tests for the base space of a Seifert fibration.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Closed
import Canon.Lemmas.Manifold3.SeifertFibred.TubeModel
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereOneTwo
import Canon.Manifold3.Models.SeifertSolidTorus
import Canon.Published.Seifert.BaseSpace

/-!
# Tests: the base space of a Seifert fibration

The base of the fibred solid torus of type `(p, q)` is a disc, on which the projection is
`(z, w) ↦ z ^ q * w ^ (-p)`: transverse to the core it is the branched covering `z ↦ z ^ q`.  The
base of the fibration of the 3-sphere by the orbits of `(u, v) ↦ (θ u, θ² v)` is a 2-sphere.
-/

namespace Published.Seifert

open Set Topology Metric Manifold3

variable {M : Type*} [TopologicalSpace M]

/-! ### First properties -/

/-- Two points have the same image exactly when they lie on one fibre. -/
theorem projection_eq_projection_iff (S : SeifertFibration M) {x y : M} :
    projection S x = projection S y ↔ S.fibres x y :=
  Quotient.eq

/-- The projection is a quotient map, and in particular it is surjective. -/
theorem isQuotientMap_projection (S : SeifertFibration M) : IsQuotientMap (projection S) :=
  isQuotientMap_quotient_mk'

/-- The preimages of the points of the base are the fibres. -/
theorem range_preimage_projection (S : SeifertFibration M) :
    range (fun b : BaseSpace S => projection S ⁻¹' {b}) = S.fibres.classes := by
  ext c
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨x, rfl⟩ := (isQuotientMap_projection S).surjective b
    exact ⟨x, Set.ext fun y => projection_eq_projection_iff S⟩
  · rintro ⟨x, rfl⟩
    exact ⟨projection S x, Set.ext fun y => projection_eq_projection_iff S⟩

/-- The preimage of each point of the base is a circle. -/
theorem nonempty_homeomorph_circle (S : SeifertFibration M) (b : BaseSpace S) :
    Nonempty (projection S ⁻¹' {b} ≃ₜ Circle) :=
  S.isCircle _ (range_preimage_projection S ▸ mem_range_self b)

/-- The continuous maps on the base are the continuous maps on `M` that are constant on each
fibre. -/
theorem existsUnique_comp_projection (S : SeifertFibration M) {X : Type*} [TopologicalSpace X]
    (f : C(M, X)) (hf : ∀ x y, S.fibres x y → f x = f y) :
    ∃! g : C(BaseSpace S, X), g.comp (projection S) = f := by
  refine ⟨⟨Quotient.lift f hf, f.continuous.quotient_lift hf⟩, rfl, fun g hg => ?_⟩
  refine ContinuousMap.ext fun b => ?_
  obtain ⟨x, rfl⟩ := (isQuotientMap_projection S).surjective b
  exact DFunLike.congr_fun hg x

/-- The projection is open: the fibres that meet an open set fill an open set. -/
theorem isOpenMap_projection (S : SeifertFibration M) : IsOpenMap (projection S) := by
  intro U hU
  rw [← (isQuotientMap_projection S).isOpen_preimage, isOpen_iff_mem_nhds]
  rintro x ⟨y, hy, hyx⟩
  rw [projection_eq_projection_iff] at hyx
  obtain ⟨N, p, q, e, hN, hsat, -, -, he⟩ := S.exists_nhds x
  have hNx : N ∈ 𝓝 x := mem_nhdsSet_iff_forall.mp hN x (S.fibres.refl x)
  have hx : x ∈ N := mem_of_mem_nhds hNx
  have hyN : y ∈ N := hsat x hx y (S.fibres.symm hyx)
  obtain ⟨θ, hθ⟩ := fibredSolidTorus_rel_iff.mp ((he ⟨x, hx⟩ ⟨y, hyN⟩).mp (S.fibres.symm hyx))
  -- near `x` the turn by `θ` along the fibres stays in `U`
  have hcont : Continuous fun a : N => e.symm (solidTorusAct p q θ (e a)) :=
    e.symm.continuous.comp ((continuous_solidTorusAct p q).comp
      (continuous_const.prodMk e.continuous))
  have hmem : {a : N | (e.symm (solidTorusAct p q θ (e a)) : M) ∈ U} ∈ 𝓝 (⟨x, hx⟩ : N) := by
    refine (continuous_subtype_val.comp hcont).continuousAt.preimage_mem_nhds ?_
    refine hU.mem_nhds ?_
    change (e.symm (solidTorusAct p q θ (e ⟨x, hx⟩)) : M) ∈ U
    rw [← hθ, e.symm_apply_apply]
    exact hy
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype N ⟨x, hx⟩ _).mp hmem
  filter_upwards [hV, hNx] with z hzV hzN
  refine ⟨_, hVU (show (⟨z, hzN⟩ : N) ∈ Subtype.val ⁻¹' V from hzV), ?_⟩
  rw [projection_eq_projection_iff]
  refine S.fibres.symm ((he ⟨z, hzN⟩ _).mpr ?_)
  rw [e.apply_symm_apply]
  exact fibredSolidTorus_rel_iff.mpr ⟨θ, rfl⟩

/-- The base space is a Hausdorff space. -/
theorem t2Space_baseSpace (S : SeifertFibration M) : T2Space (BaseSpace S) := by
  refine (t2Space_iff_of_isOpenQuotientMap ⟨(isQuotientMap_projection S).surjective,
    (projection S).continuous, isOpenMap_projection S⟩).mpr ?_
  convert S.isClosed_setOf_rel using 1
  ext a
  exact projection_eq_projection_iff S

/-! ### Values -/

/-- The fibred solid torus of type `(p, q)` is a Seifert fibred space.  Its base is a disc, and the
projection is `(z, w) ↦ z ^ q * w ^ (-p)`, which is a bundle for `q = 1` and is branched along the
core for `q > 1`. -/
theorem exists_baseSpace_homeomorph_disc {p : ℤ} {q : ℕ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle), S.fibres = fibredSolidTorus p q ∧
      ∃ e : BaseSpace S ≃ₜ closedBall (0 : ℂ) 1,
        ∀ z w, (e (projection S (z, w)) : ℂ) = (z : ℂ) ^ q * ((w ^ (-p) : Circle) : ℂ) := by
  let S := SeifertFibration.ofLocalModels isOrientableManifold_solidTorus (fibredSolidTorus p q)
    fun _ => ⟨univ, p, q, Homeomorph.Set.univ _, Filter.univ_mem, fun _ _ _ _ => mem_univ _, hpq,
      Int.natCast_ne_zero.mpr hq, fun _ _ => Iff.rfl⟩
  have hS : S.fibres = fibredSolidTorus p q := rfl
  refine ⟨S, hS, ?_⟩
  have hmem (a : closedBall (0 : ℂ) 1 × Circle) :
      tubeProj p q (a.1, a.2) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_tubeProj]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp a.1.2)
  let f : C(closedBall (0 : ℂ) 1 × Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun a => ⟨tubeProj p q (a.1, a.2), hmem a⟩, Continuous.subtype_mk
      (continuous_tubeProj.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)) _⟩
  have hsurj : Function.Surjective f := fun v => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v : ℂ) (Nat.pos_of_ne_zero hq)
    have hz1 : ‖z‖ ≤ 1 := by
      rw [← pow_le_one_iff_of_nonneg (norm_nonneg z) hq, ← norm_pow, hz]
      exact mem_closedBall_zero_iff.mp v.2
    exact ⟨(⟨z, mem_closedBall_zero_iff.mpr hz1⟩, 1), Subtype.ext (by simp [f, tubeProj, hz])⟩
  have hker : S.fibres = Setoid.ker f := by
    rw [hS]
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Subtype.ext_iff]
    change _ ↔ tubeProj p q (a.1, a.2) = tubeProj p q (b.1, b.2)
    rw [tubeProj_eq_iff hpq hq]
    refine exists_congr fun θ => ?_
    rw [Prod.ext_iff]
    simp [tubeAct]
  obtain ⟨g, hg, -⟩ := existsUnique_comp_projection S f fun x y h => by
    rw [hker] at h
    exact h
  have hbij : Function.Bijective g := by
    constructor
    · intro b c hbc
      obtain ⟨x, rfl⟩ := (isQuotientMap_projection S).surjective b
      obtain ⟨y, rfl⟩ := (isQuotientMap_projection S).surjective c
      rw [projection_eq_projection_iff, hker, ← hg]
      exact hbc
    · intro v
      obtain ⟨a, rfl⟩ := hsurj v
      exact ⟨projection S a, DFunLike.congr_fun hg a⟩
  have : CompactSpace (BaseSpace S) :=
    (isQuotientMap_projection S).surjective.compactSpace (projection S).continuous
  refine ⟨g.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij), fun z w => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hg (z, w))

/-- The base of the fibration of the 3-sphere by the orbits of `(u, v) ↦ (θ u, θ² v)` is a closed
surface of genus `0`. -/
theorem isOfType_baseSpace_sphere : Surface.IsOfType (BaseSpace SphereOneTwo.fibration) 0 0 0 :=
  SphereOneTwo.isOfType_base

end Published.Seifert
