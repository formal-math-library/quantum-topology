/-
Tests of end collars and of the action of the skein algebra of a boundary surface.
-/
import Canon.Skein.CollarAction
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.CollarActionHeegaard
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.FiniteGeneration.ArcSystem
import Canon.Lemmas.Skein.ProjectiveSpace.Diagonal
import Canon.Lemmas.Skein.TorusLinkClass
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Skein.UnknotComplement.MeridianCore
import Canon.Lemmas.Skein.UnknotComplement.PowerBasis
import Canon.Lemmas.Skein.UnknotComplement.ThickAnnulus
import Canon.Skein.TorusThreaded
import Canon.Surface.Torus
import Canon.WRT.BHMVSpace

/-!
# Tests of the collar action

* End collars: the thickened surface `F × ℝ` is a collar of its own upper end, by the identity
  and by `(x, t) ↦ (x, e^t)`; the maps `(x, t) ↦ (x, -e^{-t})` (image of `F × [0, ∞)` not
  closed) and `(x, t) ↦ (x, 0)` (not injective) are not end collars, and an end collar for one
  orientation of `M` is not one for the opposite orientation.  An end collar is an open
  embedding, it runs out of every compact set, and the squeeze profile and the shrinking behave
  as described.
* The action: its values on framed links, also for the framed links off the collar, uniqueness,
  the laws of a left module and the module structure they give, the action on the empty link,
  the change of the action under a change of the parametrisation.
* The thickened surface acts on itself by left multiplication; for the torus this gives the
  product-to-sum formula, and the two orders differ.  Along the half collar `(x, t) ↦ (x, e^t)`,
  which is not surjective, the action on the empty link is the homomorphism induced by the
  collar.
* The action depends on the collar: along the identity collar of the thickened torus and along
  the Dehn twist `(a, b, t) ↦ (a, a b, t)`, the curve of slope `(1, 0)` sends the unit to
  different classes.
* The solid torus: the open solid torus `|w| < |z|` of real projective three-space with the
  collar of its boundary torus; the element `(1, 1)_T + A⁻³ (1, 0)_T` of the skein algebra of
  the torus acts on the empty link by zero.
* The solid torus `S¹ × ℝ²`: the complement of the great circle of the 3-sphere with the collar
  of the standard tube of the great circle; the meridian acts on the empty link by
  `-(A² + A⁻²)`, the action on the empty link is onto, and the parallel copies of the core form
  a basis of the skein module.
* Handlebodies: the interior of the first handlebody of a Heegaard splitting of the 3-sphere
  with the collar of its boundary; the collar action is the action through the collar used for
  the Witten–Reshetikhin–Turaev spaces.
-/

namespace Skein.CollarActionSanity

open Set Function Filter Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

/-! ### End collars -/

/-- Example: the thickened surface is a collar of its own upper end. -/
theorem isCollarOfEnd_thickened (oF : Manifold.Orientation I F) :
    IsCollarOfEnd oF (thickenedOrientation oF) (id : F × ℝ → F × ℝ) :=
  isCollarOfEnd_id oF

/-- Example: the map `(x, t) ↦ (x, e^t)` is an end collar of the thickened surface.  Its image is
the part `F × (0, ∞)`, and the image of `F × [0, ∞)` is the closed set `F × [1, ∞)`, while the
image of `F × (-∞, 0]` is not closed. -/
theorem isCollarOfEnd_up (oF : Manifold.Orientation I F) :
    IsCollarOfEnd oF (thickenedOrientation oF) (Prod.map (id : F → F) Height.up) := by
  refine ⟨IsLocalDiffeomorph.prodMap (Diffeomorph.refl I F ∞).isLocalDiffeomorph
    (Manifold.isLocalDiffeomorph_of_deriv_ne_zero Height.contDiff_up
      fun t => (Height.deriv_up_pos t).ne'),
    injective_id.prodMap Height.injective_up,
    thickenedOrientation_preserves_prodMap_id oF Height.differentiable_up Height.deriv_up_pos,
    ?_⟩
  have h : Prod.map (id : F → F) Height.up '' {p | 0 ≤ p.2} = {p | 1 ≤ p.2} := by
    ext ⟨x, s⟩
    constructor
    · rintro ⟨p, hp, hps⟩
      have h2 : Height.up p.2 = s := congrArg Prod.snd hps
      have h1 : (1 : ℝ) ≤ Height.up p.2 := Real.one_le_exp hp
      rw [h2] at h1
      exact h1
    · intro hs
      have hs' : (1 : ℝ) ≤ s := hs
      exact ⟨(x, Real.log s), Real.log_nonneg hs',
        Prod.ext rfl (Real.exp_log (zero_lt_one.trans_le hs'))⟩
  rw [h]
  exact isClosed_le continuous_const continuous_snd

/-- Non-example: the map `(x, t) ↦ (x, -e^{-t})` is an orientation-preserving open embedding of
the thickened surface in itself, but it is not an end collar: the image `F × [-1, 0)` of
`F × [0, ∞)` is not closed.  The heights must increase towards an end. -/
theorem not_isCollarOfEnd_down [Nonempty F] (oF : Manifold.Orientation I F) :
    ¬ IsCollarOfEnd oF (thickenedOrientation oF) (Prod.map (id : F → F) Height.down) := by
  rintro ⟨-, -, -, hcl⟩
  obtain ⟨x⟩ := ‹Nonempty F›
  have hlim : Tendsto (fun n : ℕ => ((x, Height.down n) : F × ℝ)) atTop (𝓝 (x, 0)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).neg
    rw [neg_zero] at h
    exact h
  obtain ⟨p, -, hp⟩ := hcl.mem_of_tendsto hlim (Eventually.of_forall fun n =>
    ⟨(x, (n : ℝ)), (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)), rfl⟩)
  have h1 : Height.down p.2 = 0 := congrArg Prod.snd hp
  exact (Height.down_neg p.2).ne h1

/-- Non-example: the map `(x, t) ↦ (x, 0)` is not an end collar, since it is not injective. -/
theorem not_isCollarOfEnd_const [Nonempty F] (oF : Manifold.Orientation I F) :
    ¬ IsCollarOfEnd oF (thickenedOrientation oF) (fun p : F × ℝ => (p.1, (0 : ℝ))) := by
  rintro ⟨-, hinj, -, -⟩
  obtain ⟨x⟩ := ‹Nonempty F›
  have h := @hinj (x, 0) (x, 1) rfl
  exact zero_ne_one (congrArg Prod.snd h)

/-- An end collar carries the orientation of the thickened surface to that of `M`: a collar for
the orientation `o` is not a collar for the opposite orientation. -/
theorem not_isCollarOfEnd_neg [Nonempty F] (h : IsCollarOfEnd oF o e) :
    ¬ IsCollarOfEnd oF (-o) e := by
  intro h'
  obtain ⟨x⟩ := ‹Nonempty F›
  exact (h.2.2.1 (x, 0)).not_neg (h'.2.2.1 (x, 0))

/-- An end collar is an open embedding. -/
theorem isOpenEmbedding_of_isCollarOfEnd (h : IsCollarOfEnd oF o e) : IsOpenEmbedding e :=
  h.isOpenEmbedding

/-- An end collar runs to an end of `M`: the heights of the collar points in a compact subset
of `M` are bounded above. -/
theorem exists_height_bound_of_isCollarOfEnd (h : IsCollarOfEnd oF o e) {K : Set M}
    (hK : IsCompact K) : ∃ T : ℝ, ∀ p, e p ∈ K → p.2 < T :=
  h.exists_height_bound hK

/-- The squeeze profile fixes the heights `t ≤ 0`, is `t (1 - e^{-1/t})` for `t > 0`, is strictly
increasing and has values less than `1`. -/
theorem squeeze_values :
    (∀ t : ℝ, t ≤ 0 → Collar.squeeze t = t) ∧
      (∀ t : ℝ, 0 < t → Collar.squeeze t = t * (1 - Real.exp (-t⁻¹))) ∧
      StrictMono Collar.squeeze ∧ ∀ t, Collar.squeeze t < 1 := by
  refine ⟨fun t => Collar.squeeze_of_nonpos, fun t ht => ?_, Collar.strictMono_squeeze,
    Collar.squeeze_lt_one⟩
  simp [Collar.squeeze, expNegInvGlue, not_le.2 ht]

/-- The shrinking along an end collar moves `e (x, t)` to `e (x, squeeze t)`, fixes the points
outside the collar, and its image misses the outer copy of the thickened surface. -/
theorem shrink_values (h : IsCollarOfEnd oF o e) :
    (∀ p : F × ℝ, Collar.shrink e (e p) = e (p.1, Collar.squeeze p.2)) ∧
      (∀ w, w ∉ range e → Collar.shrink e w = w) ∧
      Disjoint (range (Collar.outer e)) (range (Collar.shrink e)) :=
  ⟨fun p => Collar.push_apply h.2.1 _ p, fun _ hw => Collar.push_of_notMem_range hw _,
    Collar.disjoint_range_outer_shrink h.2.1⟩

omit [TopologicalSpace F] [TopologicalSpace M] in
/-- The outer copy of the thickened surface is `(x, t) ↦ e (x, 1 + e^t)`. -/
theorem outer_apply (e : F × ℝ → M) (p : F × ℝ) :
    Collar.outer e p = e (p.1, 1 + Real.exp p.2) :=
  rfl

/-! ### The action -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The action on framed links: the class of `L₁` acts on the class of `L₂` by placing `L₁` in
the outer part of the collar and shrinking `L₂` away from it. -/
theorem collarAction_mk_mk [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e)
    {L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {L₂ L : FramedLink I' M}
    (hL : (L : Set M) = (fun p : F × ℝ => e (p.1, 1 + Real.exp p.2)) '' (L₁ : Set (F × ℝ)) ∪
      Collar.shrink e '' (L₂ : Set M)) :
    collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A L₁)
      (SkeinModule.mk o R A L₂) = SkeinModule.mk o R A L :=
  h.collarAction_mk_mk R A hL

/-- For every pair of framed links there is a framed link of `M` made of the outer copy of the
first and the shrunk copy of the second, so the values above determine the action. -/
theorem exists_union [T2Space M] (h : IsCollarOfEnd oF o e)
    (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (L₂ : FramedLink I' M) :
    ∃ L : FramedLink I' M,
      (L : Set M) = Collar.outer e '' (L₁ : Set (F × ℝ)) ∪ Collar.shrink e '' (L₂ : Set M) :=
  FramedLink.exists_coe_eq_image_union_image
    (Collar.contMDiff_level h.1.contMDiff Collar.contDiff_lift)
    (Collar.injective_level h.2.1 Collar.deriv_lift_pos)
    (Collar.preserves_level h.1.contMDiff h.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)
    (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2) (Collar.injective_shrink h.2.1)
    (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2) (Collar.disjoint_range_outer_shrink h.2.1)
    L₁ L₂

/-- The description of the source for framed links off the collar: if the framed link `L₂` of
`M` does not meet the collar, the class of `L₁` acts on the class of `L₂` by the class of the
union of `L₂` with the copy `e (L₁)` of `L₁` in the collar. -/
theorem collarAction_mk_mk_of_disjoint [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e)
    {L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {L₂ K : FramedLink I' M}
    (hd : Disjoint (range e) (L₂ : Set M))
    (hK : (K : Set M) = e '' (L₁ : Set (F × ℝ)) ∪ (L₂ : Set M)) :
    collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A L₁)
      (SkeinModule.mk o R A L₂) = SkeinModule.mk o R A K :=
  h.collarAction_mk_mk_of_disjoint R A hd hK

/-- The action is the only bilinear map with these values on framed links. -/
theorem collarAction_unique [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e)
    {B : SkeinAlgebra oF R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A}
    (hB : ∀ (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ L : FramedLink I' M),
      (L : Set M) = Collar.outer e '' (L₁ : Set (F × ℝ)) ∪ Collar.shrink e '' (L₂ : Set M) →
        B (SkeinModule.mk (thickenedOrientation oF) R A L₁) (SkeinModule.mk o R A L₂) =
          SkeinModule.mk o R A L) (x : SkeinAlgebra oF R A) (m : SkeinModule o R A) :
    B x m = collarAction h R A x m := by
  rw [h.eq_collarAction R A hB]
  rfl

/-- The laws of a left module: the unit acts by the identity and a product acts by the
composite, `1 · m = m` and `(x * y) · m = x · (y · m)`. -/
theorem collarAction_module_laws [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e) :
    (∀ m : SkeinModule o R A, collarAction h R A 1 m = m) ∧
      ∀ (x y : SkeinAlgebra oF R A) (m : SkeinModule o R A),
        collarAction h R A (x * y) m = collarAction h R A x (collarAction h R A y m) :=
  ⟨fun m => by rw [map_one, Module.End.one_apply],
    fun x y m => by rw [map_mul, Module.End.mul_apply]⟩

/-- The module structure: the skein module of `M` is a module over the skein algebra of the
surface, with `x • m = x · m`. -/
theorem exists_module_collarAction [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e) :
    ∃ inst : Module (SkeinAlgebra oF R A) (SkeinModule o R A),
      letI := inst
      ∀ (x : SkeinAlgebra oF R A) (m : SkeinModule o R A), x • m = collarAction h R A x m :=
  ⟨Module.compHom (SkeinModule o R A)
    ((collarAction h R A : SkeinAlgebra oF R A →ₐ[R] Module.End R (SkeinModule o R A)) :
      SkeinAlgebra oF R A →+* Module.End R (SkeinModule o R A)),
    fun _ _ => rfl⟩

/-- Scalars act through the unit: `(r • 1) · m = r • m`. -/
theorem collarAction_algebraMap [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e) (r : R)
    (m : SkeinModule o R A) :
    collarAction h R A (algebraMap R (SkeinAlgebra oF R A) r) m = r • m := by
  rw [AlgHom.commutes, Module.algebraMap_end_apply]

/-- The action on the empty link of `M` is the homomorphism of skein modules induced by the
collar: `x · [∅] = e_*(x)`. -/
theorem collarAction_mk_empty [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e)
    (x : SkeinAlgebra oF R A) :
    collarAction h R A x (SkeinModule.mk o R A ∅) =
      SkeinModule.map (thickenedOrientation oF) o R A e x :=
  h.collarAction_mk_empty R A x

/-- The action depends on the parametrisation of the boundary, which is part of the data: if
the collar is composed, at each height, with an orientation-preserving diffeomorphism `Φ` onto
the parametrising surface, the result is an end collar again, and the action along it is the
action along `e` composed with the isomorphism of skein algebras induced by `Φ`. -/
theorem collarAction_comp_prodMap [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e)
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {F₂ : Type*}
    [TopologicalSpace F₂] [ChartedSpace H₂ F₂] [IsManifold I₂ ∞ F₂] [T2Space F₂]
    {oF₂ : Manifold.Orientation I₂ F₂} (Φ : F₂ ≃ₘ^∞⟮I₂, I⟯ F) (hΦ : oF₂.Preserves oF Φ)
    (x : SkeinAlgebra oF₂ R A) (m : SkeinModule o R A) :
    ∃ h' : IsCollarOfEnd oF₂ o (e ∘ Prod.map Φ (id : ℝ → ℝ)),
      collarAction h' R A x m = collarAction h R A (SkeinAlgebra.mapAlgEquiv Φ hΦ x) m :=
  ⟨h.comp_prodMap Φ hΦ, by rw [h.collarAction_comp_prodMap R A Φ hΦ x]⟩

/-! ### The thickened surface and the torus -/

/-- The source's multiplication: along the identity collar, the skein algebra of `F` acts on the
skein module of `F × ℝ`, which is the skein algebra itself, by left multiplication. -/
theorem collarAction_thickened [T2Space F] (oF : Manifold.Orientation I F)
    (x y : SkeinAlgebra oF R A) :
    collarAction (isCollarOfEnd_thickened oF) R A x y = x * y :=
  collarAction_id oF R A x y

/-- Example: the half cylinder.  The map `(x, t) ↦ (x, e^t)` is an end collar of the thickened
surface `F × ℝ`, although it covers only the part `F × (0, ∞)`, which is not closed: an end collar
need not be surjective.  Along this collar an element `x` of the skein algebra sends the class of
the empty link to the image of `x` under the homomorphism of skein modules induced by the
collar. -/
theorem exists_collarAction_up_mk_empty [T2Space F] (oF : Manifold.Orientation I F)
    (x : SkeinAlgebra oF R A) :
    ∃ h : IsCollarOfEnd oF (thickenedOrientation oF) (Prod.map (id : F → F) Height.up),
      collarAction h R A x (SkeinModule.mk (thickenedOrientation oF) R A ∅) =
        SkeinModule.map (thickenedOrientation oF) (thickenedOrientation oF) R A
          (Prod.map (id : F → F) Height.up) x :=
  ⟨isCollarOfEnd_up oF, (isCollarOfEnd_up oF).collarAction_mk_empty R A x⟩

/-- The torus: the curve of slope `(1, 0)` acts on the curve of slope `(0, 1)` of the cylinder
over the torus by the product-to-sum formula `(1, 0)_T · (0, 1)_T = A (1, 1)_T + A⁻¹ (1, -1)_T`
of Frohman and Gelca. -/
theorem collarAction_torus_one_zero :
    collarAction (isCollarOfEnd_thickened Surface.torusOrientation) R A (torusThreaded R A (1, 0))
        (torusThreaded R A (0, 1)) =
      (A : R) • torusThreaded R A (1, 1) + ((A⁻¹ : Rˣ) : R) • torusThreaded R A (1, -1) := by
  rw [collarAction_thickened]
  have h := (torusThreaded_isThreadedFamily R A).2.2 (1, 0) (0, 1)
  simpa [TorusProductToSum.det, TorusProductToSum.zp] using h

/-- The torus: in the other order the coefficients are exchanged,
`(0, 1)_T · (1, 0)_T = A⁻¹ (1, 1)_T + A (1, -1)_T`; the action is on the left. -/
theorem collarAction_torus_zero_one :
    collarAction (isCollarOfEnd_thickened Surface.torusOrientation) R A (torusThreaded R A (0, 1))
        (torusThreaded R A (1, 0)) =
      ((A⁻¹ : Rˣ) : R) • torusThreaded R A (1, 1) + (A : R) • torusThreaded R A (1, -1) := by
  rw [collarAction_thickened]
  have h := (torusThreaded_isThreadedFamily R A).2.2 (0, 1) (1, 0)
  have h2 : torusThreaded R A ((0, 1) - (1, 0)) = torusThreaded R A (1, -1) := by
    have := (torusThreaded_isThreadedFamily R A).2.1 (1, -1)
    simpa using this
  rw [h2] at h
  simpa [TorusProductToSum.det, TorusProductToSum.zp] using h

/-- The action is on the left, and the two orders differ: over a field, if `A² ≠ 1`, the curve
of slope `(1, 0)` acts on the curve of slope `(0, 1)` of the cylinder over the torus otherwise
than the curve of slope `(0, 1)` acts on the curve of slope `(1, 0)`. -/
theorem collarAction_torus_ne_swap {k : Type*} [Field k] (A : kˣ) (hA : (A : k) ^ 2 ≠ 1) :
    collarAction (isCollarOfEnd_thickened Surface.torusOrientation) k A (torusThreaded k A (1, 0))
        (torusThreaded k A (0, 1)) ≠
      collarAction (isCollarOfEnd_thickened Surface.torusOrientation) k A
        (torusThreaded k A (0, 1)) (torusThreaded k A (1, 0)) := by
  rw [collarAction_torus_one_zero, collarAction_torus_zero_one]
  intro h
  have h1 : ((A : k) - ((A⁻¹ : kˣ) : k)) •
      (torusThreaded k A (1, 1) - torusThreaded k A (1, -1)) = 0 := by
    have h2 : ((A : k) - ((A⁻¹ : kˣ) : k)) •
        (torusThreaded k A (1, 1) - torusThreaded k A (1, -1)) =
        ((A : k) • torusThreaded k A (1, 1) + ((A⁻¹ : kˣ) : k) • torusThreaded k A (1, -1)) -
          (((A⁻¹ : kˣ) : k) • torusThreaded k A (1, 1) + (A : k) • torusThreaded k A (1, -1)) := by
      simp only [sub_smul, smul_sub]
      abel
    rw [h2, h, sub_self]
  have h3 : (A : k) - ((A⁻¹ : kˣ) : k) ≠ 0 := by
    intro h0
    apply hA
    rw [sq]
    nth_rewrite 2 [sub_eq_zero.1 h0]
    exact A.mul_inv
  have h4 := (torusThreaded_eq_iff k A (v := (1, 1)) (w := (1, -1)) (by simp) (by simp)).1
    (sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left h3))
  rcases h4 with h4 | h4 <;> simp [Prod.ext_iff] at h4

/-- The isomorphism of skein algebras induced by the Dehn twist `(a, b) ↦ (a, a b)` of
the torus sends the curve of slope `(1, 0)` to the curve of slope `(1, 1)`. -/
private theorem mapAlgEquiv_dehnTwist_torusThreaded (hdet : (1 : ℤ) * 1 - 0 * 1 = 1)
    (hΦ : Surface.torusOrientation.Preserves Surface.torusOrientation
      (Torus.linDiffeomorph hdet)) :
    SkeinAlgebra.mapAlgEquiv (R := R) (A := A) (Torus.linDiffeomorph hdet) hΦ
      (torusThreaded R A (1, 0)) = torusThreaded R A (1, 1) := by
  rw [SkeinAlgebra.mapAlgEquiv_apply,
    ← mk_ofSet_torusCurve_prod_Icc R A (isCoprime_one_left : IsCoprime (1 : ℤ) 0)
      (by norm_num : (-1 : ℝ) < 1),
    ← mk_ofSet_torusCurve_prod_Icc R A (isCoprime_one_left : IsCoprime (1 : ℤ) 1)
      (by norm_num : (-1 : ℝ) < 1)]
  refine SkeinModule.map_prodMap_id_mk_of_coe_eq (Torus.linDiffeomorph hdet).contMDiff
    (Torus.linDiffeomorph hdet).injective hΦ ?_
  rw [coe_ofSet_torusCurve_prod_Icc (isCoprime_one_left : IsCoprime (1 : ℤ) 0)
      (by norm_num : (-1 : ℝ) < 1),
    coe_ofSet_torusCurve_prod_Icc (isCoprime_one_left : IsCoprime (1 : ℤ) 1)
      (by norm_num : (-1 : ℝ) < 1), prodMap_image_prod, image_id]
  congr 1
  exact (Torus.linMap_image_range_slopeMap 1 0 1 1 1 0).symm

/-- The action depends on the collar, which is part of the data, and not only on the manifold
and the surface.  The thickened torus has two end collars, the identity and the Dehn twist
`(a, b, t) ↦ (a, a b, t)`, along which the curve of slope `(1, 0)` of the torus sends the unit
to two classes, the curve of slope `(1, 0)` and the curve of slope `(1, 1)`, and these classes
differ over a ring other than zero. -/
theorem exists_collarAction_torus_dehnTwist [Nontrivial R] :
    ∃ (h₁ : IsCollarOfEnd Surface.torusOrientation
        (thickenedOrientation Surface.torusOrientation)
        (id : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ))
      (h₂ : IsCollarOfEnd Surface.torusOrientation
        (thickenedOrientation Surface.torusOrientation)
        (fun p : (Circle × Circle) × ℝ => ((p.1.1, p.1.1 * p.1.2), p.2))),
      collarAction h₁ R A (torusThreaded R A (1, 0)) 1 = torusThreaded R A (1, 0) ∧
        collarAction h₂ R A (torusThreaded R A (1, 0)) 1 = torusThreaded R A (1, 1) ∧
        torusThreaded R A (1, 0) ≠ torusThreaded R A (1, 1) := by
  have hdet : (1 : ℤ) * 1 - 0 * 1 = 1 := by norm_num
  have hΦ : Surface.torusOrientation.Preserves Surface.torusOrientation
      (Torus.linDiffeomorph hdet) :=
    Surface.preserves_torusOrientation_linMap (by norm_num)
  have h₁ := isCollarOfEnd_thickened Surface.torusOrientation
  have hfun : (id ∘ Prod.map (Torus.linDiffeomorph hdet) (id : ℝ → ℝ) :
      (Circle × Circle) × ℝ → (Circle × Circle) × ℝ) =
      fun p => ((p.1.1, p.1.1 * p.1.2), p.2) := by
    funext p
    show ((p.1.1 ^ (1 : ℤ) * p.1.2 ^ (0 : ℤ), p.1.1 ^ (1 : ℤ) * p.1.2 ^ (1 : ℤ)), p.2) = _
    simp
  have key : ∀ (e' : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ)
      (_ : id ∘ Prod.map (Torus.linDiffeomorph hdet) (id : ℝ → ℝ) = e')
      (h' : IsCollarOfEnd Surface.torusOrientation
        (thickenedOrientation Surface.torusOrientation) e'),
      collarAction h' R A (torusThreaded R A (1, 0)) 1 = torusThreaded R A (1, 1) := by
    rintro e' rfl h'
    rw [h₁.collarAction_comp_prodMap R A (Torus.linDiffeomorph hdet) hΦ,
      mapAlgEquiv_dehnTwist_torusThreaded R A hdet hΦ, collarAction_thickened, mul_one]
  refine ⟨h₁, hfun ▸ h₁.comp_prodMap (Torus.linDiffeomorph hdet) hΦ, ?_, key _ hfun _,
    fun h => ?_⟩
  · rw [collarAction_thickened, mul_one]
  · rcases (torusThreaded_eq_iff R A (by simp) (by simp)).1 h with h' | h' <;>
      simp [Prod.ext_iff] at h'

/-! ### The solid torus -/

/-- Example of the source's kind, a solid torus: the open solid torus `|w| < |z|` of real
projective three-space, around the circle `w = 0`, lacks its boundary torus `|w| = |z|`, and the
map `(x, t) ↦ torusChart (x, -e^{-t})` is an end collar of it.  It parametrises the tori
`|w| = c |z|` with `0 < c < 1`, and `c` increases to `1` as the height grows. -/
theorem isCollarOfEnd_lower :
    IsCollarOfEnd Surface.torusOrientation (RP3.modelOrientation.restrictOpens RP3.openSolidA)
      RP3.lower := by
  refine ⟨fun x => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => RP3.contMDiff_lower y)
    ⟨injective_mfderiv_of_preserves RP3.preserves_lower x,
      surjective_mfderiv_of_preserves RP3.preserves_lower x⟩,
    RP3.injective_lower, RP3.preserves_lower, ?_⟩
  have hK : IsCompact (RP3.torusChart '' (univ ×ˢ Icc (-1 : ℝ) 0)) :=
    (isCompact_univ.prod isCompact_Icc).image RP3.contMDiff_torusChart.continuous
  have h : RP3.lower '' {p | 0 ≤ p.2} =
      Subtype.val ⁻¹' (RP3.torusChart '' (univ ×ˢ Icc (-1 : ℝ) 0)) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : (0 : ℝ) ≤ p.2 := hp
      refine ⟨(p.1, Height.down p.2), ⟨mem_univ _, ?_, (Height.down_neg _).le⟩, rfl⟩
      have h1 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      unfold Height.down
      linarith
    · rintro ⟨⟨x, s⟩, ⟨-, hs⟩, hq⟩
      have hs0 : s < 0 := by
        rw [← RP3.torusChart_mem_openSolidA_iff x s, hq]
        exact q.2
      refine ⟨(x, -Real.log (-s)), ?_, Subtype.ext ?_⟩
      · exact neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith [hs.1]))
      · rw [← hq]
        show RP3.torusChart (x, Height.down (-Real.log (-s))) = RP3.torusChart (x, s)
        unfold Height.down
        rw [neg_neg, Real.exp_log (by linarith), neg_neg]
  rw [h]
  exact hK.isClosed.preimage continuous_subtype_val

/-- The solid torus: the element `(1, 1)_T + A⁻³ (1, 0)_T` of the skein algebra of the torus acts
on the empty link of the solid torus by zero, since the curve of slope `(1, 1)`, pushed into the
solid torus, is the longitude with one twist of its framing.  This is one of the two relations
of Frohman and Gelca which present the skein module of the solid torus over the skein algebra
of the torus. -/
theorem collarAction_lower_diagonal :
    collarAction isCollarOfEnd_lower R A
        (torusThreaded R A (1, 1) + (((A⁻¹ : Rˣ) : R) ^ 3) • torusThreaded R A (1, 0))
        (SkeinModule.mk (RP3.modelOrientation.restrictOpens RP3.openSolidA) R A ∅) = 0 := by
  rw [isCollarOfEnd_lower.collarAction_mk_empty R A, map_add, map_smul,
    RP3.map_lower_torusThreaded R A 1
      (RP3.isBandFamilyMod_helix 1 (left_mem_Icc.2 zero_le_one))
      (fun _ s t => RP3.helix_zero_apply 1 s t),
    RP3.map_lower_torusThreaded R A 0
      (RP3.isBandFamilyMod_helix 0 (left_mem_Icc.2 zero_le_one))
      (fun _ s t => RP3.helix_zero_apply 0 s t),
    RP3.mk_link_helix_one A, ← add_smul]
  have h : (((-(A ^ 3)) ^ (-1 : ℤ) : Rˣ) : R) + ((A⁻¹ : Rˣ) : R) ^ 3 = 0 := by
    rw [zpow_neg_one, ← Units.val_pow_eq_pow_val, inv_neg, Units.val_neg, inv_pow,
      neg_add_cancel]
  rw [h, zero_smul]

/-! ### The solid torus `S¹ × ℝ²` -/

open Knot.SphereTube in
/-- Example of the source's kind, the solid torus `S¹ × ℝ²` with the thickened torus as the
collar of its end: the complement of the great circle of the 3-sphere, which a diffeomorphism
`Ξ` carries onto `(S¹ × ℝ) × ℝ`, the longitudes `S¹ × 1` of the levels of the collar going to the
circles `(S¹ × 0) × eᵗ`.  It has an orientation for which the collar of the standard tube of the
great circle is an end collar.  Along it the meridian `(0, 1)_T` acts on the empty link by
`-(A² + A⁻²)`, every class of the skein module is the image `x · ∅` of an element `x` of the
skein algebra of the torus, and the classes `(1, 0)_Tᵏ · ∅`, `k ≥ 0`, of the parallel copies of
the core form a basis of the skein module. -/
theorem exists_collarAction_solidTorus :
    ∃ (o : Manifold.Orientation (𝓡 3) greatCircle.complement)
      (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0)))
      (Ξ : greatCircle.complement → (Circle × ℝ) × ℝ),
      IsLocalDiffeomorph (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ Ξ ∧ Bijective Ξ ∧
      (∀ (a : Circle) (t : ℝ), Ξ (tubeCollar (tube 0) ((a, 1), t)) = ((a, 0), Real.exp t)) ∧
      collarAction h R A (torusThreaded R A (0, 1)) (SkeinModule.mk o R A ∅) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • SkeinModule.mk o R A ∅) ∧
      (∀ m : SkeinModule o R A, ∃ x : SkeinAlgebra Surface.torusOrientation R A,
        collarAction h R A x (SkeinModule.mk o R A ∅) = m) ∧
      ∃ b : Module.Basis ℕ R (SkeinModule o R A), ∀ k : ℕ,
        b k = (collarAction h R A (torusThreaded R A (1, 0)) ^ k) (SkeinModule.mk o R A ∅) := by
  obtain ⟨o, h⟩ := UnknotComplement.exists_isCollarOfEnd_tubeCollar
  obtain ⟨Ξ, h1, h2, -, h4⟩ := UnknotComplement.exists_diffeomorph_thickAnnulus o
  refine ⟨o, h, Ξ, h1, h2, h4, ?_, greatCircle_exists_collarAction_empty h R A,
    UnknotComplement.exists_basis_collarAction_pow_empty h R A⟩
  rw [h.collarAction_mk_empty R A, UnknotComplement.map_torusThreaded_zero_one R A
    h.1.contMDiff h.2.1 h.2.2.1 fun p => rfl, sq, sq]

/-! ### Handlebodies -/

/-- Example of the source's kind: the interior of the first handlebody of a Heegaard splitting
of the 3-sphere along a closed oriented surface `F` of genus `g`, a solid torus for `g = 1`,
with the collar of its boundary surface, is a manifold with an end collar. -/
theorem isCollarOfEnd_heegaard {g : ℕ} (s : WRT.HeegaardSplitting oF g) :
    IsCollarOfEnd oF s.lowerOrientation s.collar :=
  s.isCollarOfEnd_collar

/-- The action of the skein algebra of the Heegaard surface on the skein module of the first
handlebody through the collar, from which the operators on the Witten–Reshetikhin–Turaev spaces
are made (`WRT.BHMVSpace.collarAction`), is the collar action along the collar of the
handlebody. -/
theorem collarAction_heegaard [T2Space F] {g : ℕ} (s : WRT.HeegaardSplitting oF g)
    (x : SkeinAlgebra oF R A) (u : SkeinModule s.lowerOrientation R A) :
    collarAction (isCollarOfEnd_heegaard s) R A x u = WRT.BHMVSpace.collarAction s R A x u := by
  rw [s.collarAction_eq R A]
  rfl

end Skein.CollarActionSanity
